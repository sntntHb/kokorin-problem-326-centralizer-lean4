/-
  Formalization of the Counterexample Construction Refuting Problem 3.26
  (A. I. Kokorin, Linearly Ordered Groups [KK72], Problem 28;
   V. V. Bludov, A. M. W. Glass, V. M. Kopytov, N. Ya. Medvedev,
   Unsolved Problems in Ordered and Orderable Groups, arXiv:0906.2621, lines 974-975).

  Problem 3.26 asks:
    "If the centraliser of a relatively convex subgroup is R*-isolated,
     then is the centraliser relatively convex?"

  We construct an explicit counterexample functor (Q, F, pi) |-> (G, C) where:
    - Q is any left-orderable R*-group that is not bi-orderable
      (existence established in [B295], [R296], [BL], arXiv:2303.07499, arXiv:2504.08084),
    - F is any bi-orderable group with a surjection pi : F ->> Q (e.g., a free group),
    - C = FSupp Q Z is the free abelian group on Q equipped with the Hahn
      lexicographic order induced by a left-invariant total order on Q,
    - G = C \rtimes_pi F is the semidirect product with F acting on C via pi.

  We prove in pure Lean 4 (zero external imports):
    1. G is bi-orderable.
    2. C_sub = {(c, 1)} is relatively convex in G.
    3. Z = Centralizer G C_sub = {(c, f) | pi(f) = 1} is R*-isolated (and root-isolated).
    4. Z is NOT relatively convex in G.
-/

universe u v

class MyGroup (G : Type u) where
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  inv_mul_self : ∀ a : G, mul (inv a) a = one

namespace MyGroup

variable {G : Type u} [MyGroup G]

theorem mul_left_cancel {a b c : G} (h : mul a b = mul a c) : b = c := by
  have h1 : mul (inv a) (mul a b) = mul (inv a) (mul a c) := congrArg (mul (inv a)) h
  rw [← mul_assoc, ← mul_assoc, inv_mul_self, one_mul, one_mul] at h1
  exact h1

theorem mul_inv_self (a : G) : mul a (inv a) = one := by
  have h : mul (inv a) (mul a (inv a)) = mul (inv a) one := by
    rw [← mul_assoc, inv_mul_self, one_mul, mul_one]
  exact mul_left_cancel h

theorem mul_right_cancel {a b c : G} (h : mul a c = mul b c) : a = b := by
  have h1 : mul (mul a c) (inv c) = mul (mul b c) (inv c) := congrArg (fun x => mul x (inv c)) h
  rw [mul_assoc, mul_assoc, mul_inv_self, mul_one, mul_one] at h1
  exact h1

theorem inv_inv (a : G) : inv (inv a) = a := by
  have h : mul (inv a) (inv (inv a)) = mul (inv a) a := by
    rw [mul_inv_self, inv_mul_self]
  exact mul_left_cancel h

theorem inv_one : inv (one : G) = one := by
  have h : mul (one : G) (inv one) = mul one one := by
    rw [mul_inv_self, one_mul]
  exact mul_left_cancel h

theorem mul_inv_rev (a b : G) : inv (mul a b) = mul (inv b) (inv a) := by
  have h : mul (mul a b) (inv (mul a b)) = mul (mul a b) (mul (inv b) (inv a)) := by
    rw [mul_inv_self, mul_assoc, ← mul_assoc b (inv b) (inv a), mul_inv_self, one_mul, mul_inv_self]
  exact mul_left_cancel h

theorem eq_inv_of_mul_eq_one {a b : G} (h : mul a b = one) : a = inv b := by
  have h1 : mul a b = mul (inv b) b := by rw [h, inv_mul_self]
  exact mul_right_cancel h1

theorem inv_eq_of_mul_eq_one {a b : G} (h : mul a b = one) : b = inv a := by
  have h1 : mul a b = mul a (inv a) := by rw [h, mul_inv_self]
  exact mul_left_cancel h1

def conj (g x : G) : G := mul (mul g x) (inv g)

theorem conj_one (g : G) : conj g one = one := by
  simp [conj, mul_one, mul_inv_self]

theorem conj_mul (g x y : G) : conj g (mul x y) = mul (conj g x) (conj g y) := by
  simp only [conj]
  rw [mul_assoc (mul g x) (inv g) (mul (mul g y) (inv g))]
  rw [← mul_assoc (inv g) (mul g y) (inv g)]
  rw [← mul_assoc (inv g) g y, inv_mul_self, one_mul]
  rw [← mul_assoc (mul g x) y (inv g), mul_assoc g x y]

end MyGroup

structure GroupHom (F : Type u) (Q : Type v) [MyGroup F] [MyGroup Q] where
  toFun : F → Q
  map_mul : ∀ x y : F, toFun (MyGroup.mul x y) = MyGroup.mul (toFun x) (toFun y)

namespace GroupHom

variable {F : Type u} {Q : Type v} [MyGroup F] [MyGroup Q] (π : GroupHom F Q)

theorem map_one : π.toFun MyGroup.one = MyGroup.one := by
  have h : MyGroup.mul (π.toFun MyGroup.one) (π.toFun MyGroup.one) =
           MyGroup.mul (π.toFun MyGroup.one) MyGroup.one := by
    rw [← π.map_mul, MyGroup.one_mul, MyGroup.mul_one]
  exact MyGroup.mul_left_cancel h

theorem map_inv (x : F) : π.toFun (MyGroup.inv x) = MyGroup.inv (π.toFun x) := by
  have h : MyGroup.mul (π.toFun (MyGroup.inv x)) (π.toFun x) = MyGroup.one := by
    rw [← π.map_mul, MyGroup.inv_mul_self, π.map_one]
  exact MyGroup.eq_inv_of_mul_eq_one h

theorem map_conj (x y : F) :
    π.toFun (MyGroup.conj x y) = MyGroup.conj (π.toFun x) (π.toFun y) := by
  simp [MyGroup.conj, π.map_mul, π.map_inv]

end GroupHom

/-- A left-invariant strict total order given via its positive cone. -/
structure LeftOrder (G : Type u) [MyGroup G] where
  pos : G → Prop
  pos_mul : ∀ {a b : G}, pos a → pos b → pos (MyGroup.mul a b)
  pos_irrefl : ¬ pos MyGroup.one
  pos_total : ∀ a : G, a ≠ MyGroup.one → pos a ∨ pos (MyGroup.inv a)

namespace LeftOrder

variable {G : Type u} [MyGroup G] (L : LeftOrder G)

def lt (a b : G) : Prop := L.pos (MyGroup.mul (MyGroup.inv a) b)

theorem lt_irrefl (a : G) : ¬ L.lt a a := by
  simp only [lt, MyGroup.inv_mul_self]
  exact L.pos_irrefl

theorem lt_trans {a b c : G} (hab : L.lt a b) (hbc : L.lt b c) : L.lt a c := by
  simp only [lt] at *
  have h : MyGroup.mul (MyGroup.inv a) c =
      MyGroup.mul (MyGroup.mul (MyGroup.inv a) b) (MyGroup.mul (MyGroup.inv b) c) := by
    rw [MyGroup.mul_assoc, ← MyGroup.mul_assoc b (MyGroup.inv b) c,
        MyGroup.mul_inv_self, MyGroup.one_mul]
  rw [h]
  exact L.pos_mul hab hbc

theorem lt_asym {a b : G} (hab : L.lt a b) (hba : L.lt b a) : False :=
  L.lt_irrefl a (L.lt_trans hab hba)

theorem lt_trichotomy (a b : G) : L.lt a b ∨ a = b ∨ L.lt b a := by
  by_cases h : a = b
  · exact Or.inr (Or.inl h)
  · have hne : MyGroup.mul (MyGroup.inv a) b ≠ MyGroup.one := by
      intro heq
      apply h
      have h1 := MyGroup.inv_eq_of_mul_eq_one heq
      rw [MyGroup.inv_inv] at h1
      exact h1.symm
    rcases L.pos_total (MyGroup.mul (MyGroup.inv a) b) hne with hp | hn
    · exact Or.inl hp
    · rw [MyGroup.mul_inv_rev, MyGroup.inv_inv] at hn
      exact Or.inr (Or.inr hn)

theorem lt_mul_left (x : G) {a b : G} (hab : L.lt a b) :
    L.lt (MyGroup.mul x a) (MyGroup.mul x b) := by
  simp only [lt] at *
  rw [MyGroup.mul_inv_rev, MyGroup.mul_assoc, ← MyGroup.mul_assoc (MyGroup.inv x) x b,
      MyGroup.inv_mul_self, MyGroup.one_mul]
  exact hab

end LeftOrder

/-- A bi-invariant strict total order given via its normal positive cone. -/
structure BiOrder (G : Type u) [MyGroup G] where
  pos : G → Prop
  pos_mul : ∀ {a b : G}, pos a → pos b → pos (MyGroup.mul a b)
  pos_irrefl : ¬ pos MyGroup.one
  pos_total : ∀ a : G, a ≠ MyGroup.one → pos a ∨ pos (MyGroup.inv a)
  pos_conj : ∀ g : G, ∀ {p : G}, pos p → pos (MyGroup.conj g p)

def BiOrderable (G : Type u) [MyGroup G] : Prop := Nonempty (BiOrder G)

namespace BiOrder

variable {G : Type u} [MyGroup G] (O : BiOrder G)

def le (a b : G) : Prop := a = b ∨ O.pos (MyGroup.mul (MyGroup.inv a) b)

theorem le_refl (a : G) : O.le a a := Or.inl rfl

theorem le_mul_left (x : G) {a b : G} (h : O.le a b) :
    O.le (MyGroup.mul x a) (MyGroup.mul x b) := by
  rcases h with rfl | hp
  · exact Or.inl rfl
  · right
    rw [MyGroup.mul_inv_rev, MyGroup.mul_assoc, ← MyGroup.mul_assoc (MyGroup.inv x) x b,
        MyGroup.inv_mul_self, MyGroup.one_mul]
    exact hp

theorem le_trans {a b c : G} (hab : O.le a b) (hbc : O.le b c) : O.le a c := by
  rcases hab with rfl | hab
  · exact hbc
  · rcases hbc with rfl | hbc
    · exact Or.inr hab
    · right
      have h : MyGroup.mul (MyGroup.inv a) c =
          MyGroup.mul (MyGroup.mul (MyGroup.inv a) b) (MyGroup.mul (MyGroup.inv b) c) := by
        rw [MyGroup.mul_assoc, ← MyGroup.mul_assoc b (MyGroup.inv b) c,
            MyGroup.mul_inv_self, MyGroup.one_mul]
      rw [h]
      exact O.pos_mul hab hbc

theorem pos_asym {a : G} (ha : O.pos a) (hia : O.pos (MyGroup.inv a)) : False := by
  have h := O.pos_mul ha hia
  rw [MyGroup.mul_inv_self] at h
  exact O.pos_irrefl h

theorem le_antisym {a b : G} (hab : O.le a b) (_hba : O.le b a) : a = b := by
  rcases hab with rfl | hab
  · rfl
  · rcases _hba with rfl | hba
    · rfl
    · exfalso
      have h1 : MyGroup.inv (MyGroup.mul (MyGroup.inv a) b) = MyGroup.mul (MyGroup.inv b) a := by
        rw [MyGroup.mul_inv_rev, MyGroup.inv_inv]
      rw [← h1] at hba
      exact O.pos_asym hab hba

end BiOrder

structure Subgroup (G : Type u) [MyGroup G] where
  mem : G → Prop
  one_mem : mem MyGroup.one
  mul_mem : ∀ {a b : G}, mem a → mem b → mem (MyGroup.mul a b)
  inv_mem : ∀ {a : G}, mem a → mem (MyGroup.inv a)

def Convex {G : Type u} [MyGroup G] (O : BiOrder G) (H : Subgroup G) : Prop :=
  ∀ x y z : G, H.mem x → H.mem z → O.le x y → O.le y z → H.mem y

def RelativelyConvex (G : Type u) [MyGroup G] (H : Subgroup G) : Prop :=
  ∃ O : BiOrder G, Convex O H

def Centralizer (G : Type u) [MyGroup G] (H : Subgroup G) : Subgroup G where
  mem g := ∀ h : G, H.mem h → MyGroup.mul g h = MyGroup.mul h g
  one_mem h _ := by rw [MyGroup.one_mul, MyGroup.mul_one]
  mul_mem {a b} ha hb h hh := by
    rw [MyGroup.mul_assoc, hb h hh, ← MyGroup.mul_assoc, ha h hh, MyGroup.mul_assoc]
  inv_mem {a} ha h hh := by
    have h1 : MyGroup.mul a h = MyGroup.mul h a := ha h hh
    have h2 := congrArg (fun x => MyGroup.mul (MyGroup.inv a) (MyGroup.mul x (MyGroup.inv a))) h1
    rw [← MyGroup.mul_assoc (MyGroup.inv a) (MyGroup.mul a h) (MyGroup.inv a),
        ← MyGroup.mul_assoc (MyGroup.inv a) a h, MyGroup.inv_mul_self, MyGroup.one_mul] at h2
    rw [MyGroup.mul_assoc h a (MyGroup.inv a), MyGroup.mul_inv_self, MyGroup.mul_one] at h2
    exact h2.symm

def prodConj {G : Type u} [MyGroup G] : List G → G → G
  | [], _ => MyGroup.one
  | x :: xs, g => MyGroup.mul (MyGroup.conj x g) (prodConj xs g)

def RStar (G : Type u) [MyGroup G] : Prop :=
  ∀ (g : G) (xs : List G), xs ≠ [] → prodConj xs g = MyGroup.one → g = MyGroup.one

def RStarIsolated {G : Type u} [MyGroup G] (H : Subgroup G) : Prop :=
  ∀ (g : G) (xs : List G), xs ≠ [] → H.mem (prodConj xs g) → H.mem g

def powG {G : Type u} [MyGroup G] : Nat → G → G
  | 0, _ => MyGroup.one
  | n + 1, g => MyGroup.mul g (powG n g)

def RootIsolated {G : Type u} [MyGroup G] (H : Subgroup G) : Prop :=
  ∀ (g : G) (n : Nat), n ≥ 1 → H.mem (powG n g) → H.mem g

theorem rootIsolated_of_rStarIsolated {G : Type u} [MyGroup G] {H : Subgroup G}
    (hR : RStarIsolated H) : RootIsolated H := by
  intro g n hn hpow
  have hpow_eq : ∀ k : Nat, prodConj (List.replicate k MyGroup.one) g = powG k g := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [List.replicate_succ, prodConj, powG, MyGroup.conj,
        MyGroup.one_mul, MyGroup.inv_one, MyGroup.mul_one]
      rw [ih]
  rw [← hpow_eq n] at hpow
  have hne : List.replicate n (MyGroup.one : G) ≠ [] := by
    cases n with
    | zero => cases hn
    | succ k => simp
  exact hR g (List.replicate n MyGroup.one) hne hpow

/-! ## Free Abelian Group FSupp Q with Hahn Lexicographic Order -/

structure FSupp (Q : Type u) where
  fn : Q → Int
  fin : ∃ L : List Q, ∀ q : Q, fn q ≠ 0 → q ∈ L

namespace FSupp

theorem ext {Q : Type u} {a b : FSupp Q} (h : ∀ q, a.fn q = b.fn q) : a = b := by
  cases a with
  | mk f1 p1 =>
    cases b with
    | mk f2 p2 =>
      have hf : f1 = f2 := funext h
      subst hf
      rfl

def zero {Q : Type u} : FSupp Q where
  fn _ := 0
  fin := ⟨[], fun _ h => absurd rfl h⟩

def add {Q : Type u} (a b : FSupp Q) : FSupp Q where
  fn q := a.fn q + b.fn q
  fin := by
    rcases a.fin with ⟨La, hLa⟩
    rcases b.fin with ⟨Lb, hLb⟩
    refine ⟨La ++ Lb, fun q hq => ?_⟩
    by_cases ha : a.fn q = 0
    · by_cases hb : b.fn q = 0
      · exfalso; apply hq; rw [ha, hb]; rfl
      · exact List.mem_append.mpr (Or.inr (hLb q hb))
    · exact List.mem_append.mpr (Or.inl (hLa q ha))

def neg {Q : Type u} (a : FSupp Q) : FSupp Q where
  fn q := -a.fn q
  fin := by
    rcases a.fin with ⟨L, hL⟩
    refine ⟨L, fun q hq => hL q (fun h0 => hq (by rw [h0]; rfl))⟩

theorem add_assoc {Q : Type u} (a b c : FSupp Q) :
    add (add a b) c = add a (add b c) := by
  apply ext; intro q; exact Int.add_assoc (a.fn q) (b.fn q) (c.fn q)

theorem zero_add {Q : Type u} (a : FSupp Q) : add zero a = a := by
  apply ext; intro q; exact Int.zero_add (a.fn q)

theorem add_zero {Q : Type u} (a : FSupp Q) : add a zero = a := by
  apply ext; intro q; exact Int.add_zero (a.fn q)

theorem add_comm {Q : Type u} (a b : FSupp Q) : add a b = add b a := by
  apply ext; intro q; exact Int.add_comm (a.fn q) (b.fn q)

theorem neg_add_self {Q : Type u} (a : FSupp Q) : add (neg a) a = zero := by
  apply ext; intro q; exact Int.add_left_neg (a.fn q)

theorem add_neg_self {Q : Type u} (a : FSupp Q) : add a (neg a) = zero := by
  apply ext; intro q; exact Int.add_right_neg (a.fn q)

section QAction

variable {Q : Type u} [MyGroup Q]

def smul (x : Q) (a : FSupp Q) : FSupp Q where
  fn q := a.fn (MyGroup.mul (MyGroup.inv x) q)
  fin := by
    rcases a.fin with ⟨L, hL⟩
    refine ⟨L.map (MyGroup.mul x), fun q hq => ?_⟩
    have hm : MyGroup.mul (MyGroup.inv x) q ∈ L := hL _ hq
    apply List.mem_map.mpr
    refine ⟨MyGroup.mul (MyGroup.inv x) q, hm, ?_⟩
    rw [← MyGroup.mul_assoc, MyGroup.mul_inv_self, MyGroup.one_mul]

theorem smul_one (a : FSupp Q) : smul (MyGroup.one : Q) a = a := by
  apply ext; intro q
  simp [smul, MyGroup.inv_one, MyGroup.one_mul]

theorem smul_zero (x : Q) : smul x (zero : FSupp Q) = zero := by
  apply ext; intro q; rfl

theorem smul_mul (x y : Q) (a : FSupp Q) :
    smul (MyGroup.mul x y) a = smul x (smul y a) := by
  apply ext; intro q
  simp only [smul]
  rw [MyGroup.mul_inv_rev, MyGroup.mul_assoc]

theorem smul_add (x : Q) (a b : FSupp Q) :
    smul x (add a b) = add (smul x a) (smul x b) := by
  apply ext; intro q; rfl

theorem smul_neg (x : Q) (a : FSupp Q) :
    smul x (neg a) = neg (smul x a) := by
  apply ext; intro q; rfl

noncomputable def eOne : FSupp Q where
  fn q := @ite Int (q = MyGroup.one) (Classical.propDecidable _) 1 0
  fin := ⟨[MyGroup.one], fun q hq => by
    by_cases h : q = MyGroup.one
    · subst h; simp
    · exfalso; apply hq; simp [h]⟩

theorem smul_eOne_eq_eOne {x : Q} (h : smul x (eOne : FSupp Q) = eOne) :
    x = MyGroup.one := by
  have hx : (smul x (eOne : FSupp Q)).fn x = (eOne : FSupp Q).fn x :=
    congrArg (fun c => c.fn x) h
  simp only [smul, eOne, MyGroup.inv_mul_self] at hx
  by_cases h1 : x = MyGroup.one
  · exact h1
  · exfalso
    simp [h1] at hx

end QAction

/-! ### Hahn Lexicographic Positive Cone on FSupp Q -/

section HahnOrder

variable {Q : Type u} [MyGroup Q] (L : LeftOrder Q)

def IsPosC (c : FSupp Q) : Prop :=
  ∃ m : Q, c.fn m > 0 ∧ ∀ q : Q, L.lt m q → c.fn q = 0

theorem isPosC_irrefl : ¬ IsPosC L (zero : FSupp Q) := by
  rintro ⟨m, hm, _⟩
  have hz : (zero : FSupp Q).fn m = 0 := rfl
  rw [hz] at hm
  exact absurd hm (by decide)

theorem isPosC_add {a b : FSupp Q} (ha : IsPosC L a) (hb : IsPosC L b) :
    IsPosC L (add a b) := by
  rcases ha with ⟨m1, hm1_pos, hm1_max⟩
  rcases hb with ⟨m2, hm2_pos, hm2_max⟩
  rcases L.lt_trichotomy m1 m2 with h12 | rfl | h21
  · refine ⟨m2, ?_, ?_⟩
    · have h0 : a.fn m2 = 0 := hm1_max m2 h12
      simp only [add, h0, Int.zero_add]
      exact hm2_pos
    · intro q hmq
      simp only [add, hm1_max q (L.lt_trans h12 hmq), hm2_max q hmq]; rfl
  · refine ⟨m1, ?_, ?_⟩
    · simp only [add]
      exact Int.add_pos hm1_pos hm2_pos
    · intro q hmq
      simp only [add, hm1_max q hmq, hm2_max q hmq]; rfl
  · refine ⟨m1, ?_, ?_⟩
    · have h0 : b.fn m1 = 0 := hm2_max m1 h21
      simp only [add, h0, Int.add_zero]
      exact hm1_pos
    · intro q hmq
      simp only [add, hm1_max q hmq, hm2_max q (L.lt_trans h21 hmq)]; rfl

private theorem list_exists_max (xs : List Q) (hne : xs ≠ []) :
    ∃ m : Q, m ∈ xs ∧ ∀ q : Q, q ∈ xs → q = m ∨ L.lt q m := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases xs with
    | nil =>
      refine ⟨x, by simp, fun q hq => ?_⟩
      simp at hq
      exact Or.inl hq
    | cons y ys =>
      have hne' : y :: ys ≠ [] := by simp
      rcases ih hne' with ⟨m, hm_mem, hm_max⟩
      rcases L.lt_trichotomy x m with hxm | rfl | hmx
      · refine ⟨m, List.mem_cons_of_mem x hm_mem, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact Or.inr hxm
        · exact hm_max q hq'
      · refine ⟨x, List.mem_cons_self .., fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact Or.inl rfl
        · exact hm_max q hq'
      · refine ⟨x, List.mem_cons_self .., fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact Or.inl rfl
        · rcases hm_max q hq' with rfl | hqm
          · exact Or.inr hmx
          · exact Or.inr (L.lt_trans hqm hmx)

theorem isPosC_total {c : FSupp Q} (hc : c ≠ zero) :
    IsPosC L c ∨ IsPosC L (neg c) := by
  classical
  rcases c.fin with ⟨supL, hsupL⟩
  let nzList := supL.filter (fun q => decide (c.fn q ≠ 0))
  have hne : nzList ≠ [] := by
    intro hemp
    apply hc
    apply ext; intro q
    by_cases hq : c.fn q = 0
    · exact hq
    · have hmem : q ∈ supL := hsupL q hq
      have hmem_nz : q ∈ nzList := List.mem_filter.mpr ⟨hmem, decide_eq_true hq⟩
      rw [hemp] at hmem_nz
      cases hmem_nz
  rcases list_exists_max L nzList hne with ⟨m, hm_mem, hm_max⟩
  have hm_nz : c.fn m ≠ 0 := by
    have hf := (List.mem_filter.mp hm_mem).2
    exact of_decide_eq_true hf
  have hm_top : ∀ q : Q, L.lt m q → c.fn q = 0 := by
    intro q hmq
    by_cases hq_nz : c.fn q = 0
    · exact hq_nz
    · exfalso
      have hmem_q : q ∈ nzList := List.mem_filter.mpr ⟨hsupL q hq_nz, decide_eq_true hq_nz⟩
      rcases hm_max q hmem_q with rfl | hqm
      · exact L.lt_irrefl q hmq
      · exact L.lt_asym hmq hqm
  by_cases hpos : c.fn m > 0
  · exact Or.inl ⟨m, hpos, hm_top⟩
  · right
    refine ⟨m, ?_, fun q hmq => ?_⟩
    · simp only [neg]; omega
    · simp only [neg, hm_top q hmq]; rfl

theorem isPosC_smul (x : Q) {c : FSupp Q} (hc : IsPosC L c) :
    IsPosC L (smul x c) := by
  rcases hc with ⟨m, hm_pos, hm_max⟩
  refine ⟨MyGroup.mul x m, ?_, ?_⟩
  · simp only [smul, ← MyGroup.mul_assoc, MyGroup.inv_mul_self, MyGroup.one_mul]
    exact hm_pos
  · intro q hxq
    simp only [smul]
    apply hm_max
    have hlt := L.lt_mul_left (MyGroup.inv x) hxq
    rw [← MyGroup.mul_assoc, MyGroup.inv_mul_self, MyGroup.one_mul] at hlt
    exact hlt

end HahnOrder

end FSupp

/-! ## Semidirect Product G = C \rtimes_\pi F -/

structure SDP {Q : Type u} {F : Type v} [MyGroup Q] [MyGroup F] (π : GroupHom F Q) where
  c : FSupp Q
  f : F

namespace SDP

section Construction

variable {Q : Type u} {F : Type v} [MyGroup Q] [MyGroup F] {π : GroupHom F Q}

def mul (a b : SDP π) : SDP π :=
  ⟨FSupp.add a.c (FSupp.smul (π.toFun a.f) b.c), MyGroup.mul a.f b.f⟩

def one : SDP π := ⟨FSupp.zero, MyGroup.one⟩

def inv (a : SDP π) : SDP π :=
  ⟨FSupp.neg (FSupp.smul (π.toFun (MyGroup.inv a.f)) a.c), MyGroup.inv a.f⟩

theorem ext {a b : SDP π} (hc : a.c = b.c) (hf : a.f = b.f) : a = b := by
  cases a; cases b; simp only at hc hf; subst hc; subst hf; rfl

theorem mul_assoc (a b d : SDP π) :
    mul (mul a b) d = mul a (mul b d) := by
  apply ext
  · simp only [mul, FSupp.add_assoc, FSupp.smul_add, π.map_mul, FSupp.smul_mul]
  · exact MyGroup.mul_assoc a.f b.f d.f

theorem one_mul (a : SDP π) : mul one a = a := by
  apply ext
  · simp only [mul, one, π.map_one, FSupp.smul_one, FSupp.zero_add]
  · exact MyGroup.one_mul a.f

theorem mul_one (a : SDP π) : mul a one = a := by
  apply ext
  · simp only [mul, one, FSupp.smul_zero, FSupp.add_zero]
  · exact MyGroup.mul_one a.f

theorem inv_mul_self (a : SDP π) : mul (inv a) a = one := by
  apply ext
  · simp only [mul, inv, one, FSupp.neg_add_self]
  · exact MyGroup.inv_mul_self a.f

instance instMyGroup : MyGroup (SDP π) where
  mul := mul
  one := one
  inv := inv
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  inv_mul_self := inv_mul_self

theorem zero_mul (f1 f2 : F) :
    MyGroup.mul (⟨FSupp.zero, f1⟩ : SDP π) ⟨FSupp.zero, f2⟩ = ⟨FSupp.zero, MyGroup.mul f1 f2⟩ := by
  apply ext
  · simp only [MyGroup.mul, mul, FSupp.smul_zero, FSupp.zero_add]
  · rfl

theorem zero_inv (f : F) :
    MyGroup.inv (⟨FSupp.zero, f⟩ : SDP π) = ⟨FSupp.zero, MyGroup.inv f⟩ := by
  apply ext
  · simp only [MyGroup.inv, inv, FSupp.smul_zero]
    apply FSupp.ext; intro q; rfl
  · rfl

theorem zero_conj (fx f : F) :
    MyGroup.conj (⟨FSupp.zero, fx⟩ : SDP π) ⟨FSupp.zero, f⟩ = ⟨FSupp.zero, MyGroup.conj fx f⟩ := by
  simp only [MyGroup.conj]
  rw [zero_mul, zero_inv, zero_mul]

/-- Lexicographic bi-order on G = C \rtimes_\pi F. -/
def sdpBiOrder (LQ : LeftOrder Q) (OF : BiOrder F) : BiOrder (SDP π) where
  pos g := OF.pos g.f ∨ (g.f = MyGroup.one ∧ FSupp.IsPosC LQ g.c)
  pos_mul {a b} ha hb := by
    change OF.pos (MyGroup.mul a.f b.f) ∨
        (MyGroup.mul a.f b.f = MyGroup.one ∧
         FSupp.IsPosC LQ (FSupp.add a.c (FSupp.smul (π.toFun a.f) b.c)))
    rcases ha with haf | ⟨ha1, hac⟩
    · rcases hb with hbf | ⟨hb1, _⟩
      · exact Or.inl (OF.pos_mul haf hbf)
      · rw [hb1, MyGroup.mul_one]; exact Or.inl haf
    · rcases hb with hbf | ⟨hb1, hbc⟩
      · rw [ha1, MyGroup.one_mul]; exact Or.inl hbf
      · right
        refine ⟨by rw [ha1, hb1, MyGroup.one_mul], ?_⟩
        rw [ha1, π.map_one, FSupp.smul_one]
        exact FSupp.isPosC_add LQ hac hbc
  pos_irrefl := by
    rintro (hf | ⟨_, hc⟩)
    · exact OF.pos_irrefl hf
    · exact FSupp.isPosC_irrefl LQ hc
  pos_total g hg := by
    by_cases hf : g.f = MyGroup.one
    · have hcn : g.c ≠ FSupp.zero := by
        intro hcz
        apply hg
        exact ext hcz hf
      rcases FSupp.isPosC_total LQ hcn with hcpos | hcneg
      · exact Or.inl (Or.inr ⟨hf, hcpos⟩)
      · right; right
        refine ⟨by change MyGroup.inv g.f = MyGroup.one; rw [hf, MyGroup.inv_one], ?_⟩
        change FSupp.IsPosC LQ (FSupp.neg (FSupp.smul (π.toFun (MyGroup.inv g.f)) g.c))
        rw [hf, MyGroup.inv_one, π.map_one, FSupp.smul_one]
        exact hcneg
    · rcases OF.pos_total g.f hf with hfp | hfn
      · exact Or.inl (Or.inl hfp)
      · exact Or.inr (Or.inl hfn)
  pos_conj g {p} hp := by
    change OF.pos (MyGroup.conj g.f p.f) ∨
        (MyGroup.conj g.f p.f = MyGroup.one ∧ _)
    rcases hp with hpf | ⟨hp1, hpc⟩
    · exact Or.inl (OF.pos_conj g.f hpf)
    · right
      have hf1 : MyGroup.conj g.f p.f = MyGroup.one := by
        rw [hp1, MyGroup.conj_one]
      refine ⟨hf1, ?_⟩
      change FSupp.IsPosC LQ
        (FSupp.add
          (FSupp.add g.c (FSupp.smul (π.toFun g.f) p.c))
          (FSupp.smul (π.toFun (MyGroup.mul g.f p.f))
            (FSupp.neg (FSupp.smul (π.toFun (MyGroup.inv g.f)) g.c))))
      rw [hp1, MyGroup.mul_one, FSupp.smul_neg, ← FSupp.smul_mul,
          ← π.map_mul, MyGroup.mul_inv_self, π.map_one, FSupp.smul_one]
      have hc_eq :
          FSupp.add
            (FSupp.add g.c (FSupp.smul (π.toFun g.f) p.c))
            (FSupp.neg g.c) =
          FSupp.smul (π.toFun g.f) p.c := by
        rw [FSupp.add_comm g.c (FSupp.smul (π.toFun g.f) p.c),
            FSupp.add_assoc, FSupp.add_neg_self, FSupp.add_zero]
      rw [hc_eq]
      exact FSupp.isPosC_smul LQ (π.toFun g.f) hpc

def CSub (π : GroupHom F Q) : Subgroup (SDP π) where
  mem g := g.f = MyGroup.one
  one_mem := rfl
  mul_mem {a b} ha hb := by
    change MyGroup.mul a.f b.f = MyGroup.one
    rw [ha, hb, MyGroup.one_mul]
  inv_mem {a} ha := by
    change MyGroup.inv a.f = MyGroup.one
    rw [ha, MyGroup.inv_one]

theorem CSub_convex (LQ : LeftOrder Q) (OF : BiOrder F) :
    Convex (sdpBiOrder LQ OF : BiOrder (SDP π)) (CSub π) := by
  let O : BiOrder (SDP π) := sdpBiOrder LQ OF
  intro x y z hx hz hxy hyz
  change y.f = MyGroup.one
  change x.f = MyGroup.one at hx
  change z.f = MyGroup.one at hz
  have hxy_f : O.le x y → x.f = y.f ∨ OF.pos (MyGroup.mul (MyGroup.inv x.f) y.f) := by
    intro h
    rcases h with rfl | hpos
    · exact Or.inl rfl
    · rcases hpos with hfp | ⟨hf1, _⟩
      · exact Or.inr hfp
      · left
        have hf1' : MyGroup.mul (MyGroup.inv x.f) y.f = MyGroup.one := hf1
        have h1 := MyGroup.inv_eq_of_mul_eq_one hf1'
        rw [MyGroup.inv_inv] at h1
        exact h1.symm
  have hyz_f : O.le y z → y.f = z.f ∨ OF.pos (MyGroup.mul (MyGroup.inv y.f) z.f) := by
    intro h
    rcases h with rfl | hpos
    · exact Or.inl rfl
    · rcases hpos with hfp | ⟨hf1, _⟩
      · exact Or.inr hfp
      · left
        have hf1' : MyGroup.mul (MyGroup.inv y.f) z.f = MyGroup.one := hf1
        have h1 := MyGroup.inv_eq_of_mul_eq_one hf1'
        rw [MyGroup.inv_inv] at h1
        exact h1.symm
  rcases hxy_f hxy with h1 | h1p
  · rw [← h1, hx]
  · rcases hyz_f hyz with h2 | h2p
    · rw [h2, hz]
    · exfalso
      rw [hx, MyGroup.inv_one, MyGroup.one_mul] at h1p
      rw [hz, MyGroup.mul_one] at h2p
      exact OF.pos_asym h1p h2p

theorem CSub_rel_convex (LQ : LeftOrder Q) (OF : BiOrder F) :
    RelativelyConvex (SDP π) (CSub π) :=
  ⟨sdpBiOrder LQ OF, CSub_convex LQ OF⟩

theorem CSub_normal (g h : SDP π) (hh : (CSub π).mem h) :
    (CSub π).mem (MyGroup.conj g h) := by
  change MyGroup.conj g.f h.f = MyGroup.one
  have hf1 : h.f = MyGroup.one := hh
  rw [hf1, MyGroup.conj_one]

theorem centralizer_CSub_iff (g : SDP π) :
    (Centralizer (SDP π) (CSub π)).mem g ↔ π.toFun g.f = MyGroup.one := by
  constructor
  · intro hg
    have hh : (CSub π).mem ⟨FSupp.eOne, MyGroup.one⟩ := rfl
    have heq := hg ⟨FSupp.eOne, MyGroup.one⟩ hh
    have hc : (mul g ⟨FSupp.eOne, MyGroup.one⟩).c =
              (mul ⟨FSupp.eOne, MyGroup.one⟩ g).c := congrArg SDP.c heq
    simp only [mul, π.map_one, FSupp.smul_one] at hc
    have hc' : ∀ q, (FSupp.add g.c (FSupp.smul (π.toFun g.f) FSupp.eOne)).fn q =
                    (FSupp.add FSupp.eOne g.c).fn q := fun q => congrArg (fun x => x.fn q) hc
    have hsm : FSupp.smul (π.toFun g.f) (FSupp.eOne : FSupp Q) = FSupp.eOne := by
      apply FSupp.ext; intro q
      have hq := hc' q
      simp only [FSupp.add] at hq
      omega
    exact FSupp.smul_eOne_eq_eOne hsm
  · intro hpi h hh
    apply ext
    · simp only [MyGroup.mul, mul, hpi, FSupp.smul_one]
      have hf1 : h.f = MyGroup.one := hh
      rw [hf1, π.map_one, FSupp.smul_one, FSupp.add_comm]
    · have hf1 : h.f = MyGroup.one := hh
      change MyGroup.mul g.f h.f = MyGroup.mul h.f g.f
      rw [hf1, MyGroup.mul_one, MyGroup.one_mul]

private theorem prodConj_f (xs : List (SDP π)) (g : SDP π) :
    (prodConj xs g).f = prodConj (xs.map SDP.f) g.f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [prodConj, List.map_cons]
    change MyGroup.mul (MyGroup.conj x.f g.f) (prodConj xs g).f =
           MyGroup.mul (MyGroup.conj x.f g.f) (prodConj (xs.map SDP.f) g.f)
    rw [ih]

private theorem map_prodConj (xs : List F) (f : F) :
    π.toFun (prodConj xs f) = prodConj (xs.map π.toFun) (π.toFun f) := by
  induction xs with
  | nil => exact π.map_one
  | cons x xs ih =>
    simp only [prodConj, List.map_cons, π.map_mul, π.map_conj, ih]

theorem centralizer_rStarIsolated (hR : RStar Q) :
    RStarIsolated (Centralizer (SDP π) (CSub π)) := by
  intro g xs hxs hmem
  rw [centralizer_CSub_iff] at hmem ⊢
  rw [prodConj_f, map_prodConj] at hmem
  have hne : (xs.map SDP.f).map π.toFun ≠ [] := by
    cases xs with
    | nil => exact absurd rfl hxs
    | cons x xs' => simp
  exact hR (π.toFun g.f) ((xs.map SDP.f).map π.toFun) hne hmem

theorem centralizer_normal (g h : SDP π)
    (hh : (Centralizer (SDP π) (CSub π)).mem h) :
    (Centralizer (SDP π) (CSub π)).mem (MyGroup.conj g h) := by
  rw [centralizer_CSub_iff] at hh ⊢
  change π.toFun (MyGroup.conj g.f h.f) = MyGroup.one
  rw [π.map_conj, hh, MyGroup.conj_one]

theorem centralizer_not_rel_convex
    (hsurj : ∀ q : Q, ∃ f : F, π.toFun f = q)
    (hnbi : ¬ BiOrderable Q) :
    ¬ RelativelyConvex (SDP π) (Centralizer (SDP π) (CSub π)) := by
  let Z := Centralizer (SDP π) (CSub π)
  rintro ⟨O, hconv⟩
  apply hnbi
  refine ⟨⟨fun q => q ≠ MyGroup.one ∧ ∃ f : F, π.toFun f = q ∧ O.pos ⟨FSupp.zero, f⟩,
    ?_, ?_, ?_, ?_⟩⟩
  · -- pos_mul
    rintro q1 q2 ⟨hq1, f1, hf1, hp1⟩ ⟨_hq2, f2, hf2, hp2⟩
    have hmul_pos : O.pos (⟨FSupp.zero, MyGroup.mul f1 f2⟩ : SDP π) := by
      rw [← zero_mul (π := π) f1 f2]
      exact O.pos_mul hp1 hp2
    have hq12 : MyGroup.mul q1 q2 ≠ MyGroup.one := by
      intro heq
      have hz : Z.mem (⟨FSupp.zero, MyGroup.mul f1 f2⟩ : SDP π) := by
        rw [centralizer_CSub_iff]
        rw [π.map_mul, hf1, hf2, heq]
      have h1le : O.le MyGroup.one (⟨FSupp.zero, f1⟩ : SDP π) := by
        right
        rw [MyGroup.inv_one, MyGroup.one_mul]
        exact hp1
      have h12le : O.le (⟨FSupp.zero, f1⟩ : SDP π) ⟨FSupp.zero, MyGroup.mul f1 f2⟩ := by
        have hstep : O.le MyGroup.one (⟨FSupp.zero, f2⟩ : SDP π) := by
          right
          rw [MyGroup.inv_one, MyGroup.one_mul]
          exact hp2
        have hlm := O.le_mul_left (⟨FSupp.zero, f1⟩ : SDP π) hstep
        rw [MyGroup.mul_one, zero_mul] at hlm
        exact hlm
      have hzf1 : Z.mem (⟨FSupp.zero, f1⟩ : SDP π) :=
        hconv MyGroup.one ⟨FSupp.zero, f1⟩ ⟨FSupp.zero, MyGroup.mul f1 f2⟩
          Z.one_mem hz h1le h12le
      rw [centralizer_CSub_iff] at hzf1
      rw [hf1] at hzf1
      exact hq1 hzf1
    refine ⟨hq12, MyGroup.mul f1 f2, by rw [π.map_mul, hf1, hf2], hmul_pos⟩
  · -- pos_irrefl
    rintro ⟨hne, _⟩
    exact hne rfl
  · -- pos_total
    intro q hq
    rcases hsurj q with ⟨f, hf⟩
    have hgne : (⟨FSupp.zero, f⟩ : SDP π) ≠ MyGroup.one := by
      intro heq
      apply hq
      have hf1 : f = MyGroup.one := congrArg SDP.f heq
      rw [← hf, hf1, π.map_one]
    rcases O.pos_total ⟨FSupp.zero, f⟩ hgne with hp | hn
    · exact Or.inl ⟨hq, f, hf, hp⟩
    · right
      have hqi : MyGroup.inv q ≠ MyGroup.one := by
        intro heq
        apply hq
        rw [← MyGroup.inv_inv q, heq, MyGroup.inv_one]
      rw [zero_inv] at hn
      exact ⟨hqi, MyGroup.inv f, by rw [π.map_inv, hf], hn⟩
  · -- pos_conj
    rintro x q ⟨hq, f, hf, hp⟩
    rcases hsurj x with ⟨fx, hfx⟩
    have hqconj : MyGroup.conj x q ≠ MyGroup.one := by
      intro heq
      apply hq
      have h1 : MyGroup.mul x q = x := by
        have h2 := congrArg (fun z => MyGroup.mul z x) heq
        dsimp only [MyGroup.conj] at h2
        rw [MyGroup.mul_assoc, MyGroup.inv_mul_self, MyGroup.mul_one, MyGroup.one_mul] at h2
        exact h2
      exact MyGroup.mul_left_cancel (h1.trans (MyGroup.mul_one x).symm)
    have hpos_conj : O.pos (⟨FSupp.zero, MyGroup.conj fx f⟩ : SDP π) := by
      rw [← zero_conj (π := π) fx f]
      exact O.pos_conj ⟨FSupp.zero, fx⟩ hp
    refine ⟨hqconj, MyGroup.conj fx f, by rw [π.map_conj, hfx, hf], hpos_conj⟩

end Construction

end SDP

/-! ## Main Theorem Refuting Problem 3.26 -/

theorem problem_3_26_refuted
    (Q : Type u) (F : Type v) [MyGroup Q] [MyGroup F]
    (LQ : LeftOrder Q) (hR : RStar Q) (hNBi : ¬ BiOrderable Q)
    (OF : BiOrder F) (π : GroupHom F Q) (hSurj : ∀ q : Q, ∃ f : F, π.toFun f = q) :
    ∃ (G : Type (max u v)) (_ : MyGroup G) (C : Subgroup G),
      BiOrderable G ∧
      (∀ g h : G, C.mem h → C.mem (MyGroup.conj g h)) ∧
      RelativelyConvex G C ∧
      (∀ g h : G, (Centralizer G C).mem h → (Centralizer G C).mem (MyGroup.conj g h)) ∧
      RStarIsolated (Centralizer G C) ∧
      RootIsolated (Centralizer G C) ∧
      ¬ RelativelyConvex G (Centralizer G C) := by
  refine ⟨SDP π, SDP.instMyGroup, SDP.CSub π,
    ⟨SDP.sdpBiOrder LQ OF⟩,
    SDP.CSub_normal,
    SDP.CSub_rel_convex LQ OF,
    SDP.centralizer_normal,
    SDP.centralizer_rStarIsolated hR,
    rootIsolated_of_rStarIsolated (SDP.centralizer_rStarIsolated hR),
    SDP.centralizer_not_rel_convex hSurj hNBi⟩

#print axioms problem_3_26_refuted
