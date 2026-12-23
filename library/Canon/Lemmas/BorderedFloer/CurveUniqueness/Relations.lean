/-
Linear relations between the sides of the cut-open torus defined by a type D structure.
-/
import Canon.Lemmas.BorderedFloer.CurveClassification.Corners

/-!
# Relations between sides

A type D structure over the torus algebra filters the vectors on its corners by the sides.  For two
sides `s` and `t` the structure matrix relates a vector on the side `s` to one on the side `t`:
a vector on `s` continued to higher sides is carried to a vector that starts on `t`.  Composing
such relations along a sequence of sides gives relations that are preserved by homotopy
equivalences of reduced structures.  They serve to recover the curves of a structure.

## Main definitions

* `BorderedFloer.CurveUniqueness.push`: a matrix over the torus algebra acting on corner vectors.
* `BorderedFloer.CurveUniqueness.lead`: its action on one side.
* `BorderedFloer.CurveUniqueness.Linked`: the relation of two sides.
* `BorderedFloer.CurveUniqueness.Chain`: the composed relation along a sequence of sides.

## Main statements

* `BorderedFloer.CurveUniqueness.exists_lead_inverse`: homotopy equivalent reduced structures have
  leading maps inverse to each other that preserve all these relations.
-/

namespace BorderedFloer.CurveUniqueness

open TorusAlgebra CurveClassification

variable {G G' G'' : Type*} [Fintype G] [Fintype G'] [Fintype G'']

/-- The action of a matrix over the torus algebra on vectors indexed by sides and generators. -/
def push (A : Matrix G G' torusSubalgebra) (x : Fin 4 → G → ZMod 2) : Fin 4 → G' → ZMod 2 :=
  fun l z => ∑ k, ∑ a, x k a * (A a z).1 k l

/-- The action of a matrix over the torus algebra on the vectors of the side `k`. -/
def lead (A : Matrix G G' torusSubalgebra) (k : Fin 4) (x : G → ZMod 2) : G' → ZMod 2 :=
  fun z => ∑ a, x a * (A a z).1 k k

omit [Fintype G] [Fintype G''] in
/-- An entry of a product of matrices over the torus algebra. -/
theorem coe_mul_matrix_apply (A : Matrix G G' torusSubalgebra)
    (B : Matrix G' G'' torusSubalgebra) (a : G) (z : G'') (k l : Fin 4) :
    ((A * B) a z).1 k l = ∑ y, ∑ m, (A a y).1 k m * (B y z).1 m l := by
  simp only [Matrix.mul_apply, AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply, coe_mul_apply]

omit [Fintype G''] in
/-- The action of a product is the composite of the actions. -/
theorem push_mul (A : Matrix G G' torusSubalgebra) (B : Matrix G' G'' torusSubalgebra)
    (x : Fin 4 → G → ZMod 2) : push (A * B) x = push B (push A x) := by
  funext l z
  simp only [push, coe_mul_matrix_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  calc ∑ k, ∑ a, ∑ y, ∑ m, x k a * ((A a y).1 k m * (B y z).1 m l)
      = ∑ k, ∑ a, ∑ m, ∑ y, x k a * ((A a y).1 k m * (B y z).1 m l) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ k, ∑ m, ∑ a, ∑ y, x k a * ((A a y).1 k m * (B y z).1 m l) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ m, ∑ k, ∑ a, ∑ y, x k a * ((A a y).1 k m * (B y z).1 m l) := Finset.sum_comm
    _ = ∑ m, ∑ k, ∑ y, ∑ a, x k a * ((A a y).1 k m * (B y z).1 m l) :=
        Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ m, ∑ y, ∑ k, ∑ a, x k a * ((A a y).1 k m * (B y z).1 m l) :=
        Finset.sum_congr rfl fun m _ => Finset.sum_comm

omit [Fintype G'] in
/-- The action of a sum is the sum of the actions. -/
theorem push_add (A B : Matrix G G' torusSubalgebra) (x : Fin 4 → G → ZMod 2) :
    push (A + B) x = push A x + push B x := by
  funext l z
  simp only [push, Pi.add_apply, Matrix.add_apply, AddMemClass.coe_add, mul_add,
    Finset.sum_add_distrib]

omit [Fintype G'] in
/-- Vectors that vanish below a side are carried to such vectors. -/
theorem push_eq_zero_of_lt (A : Matrix G G' torusSubalgebra) {x : Fin 4 → G → ZMod 2}
    {s : Fin 4} (hx : ∀ k < s, x k = 0) {l : Fin 4} (hl : l < s) : push A x l = 0 := by
  funext z
  refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun a _ => ?_
  rcases lt_or_ge k s with h | h
  · simp [hx k h]
  · simp [(A a z).2.1 k l (lt_of_lt_of_le hl h)]

omit [Fintype G'] in
/-- On the lowest side that is not zero the action is the action of the diagonal block. -/
theorem push_apply_eq_lead (A : Matrix G G' torusSubalgebra) {x : Fin 4 → G → ZMod 2}
    {s : Fin 4} (hx : ∀ k < s, x k = 0) : push A x s = lead A s (x s) := by
  funext z
  refine (Finset.sum_eq_single s (fun k _ hk => ?_) (by simp)).trans rfl
  refine Finset.sum_eq_zero fun a _ => ?_
  rcases lt_or_gt_of_ne hk with h | h
  · simp [hx k h]
  · simp [(A a z).2.1 k s h]

omit [Fintype G'] in
/-- Opposite sides have the same diagonal block. -/
theorem lead_add_two (A : Matrix G G' torusSubalgebra) (k : Fin 4) :
    lead A (k + 2) = lead A k := by
  funext x z
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨-, h₀, h₁⟩ := (A a z).2
  match k with
  | 0 => exact congrArg _ h₀.symm
  | 1 => exact congrArg _ h₁.symm
  | 2 => exact congrArg _ h₀
  | 3 => exact congrArg _ h₁

omit [Fintype G''] in
/-- The diagonal block of a product is the product of the diagonal blocks. -/
theorem lead_mul (A : Matrix G G' torusSubalgebra) (B : Matrix G' G'' torusSubalgebra)
    (k : Fin 4) (x : G → ZMod 2) : lead (A * B) k x = lead B k (lead A k x) := by
  funext z
  simp only [lead, coe_mul_matrix_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_eq_single k (fun m _ hm => ?_) (by simp)
  rcases lt_or_gt_of_ne hm with h | h
  · simp [(A a y).2.1 k m h]
  · simp [(B y z).2.1 m k h]

/-- A vector on the side `s`: it only involves generators with the idempotent of that side. -/
def IsOnSide (idem : G → ZMod 2) (s : Fin 4) (x : G → ZMod 2) : Prop :=
  ∀ a, x a ≠ 0 → idem a = sideIdem s

omit [Fintype G] in
/-- Vectors on a side are those on the opposite side. -/
theorem isOnSide_add_two {idem : G → ZMod 2} {s : Fin 4} {x : G → ZMod 2} :
    IsOnSide idem (s + 2) x ↔ IsOnSide idem s x := by
  simp only [IsOnSide, sideIdem_add_two]

variable [DecidableEq G] [DecidableEq G'] {N : TypeD G} {N' : TypeD G'}

/-- A compatible matrix carries vectors on a side to vectors on that side. -/
theorem isOnSide_lead {f : Matrix G G' torusSubalgebra} (hf : N.IsCompatible N' f) (s : Fin 4)
    (x : G → ZMod 2) : IsOnSide N'.idem s (lead f s x) := by
  intro z hz
  by_contra h
  exact hz (Finset.sum_eq_zero fun a _ => by
    rw [coe_apply_eq_zero_of_isCompatible hf fun h' => h h'.2, mul_zero])

/-- The identity morphism fixes the vectors on a side. -/
theorem lead_idMatrix (N : TypeD G) {s : Fin 4} {x : G → ZMod 2} (hx : IsOnSide N.idem s x) :
    lead N.idMatrix s x = x := by
  funext z
  refine (Finset.sum_eq_single z (fun a _ ha => ?_) (by simp)).trans ?_
  · simp [TypeD.idMatrix, Matrix.diagonal_apply_ne _ ha]
  · rcases eq_or_ne (x z) 0 with h | h
    · simp [h]
    · simp [TypeD.idMatrix, coe_ι_apply, hx z h]

/-- A reduced structure: no coefficient of the structure matrix has an idempotent part. -/
def IsStrictlyUpper (N : TypeD G) : Prop :=
  ∀ a z k, (N.δ a z).1 k k = 0

/-- The relation of the side `s` with the higher side `t`: a vector on `s`, continued to higher
sides, is carried to a vector that vanishes below `t` and is the given one on `t`. -/
def LinkedUp (N : TypeD G) (s t : Fin 4) (x y : G → ZMod 2) : Prop :=
  ∃ v : Fin 4 → G → ZMod 2, (∀ k < s, v k = 0) ∧ v s = x ∧
    (∀ l < t, push N.δ v l = 0) ∧ push N.δ v t = y

/-- The relation of two sides, which does not depend on their order. -/
def Linked (N : TypeD G) (s t : Fin 4) (x y : G → ZMod 2) : Prop :=
  IsOnSide N.idem s x ∧ IsOnSide N.idem t y ∧
    if s < t then LinkedUp N s t x y else LinkedUp N t s y x

/-- The relation along a path that starts on the side `s` and crosses the square to the sides
`f 0`, `f 1`, …, each time going on from the opposite side. -/
def Chain (N : TypeD G) : ℕ → Fin 4 → (ℕ → Fin 4) → (G → ZMod 2) → (G → ZMod 2) → Prop
  | 0, s, _, x, y => IsOnSide N.idem s x ∧ x = y
  | n + 1, s, f, x, y =>
    ∃ z, Linked N s (f 0) x z ∧ Chain N n (f 0 + 2) (fun j => f (j + 1)) z y

/-- The start of a chain is a vector on the first side. -/
theorem Chain.isOnSide {n : ℕ} {s : Fin 4} {f : ℕ → Fin 4} {x y : G → ZMod 2}
    (h : Chain N n s f x y) : IsOnSide N.idem s x := by
  cases n with
  | zero => exact h.1
  | succ n => exact h.choose_spec.1.1

/-- A morphism preserves the relation of a side with a higher one. -/
theorem linkedUp_lead {f : Matrix G G' torusSubalgebra} (hd : N.δ * f + f * N'.δ = 0)
    {s t : Fin 4} {x y : G → ZMod 2} (h : LinkedUp N s t x y) :
    LinkedUp N' s t (lead f s x) (lead f t y) := by
  obtain ⟨v, hv, hvs, hw, hwt⟩ := h
  have key : push N'.δ (push f v) = push f (push N.δ v) := by
    have h0 : push (N.δ * f + f * N'.δ) v = 0 := by
      rw [hd]; funext l z; simp [push]
    rw [push_add, push_mul, push_mul] at h0
    funext l z
    exact (CharTwo.add_eq_zero.1 (congrFun (congrFun h0 l) z)).symm
  refine ⟨push f v, fun k hk => push_eq_zero_of_lt f hv hk, ?_, fun l hl => ?_, ?_⟩
  · rw [push_apply_eq_lead f hv, hvs]
  · rw [key, push_eq_zero_of_lt f hw hl]
  · rw [key, push_apply_eq_lead f hw, hwt]

/-- A morphism preserves the relation of two sides. -/
theorem linked_lead {f : Matrix G G' torusSubalgebra} (hf : N.IsCompatible N' f)
    (hd : N.δ * f + f * N'.δ = 0) {s t : Fin 4} {x y : G → ZMod 2} (h : Linked N s t x y) :
    Linked N' s t (lead f s x) (lead f t y) := by
  refine ⟨isOnSide_lead hf s x, isOnSide_lead hf t y, ?_⟩
  have h' := h.2.2
  split_ifs with hst
  · rw [if_pos hst] at h'
    exact linkedUp_lead hd h'
  · rw [if_neg hst] at h'
    exact linkedUp_lead hd h'

/-- The side at which a path arrives after `n` steps. -/
def endSide : ℕ → Fin 4 → (ℕ → Fin 4) → Fin 4
  | 0, s, _ => s
  | n + 1, _, f => endSide n (f 0 + 2) fun j => f (j + 1)

/-- A morphism preserves the relation along a path. -/
theorem chain_lead {f : Matrix G G' torusSubalgebra} (hf : N.IsCompatible N' f)
    (hd : N.δ * f + f * N'.δ = 0) :
    ∀ {n : ℕ} {s : Fin 4} {p : ℕ → Fin 4} {x y : G → ZMod 2}, Chain N n s p x y →
      Chain N' n s p (lead f s x) (lead f (endSide n s p) y) := by
  intro n
  induction n with
  | zero =>
    rintro s p x y ⟨-, rfl⟩
    exact ⟨isOnSide_lead hf s x, rfl⟩
  | succ n ih =>
    rintro s p x y ⟨z, hz, hc⟩
    refine ⟨lead f (p 0) z, linked_lead hf hd hz, ?_⟩
    rw [← lead_add_two]
    exact ih hc

/-- A composite that differs from the identity by a boundary leads with the identity, if the
structure matrix is strictly upper triangular. -/
theorem lead_eq_self_of_homotopic (hN : IsStrictlyUpper N) {c : Matrix G G torusSubalgebra}
    (a : Matrix G G torusSubalgebra) (hc : c = N.idMatrix + N.δ * a + a * N.δ) {s : Fin 4}
    {x : G → ZMod 2} (hx : IsOnSide N.idem s x) : lead c s x = x := by
  have h1 : ∀ u z, ((N.δ * a) u z).1 s s = 0 ∧ ((a * N.δ) u z).1 s s = 0 := fun u z => by
    simp only [coe_mul_matrix_apply]
    refine ⟨Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun m _ => ?_,
      Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun m _ => ?_⟩
    · rcases lt_trichotomy m s with h | h | h
      · simp [(N.δ u y).2.1 s m h]
      · simp [h, hN u y s]
      · simp [(a y z).2.1 m s h]
    · rcases lt_trichotomy m s with h | h | h
      · simp [(a u y).2.1 s m h]
      · simp [h, hN y z s]
      · simp [(N.δ y z).2.1 m s h]
  refine Eq.trans ?_ (lead_idMatrix N hx)
  subst hc
  funext z
  refine Finset.sum_congr rfl fun u _ => congrArg (x u * ·) ?_
  show (N.idMatrix u z).1 s s + ((N.δ * a) u z).1 s s + ((a * N.δ) u z).1 s s =
    (N.idMatrix u z).1 s s
  simp [(h1 u z).1, (h1 u z).2]

/-- The leading parts of a homotopy equivalence of reduced structures are inverse to each
other, and both preserve the relations along paths. -/
theorem exists_lead_inverse (hN : IsStrictlyUpper N) (hN' : IsStrictlyUpper N')
    (h : N.IsHomotopyEquivalent N') :
    ∃ (f : Matrix G G' torusSubalgebra) (g : Matrix G' G torusSubalgebra),
      (∀ s x, IsOnSide N'.idem s (lead f s x)) ∧ (∀ s x, IsOnSide N.idem s (lead g s x)) ∧
      (∀ s x, IsOnSide N.idem s x → lead g s (lead f s x) = x) ∧
      (∀ s x, IsOnSide N'.idem s x → lead f s (lead g s x) = x) ∧
      (∀ {n s p x y}, Chain N n s p x y →
        Chain N' n s p (lead f s x) (lead f (endSide n s p) y)) ∧
      (∀ {n s p x y}, Chain N' n s p x y →
        Chain N n s p (lead g s x) (lead g (endSide n s p) y)) := by
  obtain ⟨f, g, a, b, hf, hg, -, -, hdf, hdg, hfg, hgf⟩ := h
  exact ⟨f, g, isOnSide_lead hf, isOnSide_lead hg,
    fun s x hx => (lead_mul f g s x).symm.trans (lead_eq_self_of_homotopic hN a hfg hx),
    fun s x hx => (lead_mul g f s x).symm.trans (lead_eq_self_of_homotopic hN' b hgf hx),
    chain_lead hf hdf, chain_lead hg hdg⟩

end BorderedFloer.CurveUniqueness
