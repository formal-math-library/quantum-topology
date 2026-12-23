/-
A trident on one input is multiplicative.
-/
import Canon.Lemmas.BorderedKnot.Invariance.Trident.Strand

/-!
# A trident as a map of algebras

As a trident has no operations with two or more inputs, its operations on one input form a map
into matrices that respects products, and it takes the unit to the diagonal of the idempotents
below.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.TridentWindow.sideMatrix`: the matrices.

## Main results

* `BorderedKnot.TridentWindow.sideMatrix_mul`, `BorderedKnot.TridentWindow.sideMap_idem`,
  `BorderedKnot.TridentWindow.sideMatrix_one`: the
  laws.
-/

namespace BorderedKnot.TridentWindow

open DDWindow SliceState SliceAlgebra Duality DAOperations Coefficients

attribute [local instance] Classical.propDecidable

variable {m k o : ℕ} {S T : Finset ℕ} {p low u : Bool}

variable (hT : (maximumPoints (o + maxPos low) u S).image
  (Equiv.swap (o + crossPos low) (o + crossPos low + 1)) = T)

/-- The operations on one input as a matrix. -/
noncomputable def sideMatrix (p : Bool) (a : SliceAlgebra m k S) :
    Matrix (TridentGen m k o low) (TridentGen m k o low) (SliceAlgebra (m + 2) (k + 1) T) :=
  fun g g' => sideMap hT p g g' a

/-- Matrices of sums. -/
theorem sideMatrix_add (a b : SliceAlgebra m k S) :
    sideMatrix hT p (a + b) = sideMatrix hT p a + sideMatrix hT p b := by
  funext g g'
  simp [sideMatrix]

/-- The matrix of zero. -/
theorem sideMatrix_zero : sideMatrix hT p (0 : SliceAlgebra m k S) = 0 := by
  funext g g'
  simp [sideMatrix]

/-- A bimodule without long operations is multiplicative on one input. -/
theorem extend_op_mul {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ}
    {X : DAOperations m₂ k₂ S₂ m₁ k₁ S₁} (hX : X.IsDABimodule)
    (hlong : ∀ x y as, 2 ≤ as.length → X.op x as y = 0) (a b : PureElement m₁ k₁ S₁)
    (x y : X.Gen) :
    extend (fun v => X.op x [v] y) (basisElem a * basisElem b) =
      ∑ z, X.op x [a] z * X.op z [b] y := by
  have h := hX.structure_eq x [a, b] y
  simp only [relation_pair, fun x y v w => hlong x y [v, w] le_rfl, map_zero, extend_zero_fun,
    mul_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero] at h
  rwa [← ZModModule.sub_eq_add, sub_eq_zero] at h

/-- The matrix of a product. -/
theorem sideMatrix_mul (hS : S ⊆ Finset.Icc 1 m) (hom : o + 3 ≤ m + 2)
    (a b : SliceAlgebra m k S) :
    sideMatrix hT p (a * b) = sideMatrix hT p a * sideMatrix hT p b := by
  subst hT
  have key : ∀ a b : PureElement m k S, sideMatrix (T := (maximumPoints (o + maxPos low) u S).image
      (Equiv.swap (o + crossPos low) (o + crossPos low + 1))) rfl p (basisElem a * basisElem b) =
      sideMatrix rfl p (basisElem a) * sideMatrix rfl p (basisElem b) := fun a b => by
    funext g g'
    have hlong : ∀ x y : (tridentBox p m k S o low u).Gen, ∀ as : List (PureElement m k S),
        2 ≤ as.length → (tridentBox p m k S o low u).op x as y = 0 := fun x y as h => by
      obtain ⟨g, rfl⟩ := (boxGen (S := S) (u := u) p low).surjective x
      obtain ⟨g', rfl⟩ := (boxGen (S := S) (u := u) p low).surjective y
      exact sideOp_eq_zero_of_long rfl g g' h
    have h := extend_op_mul
      (tridentBox_isDABimodule (k := k) (p := p) (low := low) (u := u) hS hom) hlong a b
      (boxGen p low g) (boxGen p low g')
    rw [← Equiv.sum_comp (boxGen p low)] at h
    simp only [Matrix.mul_apply, sideMatrix, sideMap_basisElem]
    exact h
  induction a using SliceAlgebra.induction_linear with
  | zero => simp [sideMatrix_zero]
  | add a a' ha ha' => simp only [add_mul, sideMatrix_add, ha, ha']
  | single a r =>
    induction b using SliceAlgebra.induction_linear with
    | zero => simp [sideMatrix_zero]
    | add b b' hb hb' => simp only [mul_add, sideMatrix_add, hb, hb']
    | single b r' =>
      have h2 : ∀ r : ZMod 2, r = 0 ∨ r = 1 := by decide
      rcases h2 r with rfl | rfl
      · rw [zero_smul, zero_mul, sideMatrix_zero, zero_mul]
      rcases h2 r' with rfl | rfl
      · rw [zero_smul, mul_zero, sideMatrix_zero, mul_zero]
      rw [one_smul, one_smul]
      exact key a b

/-- An idempotent through a trident. -/
theorem sideMap_idem (hS : S ⊆ Finset.Icc 1 m) (hom : o + 3 ≤ m + 2) (x : IdemState m k)
    (g g' : TridentGen m k o low) :
    sideMap hT p g g' (basisElem (PureElement.idem x)) =
      if g = g' ∧ g.above = x then basisElem (PureElement.idem g.below) else 0 := by
  subst hT
  have hB := tridentBox_isDABimodule (k := k) (p := p) (low := low) (u := u) hS hom
  have hr : ∀ h : TridentGen m k o low, (tridentBox p m k S o low u).right (boxGen p low h) =
      h.above := fun h => (boxGen_states p h).2
  rw [sideMap_basisElem]
  by_cases hx : g.above = x
  · subst hx
    split_ifs with h
    · obtain ⟨rfl, -⟩ := h
      have := hB.unit_self (boxGen p low g)
      rw [hr, (boxGen_states p g).1] at this
      exact this
    · have := hB.unit_other (boxGen p low g) (boxGen p low g') fun e =>
        h ⟨(boxGen p low).injective e, rfl⟩
      rw [hr] at this
      exact this
  · rw [if_neg fun e => hx e.2]
    exact sideOp_single_eq_zero rfl hS hom g g' _ fun e => hx e.1.symm

/-- The matrix of the unit. -/
theorem sideMatrix_one (hS : S ⊆ Finset.Icc 1 m) (hom : o + 3 ≤ m + 2) :
    sideMatrix hT p (1 : SliceAlgebra m k S) =
      Matrix.diagonal fun g : TridentGen m k o low => basisElem (PureElement.idem g.below) := by
  funext g g'
  rw [sideMatrix, one_def, map_sum, Finset.sum_eq_single g.above (fun x _ hx => ?_) (by simp),
    sideMap_idem hT hS hom, Matrix.diagonal_apply]
  · exact if_congr (and_iff_left rfl) rfl rfl
  · rw [sideMap_idem hT hS hom, if_neg fun e => hx e.2.symm]

end BorderedKnot.TridentWindow
