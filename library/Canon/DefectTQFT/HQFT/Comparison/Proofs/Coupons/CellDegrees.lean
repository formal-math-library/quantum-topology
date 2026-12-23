/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Coupons.Cells
import Canon.Lemmas.StateSum.RowFrame

/-!
# The degrees of the sides between cells

The degree of the side after a part of a row in cells determines that of the side before it: the
vectors of cells vanish at any other.

## Main definitions

* `FieldTheoryResults.CouponRows.cellsDegree`: the degree of the side before some cells.

## Main results

* `FieldTheoryResults.CouponRows.cellVector_eq_zero`, `FieldTheoryResults.CouponRows.cellsVector_eq_zero_of_degree`:
  the vectors vanish at other degrees.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat
  TensorCat.Grading.GCentre StateSum

universe u u₁ v₁ w

noncomputable section

namespace FieldTheoryResults.CouponRows

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {J : Type*}
  (S S' : J → C)
  (D : ∀ j, TraceDual tr (S j) (S' j)) {I₀ : Type*}
  (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  {G : Type w} [Group G] [DecidableEq G] {γ : Grading G C} {n : G → ℕ} {R : ∀ g, Fin (n g) → C}
  (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] {deg : J → G}
  (hS : ∀ j, γ.component (deg j) (S j))

variable (deg) in
/-- The degree of the side before some cells whose last side has the degree `g`. -/
def cellsDegree : List (G × J × J) → G → G
  | [], g => g
  | t :: ts, g => cellsDegree ts g * t.1⁻¹ * deg t.2.1 * ((deg t.2.2)⁻¹ * t.1)

variable (hL : Graded.IsLabelFamily k γ deg S) (hinv : ∀ j, Graded.Covers γ deg S (deg j)⁻¹)

include hL hinv in
/-- A cell that is not zero has the degree of the side before it. -/
theorem cellVector_eq_zero (t : G × J × J) (v : J) (y : Cell J I₀)
    (h : deg v ≠ deg y.side * t.1⁻¹ * deg t.2.1 * ((deg t.2.2)⁻¹ * t.1)) :
    cellVector S S' D B B' hR hS t v y = 0 := by
  have hS' := hL.dual S' D hinv
  by_cases h₀ : deg y.cut = t.1
  swap
  · simp [cellVector, cutIota, h₀, monoidalComp]
  by_cases h₁ : deg v = deg y.upLeft * deg y.downLeft
  swap
  · have := γ.eq_zero_of_ne h₁ (hL.mem v) (γ.tensor_mem (hL.mem y.upLeft) (hL.mem y.downLeft))
      (vec012 S S' D B B' y.upLeft v y.downLeft (y.state 0))
    simp [cellVector, this, monoidalComp]
  by_cases h₂ : deg y.upLeft = deg y.upRight * deg t.2.1
  swap
  · have := γ.eq_zero_of_ne h₂ (hL.mem y.upLeft) (γ.tensor_mem (hL.mem y.upRight) (hL.mem t.2.1))
      (vec012 S S' D B B' y.upRight y.upLeft t.2.1 (y.state 1))
    simp [cellVector, node, this, monoidalComp]
  by_cases h₃ : deg y.downLeft = (deg t.2.2)⁻¹ * deg y.cut
  swap
  · have := γ.eq_zero_of_ne h₃ (hL.mem y.downLeft) (γ.tensor_mem (hS'.mem t.2.2) (hL.mem y.cut))
      (vec021 S S' D B B' t.2.2 y.cut y.downLeft (y.state 2))
    simp [cellVector, this, monoidalComp]
  by_cases h₄ : deg y.upRight = deg y.side * (deg y.cut)⁻¹
  swap
  · have := γ.eq_zero_of_ne h₄ (hL.mem y.upRight) (γ.tensor_mem (hL.mem y.side) (hS'.mem y.cut))
      (vec102 S S' D B B' y.upRight y.side y.cut (y.state 3))
    simp [cellVector, node, this, monoidalComp]
  exact absurd (by rw [h₁, h₂, h₃, h₄, h₀]) h

include hL hinv in
/-- Cells in front of an end of degree `g` that are not zero have the degree of the side before
them. -/
theorem cellsVector_eq_zero_of_degree {g : G} {X : C} (e : ∀ j, S j ⟶ X)
    (he : ∀ j, deg j ≠ g → e j = 0) : ∀ (ts : List (G × J × J)) (v : J) (l : List (Cell J I₀)),
    deg v ≠ cellsDegree deg ts g → cellsVector S S' D B B' hR hS ts v l e = 0
  | [], v, [], h => he v h
  | [], _, _ :: _, _ => by simp [cellsVector]
  | _ :: _, _, [], _ => by simp [cellsVector]
  | t :: ts, v, y :: l, h => by
    simp only [cellsVector]
    by_cases h' : deg y.side = cellsDegree deg ts g
    · rw [cellVector_eq_zero S S' D B B' hR hS hL hinv t v y (by rwa [h'])]
      exact zero_comp
    · rw [cellsVector_eq_zero_of_degree e he ts y.side l h', MonoidalPreadditive.zero_whiskerRight]
      exact comp_zero

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [Group G] [DecidableEq G] in
/-- The identity at a side vanishes at the sides of other degrees. -/
theorem endTo_eq_zero [DecidableEq J] {t' j : J} (h : deg j ≠ deg t') : endTo S t' j = 0 :=
  dif_neg fun e => h (congrArg deg e)

end FieldTheoryResults.CouponRows

end
