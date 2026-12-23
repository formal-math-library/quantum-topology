/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.MarkValue

/-!
# One value of all fillings of the same marks

The state sum with frozen colours at the boundary is invariant under the changes that join any two
fillings of the same marks, and it is the value of a filling up to the weights of the incoming
mark.  So the value depends only on the X-cobordism and the two marks, with no projector at the
ends.

## Main results

* `HQFT.StateSum.Filling.value_eq`: two fillings of the same marks have the same value.
-/

open CategoryTheory MonoidalCategory TensorCat
open FieldTheoryResults.HQFTComparison (isChangeInvariant_rimValue)
open FieldTheoryResults.RimSystem (isRimFunctional_markFrozen labelsOfDegree_nonempty rimValue_markFrozen)

universe w w' v' v₁ u₁

namespace HQFT.StateSum

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {X : Type v'} [TopologicalSpace X] {x : X} {W : XCobordism.{0} X x 2}
  {m₀ : Mark x W.xBase₀} {m₁ : Mark x W.xBase₁}

/-- **Two fillings of the same marks have the same value.** -/
theorem Filling.value_eq (φ : FundamentalGroup.Concat X x ≃* G) (hγ : γ.IsGFusion k) {n : G → ℕ}
    {S : ∀ a, Fin (n a) → C} (hS : ∀ a, γ.IsRepresentativeSimples k a (S a))
    (hD : PivotalCategoryB.categoryDim k (S 1) ≠ 0) (F F' : Filling W m₀ m₁) :
    F.value φ (Reps.ofFamily hγ n S hS) = F'.value φ (Reps.ofFamily hγ n S hS) := by
  classical
  have : Nonempty (Reps.ofFamily hγ n S hS).Label :=
    (labelsOfDegree_nonempty (Reps.ofFamily hγ n S hS) 1).to_subtype.map Subtype.val
  ext c₁ c₀
  have h := F.eq_of_isChangeInvariant φ (isChangeInvariant_rimValue
    (o := W.orientation.toOrientation)
    (isRimFunctional_markFrozen φ (Reps.ofFamily hγ n S hS) rfl c₀ c₁)
    (labelsOfDegree_nonempty _) fun _ hP hP' =>
      (Reps.ofFamily hγ n S hS).isPatternIdentity hγ hD hP hP') F'
  exact (mul_right_cancel₀ (gradedWeight_ne_zero hS hγ hD m₀.T _)
    ((rimValue_markFrozen φ hγ hS F' c₀ c₁).symm.trans
      (h.trans (rimValue_markFrozen φ hγ hS F c₀ c₁)))).symm

end HQFT.StateSum
