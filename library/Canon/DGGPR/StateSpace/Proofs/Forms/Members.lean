import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.Recolour
import Canon.Lemmas.TensorCat.FamilyTwist

/-!
# Members of diagrams of families

The member of a family of objects of a ribbon category at an index respects the structure of ribbon
categories, so it carries diagrams and their values along.

## Main results

* `DGGPR.isRecolouring_evaluation`.
-/

open CategoryTheory MonoidalCategory

universe v u w

namespace DGGPR

attribute [local instance] TensorCat.evaluationBraided

/-- **The members of families carry diagrams along.** -/
theorem isRecolouring_evaluation {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {A : Type w} (a : Discrete A) :
    LatticeConjectures.Skein.IsRecolouring ((evaluation (Discrete A) C).obj a)
      (TensorCat.familyTwist fun _ => θ) θ where
  obj_unit := rfl
  obj_tensor _ _ := rfl
  obj_dual _ := rfl
  map_ε := HEq.rfl
  map_μ _ _ := HEq.rfl
  map_coevaluation _ := HEq.rfl
  map_evaluation _ := HEq.rfl
  map_twist _ := rfl

end DGGPR
