/-
The double dual of the monoidal opposite of a rigid category.
-/
import Canon.CategoryTheory.Monad.HopfMonad.Opposite
import Canon.Lemmas.TensorCat.RadfordFourth.Extend
import Canon.TensorCat.QuadrupleDual

/-!
# The double dual of the monoidal opposite

With the duals of `CategoryTheory.MonoidalOpposite.rightRigidCategory`, taken from the other side
of a rigid category `C`, the double dual of the monoidal opposite of `C` is a monoidal
autoequivalence: full, faithful, essentially surjective, with invertible comparisons
`(X ⊗ Y)'' ≅ X'' ⊗ Y''`. On objects it is the double dual `ᘁᘁX` of `C`.

## Main results

* `CategoryTheory.MonoidalOpposite.doubleDualFunctor_mop`.
-/

universe v u

namespace CategoryTheory.MonoidalOpposite

open MonoidalCategory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- The double dual of the monoidal opposite is a monoidal autoequivalence, `X ↦ ᘁᘁX`. -/
theorem doubleDualFunctor_mop :
    letI := rightRigidCategory C
    (doubleDualFunctor Cᴹᵒᵖ).IsEquivalence ∧ Nonempty (doubleDualFunctor Cᴹᵒᵖ).Monoidal ∧
      ∀ X : C, ((doubleDualFunctor Cᴹᵒᵖ).obj (mop X)).unmop = (ᘁ(ᘁX : C) : C) := by
  let := rightRigidCategory C
  refine ⟨doubleDualFunctor_isEquivalence fun X => ⟨?_⟩,
    ⟨(TensorCat.doubleRightDualCore Cᴹᵒᵖ).toMonoidal⟩, fun _ => rfl⟩
  exact
    { leftDual := mop ((unmop X)ᘁ : C)
      exact :=
        { coevaluation' := (η_ (unmop X) ((unmop X)ᘁ : C)).mop
          evaluation' := (ε_ (unmop X) ((unmop X)ᘁ : C)).mop
          coevaluation_evaluation' := Quiver.Hom.unmop_inj
            (ExactPairing.evaluation_coevaluation (unmop X) ((unmop X)ᘁ : C))
          evaluation_coevaluation' := Quiver.Hom.unmop_inj
            (ExactPairing.coevaluation_evaluation (unmop X) ((unmop X)ᘁ : C)) } }

end CategoryTheory.MonoidalOpposite
