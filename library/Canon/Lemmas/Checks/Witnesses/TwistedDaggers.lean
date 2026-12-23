import Canon.Lemmas.FurtherNotions.SignedCopies
import Canon.Lemmas.TensorCat.Stability.Tower
import Canon.Models.FurtherTheory.UnitaryDimension
import Canon.TensorCat.Unitary.ModuleEquivalence
import Canon.TensorCat.Witnesses.SignTwist

/-!
# Unitary structures that are proper and not positive

Equivalences of unitary fusion categories, braided or not, and of their unitary module categories
can be made unitary when the categories are C*-categories. Without positivity, with `f† ∘ f = 0`
only for `f = 0` in its place, this is false: the adjoint of Hilbert spaces, multiplied by signs of
source and target, satisfies these laws, and no unitary equivalence leads from it to the adjoint.

## Main results

* `Checks.TwistedDaggers.not_isUnitaryMonoidalEquivalence`: Hilbert spaces with the twisted adjoint
  and with the adjoint satisfy the laws of unitary braided fusion categories without positivity, and
  no monoidal functor between them is a unitary equivalence.
* `Checks.TwistedDaggers.not_isUnitaryModuleEquivalence`: the same for two module categories over
  Hilbert spaces with the adjoint, which are equivalent as module categories.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

namespace Checks.TwistedDaggers

/-- **Monoidal equivalences can not be made unitary without positivity.** With the adjoint the
category of finite-dimensional Hilbert spaces is a unitary braided fusion category; with the adjoint
twisted by the signs of source and target it satisfies the same laws except for positivity. No
monoidal functor from the second to the first is a unitary monoidal equivalence; so the identity
functor, a braided linear equivalence, is isomorphic to no unitary one, and the two structures are
not equivalent. -/
theorem not_isUnitaryMonoidalEquivalence :
    @FurtherNotions.IsProperMonoidalDagger FdHilb _ _ _ _ FdHilb.signTwistedDagger ∧
      (∀ X Y : FdHilb, FdHilb.signTwistedDagger.dagger (β_ X Y).hom = (β_ X Y).inv) ∧
      @IsUnitaryBraidedFusion FdHilb _ _ _ _ _ _ FdHilb.adjointDagger ∧
      ∀ (G : FdHilb ⥤ FdHilb) [G.Monoidal],
        ¬ @IsUnitaryMonoidalEquivalence FdHilb _ _ _ _ FdHilb.signTwistedDagger
          FdHilb _ _ _ _ FdHilb.adjointDagger G _ := by
  refine ⟨FurtherNotions.isProperMonoidalDagger_signTwistedDagger, fun X Y => ?_, ?_, fun G _ h => ?_⟩
  · rw [FdHilb.signTwistedDagger_apply, FdHilb.sgn_eq_of_iso (β_ X Y), FdHilb.sgn_mul_self,
      one_smul, FdHilb.adjoint_braiding_hom]
  · let _ := FdHilb.adjointDagger
    exact
      { FurtherNotions.isUnitaryFusion_adjointDagger with
        dagger_braiding := FdHilb.adjoint_braiding_hom }
  · obtain ⟨-, ⟨_, _⟩, ⟨hG, -⟩, -⟩ := h
    obtain ⟨X, Y, f, hf⟩ := FdHilb.exists_comp_signTwistedDagger_ne
    let _ := FdHilb.adjointDagger
    obtain ⟨g, hg⟩ := FurtherTheory.UnitaryDim.isCStarFusion_fdHilb.cstarPositive (G.map f)
    obtain ⟨g, rfl⟩ := G.map_surjective g
    refine hf g (G.map_injective ?_)
    rw [G.map_comp, G.map_comp, hG f, hG g]
    exact hg

section Module

open FurtherNotions (SignedCopies)

attribute [local instance] FdHilb.adjointDagger FurtherTheory.UnitaryDim.isCStarFusion_fdHilb

/-- Forgetting the copy commutes with the action of Hilbert spaces. -/
@[instance_reducible]
def leftLinearForgetCopy : (SignedCopies.forgetCopy FdHilb).LeftLinear FdHilb where
  μₗ c X := 𝟙 (c ⊗ X.1)
  μₗ_naturality_left _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  μₗ_naturality_right _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  μₗ_associativity c c' X := by
    change 𝟙 _ ≫ (α_ c c' X.1).hom = (α_ c c' X.1).hom ≫ c ◁ 𝟙 (c' ⊗ X.1) ≫ 𝟙 _
    simp
  μₗ_unitality _ := (Category.id_comp _).symm
  δₗ c X := 𝟙 (c ⊗ X.1)
  δₗ_naturality_left _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  δₗ_naturality_right _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  δₗ_associativity c c' X := by
    change 𝟙 _ ≫ (α_ c c' X.1).hom = (α_ c c' X.1).hom ≫ 𝟙 _ ≫ c ◁ 𝟙 (c' ⊗ X.1)
    simp
  δₗ_unitality_inv _ := (Category.comp_id _).symm
  μₗ_comp_δₗ _ _ := Category.id_comp _
  δₗ_comp_μₗ _ _ := Category.id_comp _

/-- **Module equivalences can not be made unitary without positivity.** Hilbert spaces with the
adjoint form a C*-fusion category and a unitary module category over it. Two copies of every Hilbert
space, with the adjoint multiplied by `-1` between the copies, satisfy the laws of a unitary module
category except for positivity, and the two module categories are equivalent. No module functor from
the second to the first is a unitary module equivalence. -/
theorem not_isUnitaryModuleEquivalence :
    FurtherNotions.IsProperModuleCategory FdHilb (SignedCopies FdHilb) ∧
      IsUnitaryModuleCategory FdHilb FdHilb ∧
      (∃ (F : SignedCopies FdHilb ⥤ FdHilb) (_ : F.LeftLinear FdHilb),
        F.Additive ∧ F.Linear ℂ ∧ F.IsEquivalence) ∧
      ∀ (G : SignedCopies FdHilb ⥤ FdHilb) [G.LeftLinear FdHilb],
        ¬ IsUnitaryModuleEquivalence FdHilb G := by
  refine ⟨SignedCopies.isProperModuleCategory FdHilb, isUnitaryModuleCategory_regular,
    ⟨_, leftLinearForgetCopy, ⟨rfl⟩, ⟨fun _ _ => rfl⟩,
      SignedCopies.isEquivalence_forgetCopy FdHilb⟩,
    fun G _ h => SignedCopies.not_isCStarPositive FdHilb fun X Y f => ?_⟩
  obtain ⟨-, -, _, hG, -⟩ := h
  obtain ⟨g, hg⟩ := FurtherTheory.UnitaryDim.isCStarFusion_fdHilb.cstarPositive (G.map f)
  obtain ⟨g, rfl⟩ := G.map_surjective g
  refine ⟨g, G.map_injective ?_⟩
  rw [G.map_comp, G.map_comp, hG f, hG g]
  exact hg

end Module

end Checks.TwistedDaggers

end
