/-
The invariant of a modular category on a surface times the circle.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.TimesCircle.Value

/-!
# The invariant of a modular category on a surface times the circle
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits
open scoped Manifold ContDiff

universe v u

namespace ReshetikhinTuraev

/-- **The invariant of a surface times the circle.** -/
theorem IsInvariant.eq_sum_of_homeomorph_prod_circle {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    {θ : 𝟭 C ≅ 𝟭 C} [Fintype (TensorCat.SimpleClass C)] {D z : ℂ}
    {M : BordismB.ClosedOrientedManifold 3}
    (hz : IsInvariant ℂ θ D M.carrier M.orientation z) {g : ℕ} {T : Type} [TopologicalSpace T]
    (hT : Surface.IsOfType T g 0 0) (h : Nonempty (M.carrier ≃ₜ T × Circle)) :
    z = ∑ s : TensorCat.SimpleClass C,
      (D / TensorCat.ribbonScalarDim ℂ θ s.out) ^ (2 * (g : ℤ) - 2) := by
  classical
  obtain ⟨⟨hmod, hsimple⟩, hD, -⟩ := id hz
  have hF : TensorCat.IsFusion ℂ C := hmod.1.1
  obtain ⟨a, rfl⟩ := hF.abelian
  have := hF.monoidalPreadditiveB
  have : MonoidalLinear ℂ C := hF.monoidalLinear
  obtain ⟨rigid⟩ := hF.rigid
  let : RigidCategory C :=
    { toRightRigidCategory := ‹RightRigidCategory C›
      toLeftRigidCategory := rigid.toLeftRigidCategory }
  let := TensorCat.toOtherRibbonCategory θ hmod.1.2
  have : Canon.IsModularCategory ℂ C := hmod.toOtherModular ℂ
  have := Canon.IsMultifusionCategory.finite_simpleClass (k := ℂ) (C := C)
  let : Fintype (Canon.SimpleClass C) :=
    Fintype.ofEquiv (TensorCat.SimpleClass C) TensorCat.otherSimpleClassEquiv.symm
  have htw : TensorCat.otherTwist C = θ := Iso.ext (NatTrans.ext rfl)
  have hdim : D ^ 2 = Canon.sphericalDim ℂ C := by
    rw [hD, TensorCat.otherSphericalDim_eq ℂ hmod.1.2 hmod.1]
  rw [← htw] at hz hmod
  rw [isInvariant_iff_multiplicativeValue hdim hmod hsimple M z] at hz
  rw [hz.eq_sum_of_homeomorph_prod_circle hT h]
  refine Fintype.sum_equiv TensorCat.otherSimpleClassEquiv _ _ fun s => ?_
  rw [TensorCat.qdim_eq_ribbonScalarDim ℂ, TensorCat.out_otherSimpleClassEquiv]

end ReshetikhinTuraev

end
