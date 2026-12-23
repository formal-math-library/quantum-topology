/-
For a spherical structure the dimension of an algebra need not be the ratio of global dimensions.
-/
import Canon.Lemmas.Bimod.Ambient
import Canon.Lemmas.Checks.TensorCat.SphericalLagrangian
import Canon.Lemmas.TensorCat.Condensation.LagrangianCriterion
import Canon.Lemmas.TensorCat.LocalModule.BosonAlgebra
import Canon.TensorCat.RightModule.Monoidal

/-!
# Spherical dimensions and ratios of global dimensions

For a connected étale algebra `A` of a non-degenerate braided fusion category `C` the ratio
`dim C / dim C_A` is never zero.  In the toric code there is a spherical structure for which the
boson `e` has dimension `-1`, so the algebra `𝟙 ⊕ e` has dimension `0`: the two numbers agree for
ribbon structures whose twist is trivial on `A`, but not for all.

## Main results

* `Checks.SphericalRatio.exists_isCondensable_ribbonScalarDim_eq_zero`: the algebra `𝟙 ⊕ e`.
* `Checks.SphericalRatio.not_forall_ribbonScalarDim_eq_globalDim_div`: the two numbers differ.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj TensorCat TensorCat.VecG
  groupCohomology groupCohomology.mulAbelianCocycles₃ Checks.SphericalLagrangian

noncomputable section

namespace Checks.SphericalRatio

/-- The toric code in which `e` and `m` have dimension `-1` has a connected étale algebra of
dimension `0`. -/
theorem exists_isCondensable_ribbonScalarDim_eq_zero :
    ∃ (A : Toric) (_ : MonObj A) (_ : IsCommMonObj A),
      IsCondensable ℂ A ∧ ribbonScalarDim ℂ toricTwist A = 0 := by
  have : IsFusion ℂ Toric := VecG.isFusion
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := Toric)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := Toric)
  have := IsLocallyFinite.hasFiniteBiproducts ℂ Toric
  let ω := toCocycle (toricCocycle ℂ)
  let g : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (1, 0)
  obtain ⟨e⟩ := nonempty_single_tensor_single_iso (k := ℂ) (ω := ω) g g
  rw [show g * g = 1 by decide] at e
  have hβ : (β_ (single ℂ ω g) (single ℂ ω g)).hom = 𝟙 _ := by
    rw [braiding_hom_single_self, toricCocycle_braid_self, if_neg (by decide), Units.val_one,
      one_smul]
  have hU := VecG.unit_end (k := ℂ) (ω := ω)
  have hX : ∀ f : 𝟙_ Toric ⟶ single ℂ ω g, f = 0 := fun f =>
    single_hom_eq_zero (g := 1) (h := g) (by decide) f
  obtain ⟨A, iA, cA, hA, b, i, ⟨hb⟩, -⟩ := exists_isCondensable_of_boson ℂ two_ne_zero
    (single ℂ ω g) e hβ (fun f => by
      obtain ⟨c, hc⟩ := hU.2 f
      exact ⟨c, hc.symm.trans (Algebra.algebraMap_eq_smul_one c)⟩) (id_unit_ne_zero _) hX
  refine ⟨A, iA, cA, hA, ?_⟩
  have hs := ribbonDim_eq_sum_of_decomposition toricTwist Finset.univ (X := b.pt)
    (Bool.rec (𝟙_ Toric) (single ℂ ω g)) (Bool.rec b.fst b.snd) (Bool.rec b.inl b.inr)
    (by rw [Fintype.sum_bool, add_comm]; exact IsBilimit.binary_total hb)
    (by rintro (_ | _) _ <;> simp)
  have hR : IsRibbon toricTwist := isRibbon_twist_trans_charAut _ _ (toricSumCharacter_sq ℂ)
  have d1 : ribbonScalarDim ℂ toricTwist (𝟙_ Toric) = 1 :=
    hR.1.ribbonScalarDim_unit ℂ (id_unit_ne_zero _)
  have dg : ribbonScalarDim ℂ toricTwist (single ℂ ω g) = -1 := by
    refine (endScalar_ribbonDim_twist_trans_charAut_single _ _ g).trans ?_
    rw [toricSumCharacter_apply, show g.toAdd.1 + g.toAdd.2 = 1 by decide, zsign_one]
    simp
  rw [ribbonScalarDim_eq_of_iso ℂ toricTwist i, ribbonScalarDim, hs, endScalar_sum hU,
    Fintype.sum_bool]
  exact (congrArg₂ (· + ·) dg d1).trans (neg_add_cancel 1)

/-- **The dimension of an algebra for a spherical structure need not be the ratio of the global
dimensions.**  In the toric code in which `e` and `m` have dimension `-1` the connected étale
algebra `A = 𝟙 ⊕ e` has dimension `0`, and `dim C / dim C_A` is not zero. -/
theorem not_forall_ribbonScalarDim_eq_globalDim_div :
    ¬ ∀ (C : Type 1) [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
      [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RightRigidCategory C]
      [IsFusion ℂ C], HasTrivialMugerCenter C →
      ∀ (A : C) [MonObj A] [IsCommMonObj A], IsCondensable ℂ A →
      haveI := IsMultitensor.hasCoequalizers ℂ C
      haveI : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
        IsMultitensor.preservesColimits_tensorLeft ℂ
      haveI : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
        IsMultitensor.preservesColimits_tensorRight ℂ
      ∀ [RightRigidCategory (RightMod A)] (θ : 𝟭 C ≅ 𝟭 C), IsPremodular ℂ θ →
        ribbonScalarDim ℂ θ A = globalDim ℂ C / globalDim ℂ (RightMod A) := by
  intro H
  have : IsFusion ℂ Toric := VecG.isFusion
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := Toric)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := Toric)
  obtain ⟨A, _, _, hA, h0⟩ := exists_isCondensable_ribbonScalarDim_eq_zero
  have := IsMultitensor.hasCoequalizers ℂ Toric
  have : ∀ X : Toric, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    IsMultitensor.preservesColimits_tensorLeft ℂ
  have : ∀ X : Toric, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    IsMultitensor.preservesColimits_tensorRight ℂ
  have hR : IsFusion ℂ (RightMod A) := RightMod.isFusion_of_isCondensable ℂ A hA
  let _ : RigidCategory (RightMod A) := IsMultitensor.rigidCategory ℂ (RightMod A)
  refine div_ne_zero (globalDim_ne_zero_of_charZero ℂ Toric)
    (globalDim_ne_zero_of_charZero ℂ (RightMod A)) ?_
  rw [← h0]
  exact (H Toric (VecG.hasTrivialMugerCenter (toricCocycle_nondegenerate two_ne_zero)) A hA
    toricTwist (isPremodular_twist_trans_charAut _ _ (toricSumCharacter_sq ℂ))).symm

end Checks.SphericalRatio
