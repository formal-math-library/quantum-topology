/-
The dichromatic invariant of the identity functor of a modular category on small links.
-/
import Canon.Lemmas.Dichromatic.CrossingValues
import Canon.Lemmas.TensorCat.HomTrace
import Canon.Lemmas.TensorCat.ModularRelations
import Canon.Lemmas.TensorCat.ModularityCriterion
import Canon.Lemmas.TensorCat.MugerCenterSimple
import Canon.Lemmas.TensorCat.Premodular
import Canon.Lemmas.TensorCat.VecG.TrivialTwistPivotal
import Canon.Lemmas.TensorCat.VecG.SemionGaussSum
import Canon.TensorCat.Centralizer.Subcategory

/-!
# The identity functor of a modular category

For a modular category with the pivotal structure of its twist, the transparent part of the
Kirby colour is the unit, once.  So the Hopf link with one dot, which presents the 4-sphere by a
cancelling pair of handles, has the value `1`, and the unknots of framing `1` and `-1`, which
present the complex projective plane and the same with the reversed orientation, have the Gauss
sums divided by the dimension of the category: for the semion `(1 + i) / 2` and `(1 - i) / 2`.

* `Dichromatic.transparentDim_id_of_isModular`.
* `Dichromatic.linkInvariant_hopf_id`.
* `Dichromatic.linkInvariant_pos_kink_id`, `Dichromatic.linkInvariant_neg_kink_id`.
* `Dichromatic.linkInvariant_kink_id_semion`.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits TensorCat ReshetikhinTuraev

namespace Dichromatic

variable {k : Type w} [Field k] [IsAlgClosed k]
  {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D] {θ : 𝟭 D ≅ 𝟭 D}

/-- For the identity functor of a pre-modular category the Kirby colour has the dimensions as
coefficients. -/
theorem imageKirbyColour_id (hD : IsPremodular k θ) (a : SimpleClass D) :
    letI : PivotalCategoryB D := twistPivotal θ hD.2.1
    imageKirbyColour k (𝟭 D) a = ribbonScalarDim k θ a.out := by
  let _ : PivotalCategoryB D := twistPivotal θ hD.2.1
  have := hD.1
  have := IsLocallyFinite.hasKernels (k := k) (C := D)
  rw [imageKirbyColour, finsum_eq_single _ a fun b hb => ?_]
  · have hone : Module.finrank k (a.out ⟶ a.out) = 1 :=
      (LinearEquiv.ofBijective (Algebra.linearMap k (End a.out))
        (IsLocallyFinite.bijective_algebraMap_end k a.out)).finrank_eq.symm.trans
          (Module.finrank_self k)
    rw [Functor.id_obj, hone, Nat.cast_one, mul_one, hD.2.scalarDim_twistPivotal k]
  · have : Subsingleton (a.out ⟶ b.out) := SimpleClass.homOrthogonal_out (C := D) (Ne.symm hb)
    rw [Functor.id_obj, Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]

/-- In a modular category a simple object is transparent only if its class is that of the unit. -/
theorem eq_unit_of_mugerCenter (hD : IsModular k θ) {a : SimpleClass D}
    (ha : TensorCat.mugerCenter D a.out) :
    haveI := hD.1.1
    a = SimpleClass.unit k D := by
  have := hD.1.1
  have := simple_unit_of_isSemisimple (C := D) k
  have hM := ((isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k θ hD.1 fun X _ =>
    IsLocallyFinite.bijective_algebraMap_end k X).1 hD).2
  obtain ⟨e⟩ := (hasTrivialMugerCenter_iff_forall_simple k).1 hM a.out inferInstance ha
  obtain ⟨e'⟩ := SimpleClass.nonempty_unit_out_iso k (C := D)
  exact SimpleClass.eq_of_nonempty_out_iso ⟨e ≪≫ e'.symm⟩

/-- For the identity functor of a modular category the transparent part of the Kirby colour is
the unit, once. -/
theorem transparentDim_id_of_isModular (hD : IsModular k θ) :
    letI : PivotalCategoryB D := twistPivotal θ hD.1.2.1
    transparentDim k θ (𝟭 D) = 1 := by
  classical
  let _ : PivotalCategoryB D := twistPivotal θ hD.1.2.1
  have := hD.1.1
  obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso k (C := D)
  rw [transparentDim, finsum_eq_single _ (SimpleClass.unit k D) fun a ha => ?_]
  · rw [transparentPart, if_pos ((mugerCenter D).prop_of_iso e.symm (mugerCenter_unit D)),
      imageKirbyColour_id hD.1, ribbonScalarDim_unit_out k θ hD.1.2.1, one_mul]
  · rw [transparentPart, if_neg fun h => ha (eq_unit_of_mugerCenter hD h), zero_mul]

omit [IsAlgClosed k] in
/-- For the pivotal structure of the twist `dim Ω_C` is the dimension of the category. -/
theorem kirbyDim_twistPivotal [Fintype (SimpleClass D)] (hD : IsPremodular k θ) :
    letI : PivotalCategoryB D := twistPivotal θ hD.2.1
    kirbyDim k D = premodularDim k θ := by
  let _ : PivotalCategoryB D := twistPivotal θ hD.2.1
  rw [kirbyDim, IsPremodular.premodularDim_eq_sum k hD, finsum_eq_sum_of_fintype]
  simp [hD.2.scalarDim_twistPivotal k, sq]

variable [Fintype (SimpleClass D)]

/-- **Cancellation.** The Hopf link with both framings `0` and one dot has the value `1`. -/
theorem linkInvariant_hopf_id (hD : IsModular k θ)
    [HasBiproduct (colour (C := D) (𝟭 D))] :
    letI : PivotalCategoryB D := twistPivotal θ hD.1.2.1
    linkInvariant k θ (𝟭 D) [((0 : Fin (2 - 1)), true), ((0 : Fin (2 - 1)), true)]
      {Component.mk _ 0} = 1 := by
  classical
  let _ : PivotalCategoryB D := twistPivotal θ hD.1.2.1
  have := hD.1.1
  have hN := ((isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k θ hD.1 fun X _ =>
    IsLocallyFinite.bijective_algebraMap_end k X).1 hD).1
  have hev : kirbyEvaluation k θ (𝟭 D) [((0 : Fin (2 - 1)), true), ((0 : Fin (2 - 1)), true)]
      {Component.mk _ 0} = premodularDim k θ := by
    rw [kirbyEvaluation_hopf, Finset.sum_comm]
    calc ∑ b : SimpleClass D, ∑ a : SimpleClass D,
          ribbonScalarDim k θ a.out * PivotalCategoryB.scalarDim k b.out *
            endScalar k (sPairing θ a.out b.out)
        = ∑ b : SimpleClass D, ribbonScalarDim k θ b.out *
            ∑ a : SimpleClass D, ribbonScalarDim k θ a.out * sMatrix k θ a b := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hD.1.2.scalarDim_twistPivotal k]
          change _ * endScalar k (sPairing θ a.out b.out) =
            _ * (_ * endScalar k (sPairing θ a.out b.out))
          ring
      _ = premodularDim k θ := by
          simp only [hD.1.2.sum_ribbonScalarDim_mul_sMatrix k (hD.isUnit_det_sMatrix k)]
          simp [ribbonScalarDim_unit_out k θ hD.1.2.1]
  have hd : ({Component.mk [((0 : Fin (2 - 1)), true), ((0 : Fin (2 - 1)), true)] 0} :
      Set (Component [((0 : Fin (2 - 1)), true), ((0 : Fin (2 - 1)), true)])).ncard = 1 :=
    Set.ncard_singleton _
  have hdc : ({Component.mk [((0 : Fin (2 - 1)), true), ((0 : Fin (2 - 1)), true)] 0} :
      Set (Component [((0 : Fin (2 - 1)), true), ((0 : Fin (2 - 1)), true)]))ᶜ.ncard = 1 := by
    rw [Set.ncard_compl, hd, Nat.card_eq_fintype_card]
    decide
  rw [linkInvariant, hev, hd, hdc, transparentDim_id_of_isModular hD]
  simp [hN]

/-- The unknot of framing `1` has the Gauss sum `τ⁺` divided by the dimension of the category. -/
theorem linkInvariant_pos_kink_id (hD : IsPremodular k θ)
    [HasBiproduct (colour (C := D) (𝟭 D))] :
    letI : PivotalCategoryB D := twistPivotal θ hD.2.1
    linkInvariant k θ (𝟭 D) [((0 : Fin (2 - 1)), true)] ∅ =
      gaussSumAux k θ 1 / premodularDim k θ := by
  let _ : PivotalCategoryB D := twistPivotal θ hD.2.1
  have := hD.1
  let _ : Unique (Component [((0 : Fin (2 - 1)), true)]) :=
    { default := Component.mk _ 0, uniq := by decide }
  have : MonoidalPreadditive D := IsMultitensor.monoidalPreadditiveB k
  have : MonoidalLinear k D := IsMultitensor.monoidalLinear
  have h1 : Function.Bijective (algebraMap k (End (𝟙_ D))) := IsTensor.unit_end
  rw [linkInvariant, kirbyEvaluation_pos_kink_undotted hD.2.1, kirbyDim_twistPivotal hD,
    gaussSumAux, finsum_eq_sum_of_fintype]
  simp only [Set.compl_empty, Set.ncard_empty, Set.ncard_univ, Nat.card_unique, Nat.cast_one,
    Nat.cast_zero, sub_zero, zpow_one, pow_zero, mul_one, Units.val_one]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  change PivotalCategoryB.scalarDim k a.out * endScalar k (ribbonTrace θ (θ.hom.app a.out)) = _
  rw [hD.2.scalarDim_twistPivotal k,
    ← twistScalar_smul_id k θ (IsLocallyFinite.bijective_algebraMap_end k a.out),
    ribbonTrace_smul, endScalar_smul h1]
  change ribbonScalarDim k θ a.out * (twistScalar k θ a.out * ribbonScalarDim k θ a.out) = _
  ring

/-- The unknot of framing `-1` has the Gauss sum `τ⁻` divided by the dimension of the category. -/
theorem linkInvariant_neg_kink_id (hD : IsPremodular k θ)
    [HasBiproduct (colour (C := D) (𝟭 D))] :
    letI : PivotalCategoryB D := twistPivotal θ hD.2.1
    linkInvariant k θ (𝟭 D) [((0 : Fin (2 - 1)), false)] ∅ =
      gaussSumAux k θ (-1) / premodularDim k θ := by
  let _ : PivotalCategoryB D := twistPivotal θ hD.2.1
  have := hD.1
  let _ : Unique (Component [((0 : Fin (2 - 1)), false)]) :=
    { default := Component.mk _ 0, uniq := by decide }
  have : MonoidalPreadditive D := IsMultitensor.monoidalPreadditiveB k
  have : MonoidalLinear k D := IsMultitensor.monoidalLinear
  have h1 : Function.Bijective (algebraMap k (End (𝟙_ D))) := IsTensor.unit_end
  rw [linkInvariant, kirbyEvaluation_neg_kink_undotted hD.2, kirbyDim_twistPivotal hD,
    gaussSumAux, finsum_eq_sum_of_fintype]
  simp only [Set.compl_empty, Set.ncard_empty, Set.ncard_univ, Nat.card_unique, Nat.cast_one,
    Nat.cast_zero, sub_zero, zpow_one, pow_zero, mul_one, Units.val_neg, Units.val_one]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have hb := IsLocallyFinite.bijective_algebraMap_end k a.out
  have hinv : θ.inv.app a.out = (twistScalar k θ a.out)⁻¹ • 𝟙 a.out := by
    have h2 : twistScalar k θ a.out • θ.inv.app a.out = 𝟙 a.out := by
      have := congrArg (· ≫ θ.inv.app a.out) (twistScalar_smul_id k θ hb)
      simpa using this
    rw [← h2, smul_smul, inv_mul_cancel₀ (twistScalar_ne_zero k θ hb), one_smul]
  change PivotalCategoryB.scalarDim k a.out * endScalar k (ribbonTrace θ (θ.inv.app a.out)) = _
  rw [hD.2.scalarDim_twistPivotal k, hinv, ribbonTrace_smul, endScalar_smul h1,
    zpow_neg, zpow_one]
  change ribbonScalarDim k θ a.out * (_ * ribbonScalarDim k θ a.out) = _
  ring

section Semion

open TensorCat.VecG groupCohomology.mulAbelianCocycles₃

variable [Fintype SemionClass]
  [HasBiproduct (colour (C := VecG ℂ (toCocycle semion)) (𝟭 (VecG ℂ (toCocycle semion))))]

/-- For the semion the unknots of framing `1` and `-1` have the values `(1 + i) / 2` and
`(1 - i) / 2`, which differ: the sign of the twist and of the framing is seen. -/
theorem linkInvariant_kink_id_semion :
    letI : PivotalCategoryB (VecG ℂ (toCocycle semion)) :=
      twistPivotal (twist semion) isModular_semion.1.2.1
    linkInvariant ℂ (twist semion) (𝟭 _) [((0 : Fin (2 - 1)), true)] ∅ = (1 + Complex.I) / 2 ∧
      linkInvariant ℂ (twist semion) (𝟭 _) [((0 : Fin (2 - 1)), false)] ∅ =
        (1 - Complex.I) / 2 ∧
      (1 + Complex.I) / 2 ≠ (1 - Complex.I) / 2 := by
  have hN : premodularDim ℂ (twist semion) = 2 := by
    rw [premodularDim, if_pos isModular_semion.1, premodularDimAux]
    exact (finsum_simpleClass_twist semion fun _ d => d ^ 2).trans (by simp)
  refine ⟨?_, ?_, fun h => ?_⟩
  · rw [linkInvariant_pos_kink_id isModular_semion.1, gaussSumAux_semion, hN]
    simp
  · rw [linkInvariant_neg_kink_id isModular_semion.1, gaussSumAux_semion, hN]
    simp [sub_eq_add_neg]
  · norm_num [Complex.ext_iff] at h

end Semion

end Dichromatic
