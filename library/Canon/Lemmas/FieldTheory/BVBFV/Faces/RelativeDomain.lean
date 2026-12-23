/-
The domain of the relative positions of collapsing points.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.ConfigurationScales
import Canon.Lemmas.FieldTheory.BVBFV.Faces.CollapseChart
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The domain of the relative positions

A change of chart at the point of collapse maps the relative positions of distinct points to
themselves, so it changes integrals over them by the determinant of its linear part.

## Main results

* `BVBFV.isOpen_relativeDomain`: the domain is open.
* `BVBFV.pointPosition_ne_of_mem_relativeDomain`: different points have different positions.
* `BVBFV.setIntegral_comp_relativeAffine`, `BVBFV.integral_comp_relativeAffine`: integrals over it
  after a change of chart.
-/

open Set Filter MeasureTheory Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace BVBFV

variable {n k' m : ℕ}

/-- The heights of the points of the domain. -/
theorem pointPosition_apply_zero_pos {z : ConfigurationVector n k' m}
    (hz : ∀ v, 0 < z.1 v 0) (v : Fin (k' + 1)) : 0 < pointPosition (Sum.inl v) z 0 := by
  obtain rfl | ⟨v, rfl⟩ := v.eq_zero_or_eq_succ
  · simp [pointPosition, boundaryRelative]
  · simpa [pointPosition, boundaryRelative] using hz v

/-- **Different points have different relative positions.** -/
theorem pointPosition_ne_of_mem_relativeDomain {z : ConfigurationVector n k' m}
    (hz : z ∈ relativeDomain (n := n) (k' := k') m) {a a' : FacePoint k' m} (h : a ≠ a') :
    pointPosition a z ≠ pointPosition a' z := by
  rcases a with v | b <;> rcases a' with v' | b' <;> intro he
  · exact h (congrArg Sum.inl (hz.2.1 he))
  · refine (pointPosition_apply_zero_pos hz.1 v).ne' ?_
    rw [he]
    exact horizontalLift_apply_zero _
  · refine (pointPosition_apply_zero_pos hz.1 v').ne' ?_
    rw [← he]
    exact horizontalLift_apply_zero _
  · refine h (congrArg Sum.inr (hz.2.2 ?_))
    simpa [pointPosition] using congrArg horizontalPart he

/-- **The domain is open.** -/
theorem isOpen_relativeDomain :
    IsOpen (relativeDomain (n := n) (k' := k') m) := by
  have hp : ∀ a, Continuous (pointPosition (n := n) (k' := k') (m := m) a) := fun a =>
    (contDiff_pointPosition (r := 0) a).continuous
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin (n + 1)) => x 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous
  have hset : relativeDomain (n := n) (k' := k') m =
      (⋂ v : Fin k', {z | 0 < pointPosition (Sum.inl v.succ) z 0}) ∩
        (⋂ v : Fin (k' + 1), ⋂ v' : Fin (k' + 1), {z | v = v' ∨
          pointPosition (Sum.inl v) z ≠ pointPosition (Sum.inl v') z}) ∩
        ⋂ b : Fin m, ⋂ b' : Fin m, {z | b = b' ∨ z.2 b ≠ z.2 b'} := by
    ext z
    simp only [relativeDomain, Function.Injective, mem_ofPred_eq, mem_inter_iff, mem_iInter,
      pointPosition, boundaryRelative, Fin.cons_succ, and_assoc]
    refine and_congr_right fun _ => and_congr ?_ ?_ <;>
      exact ⟨fun h a a' => or_iff_not_imp_left.2 fun hne he => hne (h he),
        fun h a a' he => (h a a').resolve_right fun hne => hne he⟩
  rw [hset]
  refine ((isOpen_iInter_of_finite fun v => ?_).inter
    (isOpen_iInter_of_finite fun v => isOpen_iInter_of_finite fun v' => ?_)).inter
    (isOpen_iInter_of_finite fun b => isOpen_iInter_of_finite fun b' => ?_)
  · exact isOpen_lt continuous_const (h0.comp (hp _))
  · by_cases h : v = v'
    · simp [h]
    · simpa [h] using isOpen_ne_fun (hp _) (hp _)
  · by_cases h : b = b'
    · simp [h]
    · simpa [h] using isOpen_ne_fun ((continuous_apply b).comp continuous_snd)
        ((continuous_apply b').comp continuous_snd)

/-- A map of the model space which keeps heights and is injective, applied to all positions. -/
theorem mem_relativeDomain_iff_of_pointPosition {z z' : ConfigurationVector n k' m}
    {Φ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hΦ : Function.Injective Φ) (h0 : ∀ x, Φ x 0 = x 0)
    (hz : ∀ a, pointPosition a z' = Φ (pointPosition a z)) :
    z' ∈ relativeDomain (n := n) (k' := k') m ↔ z ∈ relativeDomain (n := n) (k' := k') m := by
  have h1 : boundaryRelative z' = Φ ∘ boundaryRelative z := funext fun v => hz (Sum.inl v)
  have h2 : horizontalLift n ∘ z'.2 = Φ ∘ horizontalLift n ∘ z.2 :=
    funext fun b => hz (Sum.inr b)
  have hl : Function.Injective (horizontalLift n) :=
    Function.LeftInverse.injective horizontalPart_horizontalLift
  have h3 : ∀ v, z'.1 v 0 = z.1 v 0 := fun v => by
    have h := congrArg (fun x : EuclideanSpace ℝ (Fin (n + 1)) => x 0) (hz (Sum.inl v.succ))
    simpa [pointPosition, boundaryRelative, h0] using h
  simp only [relativeDomain, mem_ofPred_eq, h3, h1, hΦ.of_comp_iff]
  rw [← hl.of_comp_iff z'.2, h2, hΦ.of_comp_iff, hl.of_comp_iff]

/-- A change of chart keeps the domain. -/
theorem image_relativeAffine_relativeDomain {κ : ℝ}
    {T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} (hκT : (κ⁻¹ • T).det ≠ 0)
    (q : EuclideanSpace ℝ (Fin n)) :
    Function.Injective (relativeAffine (k' := k') (m := m) κ T q) ∧
      relativeAffine κ T q '' relativeDomain (n := n) (k' := k') m =
        relativeDomain (n := n) (k' := k') m := by
  have hR : (relativeLinear k' m κ T q).det ≠ 0 := by
    rw [det_relativeLinear]
    exact pow_ne_zero _ hκT
  have hRb : Function.Bijective (relativeLinear k' m κ T q) :=
    (LinearMap.equivOfDetNeZero _ hR).bijective
  have hbij : Function.Bijective (relativeAffine (k' := k') (m := m) κ T q) :=
    (Equiv.addRight _).bijective.comp hRb
  have hH : Function.Injective (heightLinear κ T q) := by
    refine (LinearMap.equivOfDetNeZero (heightLinear κ T q).toLinearMap ?_).injective
    exact (det_heightLinear κ T q).trans_ne hκT
  have hΦ : Function.Injective fun x => heightLinear κ T q x - horizontalLift n (κ⁻¹ • q) :=
    fun x x' h => hH (sub_left_injective h)
  have hiff : ∀ z, relativeAffine κ T q z ∈ relativeDomain (n := n) (k' := k') m ↔
      z ∈ relativeDomain (n := n) (k' := k') m := fun z =>
    mem_relativeDomain_iff_of_pointPosition hΦ (fun x => by simp)
      fun a => pointPosition_relativeAffine κ T q a z
  refine ⟨hbij.1, Subset.antisymm ?_ fun z hz => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (hiff z).2 hz
  · obtain ⟨w, rfl⟩ := hbij.2 z
    exact ⟨w, (hiff w).1 hz, rfl⟩

/-- The integral over the domain after a change of chart, integrable or not. -/
theorem setIntegral_comp_relativeAffine {κ : ℝ}
    {T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} (hκT : (κ⁻¹ • T).det ≠ 0)
    (q : EuclideanSpace ℝ (Fin n)) (g : ConfigurationVector n k' m → ℝ) :
    ∫ z in relativeDomain m, (relativeLinear k' m κ T q).det * g (relativeAffine κ T q z) =
      SignType.sign (relativeLinear k' m κ T q).det * ∫ z in relativeDomain m, g z := by
  have := isAddHaarMeasure_volume_configurationVector (n := n) (k := k') (m := m)
  set R := relativeLinear k' m κ T q
  obtain ⟨hinj, himg⟩ := image_relativeAffine_relativeDomain (k' := k') (m := m) hκT q
  have h := integral_image_eq_integral_abs_det_fderiv_smul (f := relativeAffine κ T q) volume
    isOpen_relativeDomain.measurableSet
    (fun z _ => (R.hasFDerivAt.add_const _).hasFDerivWithinAt) hinj.injOn g
  rw [himg] at h
  rw [h, integral_const_mul]
  simp only [smul_eq_mul, integral_const_mul]
  rw [← mul_assoc, sign_mul_abs]

/-- **Integrals over the domain after a change of chart.** -/
theorem integral_comp_relativeAffine {κ : ℝ}
    {T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} (hκT : (κ⁻¹ • T).det ≠ 0)
    (q : EuclideanSpace ℝ (Fin n)) {g : ConfigurationVector n k' m → ℝ}
    (hg : IntegrableOn g (relativeDomain m)) :
    IntegrableOn (fun z => g (relativeAffine κ T q z)) (relativeDomain m) ∧
      ∫ z in relativeDomain m, (relativeLinear k' m κ T q).det * g (relativeAffine κ T q z) =
        SignType.sign (relativeLinear k' m κ T q).det * ∫ z in relativeDomain m, g z := by
  have := isAddHaarMeasure_volume_configurationVector (n := n) (k := k') (m := m)
  set R := relativeLinear k' m κ T q
  obtain ⟨hinj, himg⟩ := image_relativeAffine_relativeDomain (k' := k') (m := m) hκT q
  have hR : R.det ≠ 0 := by
    rw [det_relativeLinear]
    exact pow_ne_zero _ hκT
  have hd : ∀ z ∈ relativeDomain (n := n) (k' := k') m,
      HasFDerivWithinAt (relativeAffine κ T q) R (relativeDomain m) z := fun z _ =>
    (R.hasFDerivAt.add_const _).hasFDerivWithinAt
  exact ⟨(integrable_fun_smul_iff (abs_ne_zero.2 hR) _).1
    ((integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      isOpen_relativeDomain.measurableSet hd hinj.injOn g).1 (himg.symm ▸ hg)),
    setIntegral_comp_relativeAffine hκT q g⟩

end BVBFV
