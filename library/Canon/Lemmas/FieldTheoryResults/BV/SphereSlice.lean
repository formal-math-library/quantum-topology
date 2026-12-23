/-
The slices of closed forms on blown-up pairs and their integrals over small spheres.
-/
import Canon.Lemmas.FieldTheoryResults.BV.LocalExact
import Canon.Lemmas.FieldTheory.BVBFV.Parametrix.SphereLimit
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Existence
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.SmoothPairForm
import Canon.Lemmas.Manifold.Integral.InteriorStokes
import Canon.Lemmas.Manifold.LocalCohomology.ExternalWedge

/-!
# Slices and small spheres

At an interior point the integral over small spheres of first points tends to that of the slice
over the unit sphere.  A gauge fixing exists, so in the degree of the propagators the slice of a
closed form whose integrals tend to zero is exact; in the other degrees every slice is.  The slice
about a further base point is exact if the form is exact near the corresponding pair.

## Main definitions

* `FieldTheoryResults.BV.sliceIntegral`: the integral of a slice over the sphere of reversed directions.

## Main results

* `FieldTheoryResults.BV.tendsto_integral_spherePair_slice`: the limit.
* `FieldTheoryResults.BV.hasExactSlices_of_ne`: the other degrees.
* `FieldTheoryResults.BV.hasExactSlices_of_tendsto`: the degree of the propagators, at interior points.
* `FieldTheoryResults.BV.hasExactSlices_of_hasLocalPrimitive`: from exactness near a further pair.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Metric Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BV

open BVBFV

/-- The integral over the unit sphere of the pull-back by the antipodal inclusion. -/
def sliceIntegral (n : ℕ) (ξ : Coord n → Coord n [⋀^Fin n]→L[ℝ] ℝ) : ℝ :=
  Manifold.integral (𝓡 n) (Manifold.sphereOrientation n)
    (Manifold.pullback (𝓡 n) 𝓘(ℝ, Coord n)
      (fun v : Metric.sphere (0 : Coord n) 1 => -(v : Coord n)) ξ)

/-- A form smooth off the origin, pulled back to the sphere, is smooth. -/
theorem isSmoothForm_pullback_antipode {n k : ℕ} {ξ : Coord n → Coord n [⋀^Fin k]→L[ℝ] ℝ}
    (hξ : ∀ u ≠ 0, ContDiffAt ℝ ∞ ξ u) :
    Manifold.IsSmoothForm (𝓡 n) (Manifold.pullback (𝓡 n) 𝓘(ℝ, Coord n)
      (fun v : Metric.sphere (0 : Coord n) 1 => -(v : Coord n)) ξ) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  refine Manifold.isSmoothForm_of_forall_contDiffWithinAt fun v =>
    Manifold.contDiffWithinAt_formInChart_pullback
      (Eventually.of_forall fun v => (contDiff_neg.contMDiff.comp contMDiff_coe_sphere) v) ?_
  have h := Manifold.formInChart_modelSpace 𝓘(ℝ, Coord n) (V := ℝ) (k := k) (-(v : Coord n)) ξ
  refine ContDiffWithinAt.congr_of_eventuallyEq ?_
    (Eventually.of_forall fun z => congrFun h z) (congrFun h _)
  simpa [chartAt_self_eq] using
    (hξ _ (neg_ne_zero.2 (ne_zero_of_mem_unit_sphere v))).contDiffWithinAt (s := univ)

/-- The slice integral of a combination. -/
theorem sliceIntegral_combination {n : ℕ} {ξ ξ' : Coord n → Coord n [⋀^Fin n]→L[ℝ] ℝ}
    (hξ : ∀ u ≠ 0, ContDiffAt ℝ ∞ ξ u) (hξ' : ∀ u ≠ 0, ContDiffAt ℝ ∞ ξ' u) (a b : ℝ) :
    sliceIntegral n (a • ξ + b • ξ') = a * sliceIntegral n ξ + b * sliceIntegral n ξ' := by
  have hk : n = finrank ℝ (EuclideanSpace ℝ (Fin n)) := finrank_euclideanSpace_fin.symm
  simp only [sliceIntegral]
  rw [← Manifold.LocalCohomology.integral_smul_form _ a _ hk,
    ← Manifold.LocalCohomology.integral_smul_form _ b _ hk,
    ← Manifold.integral_add_of_continuousInCharts (I := 𝓡 n) _
      (((isSmoothForm_pullback_antipode hξ).const_smul a).continuousInCharts)
      (((isSmoothForm_pullback_antipode hξ').const_smul b).continuousInCharts) hk]
  refine congrArg (Manifold.integral (𝓡 n) (Manifold.sphereOrientation n)) (funext fun v => ?_)
  ext w
  rfl

/-- The slice integral of an exact form vanishes. -/
theorem sliceIntegral_eq_zero {q : ℕ} {ξ : Coord (q + 1) → Coord (q + 1) [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    {θ : Coord (q + 1) → Coord (q + 1) [⋀^Fin q]→L[ℝ] ℝ} (hθ : ∀ u ≠ 0, ContDiffAt ℝ ∞ θ u)
    (hd : ∀ u ≠ 0, extDeriv θ u = ξ u) : sliceIntegral (q + 1) ξ = 0 := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (q + 1 + 1))
  set ι := fun v : Metric.sphere (0 : Coord (q + 1)) 1 => -(v : Coord (q + 1))
  have hι : ContMDiff (𝓡 (q + 1)) 𝓘(ℝ, Coord (q + 1)) ∞ ι :=
    contDiff_neg.contMDiff.comp contMDiff_coe_sphere
  have heq : Manifold.pullback (𝓡 (q + 1)) 𝓘(ℝ, Coord (q + 1)) ι ξ =
      Manifold.extDeriv (𝓡 (q + 1)) (Manifold.pullback (𝓡 (q + 1)) 𝓘(ℝ, Coord (q + 1)) ι θ) := by
    funext v
    have hne : ι v ≠ 0 := neg_ne_zero.2 (ne_zero_of_mem_unit_sphere v)
    have h := Manifold.formInChart_modelSpace 𝓘(ℝ, Coord (q + 1)) (V := ℝ) (k := q) (ι v) θ
    have h1 := Manifold.extDeriv_pullback_apply (I := 𝓡 (q + 1)) (I' := 𝓘(ℝ, Coord (q + 1)))
      (f := ι) (η := θ) (Eventually.of_forall fun v => hι v) (x := v) (by
        refine (ContDiffWithinAt.congr_of_eventuallyEq (n := (∞ : WithTop ℕ∞)) ?_
          (Eventually.of_forall fun z => congrFun h z)
          (congrFun h _)).differentiableWithinAt (by simp)
        simpa [chartAt_self_eq] using (hθ _ hne).contDiffWithinAt (s := univ))
    refine Eq.trans ?_ h1.symm
    ext w
    refine (Manifold.pullback_apply (I' := 𝓘(ℝ, Coord (q + 1))) ι ξ v w).trans
      (Eq.trans ?_ (Manifold.pullback_apply (I' := 𝓘(ℝ, Coord (q + 1))) ι _ v w).symm)
    have h2 : Manifold.extDeriv 𝓘(ℝ, Coord (q + 1)) θ (ι v) = ξ (ι v) :=
      (Manifold.extDeriv_modelSpace 𝓘(ℝ, Coord (q + 1)) θ (ι v)).trans (by
        simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_eq, range_id,
          extDerivWithin_univ]
        exact hd _ hne)
    exact (DFunLike.congr_fun h2 _).symm
  rw [sliceIntegral, heq]
  exact Manifold.integral_extDeriv_eq_zero _ finrank_euclideanSpace_fin.symm
    (isSmoothForm_pullback_antipode hθ)

variable {n : ℕ} {P : PolarisedManifold n} {x₀ : P.M} {r r' ε : ℝ} {V : Set (P.M × P.M)}

/-- The slice of the reading of a smooth form of positive degree vanishes. -/
theorem radialSlice_eq_zero_of_smooth {q : ℕ} {U : Set (Coord n)} (hU : IsOpen U) (hε : 0 < ε)
    (hfit : ∀ c ∈ modelSet (U ∩ range (𝓡∂ (n + 1))) ε,
      (modelPair c).1 ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target ∧
      (modelPair c).2 ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target)
    {D : P.PairForm (q + 1)} {O : Set (P.M × P.M)}
    (hD : Manifold.IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) O D)
    {G : ModelPoint n → ModelPoint n [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (hG : ContDiffOn ℝ ∞ G (modelSet (U ∩ range (𝓡∂ (n + 1))) ε))
    (hGe : ∀ c ∈ modelSet (U ∩ range (𝓡∂ (n + 1))) ε, 0 < c.1.1 0 → 0 < c.1.2 →
      G c = pullForm modelPair (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (x₀, x₀) D) c)
    {b : Coord n} (hb : b ∈ U) (hb0 : 0 < b 0)
    (hbO : ((extChartAt (𝓡∂ (n + 1)) x₀).symm b, (extChartAt (𝓡∂ (n + 1)) x₀).symm b) ∈ O)
    {u : Coord n} (hu : u ≠ 0) : radialSlice b G u = 0 := by
  set B := U ∩ range (𝓡∂ (n + 1))
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  set H := Manifold.formInChartB II (x₀, x₀) D
  have hbr : b ∈ range (𝓡∂ (n + 1)) := by
    rw [range_modelWithCornersEuclideanHalfSpace]; exact hb0.le
  have hj : modelCentre b u ∈ modelSet B ε := modelCentre_mem (B := B) hε ⟨hb, hbr⟩ hu
  have hz : modelPair (modelCentre b u) = (b, b) := by simp [modelPair, modelCentre]
  have hbT : b ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target := by
    have h := (hfit _ hj).1
    rwa [hz] at h
  have hH : ContDiffAt ℝ ∞ H (b, b) :=
    (Manifold.contDiffWithinAt_formInChart (x₀, x₀)
      (by rw [extChartAt_prod]; exact ⟨hbT, hbT⟩)
      (hD _ (by rw [extChartAt_prod]; exact hbO))).contDiffAt (range_prod_mem_nhds hb0 hb0)
  -- the reading extends to the centre
  have hval : G (modelCentre b u) = pullForm modelPair H (modelCentre b u) := by
    have hbo : (b : Coord n) ∈ interior B := by
      rw [interior_inter, hU.interior_eq, interior_range_modelWithCornersEuclideanHalfSpace]
      exact ⟨hb, hb0⟩
    set γ : ℝ → ModelPoint n := fun s => ((b, s), u)
    have hγ : Tendsto γ (𝓝[>] 0) (𝓝 (modelCentre b u)) := by
      have hcont : Continuous γ := by fun_prop
      simpa [γ, modelCentre] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have hmem : ∀ᶠ s in 𝓝[>] (0 : ℝ), γ s ∈ modelSet B ε ∧ 0 < s := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min hε (by norm_num : (0 : ℝ) < 1 / 4))] with s hs
      have h4 : s < 1 / 4 := hs.2.trans_le (min_le_right _ _)
      refine ⟨⟨⟨hb, hbr⟩, hs.1.le, by show s ≤ 1; linarith, hs.2.trans_le (min_le_left _ _), hu,
        ?_⟩, hs.1⟩
      show 0 ≤ (1 - s) * ‖u‖ + s * u 0
      nlinarith [norm_pos_iff.2 hu, hs.1,
        (abs_le.1 (by simpa using PiLp.norm_apply_le u 0 : |u 0| ≤ ‖u‖)).1]
    have hP : ContinuousWithinAt (pullForm modelPair H) univ (modelCentre b u) :=
      (contDiffWithinAt_pullForm (contDiffAt_modelPair hu) (T := univ)
        (by rw [hz]; exact hH.contDiffWithinAt) (mapsTo_univ _ _)).continuousWithinAt
    refine tendsto_nhds_unique
      ((hG.continuousOn _ hj).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hγ, hmem.mono fun s hs => hs.1⟩))
      (((hP.tendsto.mono_left (by rw [nhdsWithin_univ])).comp hγ).congr' (hmem.mono fun s hs =>
        (hGe _ hs.1 hb0 hs.2).symm))
  have hd : Differentiable ℝ (modelCentre b) :=
    (differentiable_const ((b, (0 : ℝ)) : Coord n × ℝ)).prodMk differentiable_id
  rw [radialSlice, pullForm_congr_form _ hval,
    pullForm_comp H ((contDiffAt_modelPair (c := modelCentre b u) hu).differentiableAt (by simp))
      (hd u),
    pullForm_congr H (f' := fun _ : Coord n => ((b, b) : Coord n × Coord n))
      (Eventually.of_forall fun w => by simp [modelPair, modelCentre])]
  ext v
  refine (H (b, b)).toMultilinearMap.map_coord_zero 0 ?_
  simp

/-- The model coordinates of the pairs of the small spheres. -/
def sphereModel (b : Coord n) (y : ℝ × Coord n) : ModelPoint n :=
  ((b + y.1 • (y.2 + normalVector n),
    y.1 / (b 0 + y.1 * (y.2 0 + 1) *
      Real.smoothTransition (2 * (y.1 * (y.2 0 + 1)) / b 0 + 1))), -y.2)

/-- The denominator is positive. -/
theorem sphereModel_den_pos {h : ℝ} (hh : 0 < h) (x : ℝ) :
    0 < h + x * Real.smoothTransition (2 * x / h + 1) := by
  rcases le_or_gt (2 * x / h + 1) 0 with hx | hx
  · rw [Real.smoothTransition.zero_of_nonpos hx, mul_zero, add_zero]; exact hh
  · have h0 := Real.smoothTransition.nonneg (2 * x / h + 1)
    have h1 := Real.smoothTransition.le_one (2 * x / h + 1)
    have hxh : -(h / 2) < x := by
      have : 0 < (2 * x + h) / h := by rw [add_div, div_self hh.ne']; exact hx
      linarith [(div_pos_iff_of_pos_right hh).1 this]
    rcases le_or_gt 0 x with hx0 | hx0
    · positivity
    · nlinarith [mul_le_mul_of_nonpos_left h1 hx0.le]

/-- They are smooth. -/
theorem contDiff_sphereModel {b : Coord n} (hb : 0 < b 0) : ContDiff ℝ ∞ (sphereModel b) := by
  have h0 : ContDiff ℝ ∞ fun y : ℝ × Coord n => y.1 * (y.2 0 + 1) :=
    contDiff_fst.mul (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).contDiff.comp
      contDiff_snd).add contDiff_const)
  have hden : ContDiff ℝ ∞ fun y : ℝ × Coord n => b 0 + y.1 * (y.2 0 + 1) *
      Real.smoothTransition (2 * (y.1 * (y.2 0 + 1)) / b 0 + 1) :=
    contDiff_const.add (h0.mul (Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul h0).div_const (b 0)).add contDiff_const)))
  exact ((contDiff_const.add (contDiff_fst.smul (contDiff_snd.add contDiff_const))).prodMk
    (contDiff_fst.div hden fun y => (sphereModel_den_pos hb _).ne')).prodMk contDiff_snd.neg

/-- On the unit sphere they give the pair of the point moved and the centre. -/
theorem modelPair_sphereModel {b : Coord n} (hb : 0 < b 0) {s : ℝ} (hs : 0 ≤ s)
    (v : Metric.sphere (0 : Coord n) 1) :
    modelPair (sphereModel b (s, (v : Coord n))) = (b + s • (v : Coord n), b) ∧
      (sphereModel b (s, (v : Coord n))).1.2 ∈ Icc 0 (s / b 0) := by
  have hv : ‖(v : Coord n)‖ = 1 := norm_eq_of_mem_sphere v
  have hv0 : 0 ≤ (v : Coord n) 0 + 1 := by
    linarith [(abs_le.1 (by simpa using PiLp.norm_apply_le (v : Coord n) 0 :
      |(v : Coord n) 0| ≤ ‖(v : Coord n)‖)).1]
  set x := s * ((v : Coord n) 0 + 1)
  have hx : 0 ≤ x := mul_nonneg hs hv0
  have hden : b 0 + x * Real.smoothTransition (2 * x / b 0 + 1) = b 0 + x := by
    rw [Real.smoothTransition.one_of_one_le (le_add_of_nonneg_left (by positivity)), mul_one]
  have hb' : (sphereModel b (s, (v : Coord n))).1.1 0 = b 0 + x := by
    simp [sphereModel, x]
    ring
  have hκ : (sphereModel b (s, (v : Coord n))).1.2 = s / (b 0 + x) := by
    show s / (b 0 + x * Real.smoothTransition (2 * x / b 0 + 1)) = _
    rw [hden]
  refine ⟨?_, ?_⟩
  · have hprod : (sphereModel b (s, (v : Coord n))).1.1 0 *
        (sphereModel b (s, (v : Coord n))).1.2 = s := by
      rw [hb', hκ, mul_div_cancel₀]; linarith
    have hnu : NormedSpace.normalize (sphereModel b (s, (v : Coord n))).2 = -(v : Coord n) := by
      rw [show (sphereModel b (s, (v : Coord n))).2 = -(v : Coord n) from rfl,
        NormedSpace.normalize, norm_neg, hv, inv_one, one_smul]
    refine Prod.ext ?_ ?_ <;> simp only [modelPair, hprod, hnu] <;>
      simp only [sphereModel] <;> module
  · rw [hκ]
    exact ⟨div_nonneg hs (by linarith), div_le_div_of_nonneg_left hs hb (by linarith)⟩

/-- **The limit of the integrals over small spheres is the integral of the slice.** -/
theorem tendsto_integral_spherePair_slice (hx : (𝓡∂ (n + 1)).IsInteriorPoint x₀)
    (h : IsChartRadius P V x₀ r) (hF : RegionFit P x₀ r r' ε) {δ : P.PairForm n}
    {G : ModelPoint n → ModelPoint n [⋀^Fin n]→L[ℝ] ℝ}
    (hG : ContDiffOn ℝ ∞ G (modelSet (hF.base ∩ range (𝓡∂ (n + 1))) ε))
    (hGe : ∀ c ∈ modelSet (hF.base ∩ range (𝓡∂ (n + 1))) ε, 0 < c.1.1 0 → 0 < c.1.2 →
      G c = pullForm modelPair (Manifold.formInChartB ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (x₀, x₀) δ) c) :
    Tendsto (fun s => chartSign P x₀ * Manifold.integral (𝓡 n) (Manifold.sphereOrientation n)
      (Manifold.pullback (𝓡 n) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (spherePair P x₀ s) δ))
      (𝓝[>] 0)
      (𝓝 (chartSign P x₀ *
        sliceIntegral n (radialSlice (extChartAt (𝓡∂ (n + 1)) x₀ x₀) G))) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  set II := (𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))
  set φ := extChartAt (𝓡∂ (n + 1)) x₀
  set b₀ := φ x₀
  set B := hF.base ∩ range (𝓡∂ (n + 1))
  set T := modelSet B ε
  have hh : 0 < b₀ 0 := hF.interior_height hx b₀
    ⟨mem_ball_self hF.pos, extChartAt_target_subset_range x₀ (mem_extChartAt_target x₀)⟩
  set s₀ := min (r' / 3) (min (b₀ 0 / 3) (ε * b₀ 0 / 2))
  have hs₀ : 0 < s₀ :=
    lt_min (by linarith [hF.pos]) (lt_min (by linarith) (half_pos (mul_pos hF.ratio_pos hh)))
  set R := sphereModel b₀
  have hR : ∀ s ∈ Icc 0 s₀, ∀ v : Metric.sphere (0 : Coord n) 1, R (s, (v : Coord n)) ∈ T := by
    intro s hs v
    obtain ⟨-, hκ⟩ := modelPair_sphereModel hh hs.1 v
    have hv : ‖(v : Coord n)‖ = 1 := norm_eq_of_mem_sphere v
    have h1 : s ≤ r' / 3 := hs.2.trans (min_le_left _ _)
    have h2 : s ≤ b₀ 0 / 3 := hs.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h3 : s ≤ ε * b₀ 0 / 2 := hs.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hk : s / b₀ 0 ≤ 1 / 3 := (div_le_iff₀ hh).2 (by linarith)
    refine ⟨⟨?_, ?_⟩, hκ.1, by linarith [hκ.2], hκ.2.trans_lt ((div_lt_iff₀ hh).2 (by
      linarith [mul_pos hF.ratio_pos hh])), neg_ne_zero.2 (ne_zero_of_mem_unit_sphere v), ?_⟩
    · refine mem_ball_iff_norm.2 ?_
      show ‖b₀ + s • ((v : Coord n) + normalVector n) - b₀‖ < r'
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
      have h4 : ‖(v : Coord n) + normalVector n‖ ≤ 2 := (norm_add_le _ _).trans (by simp [hv]; norm_num)
      nlinarith [hs.1, hF.pos]
    · rw [range_modelWithCornersEuclideanHalfSpace]
      show 0 ≤ (b₀ + s • ((v : Coord n) + normalVector n)) 0
      simp
      have := (abs_le.1 (by simpa using PiLp.norm_apply_le (v : Coord n) 0 :
        |(v : Coord n) 0| ≤ ‖(v : Coord n)‖)).1
      nlinarith [hs.1]
    · show 0 ≤ (1 - (R (s, (v : Coord n))).1.2) * ‖-(v : Coord n)‖ +
        (R (s, (v : Coord n))).1.2 * (-(v : Coord n)) 0
      have := (abs_le.1 (by simpa using PiLp.norm_apply_le (v : Coord n) 0 :
        |(v : Coord n) 0| ≤ ‖(v : Coord n)‖)).2
      simp [norm_neg, hv]
      nlinarith [hκ.1, hκ.2]
  have hRc : ContDiff ℝ ∞ R := contDiff_sphereModel hh
  have heq : ∀ s ∈ Ioc 0 s₀, Manifold.pullback (𝓡 n) II (spherePair P x₀ s) δ =
      Manifold.pullback (𝓡 n) 𝓘(ℝ, ModelPoint n)
        (fun v : Metric.sphere (0 : Coord n) 1 => R (s, (v : Coord n))) G := by
    intro s hs
    have hs' : s ∈ Icc 0 s₀ := ⟨hs.1.le, hs.2⟩
    have hpair : ∀ v : Metric.sphere (0 : Coord n) 1,
        b₀ + s • (v : Coord n) ∈ φ.target := fun v => by
      have h1 := h.target (hF.fit (hR s hs' v)).1
      rwa [(modelPair_sphereModel hh hs.1.le v).1] at h1
    funext v
    set p := spherePair P x₀ s v
    have hpe : p = (φ.symm (b₀ + s • (v : Coord n)), x₀) := rfl
    have hps : p ∈ (extChartAt II (x₀, x₀)).source := by
      rw [extChartAt_prod]; exact ⟨φ.map_target (hpair v), mem_extChartAt_source x₀⟩
    have hpc : p ∈ (chartAt (ModelProd (EuclideanHalfSpace (n + 1)) (EuclideanHalfSpace (n + 1)))
        (x₀, x₀)).source := by rwa [← extChartAt_source II]
    have hcomp : extChartAt II (x₀, x₀) ∘ spherePair P x₀ s =
        modelPair ∘ (fun v : Metric.sphere (0 : Coord n) 1 => R (s, (v : Coord n))) := by
      funext w
      rw [Function.comp_apply, Function.comp_apply, (modelPair_sphereModel hh hs.1.le w).1,
        extChartAt_prod]
      exact Prod.ext (φ.right_inv (hpair w)) rfl
    have hsm : ContMDiff (𝓡 n) II ∞ (spherePair P x₀ s) :=
      ((contMDiffOn_extChartAt_symm x₀).comp_contMDiff
        ((contDiff_const.add (contDiff_id.const_smul s)).contMDiff.comp contMDiff_coe_sphere)
          hpair).prodMk contMDiff_const
    have hsp : MDifferentiableAt (𝓡 n) II (spherePair P x₀ s) v :=
      (hsm v).mdifferentiableAt (by simp)
    have hu : (R (s, (v : Coord n))).2 ≠ 0 := (hR s hs' v).2.2.2.2.1
    have hRs : ContDiff ℝ ∞ fun w : Coord n => R (s, w) :=
      hRc.comp (contDiff_const.prodMk contDiff_id)
    have hRv : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ModelPoint n)
        (fun v : Metric.sphere (0 : Coord n) 1 => R (s, (v : Coord n))) v :=
      ((hRs.contMDiff.comp contMDiff_coe_sphere) v).mdifferentiableAt (by simp)
    have hmp : MDifferentiableAt 𝓘(ℝ, ModelPoint n) 𝓘(ℝ, Coord n × Coord n) modelPair
        (R (s, (v : Coord n))) :=
      ((contDiffAt_modelPair hu).differentiableAt (by simp)).mdifferentiableAt
    have hD := (Filter.EventuallyEq.of_eq (l := 𝓝 v) hcomp).mfderiv_eq (I := 𝓡 n)
      (I' := 𝓘(ℝ, Coord n × Coord n))
    rw [mfderiv_comp v (mdifferentiableAt_extChartAt hpc) hsp, mfderiv_comp v hmp hRv,
      Manifold.mfderiv_extChartAt_eq_tangentCoordChange hpc, mfderiv_eq_fderiv] at hD
    obtain ⟨hb, hκ⟩ : 0 < (R (s, (v : Coord n))).1.1 0 ∧ 0 < (R (s, (v : Coord n))).1.2 := by
      refine ⟨?_, div_pos hs.1 (sphereModel_den_pos hh _)⟩
      show 0 < (b₀ + s • ((v : Coord n) + normalVector n)) 0
      simp
      have := (abs_le.1 (by simpa using PiLp.norm_apply_le (v : Coord n) 0 :
        |(v : Coord n) 0| ≤ ‖(v : Coord n)‖)).1
      nlinarith [hs.1, norm_eq_of_mem_sphere v]
    ext w
    rw [Manifold.pullback_apply]
    refine Eq.trans ?_ (Manifold.pullback_apply (I' := 𝓘(ℝ, ModelPoint n)) _ G v w).symm
    rw [hGe _ (hR s hs' v) hb hκ]
    refine Eq.trans (congrArg (fun α => α fun i => mfderiv (𝓡 n) II (spherePair P x₀ s) v (w i))
      (Manifold.LocalCohomology.chartForm_formInChartB (I := II) (x₀, x₀) δ hps).symm) ?_
    show Manifold.formInChartB II (x₀, x₀) δ (extChartAt II (x₀, x₀) p) _ =
      Manifold.formInChartB II (x₀, x₀) δ (modelPair (R (s, (v : Coord n)))) _
    rw [show extChartAt II (x₀, x₀) p = modelPair (R (s, (v : Coord n))) from congrFun hcomp v]
    exact congrArg _ (funext fun i => DFunLike.congr_fun hD (w i))
  have hlim := (continuousOn_integral_pullback_sphere (k := n) finrank_euclideanSpace_fin.symm
    hRc hG.continuousOn hR 0 (left_mem_Icc.2 hs₀.le)).mono_of_mem_nhdsWithin
      (mem_of_superset (Ioc_mem_nhdsGT hs₀) Ioc_subset_Icc_self : Icc 0 s₀ ∈ 𝓝[>] (0 : ℝ))
  have h0 : Manifold.pullback (𝓡 n) 𝓘(ℝ, ModelPoint n)
      (fun v : Metric.sphere (0 : Coord n) 1 => R (0, (v : Coord n))) G =
      Manifold.pullback (𝓡 n) 𝓘(ℝ, Coord n)
        (fun v : Metric.sphere (0 : Coord n) 1 => -(v : Coord n)) (radialSlice b₀ G) := by
    have hcen : (fun v : Metric.sphere (0 : Coord n) 1 => R (0, (v : Coord n))) =
        modelCentre b₀ ∘ fun v : Metric.sphere (0 : Coord n) 1 => -(v : Coord n) :=
      funext fun v => by simp [R, sphereModel, modelCentre]
    have hj : Differentiable ℝ (modelCentre b₀) :=
      (differentiable_const ((b₀, (0 : ℝ)) : Coord n × ℝ)).prodMk differentiable_id
    funext v
    ext w
    rw [hcen]
    refine (Manifold.pullback_apply (I' := 𝓘(ℝ, ModelPoint n)) _ G v w).trans
      (Eq.trans ?_ (Manifold.pullback_apply (I' := 𝓘(ℝ, Coord n)) _ _ v w).symm)
    refine congrArg (G _) (funext fun i => ?_)
    have hι : ContMDiff (𝓡 n) 𝓘(ℝ, Coord n) ∞
        fun v : Metric.sphere (0 : Coord n) 1 => -(v : Coord n) :=
      contDiff_neg.contMDiff.comp contMDiff_coe_sphere
    rw [mfderiv_comp v (hj _).mdifferentiableAt ((hι v).mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv]
    rfl
  refine Tendsto.const_mul _ ?_
  rw [sliceIntegral, ← h0]
  exact hlim.tendsto.congr' (eventually_of_mem (Ioc_mem_nhdsGT hs₀) fun s hs =>
    congrArg (Manifold.integral (𝓡 n) (Manifold.sphereOrientation n)) (heq s hs).symm)

/-- **In the degrees other than that of the propagators every slice is exact.** -/
theorem hasExactSlices_of_ne {q : ℕ} (hq : q + 1 ≠ n) (hF : RegionFit P x₀ r r' ε)
    (δ : P.PairForm (q + 1)) : HasExactSlices δ hF := by
  intro G hG hGc hGh _
  obtain ⟨-, hB, hb₁⟩ := hF.base_props
  set b₁ := extChartAt (𝓡∂ (n + 1)) x₀ x₀ + (r' / 2) • normalVector n
  refine ⟨b₁, hb₁, ?_⟩
  obtain ⟨θ, hθ, hθd⟩ := PuncturedSpaceForms.exists_primitive_normalize (m := n + 1) (k := q)
    (by omega)
    (fun u hu => contDiffAt_radialSlice hB inter_subset_right hb₁ hF.ratio_pos hG hu)
    fun u hu => (extDeriv_radialSlice hB inter_subset_right hb₁ hF.ratio_pos hG
      (G' := fun _ => 0) contDiffOn_const hGc hu).trans (by ext v; simp [radialSlice, pullForm])
  exact ⟨θ, hθ, fun u hu => (hθd u hu).trans
    (alongNormalize_radialSlice hF.ratio_pos (interior_subset hb₁) hGh hu)⟩

/-- A slice of a propagator at an interior point: closed, of the direction alone, and of
integral the sign of the chart. -/
theorem exists_unitSlice (hx : (𝓡∂ (n + 1)).IsInteriorPoint x₀) (h : IsChartRadius P V x₀ r)
    (hF : RegionFit P x₀ r r' ε) :
    ∃ ξ : Coord n → Coord n [⋀^Fin n]→L[ℝ] ℝ, (∀ u ≠ 0, ContDiffAt ℝ ∞ ξ u) ∧
      (∀ u ≠ 0, extDeriv ξ u = 0) ∧ (∀ u ≠ 0, PuncturedSpaceForms.alongNormalize ξ u = ξ u) ∧
      chartSign P x₀ * sliceIntegral n ξ = 1 := by
  set φ := extChartAt (𝓡∂ (n + 1)) x₀
  set b₀ := φ x₀
  set B := hF.base ∩ range (𝓡∂ (n + 1))
  obtain ⟨hU, hB, -⟩ := hF.base_props
  have hb₀B : b₀ ∈ B :=
    ⟨mem_ball_self hF.pos, extChartAt_target_subset_range x₀ (mem_extChartAt_target x₀)⟩
  have hb₀0 : 0 < b₀ 0 := hF.interior_height hx b₀ hb₀B
  have hb₀ : b₀ ∈ interior B := by
    rw [interior_inter, hU.interior_eq, interior_range_modelWithCornersEuclideanHalfSpace]
    exact ⟨hb₀B.1, hb₀0⟩
  obtain ⟨gf⟩ := nonempty_gaugeFixing P
  obtain ⟨hηs, -, -, ⟨rk, eA, eB, -, hdη⟩, hη1⟩ := gf.isPropagator
  set a : ∀ p : Fin (n + 2), Fin (rk p) → P.closedA p := fun p i => gf.repA _ (eA p i)
  set b : ∀ p : Fin (n + 2), Fin (rk p) → P.closedB (n + 1 - p) :=
    fun p i => gf.repB _ (eB p i)
  have hC := (crossForm_smooth_closed a b).1.isSmoothFormOn (univ : Set (P.M × P.M))
  set W := baseRegion P x₀ hF.base ε
  have hfit : ∀ c ∈ modelSet B ε, (modelPair c).1 ∈ φ.target ∧ (modelPair c).2 ∈ φ.target :=
    fun c hc => ⟨h.target (hF.fit hc).1, h.target (hF.fit hc).2⟩
  have hη : IsSmoothOnTwoPointsIn P univ gf.propagator := isSmoothOnTwoPointsIn_univ_iff.2 hηs
  obtain ⟨Gη, hGη, hGηh, hGηe⟩ := exists_modelReading hfit hF.height (subset_univ W) hη
  obtain ⟨GC, hGC, -, hGCe⟩ := exists_modelReading hfit hF.height (subset_univ W)
    (isSmoothOnTwoPointsIn_of_isSmoothFormOn hC)
  have hd : ∀ p ∈ W, p.1 ≠ p.2 → Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
      gf.propagator p = crossForm a b p := fun p _ hne => by
    ext w
    rw [crossForm_apply]
    exact hdη p hne w
  have hdG := extDeriv_modelReading (subset_univ W) hfit hη hd hGηe hGCe
  refine ⟨radialSlice b₀ Gη,
    fun u hu => contDiffAt_radialSlice hB inter_subset_right hb₀ hF.ratio_pos hGη hu,
    fun u hu => ?_, fun u hu => alongNormalize_radialSlice hF.ratio_pos hb₀B hGηh hu,
    tendsto_nhds_unique (tendsto_integral_spherePair_slice hx h hF hGη hGηe) (hη1 x₀ hx)⟩
  exact (extDeriv_radialSlice hB inter_subset_right hb₀ hF.ratio_pos hGη hGC hdG hu).trans
    (radialSlice_eq_zero_of_smooth hU hF.ratio_pos hfit hC hGC hGCe hb₀B.1 hb₀0 (mem_univ _) hu)

/-- **At an interior point the slices of a form of the degree of the propagators with integrals
over small spheres tending to zero are exact.** -/
theorem hasExactSlices_of_tendsto {q : ℕ} {P : PolarisedManifold (q + 1)} {x₀ : P.M}
    {r r' ε : ℝ} {V : Set (P.M × P.M)}
    (hx : (𝓡∂ (q + 1 + 1)).IsInteriorPoint x₀) (h : IsChartRadius P V x₀ r)
    (hF : RegionFit P x₀ r r' ε) {δ : P.PairForm (q + 1)}
    (hlim : Tendsto (fun s => chartSign P x₀ *
      Manifold.integral (𝓡 (q + 1)) (Manifold.sphereOrientation (q + 1))
        (Manifold.pullback (𝓡 (q + 1)) ((𝓡∂ (q + 1 + 1)).prod (𝓡∂ (q + 1 + 1)))
          (spherePair P x₀ s) δ)) (𝓝[>] 0) (𝓝 0)) :
    HasExactSlices δ hF := by
  intro G hG hGc hGh hGe
  set II := (𝓡∂ (q + 1 + 1)).prod (𝓡∂ (q + 1 + 1))
  set φ := extChartAt (𝓡∂ (q + 1 + 1)) x₀
  set b₀ := φ x₀
  set B := hF.base ∩ range (𝓡∂ (q + 1 + 1))
  obtain ⟨hU, hB, -⟩ := hF.base_props
  have hb₀B : b₀ ∈ B :=
    ⟨mem_ball_self hF.pos, extChartAt_target_subset_range x₀ (mem_extChartAt_target x₀)⟩
  have hb₀0 : 0 < b₀ 0 := hF.interior_height hx b₀ hb₀B
  have hb₀ : b₀ ∈ interior B := by
    rw [interior_inter, hU.interior_eq, interior_range_modelWithCornersEuclideanHalfSpace]
    exact ⟨hb₀B.1, hb₀0⟩
  refine ⟨b₀, hb₀, ?_⟩
  obtain ⟨ξη, hξη, hηc, hηh, hL1⟩ := exists_unitSlice hx h hF
  have hξ : ∀ u ≠ 0, ContDiffAt ℝ ∞ (radialSlice b₀ G) u := fun u hu =>
    contDiffAt_radialSlice hB inter_subset_right hb₀ hF.ratio_pos hG hu
  have hξc : ∀ u ≠ 0, extDeriv (radialSlice b₀ G) u = 0 := fun u hu =>
    (extDeriv_radialSlice hB inter_subset_right hb₀ hF.ratio_pos hG (G' := fun _ => 0)
      contDiffOn_const hGc hu).trans (by ext v; simp [radialSlice, pullForm])
  obtain ⟨c, d, hcd, θ, hθ, hθd⟩ :=
    PuncturedSpaceForms.exists_combination_normalize hξ hξc hξη hηc
  have hL0 := tendsto_nhds_unique (tendsto_integral_spherePair_slice hx h hF hG hGe) hlim
  have hsign : chartSign P x₀ ≠ 0 := left_ne_zero_of_mul_eq_one hL1
  have hL0' : sliceIntegral (q + 1) (radialSlice b₀ G) = 0 :=
    (mul_eq_zero.1 hL0).resolve_left hsign
  have hzero : sliceIntegral (q + 1)
      (c • radialSlice b₀ G + d • ξη) = 0 :=
    sliceIntegral_eq_zero hθ fun u hu => by
      rw [hθd u hu, alongNormalize_radialSlice hF.ratio_pos hb₀B hGh hu, hηh u hu]
      rfl
  rw [sliceIntegral_combination hξ hξη, hL0', mul_zero, zero_add] at hzero
  have hd0 : d = 0 := (mul_eq_zero.1 hzero).resolve_right fun h0 => by
    rw [h0, mul_zero] at hL1
    exact zero_ne_one hL1
  have hc : c ≠ 0 := hcd.resolve_right fun h0 => h0 hd0
  refine ⟨c⁻¹ • θ, fun u hu => (hθ u hu).const_smul c⁻¹, fun u hu => ?_⟩
  rw [extDeriv_smul, hθd u hu, alongNormalize_radialSlice hF.ratio_pos hb₀B hGh hu, hd0,
    zero_smul, add_zero, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- **A slice is exact if the form is exact near the pair of its base point.** -/
theorem hasExactSlices_of_hasLocalPrimitive {q : ℕ} {δ : P.PairForm (q + 1)}
    (h : IsChartRadius P V x₀ r) (hF : RegionFit P x₀ r r' ε)
    (hloc : HasLocalPrimitive δ ((extChartAt (𝓡∂ (n + 1)) x₀).symm
      (extChartAt (𝓡∂ (n + 1)) x₀ x₀ + (r' / 2) • normalVector n))) : HasExactSlices δ hF := by
  intro G hG hGc hGh hGe
  set φ := extChartAt (𝓡∂ (n + 1)) x₀
  obtain ⟨hU, hB, hb₁⟩ := hF.base_props
  set b₁ := φ x₀ + (r' / 2) • normalVector n
  set B := hF.base ∩ range (𝓡∂ (n + 1))
  obtain ⟨W, hW, hyW, β, hβ, -, hβd⟩ := hloc
  obtain ⟨hb₁U, hb₁0⟩ : b₁ ∈ hF.base ∧ 0 < b₁ 0 := by
    have h1 := hb₁
    rw [interior_inter, hU.interior_eq, interior_range_modelWithCornersEuclideanHalfSpace] at h1
    exact h1
  have hb₁T : b₁ ∈ φ.target := by
    have hc := (hF.fit (modelCentre_mem (B := B) hF.ratio_pos (interior_subset hb₁)
      (u := normalVector n) (by simp))).1
    rw [show (modelPair (modelCentre b₁ (normalVector n))).1 = b₁ by
      simp [modelPair, modelCentre]] at hc
    exact h.target hc
  -- pairs near the further pair, in the chart
  have hev : ∀ᶠ z : Coord n × Coord n in 𝓝 (b₁, b₁), z.1 ∈ φ.target ∧ z.2 ∈ φ.target ∧
      (φ.symm z.1, φ.symm z.2) ∈ W := by
    have hr : range (𝓡∂ (n + 1)) ∈ 𝓝 b₁ := by
      rw [← mem_interior_iff_mem_nhds, interior_range_modelWithCornersEuclideanHalfSpace]
      exact hb₁0
    have hT : φ.target ∈ 𝓝 b₁ := by
      have h1 : φ.target ∈ 𝓝[range (𝓡∂ (n + 1))] b₁ := extChartAt_target_mem_nhdsWithin_of_mem hb₁T
      rwa [nhdsWithin_eq_nhds.2 hr] at h1
    have hs : ContinuousAt φ.symm b₁ := (continuousOn_extChartAt_symm x₀).continuousAt hT
    have h3 : Tendsto (fun z : Coord n × Coord n => (φ.symm z.1, φ.symm z.2)) (𝓝 (b₁, b₁))
        (𝓝 (φ.symm b₁, φ.symm b₁)) := by
      rw [nhds_prod_eq, nhds_prod_eq]
      exact (hs.tendsto.comp tendsto_fst).prodMk (hs.tendsto.comp tendsto_snd)
    filter_upwards [(continuous_fst.tendsto (b₁, b₁)).eventually hT,
      (continuous_snd.tendsto (b₁, b₁)).eventually hT, h3.eventually (hW.mem_nhds hyW)]
      with z h1 h2 h4 using ⟨h1, h2, h4⟩
  obtain ⟨s, hs, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  obtain ⟨t, ht, htU⟩ := Metric.isOpen_iff.1
    (hU.inter (isOpen_lt continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous)) b₁ ⟨hb₁U, hb₁0⟩
  set t' := min t (s / 3)
  have ht' : 0 < t' := lt_min ht (by linarith)
  set e := min ε (s / (3 * (b₁ 0 + t)))
  have he : 0 < e := lt_min hF.ratio_pos (by positivity)
  set B' := ball b₁ t' ∩ range (𝓡∂ (n + 1))
  have hsubB : B' ⊆ B := fun z hz =>
    ⟨(htU (ball_subset_ball (min_le_left _ _) hz.1)).1, hz.2⟩
  have hpos' : ∀ z ∈ B', 0 < z 0 := fun z hz => (htU (ball_subset_ball (min_le_left _ _) hz.1)).2
  have hsubT : modelSet B' e ⊆ modelSet B ε := fun c hc =>
    ⟨hsubB hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1.trans_le (min_le_left _ _), hc.2.2.2.2.1,
      hc.2.2.2.2.2⟩
  have hb₁' : b₁ ∈ interior B' := by
    rw [interior_inter, isOpen_ball.interior_eq, interior_range_modelWithCornersEuclideanHalfSpace]
    exact ⟨mem_ball_self ht', hb₁0⟩
  have hB' : Convex ℝ B' := (convex_ball _ _).inter (𝓡∂ (n + 1)).convex_range
  -- the pairs of the small model domain are near the further pair
  have hnear : ∀ (b : Coord n) (d : ℝ), b ∈ B' → 0 ≤ d → d ≤ b 0 * e →
      ‖b - b₁‖ + 2 * d < s := by
    intro b d hb hd0 hd
    have h1 : ‖b - b₁‖ < t' := mem_ball_iff_norm.1 hb.1
    have h2 : b 0 ≤ b₁ 0 + t := by
      linarith [(abs_le.1 (by simpa using PiLp.norm_apply_le (b - b₁) 0 :
        |b 0 - b₁ 0| ≤ ‖b - b₁‖)).2, min_le_left t (s / 3)]
    have h3 : b 0 * e ≤ (b₁ 0 + t) * (s / (3 * (b₁ 0 + t))) :=
      mul_le_mul h2 (min_le_right _ _) he.le (by linarith)
    rw [show (b₁ 0 + t) * (s / (3 * (b₁ 0 + t))) = s / 3 by field_simp] at h3
    linarith [min_le_right t (s / 3)]
  have hfit' : ∀ c ∈ modelSet B' e, (modelPair c).1 ∈ φ.target ∧ (modelPair c).2 ∈ φ.target :=
    fun c hc => ⟨h.target (hF.fit (hsubT hc)).1, h.target (hF.fit (hsubT hc)).2⟩
  have hreg : baseRegion P x₀ (ball b₁ t') e ⊆ W := by
    rintro p ⟨hp1, hp2, hb, hε'⟩
    set d := ‖φ p.2 - φ p.1‖
    set b := φ p.1 + d • normalVector n
    have hX0 : 0 ≤ φ p.1 0 := by
      have h0 := extChartAt_target_subset_range x₀ (φ.map_source hp1)
      rwa [range_modelWithCornersEuclideanHalfSpace] at h0
    have hd0 : 0 ≤ d := norm_nonneg _
    have hbB : b ∈ B' := ⟨hb, by
      rw [range_modelWithCornersEuclideanHalfSpace]
      show 0 ≤ b 0
      simp [b]
      linarith⟩
    have hd : d ≤ b 0 * e := by
      have hb0 : b 0 = φ p.1 0 + d := by simp [b]
      rcases hε' with h1 | h1
      · rw [hb0, mul_comm]; exact h1.le
      · nlinarith
    have hn := hnear b d hbB hd0 hd
    have hX : ‖φ p.1 - b‖ = d := by simp [b, norm_smul, abs_of_nonneg hd0]
    have hY : ‖φ p.2 - φ p.1‖ = d := rfl
    have hm : (φ p.1, φ p.2) ∈ ball (b₁, b₁) s := by
      rw [mem_ball_iff_norm, Prod.mk_sub_mk, Prod.norm_mk, max_lt_iff]
      exact ⟨by linarith [norm_sub_le_norm_sub_add_norm_sub (φ p.1) b b₁],
        by linarith [norm_sub_le_norm_sub_add_norm_sub (φ p.1) b b₁,
          norm_sub_le_norm_sub_add_norm_sub (φ p.2) (φ p.1) b₁]⟩
    have hmW := (hball _ hm).2.2
    rwa [φ.left_inv hp1, φ.left_inv hp2] at hmW
  obtain ⟨Gβ, hGβ, -, hGβe⟩ := exists_modelReading hfit' (Or.inr fun z hz => hpos' z hz) hreg hβ
  have hdG := extDeriv_modelReading hreg hfit' hβ (δ' := δ) (G' := G)
    (fun p hp hne => hβd p (hreg hp) hne) hGβe fun c hc => hGe c (hsubT hc)
  refine ⟨b₁, hb₁, radialSlice b₁ Gβ,
    fun u hu => contDiffAt_radialSlice hB' inter_subset_right hb₁' he hGβ hu, fun u hu => ?_⟩
  exact extDeriv_radialSlice hB' inter_subset_right hb₁' he hGβ (hG.mono hsubT) hdG hu

end FieldTheoryResults.BV
