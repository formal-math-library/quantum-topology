/-
Holomorphic functions with boundary values on two circles.
-/
import Canon.Lemmas.BareCurves.BoundaryTurns
import Canon.Lemmas.BareCurves.GraphArea
import Canon.Lemmas.BareCurves.PlaneForm
import Canon.Lemmas.BareCurves.Ring.Moments
import Canon.Lemmas.SkeinCount.Bands.Loops

/-!
# The sheets over a ring

A holomorphic function on a compact surface whose boundary values lie on two circles, without zeros
if there is an inner circle, takes its values in the ring between them. By Stokes' theorem the
moments of its area are integral multiples of those of the ring; so its area is a multiple of the
area of the ring.

## Main results

* `BareCurves.norm_mem_ring`: the values lie in the ring.
* `BareCurves.exists_map_eq_smul_volume`: they cover the ring equally often.
* `BareCurves.exists_nhds_volume_image_le`: the area of a part is that of its image, with
  multiplicity.
-/

open Complex Filter Manifold MeasureTheory Set SkeinCount Topology
open FurtherProofs.OoguriVafa
open SkeinsOnBranes (IsBoundaryLoops)
open scoped ComplexConjugate ContDiff

noncomputable section

namespace BareCurves

/-- The curl of a monomial. -/
private theorem curl_monomial (a b : ℕ) (w : ℂ) :
    fderiv ℝ (fun w : ℂ => w ^ a * conj w ^ (b + 1)) w 1 * I -
      fderiv ℝ (fun w : ℂ => w ^ a * conj w ^ (b + 1)) w I =
        2 * (b + 1) * I * (w ^ a * conj w ^ b) := by
  have h1 : HasFDerivAt (fun w : ℂ => w ^ a * conj w ^ (b + 1)) _ w :=
    ((hasDerivAt_pow a w).hasFDerivAt.restrictScalars ℝ).mul
      ((conjCLE.hasFDerivAt (x := w)).pow (b + 1))
  rw [h1.fderiv]
  simp
  ring

variable {L : Set ℂ} {u : BareMap L}

/-- The area of a holomorphic function in the plane. -/
theorem areaDensity_plane (hu : IsHolomorphicFunction u.toFun) (p : u.carrier) :
    areaDensity planeForm u p = normSq (partialDeriv u.toFun 1 p) := by
  have h1 := planeForm_apply (u.toFun p) (partialDeriv u.toFun 1 p)
    (partialDeriv u.toFun 0 p)
  refine Eq.trans (congrArg (planeForm.toFun (u.toFun p)) (funext fun i => ?_))
    (h1.trans ?_)
  · fin_cases i <;> rfl
  · rw [hu.2]
    simp [normSq_apply]

/-- Holomorphic functions are tame. -/
theorem isTameMap_plane (hu : IsHolomorphicFunction u.toFun) :
    IsTameMap planeForm u (id : ℂ → ℂ) 2 where
  contMDiff := hu.1
  density_nonneg p := by
    rw [areaDensity_plane hu]
    exact normSq_nonneg _
  sq_norm_le p := by
    rw [areaDensity_plane hu, Function.id_comp, hu.2, norm_mul, norm_I, one_mul, normSq_eq_norm_sq]
    exact (two_mul _).ge

variable {μ : Measure u.carrier}

/-- Stokes' theorem for a holomorphic function. -/
private theorem integral_curl_eq_sum (hu : IsHolomorphicFunction u.toFun)
    (hμ : IsAreaMeasure u planeForm μ) {n : ℕ} {γ : Fin n → ℝ → u.carrier}
    (hγ : IsBoundaryLoops γ) {B : ℂ → ℂ} (hB : ContDiff ℝ ∞ B) :
    ∫ p, (fderiv ℝ B (u.toFun p) 1 * I - fderiv ℝ B (u.toFun p) I) ∂μ =
      ∑ k, ∫ t in (0 : ℝ)..1, B (u.toFun (γ k t)) * deriv (fun t => u.toFun (γ k t)) t := by
  have key (ζ : ℂ) :
      ∫ p, (ζ * (fderiv ℝ B (u.toFun p) 1 * I - fderiv ℝ B (u.toFun p) I)).re ∂μ =
        ∑ k, ∫ t in (0 : ℝ)..1,
          (ζ * (B (u.toFun (γ k t)) * deriv (fun t => u.toFun (γ k t)) t)).re := by
    let T : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
      (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ reCLM).comp ((ContinuousLinearMap.mul ℝ ℂ).comp
        (ContinuousLinearMap.mul ℝ ℂ ζ))
    have hT (z w : ℂ) : T z w = (ζ * z * w).re := rfl
    obtain ⟨a, ha, hav, had⟩ := exists_oneForm hu.1 (κ := fun p => T (B (u.toFun p)))
      ((T.contDiff.comp hB).contMDiff.comp hu.1)
    have hκ (p j) (w : ℂ) : partialDeriv (fun p => T (B (u.toFun p))) j p w =
        (ζ * fderiv ℝ B (u.toFun p) (partialDeriv u.toFun j p) * w).re := by
      have h1 : HasFDerivAt (fun z => T (B z)) _ (u.toFun p) :=
        T.hasFDerivAt.comp (u.toFun p) (hB.differentiable (by simp) _).hasFDerivAt
      rw [partialDeriv_comp_fderiv (A := fun z => T (B z)) h1.differentiableAt
        (hu.1.mdifferentiableAt (by simp)), h1.fderiv]
      rfl
    let C (p : u.carrier) : ℝ :=
      (ζ * (fderiv ℝ B (u.toFun p) 1 * I - fderiv ℝ B (u.toFun p) I)).re
    have hC : Continuous C := by
      have h1 := (hB.continuous_fderiv (by simp)).comp hu.1.continuous
      exact continuous_re.comp (continuous_const.mul
        (((h1.clm_apply continuous_const).mul continuous_const).sub
          (h1.clm_apply continuous_const)))
    have hd (p) : density (Manifold.extDeriv (𝓡∂ 2) a) p =
        C p * areaDensity planeForm u p := by
      have h1 (w : ℂ) : fderiv ℝ B (u.toFun p) w =
          w.re * fderiv ℝ B (u.toFun p) 1 + w.im * fderiv ℝ B (u.toFun p) I := by
        rw [← real_smul, ← real_smul, ← map_smul, ← map_smul, ← map_add]
        simp
      rw [had, hκ, hκ, areaDensity_plane hu, hu.2, h1, h1 (I * _)]
      simp only [C, normSq_apply, mul_re, mul_im, add_re, add_im, sub_re, sub_im, I_re, I_im,
        ofReal_re, ofReal_im]
      ring
    have h1 := integral_congr_density (β := fun p => C p •
      pullbackTwoForm (𝓡∂ 2) 𝓘(ℝ, ℂ) u.toFun planeForm.toFun p)
      ha.extDeriv.continuousInCharts
      (fun x v => hC.continuousOn.smul
        ((isTameMap_plane hu).isSmoothForm.continuousInCharts _ x v)) hd
    rw [hμ.2 C hC, ← h1, integral_extDeriv_eq_sum hγ ha]
    congr! 3 with k - t
    rw [hav, hT, deriv_comp_loop hγ hu.1, ← re_ofReal_mul]
    congr 1
    ring
  -- the two parts of the integral
  have := hμ.1
  have hc (k) : Continuous fun t => B (u.toFun (γ k t)) * deriv (fun t => u.toFun (γ k t)) t := by
    have h1 : ContDiff ℝ ∞ fun t => u.toFun (γ k t) :=
      contMDiff_iff_contDiff.1 (hu.1.comp (hγ.1 k).1)
    exact (hB.continuous.comp h1.continuous).mul (h1.continuous_deriv (by simp))
  have hC : Continuous fun p => fderiv ℝ B (u.toFun p) 1 * I - fderiv ℝ B (u.toFun p) I := by
    have h1 := (hB.continuous_fderiv (by simp)).comp hu.1.continuous
    exact ((h1.clm_apply continuous_const).mul continuous_const).sub
      (h1.clm_apply continuous_const)
  have h1 (ζ : ℂ) :
      (ζ * ∫ p, (fderiv ℝ B (u.toFun p) 1 * I - fderiv ℝ B (u.toFun p) I) ∂μ).re =
        (ζ * ∑ k, ∫ t in (0 : ℝ)..1,
          B (u.toFun (γ k t)) * deriv (fun t => u.toFun (γ k t)) t).re := by
    let T : ℂ →L[ℝ] ℝ := reCLM.comp (ContinuousLinearMap.mul ℝ ℂ ζ)
    refine ((T.integral_comp_comm (hC.integrable_of_hasCompactSupport
      (.of_compactSpace _))).symm.trans (key ζ)).trans ?_
    refine Eq.trans ?_ (map_sum T _ _).symm
    exact Finset.sum_congr rfl fun k _ =>
      T.intervalIntegral_comp_comm ((hc k).intervalIntegrable _ _)
  exact Complex.ext (by simpa using h1 1) (by simpa using h1 (-I))

/-- The moments of a holomorphic function are multiples of those of the ring. -/
private theorem exists_int_moment (hu : IsHolomorphicFunction u.toFun)
    (hμ : IsAreaMeasure u planeForm μ) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hb : ∀ p ∈ (𝓡∂ 2).boundary u.carrier, ‖u.toFun p‖ = R ∨ 0 < r ∧ ‖u.toFun p‖ = r)
    (h0 : ∀ p, 0 < r → u.toFun p ≠ 0) :
    ∃ N : ℤ, ∀ a b : ℕ, ∫ p, u.toFun p ^ a * conj (u.toFun p) ^ b ∂μ =
      N * ∫ w in {w : ℂ | ‖w‖ ∈ Icc r R}, w ^ a * conj w ^ b := by
  obtain ⟨n, γ, hγ⟩ := SkeinsOnBranes.exists_isBoundaryLoops
    (BorderedRiemannSurface.orientation u.carrier) fun _ => rfl
  have hc (k) : ContDiff ℝ ∞ fun t => u.toFun (γ k t) :=
    contMDiff_iff_contDiff.1 (hu.1.comp (hγ.1 k).1)
  have hmem (k t) : ‖u.toFun (γ k t)‖ = R ∨ 0 < r ∧ ‖u.toFun (γ k t)‖ = r :=
    hb _ ((hγ.1 k).2 t).2.1
  have hρ (k) (t : ℝ) : ‖u.toFun (γ k t)‖ = ‖u.toFun (γ k 0)‖ := by
    exact isPreconnected_univ.constant_of_mapsTo (T := {R, r}) (toFinite _).isDiscrete
      (hc k).continuous.norm.continuousOn (fun t _ => (hmem k t).imp_right And.right) (mem_univ _)
      (mem_univ _)
  have hpos (k) : 0 < ‖u.toFun (γ k 0)‖ := by
    rcases hmem k 0 with h | ⟨h, h'⟩
    · rw [h]
      exact hr.trans_lt hrR
    · rwa [h']
  have h1 (k) : u.toFun (γ k 1) = u.toFun (γ k 0) := by
    have h2 := ((hγ.1 k).2 0).1
    rw [zero_add] at h2
    rw [h2]
  choose m hm using fun k => WindingIntegral.exists_int_integral_div_eq (T := 1)
    (fun t => ((hc k).differentiable (by simp) t).hasDerivAt) ((hc k).continuous_deriv (by simp))
    (fun t => norm_ne_zero_iff.1 (by rw [hρ]; exact (hpos k).ne')) (h1 k)
  refine ⟨∑ k, if ‖u.toFun (γ k 0)‖ = R then m k else 0, fun a b => ?_⟩
  have h2 := integral_curl_eq_sum hu hμ hγ (B := fun w => w ^ a * conj w ^ (b + 1))
    ((contDiff_id.pow a).mul (conjCLE.contDiff.pow (b + 1)))
  simp only [curl_monomial] at h2
  rw [integral_const_mul, Finset.sum_congr rfl fun k _ =>
    integral_loop_moment (hc k) (h1 k) (hpos k) (hρ k) a b] at h2
  rw [integral_ring_moment hr hrR.le]
  have hb0 : (2 * (b + 1) * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_add_one_ne_zero b)) I_ne_zero
  refine mul_left_cancel₀ hb0 (h2.trans ?_)
  split_ifs with hab
  · subst hab
    have h3 : (r : ℂ) ^ (2 * a + 2) * ∑ k, (m k : ℂ) = 0 := by
      rcases hr.eq_or_lt with rfl | hr
      · simp
      · have h4 := sum_turn_eq_zero hγ hu.1 fun p => h0 p hr
        have h5 (k) : ∫ t in (0 : ℝ)..1, (deriv (fun t => u.toFun (γ k t)) t /
            u.toFun (γ k t)).im = m k * (2 * Real.pi) := by
          refine (imCLM.intervalIntegral_comp_comm (Continuous.intervalIntegrable
            (((hc k).continuous_deriv (by simp)).div (hc k).continuous fun t => h0 _ hr)
              _ _)).trans ((congrArg im (hm k)).trans ?_)
          simp
        simp only [h5, ← Finset.sum_mul] at h4
        have h6 := (mul_eq_zero.1 h4).resolve_right (by positivity)
        rw [show ∑ k, (m k : ℂ) = ((∑ k, (m k : ℝ) : ℝ) : ℂ) by push_cast; rfl, h6, ofReal_zero,
          mul_zero]
    have h4 (k) : (‖u.toFun (γ k 0)‖ : ℂ) ^ (2 * a + 2) * m k = r ^ (2 * a + 2) * m k +
        ((if ‖u.toFun (γ k 0)‖ = R then m k else 0 : ℤ) : ℂ) *
          (R ^ (2 * a + 2) - r ^ (2 * a + 2)) := by
      split_ifs with h
      · rw [h]
        ring
      · rw [((hmem k 0).resolve_left h).2]
        simp
    have h5 : ∑ k, (‖u.toFun (γ k 0)‖ : ℂ) ^ (2 * a + 2) * m k =
        ((∑ k, if ‖u.toFun (γ k 0)‖ = R then m k else 0 : ℤ) : ℂ) *
          (R ^ (2 * a + 2) - r ^ (2 * a + 2)) := by
      rw [Finset.sum_congr rfl fun k _ => h4 k, Finset.sum_add_distrib, ← Finset.mul_sum, h3,
        zero_add, ← Finset.sum_mul]
      push_cast
      rfl
    simp only [hm, ← mul_assoc]
    simp only [← Finset.sum_mul, h5]
    have h6 : (a : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero a
    push_cast
    field_simp
  · simp

/-- The values lie in the ring. -/
theorem norm_mem_ring (hu : IsHolomorphicFunction u.toFun) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hb : ∀ p ∈ (𝓡∂ 2).boundary u.carrier, ‖u.toFun p‖ = R ∨ 0 < r ∧ ‖u.toFun p‖ = r)
    (h0 : ∀ p, 0 < r → u.toFun p ≠ 0) (p : u.carrier) : ‖u.toFun p‖ ∈ Icc r R := by
  have h1 : ¬∀ q ∈ connectedComponent p, u.toFun q = u.toFun p := fun h => by
    obtain ⟨q, hq, hne⟩ := u.isBare p
    exact hne (h q hq)
  rcases hr.eq_or_lt with rfl | hr
  · exact ⟨norm_nonneg _, (norm_le_or_eq hu hrR.le (fun q hq =>
      ((hb q hq).resolve_right fun h => h.1.false).le) p).resolve_right h1⟩
  · exact (norm_mem_Icc_or_eq_of_forall hu.1 (fun p => h0 p hr) hr hrR.le (fun p _ => hu.2 p)
      (fun q hq => (hb q hq).imp_right fun h => .inl h.2) p).resolve_right h1

/-- **The values of a holomorphic function** with boundary values on two circles cover the ring
between them equally often. -/
theorem exists_map_eq_smul_volume (hu : IsHolomorphicFunction u.toFun)
    (hμ : IsAreaMeasure u planeForm μ) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hb : ∀ p ∈ (𝓡∂ 2).boundary u.carrier, ‖u.toFun p‖ = R ∨ 0 < r ∧ ‖u.toFun p‖ = r)
    (h0 : ∀ p, 0 < r → u.toFun p ≠ 0) :
    ∃ d : ℕ, μ.map u.toFun = (d : ENNReal) • volume.restrict {w : ℂ | ‖w‖ ∈ Icc r R} := by
  obtain ⟨N, hN⟩ := exists_int_moment hu hμ hr hrR hb h0
  have := hμ.1
  have hK : IsCompact {w : ℂ | ‖w‖ ∈ Icc r R} :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_Icc.preimage continuous_norm)
      ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R)).subset fun w hw =>
        mem_closedBall_zero_iff.2 hw.2)
  have hm : Measurable u.toFun := hu.1.continuous.measurable
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, N = d := by
    refine Int.eq_ofNat_of_zero_le ?_
    have h1 := hN 0 0
    rw [integral_ring_moment hr hrR.le] at h1
    have h2 : μ.real univ = N * (Real.pi * (R ^ 2 - r ^ 2)) := by
      have h3 : (μ.real univ : ℂ) = N * (Real.pi * (R ^ 2 - r ^ 2)) := by simpa using h1
      exact_mod_cast h3
    have h3 : 0 < Real.pi * (R ^ 2 - r ^ 2) :=
      mul_pos Real.pi_pos (sub_pos.2 (pow_lt_pow_left₀ hrR hr two_ne_zero))
    exact_mod_cast nonneg_of_mul_nonneg_left (h2 ▸ measureReal_nonneg : 0 ≤ (N : ℝ) * _) h3
  have : IsFiniteMeasure (volume.restrict {w : ℂ | ‖w‖ ∈ Icc r R}) :=
    ⟨by simpa using hK.measure_lt_top⟩
  have : IsFiniteMeasure ((d : ENNReal) • volume.restrict {w : ℂ | ‖w‖ ∈ Icc r R}) :=
    Measure.smul_finite _ (by simp)
  refine ⟨d, eq_of_forall_moment_eq hK ?_ ?_ fun a b => ?_⟩
  · rw [Measure.map_apply hm hK.measurableSet.compl]
    convert measure_empty (μ := μ)
    exact eq_empty_of_forall_notMem fun p hp => hp (norm_mem_ring hu hr hrR hb h0 p)
  · rw [Measure.smul_apply, Measure.restrict_apply hK.measurableSet.compl, compl_inter_self,
      measure_empty, smul_zero]
  · rw [integral_map hm.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)), hN,
      integral_smul_measure]
    simp

/-- **The area of a holomorphic function** on a small part of the domain is at least that of the
image, and it is the same if the function is injective there. -/
theorem exists_nhds_volume_image_le (hu : IsHolomorphicFunction u.toFun)
    (hμ : IsAreaMeasure u planeForm μ) (p : u.carrier) :
    ∃ N ∈ 𝓝 p, ∀ A ⊆ N, MeasurableSet A →
      volume (u.toFun '' A) ≤ μ A ∧ (InjOn u.toFun A → μ A ≤ volume (u.toFun '' A)) := by
  obtain ⟨N, hN, hNp, hNμ⟩ := (isTameMap_plane hu).exists_nhds_measure_eq hμ p
  refine ⟨N, hN, fun A hAN hA => ?_⟩
  set φ := extChartAt (𝓡∂ 2) p
  have hAp : A ⊆ φ.source := hAN.trans hNp
  have hB : MeasurableSet (φ.target ∩ φ.symm ⁻¹' A) := by
    have h5 := (measurableSet_extChartAt_target (𝓡∂ 2) p).subtype_image
      ((continuousOn_iff_continuous_domRestrict.1 (continuousOn_extChartAt_symm p)).measurable hA)
    rwa [domRestrict_eq, preimage_comp, Subtype.image_preimage_coe] at h5
  let g : u.carrier → EuclideanSpace ℝ (Fin 2) := fun s =>
    WithLp.toLp 2 ![(u.toFun s).re, (u.toFun s).im]
  have hvol : volume (u.toFun '' A) = planeBasis.addHaar (g '' A) := by
    rw [← volume_image_eq_addHaar, ← volume_preserving_equiv_real_prod.measure_preimage_equiv]
    congr 1
    ext z
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, hs, rfl⟩
    · rintro ⟨s, hs, hsz⟩
      exact ⟨s, hs, measurableEquivRealProd.injective hsz⟩
  have himg : (g ∘ φ.symm) '' (φ.target ∩ φ.symm ⁻¹' A) = g '' A := by
    rw [image_comp, φ.symm_image_target_inter_eq', φ.source_inter_preimage_inv_preimage,
      inter_eq_right.2 hAp]
  have hgm (s) := mdifferentiableAt_reIm (hu.1.mdifferentiableAt (by simp) (x := s)) (hu.2 s)
  have hgd : ∀ y ∈ φ.target ∩ φ.symm ⁻¹' A, HasFDerivWithinAt (g ∘ φ.symm)
      ((mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) g (φ.symm y) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
          (tangentCoordChange (𝓡∂ 2) p (φ.symm y) (φ.symm y))) (φ.target ∩ φ.symm ⁻¹' A) y :=
    fun y hy => by
      have h1 := StatementNotions.CurveArea.hasFDerivWithinAt_comp_extChartAt_symm (c := p)
        (hgm (φ.symm y)).1 (φ.map_target hy.1)
      rw [φ.right_inv hy.1] at h1
      exact h1.mono (inter_subset_left.trans (extChartAt_target_subset_range p))
  rw [hNμ A hAN hA, hvol, ← himg, setLIntegral_congr_fun hB fun y _ => ?_]
  · refine ⟨addHaar_image_le_lintegral_abs_det_fderiv _ hB hgd, fun hi =>
      (lintegral_abs_det_fderiv_eq_addHaar_image _ hB hgd ?_).le⟩
    intro y hy y' hy' hyy
    have h1 := congrFun (congrArg WithLp.ofLp hyy)
    exact φ.symm.injOn hy.1 hy'.1 (hi hy.2 hy'.2 (Complex.ext (h1 0) (h1 1)))
  · rw [areaDensity_plane hu, normSq_eq_norm_sq, ← (hgm (φ.symm y)).2, chartJac, ← abs_mul,
      mul_comm]
    exact congrArg (fun t : ℝ => ENNReal.ofReal |t|) (LinearMap.det_comp _ _).symm

end BareCurves
