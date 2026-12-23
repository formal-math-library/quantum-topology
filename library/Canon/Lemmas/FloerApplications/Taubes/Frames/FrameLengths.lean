/-
The lengths of the vectors of a frame at the ends of a curve.
-/
import Canon.Lemmas.FloerApplications.Taubes.Frames.VectorField
import Canon.Lemmas.FloerApplications.Taubes.Regularity.EndFrames
import Canon.Lemmas.FloerApplications.Taubes.Regularity.EndSpeed

/-!
# Lengths at the ends of a curve

Near a puncture the vectors of a frame of the normal planes and the image of a vector field on the
surface have lengths between positive constants.

## Main results

* `FarFloer.Taubes.metricLength_mul_le`: the length of the normal part of a vector in the
  contact plane.
* `FarFloer.Taubes.exists_frame_bounds`: the lengths near a puncture.
-/

universe u

open Complex EmbeddedContact Filter Manifold3 Set
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ψ : (x : M) → TangentSpace (𝓡 3) x} {v : Parametrisation M}
  {σ : v.Domain → ℤˣ} {k l : v.Domain → ℤ} {e : v.Domain → ℝ × Space} {X : v.Domain → ℂ}
  {p z : v.Domain}

section Metric

variable (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
include hα hJ

theorem norm_reebPart_le (x : M) (w : ℝ × Space) :
    ‖reebPart α x w‖ ≤ metricLength α J x w := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [reebPart_apply, Complex.sq_norm, normSq_add_mul_I, metricForm_apply, ← add_assoc, sq, sq]
  exact le_add_of_nonneg_right ((isComplexPlane hα hJ x).form_structure_nonneg
    ((isStableStructure_of_isContactForm hα hJ).complex_field x) w.2)

theorem metricLength_sq (x : M) (w : ℝ × Space) :
    metricLength α J x w ^ 2 = metricForm α J x w w := by
  refine Real.sq_sqrt ?_
  by_cases hw : w = 0
  · rw [hw, map_zero]
  · exact (metricForm_self_pos hα hJ x hw).le

variable (hz : v.IsHolomorphicAt α J z) (h0 : curveDeriv v z 1 ≠ 0)
include hz h0

/-- A vector, its normal part and its tangent part. -/
theorem exists_metricLength_sq_eq_add (w : ℝ × Space) : ∃ h : ℂ,
    w = normalPart α J v z w + curveDeriv v z h ∧ metricLength α J (v.map z).2 w ^ 2 =
      metricLength α J (v.map z).2 (normalPart α J v z w) ^ 2 +
        metricLength α J (v.map z).2 (curveDeriv v z h) ^ 2 := by
  obtain ⟨h, hw⟩ := exists_add_curveDeriv (α := α) (J := J) (v := v) (z := z) w
  refine ⟨h, hw, ?_⟩
  have h1 := (metricForm_comm hα hJ _ _ _).trans
    (GaugeAnalysis.metricForm_normalPart hα hJ hz h0 w h).1
  have h2 (a b : ℝ × Space) (hab : metricForm α J (v.map z).2 a b = 0) :
      metricForm α J (v.map z).2 (a + b) (a + b) =
        metricForm α J (v.map z).2 a a + metricForm α J (v.map z).2 b b := by
    rw [map_add, metricForm_comm hα hJ _ (a + b), metricForm_comm hα hJ _ (a + b), map_add, map_add,
      metricForm_comm hα hJ _ b a, hab, add_zero, zero_add]
  rw [metricLength_sq hα hJ, metricLength_sq hα hJ, metricLength_sq hα hJ]
  exact (congrArg (fun w => metricForm α J (v.map z).2 w w) hw).trans (h2 _ _ h1)

/-- The normal part of a vector in the contact plane is not small when the curve is steep. -/
theorem metricLength_mul_le {w : ℝ × Space} (hw : reebPart α (v.map z).2 w = 0) {h : ℂ}
    (hh : h ≠ 0) : metricLength α J (v.map z).2 w ^ 2 *
      ‖reebPart α (v.map z).2 (curveDeriv v z h)‖ ^ 2 ≤
        2 * metricLength α J (v.map z).2 (curveDeriv v z h) ^ 2 *
          metricLength α J (v.map z).2 (normalPart α J v z w) ^ 2 := by
  obtain ⟨k, hk, h1⟩ := exists_metricLength_sq_eq_add hα hJ hz h0 w
  have h2 := complexLine_curveDeriv hα hJ hz (k / h) h
  rw [div_mul_cancel₀ _ hh] at h2
  have h3 : reebPart α (v.map z).2 (normalPart α J v z w) =
      -(k / h * reebPart α (v.map z).2 (curveDeriv v z h)) := by
    rw [← reebPart_complexLine hα hJ, h2]
    exact eq_neg_of_add_eq_zero_left ((map_add _ _ _).symm.trans ((congrArg _ hk).symm.trans hw))
  have h4 := pow_le_pow_left₀ (norm_nonneg _)
    (norm_reebPart_le hα hJ (v.map z).2 (normalPart α J v z w)) 2
  have h5 := pow_le_pow_left₀ (norm_nonneg _)
    (norm_reebPart_le hα hJ (v.map z).2 (curveDeriv v z h)) 2
  rw [h3, norm_neg, norm_mul, mul_pow] at h4
  rw [h1, ← h2, metricLength_complexLine hα hJ, mul_pow]
  nlinarith [mul_le_mul_of_nonneg_left h5 (sq_nonneg (metricLength α J (v.map z).2
    (normalPart α J v z w))), mul_le_mul_of_nonneg_left h4 (sq_nonneg (metricLength α J (v.map z).2
      (curveDeriv v z h)))]

end Metric

/-- Near a puncture the length of a section of the contact planes without zeros on the orbit lies
between positive constants. -/
theorem exists_section_bounds [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) {s : ℤˣ} {C : Set M} {m : ℕ}
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0) (hC : v.IsEnd α p s C m) (hψC : IsFrameOn α ψ C) :
    ∃ c > 0, ∃ B : ℝ, ∀ᶠ z in 𝓝[≠] p,
      metricLength α J (v.map z).2 (0, ψ (v.map z).2) ∈ Icc c B := by
  have h0 := (hα.1.extDeriv.contMDiff_apply_vectorFields hψ
    fun x => IsSmoothEndomorphism.contMDiffAt_along hJ.1 (f := id) (hψ x)).continuous
  have h1 (x : M) : metricForm α J x (0, ψ x) (0, ψ x) =
      Manifold.extDeriv (𝓡 3) α x ![ψ x, J x (ψ x)] := by
    have h2 : contactCovector α x (ψ x) = 0 := (contactCovector_apply _ _).trans (hψα x)
    refine (metricForm_apply _ _ _).trans ?_
    simp only [h2, mul_zero, zero_add]
    rfl
  have hCo := isCompact_of_mem_reebOrbits hα hC.mem_reebOrbits
  obtain ⟨c, hc, h2⟩ := hCo.exists_forall_le' h0.continuousOn
    fun y hy => (hJ.2.2.2 y _ (hψα y)).2 (hψC y hy).2
  obtain ⟨B, hB⟩ := isCompact_univ.bddAbove_image h0.continuousOn
  refine ⟨√(c / 2), Real.sqrt_pos.2 (half_pos hc), √B, ?_⟩
  filter_upwards [(hC.tendsToEnd hα).near ((isOpen_lt continuous_const h0).mem_nhdsSet.2
    fun y hy => (half_lt_self hc).trans_le (h2 y hy))] with z hz
  have h3 := hz 0 ⟨le_rfl, zero_le_one⟩
  refine ⟨Real.sqrt_le_sqrt ?_, Real.sqrt_le_sqrt ?_⟩
  · rw [h1]
    exact le_of_lt h3
  · rw [h1]
    exact hB (mem_image_of_mem _ (mem_univ _))

/-- **Heights and lengths near a puncture.** -/
theorem exists_frame_bounds [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) (hv : v.IsCurve α J)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0) (he : IsLineFrame α J ψ v (normalPart α J v) σ k e)
    (hX : IsSurfaceField v σ l X) (hp : p ∈ v.punctures) {C : Set M} {m : ℕ}
    (hC : v.IsEnd α p (σ p) C m) (hψC : IsFrameOn α ψ C) :
    ∃ T > 0, ∃ c > 0, ∃ B : ℝ, ∀ᶠ z in 𝓝[≠] p,
      |(v.map z).1 - T * (endCoordinate v p (σ p) z).re| ≤ B ∧
      metricLength α J (v.map z).2 (e z) ∈ Icc c B ∧
      metricLength α J (v.map z).2 (curveDeriv v z (X z)) ∈ Icc c B := by
  have : T2Space v.Domain := hv.2.1
  obtain ⟨T, b, δ, K, hT, hδ, h1⟩ := exists_end_estimates hα hn hJ hv hX hp hC
  obtain ⟨c, hc, B, h2⟩ := exists_section_bounds hα hJ hψ hψα hC hψC
  have h3 : ∀ᶠ z in 𝓝[≠] p, K * Real.exp (-δ * |(endCoordinate v p (σ p) z).re|) ≤ T / 2 := by
    have h4 : Tendsto (fun r => K * Real.exp (-δ * r)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hδ))).const_mul K
    filter_upwards [(tendsto_re_endCoordinate p (σ p)).eventually
      (h4.eventually_le_const (half_pos hT)), eventually_abs_re_endCoordinate p (σ p)] with z h5 h6
    rwa [h6]
  refine ⟨T, hT, min (T / 2) (c / 6), lt_min (half_pos hT) (by positivity), max b (max (2 * T) B),
    ?_⟩
  filter_upwards [h1, h2, h3, he.eventually_eq p hp, eventually_mem_interior p]
    with z ⟨h1, h4⟩ h2 h3 h5 hz
  have hJz := hv.2.2.2.2.2.1 z hz
  set x := (v.map z).2
  have h6 : ‖conj (endTurn v p (σ p) (l p) z)‖ = 1 := by rw [norm_conj, norm_endTurn]
  set u := conj (endTurn v p (σ p) (l p) z)
  set t := curveDeriv v z (u * X z)
  have h7 : metricLength α J x (curveDeriv v z (X z)) = metricLength α J x t := by
    rw [← one_mul (metricLength α J x (curveDeriv v z (X z))), ← h6,
      ← metricLength_complexLine hα hJ, complexLine_curveDeriv hα hJ hJz]
  have h8 : metricLength α J x (e z) = metricLength α J x (normalPart α J v z (0, ψ x)) := by
    rw [h5, metricLength_complexLine hα hJ, norm_endTurn, one_mul]
  have h9 := h4.trans h3
  have h10 : T / 2 ≤ ‖reebPart α x t‖ := by
    have h10 := norm_sub_norm_le (T : ℂ) (T - reebPart α x t)
    have h11 : reebPart α x (t - (T, 0)) = reebPart α x t - T := by
      rw [map_sub, reebPart_apply x (T, 0), map_zero, ofReal_zero, zero_mul, add_zero]
    rw [sub_sub_cancel, norm_sub_rev, ← h11, Complex.norm_real, Real.norm_of_nonneg hT.le] at h10
    linarith [norm_reebPart_le hα hJ x (t - (T, 0))]
  have h11 := h10.trans (norm_reebPart_le hα hJ x t)
  have h12 : metricLength α J x t ≤ 2 * T := by
    have h12 := metricForm_self_le hα hJ x t (T, 0)
    have h13 : metricForm α J x (T, 0) (T, 0) = T ^ 2 := by
      rw [metricForm_apply, map_zero, mul_zero, zero_add, sq, add_eq_left]
      exact ContinuousAlternatingMap.map_coord_zero _ 0 rfl
    rw [h13, ← metricLength_sq hα hJ x (t - (T, 0))] at h12
    have h14 : metricLength α J x (t - (T, 0)) ^ 2 ≤ (T / 2) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) h9 2
    exact Real.sqrt_le_iff.2 ⟨by positivity, h12.trans (by nlinarith)⟩
  have h13 : u * X z ≠ 0 := mul_ne_zero (fun h => by simp [h] at h6) (hX.ne_zero z hz)
  have h14 : curveDeriv v z 1 ≠ 0 := fun h => by
    rw [show t = complexLine α J x (curveDeriv v z 1) _ from
      curveDeriv_eq_complexLine hα hJ hJz _, h, complexLine_apply, smul_zero, map_zero, smul_zero,
      add_zero, map_zero, norm_zero] at h10
    linarith
  obtain ⟨w, hw⟩ : ∃ w : Space, w = ψ x := ⟨_, rfl⟩
  have hw0 : contactCovector α x w = 0 := hw ▸ (contactCovector_apply _ _).trans (hψα x)
  have hw1 : reebPart α x (0, w) = 0 := by simp [reebPart_apply, hw0]
  rw [← hw] at h2 h8
  have h15 : metricLength α J x (0, w) ^ 2 * ‖reebPart α x t‖ ^ 2 ≤
      2 * metricLength α J x t ^ 2 * metricLength α J x (normalPart α J v z (0, w)) ^ 2 :=
    metricLength_mul_le hα hJ hJz h14 hw1 h13
  obtain ⟨a, -, h16⟩ : ∃ a : ℂ, _ ∧ metricLength α J x (0, w) ^ 2 =
      metricLength α J x (normalPart α J v z (0, w)) ^ 2 +
        metricLength α J x (curveDeriv v z a) ^ 2 :=
    exists_metricLength_sq_eq_add hα hJ hJz h14 (0, w)
  set n := metricLength α J x (normalPart α J v z (0, w))
  have hn0 : 0 ≤ n := Real.sqrt_nonneg _
  have h17 := pow_le_pow_left₀ hc.le h2.1 2
  have h18 := pow_le_pow_left₀ (hc.le.trans h2.1) h2.2 2
  have h19 := pow_le_pow_left₀ (half_pos hT).le h10 2
  have h20 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h12 2
  rw [h7, h8]
  refine ⟨h1.trans (le_max_left _ _), ⟨(min_le_right _ _).trans ?_, le_trans ?_
    ((le_max_right _ _).trans (le_max_right _ _))⟩, (min_le_left _ _).trans h11,
      h12.trans ((le_max_left _ _).trans (le_max_right _ _))⟩
  · refine (abs_le_of_sq_le_sq' ?_ hn0).2
    have h21 : c ^ 2 * (T / 2) ^ 2 ≤ 2 * (2 * T) ^ 2 * n ^ 2 :=
      (mul_le_mul h17 h19 (sq_nonneg _) (sq_nonneg _)).trans (h15.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h20 zero_le_two) (sq_nonneg _)))
    refine le_of_mul_le_mul_left ?_ (pow_pos hT 2)
    nlinarith [mul_nonneg (sq_nonneg T) (sq_nonneg n)]
  · refine (abs_le_of_sq_le_sq' ?_ (hc.le.trans (h2.1.trans h2.2))).2
    linarith [sq_nonneg (metricLength α J x (curveDeriv v z a))]

end FarFloer.Taubes
