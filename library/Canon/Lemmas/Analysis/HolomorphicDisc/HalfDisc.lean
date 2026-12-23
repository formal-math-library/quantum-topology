/-
Potentials on a half disc with real values on the edge.
-/
import Canon.Lemmas.Analysis.HolomorphicDisc.Differential

/-!
# Potentials on a half disc

A smooth map on the half disc `0 ≤ re t`, `|t| < 1` which vanishes near the arc and has real values
on the edge is determined by its Cauchy-Riemann derivative: it is the potential of the reflected
derivative.

## Main definitions

* `HolomorphicDisc.halfDisc`: the half disc.
* `HolomorphicDisc.fold σ`: a map in `L⁴` of the half disc, reflected at the edge.
* `HolomorphicDisc.halfPotential σ`, `HolomorphicDisc.halfFDeriv σ`: its potential and the
  differential of the potential.

## Main result

* `HolomorphicDisc.halfPotential_eq`: the potential of the Cauchy-Riemann derivative.
-/

open Complex ContinuousLinearMap Filter MeasureTheory Metric Set Topology
open FloerAnalysis.LP (reflectEdge lipschitzWith_reflectEdge)
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal

noncomputable section

namespace HolomorphicDisc

private local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The half disc. -/
def halfDisc : Set ℂ := {t ∈ ball 0 1 | 0 ≤ t.re}

theorem measurableSet_halfDisc : MeasurableSet halfDisc :=
  measurableSet_ball.inter (measurableSet_le measurable_const measurable_re)

theorem volume_halfDisc_ne_top : volume halfDisc ≠ ⊤ :=
  (measure_mono (sep_subset _ _)).trans_lt measure_ball_lt_top |>.ne

/-- The reflection at the imaginary axis. -/
def mirror : ℂ ≃ₗᵢ[ℝ] ℂ := conjLIE.trans (LinearIsometryEquiv.neg ℝ)

theorem mirror_apply (t : ℂ) : mirror t = -(starRingEnd ℂ) t := rfl

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Restriction to the half disc. -/
def cut : Lp W 4 (volume : Measure ℂ) →L[ℝ] Lp W 4 (volume : Measure ℂ) :=
  (lsmul ℝ ℝ : ℝ →L[ℝ] W →L[ℝ] W).holderL volume ⊤ 4 4
    (indicatorConstLp ⊤ measurableSet_halfDisc volume_halfDisc_ne_top 1)

theorem coeFn_cut (f : Lp W 4 (volume : Measure ℂ)) : cut f =ᵐ[volume] halfDisc.indicator f := by
  refine ((lsmul ℝ ℝ : ℝ →L[ℝ] W →L[ℝ] W).coeFn_holder (r := 4) _ f).trans ?_
  filter_upwards [indicatorConstLp_coeFn (p := ⊤) (hs := measurableSet_halfDisc)
    (hμs := volume_halfDisc_ne_top) (c := (1 : ℝ))] with t ht
  rw [ht]
  by_cases h : t ∈ halfDisc <;> simp [h]

/-- A map in `L⁴` of the half disc, reflected at the edge. -/
def fold (σ : W →L[ℝ] W) : Lp W 4 (volume : Measure ℂ) →L[ℝ] Lp W 4 (volume : Measure ℂ) :=
  cut - σ.compLpL 4 volume ∘L
    (Lp.compMeasurePreservingₗᵢ ℝ mirror mirror.measurePreserving).toContinuousLinearMap ∘L cut

theorem coeFn_fold (σ : W →L[ℝ] W) (f : Lp W 4 (volume : Measure ℂ)) : ∀ᵐ t,
    fold σ f t = halfDisc.indicator f t - σ (halfDisc.indicator f (mirror t)) := by
  have hm := mirror.measurePreserving
  let g : Lp W 4 (volume : Measure ℂ) := Lp.compMeasurePreservingₗᵢ ℝ mirror hm (cut f)
  filter_upwards [Lp.coeFn_sub (cut f) (σ.compLpL 4 volume g), coeFn_compLpL σ g,
    Lp.coeFn_compMeasurePreserving (cut f) hm, coeFn_cut f,
    hm.quasiMeasurePreserving.ae (coeFn_cut f)] with t h1 h2 h3 h4 h5
  have h6 : fold σ f t = (cut f - σ.compLpL 4 volume g : Lp W 4 volume) t := rfl
  have h7 : g t = cut f (mirror t) := h3
  rw [h6, h1, Pi.sub_apply, h2, h4, h7, h5]

variable [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W] [FiniteDimensional ℝ W]

/-- The potential of a map of the half disc, reflected at the edge. -/
def halfPotential (σ : W →L[ℝ] W) : Lp W 4 (volume : Measure ℂ) →L[ℝ] ℂ →ᵇ W := potential ∘L fold σ

/-- The differential of this potential. -/
def halfFDeriv (σ : W →L[ℝ] W) :
    Lp W 4 (volume : Measure ℂ) →L[ℝ] Lp (ℂ →L[ℝ] W) 4 (volume : Measure ℂ) :=
  potentialFDeriv ∘L fold σ

theorem ae_re_ne_zero : ∀ᵐ t : ℂ, t.re ≠ 0 :=
  volume_preserving_equiv_real_prod.quasiMeasurePreserving.ae FloerAnalysis.LP.ae_fst_ne_zero

theorem dbar_halfFDeriv (σ : W →L[ℝ] W) (f : Lp W 4 (volume : Measure ℂ)) :
    ∀ᵐ t, t ∈ halfDisc → dbar (halfFDeriv σ f t) = f t := by
  filter_upwards [coeFn_potentialFDeriv (fold σ f), coeFn_fold σ f, ae_re_ne_zero]
    with t h1 h2 h3 ht
  have h4 : mirror t ∉ halfDisc := fun h => by
    have h5 : (mirror t).re = -t.re := by simp [mirror_apply]
    exact h3 (le_antisymm (by linarith [h.2]) ht.2)
  have h5 : fold σ f t = f t := by
    rw [h2, indicator_of_mem ht, indicator_of_notMem h4, map_zero, sub_zero]
  rw [halfFDeriv, comp_apply, dbar_apply, h1, h1, h5]
  simp [smul_sub, smul_smul]

/-- A map with real values on the edge is the potential of the reflected Cauchy-Riemann
derivative. -/
theorem halfPotential_eq {σ : W →L[ℝ] W} (hσn : ∀ x, ‖σ x‖ = ‖x‖) (hσ : ∀ x, σ (I • x) = -(I • σ x))
    {u : ℂ → W} (hu : ContDiff ℝ 1 u) (hs : tsupport u ⊆ ball 0 1)
    (hb : ∀ t : ℂ, t.re = 0 → σ (u t) = u t) {f : Lp W 4 (volume : Measure ℂ)}
    (hf : ∀ᵐ t, t ∈ halfDisc → f t = dbar (fderiv ℝ u t)) :
    (∀ t ∈ halfDisc, halfPotential σ f t = u t) ∧
      ∀ᵐ t, t ∈ halfDisc → halfFDeriv σ f t = fderiv ℝ u t := by
  have hc : HasCompactSupport u := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : ℂ) 1) ((subset_tsupport u).trans (hs.trans ball_subset_closedBall))
  obtain ⟨K, hK⟩ := hu.lipschitzWith_of_hasCompactSupport hc one_ne_zero
  let e : ℂ ≃L[ℝ] ℝ × ℝ := equivRealProdCLM
  let v (t : ℂ) : W := reflectEdge σ (u ∘ e.symm) (e t)
  have hv (t : ℂ) : v t = if 0 ≤ t.re then u t else σ (u (mirror t)) := by
    have h1 : e.symm (-(e t).1, (e t).2) = mirror t := by
      apply Complex.ext <;> simp [e, mirror_apply]
    simp only [v, reflectEdge, Function.comp_apply, h1, e.symm_apply_apply]
    rfl
  obtain ⟨K', hvL⟩ : ∃ K', LipschitzWith K' v := ⟨_, (lipschitzWith_reflectEdge hσn
    ((hK.comp e.symm.lipschitz).lipschitzOnWith) fun t => hb _ (by simp [e])).comp e.lipschitz⟩
  have hvs : tsupport v ⊆ ball 0 1 := by
    refine (closure_minimal (fun t ht => ?_) ((isClosed_tsupport u).union
      ((isClosed_tsupport u).preimage mirror.continuous))).trans (union_subset hs fun t ht => ?_)
    · by_contra h
      obtain ⟨h1, h2⟩ := not_or.1 h
      refine ht ?_
      rw [hv, image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2, map_zero,
        ite_self]
    · have h1 := mem_ball_zero_iff.1 (hs ht)
      rwa [mirror.norm_map, ← mem_ball_zero_iff] at h1
  have hpos {t : ℂ} (ht : 0 < t.re) : v =ᶠ[𝓝 t] u := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds ht] with z hz
    rw [hv, if_pos (le_of_lt hz)]
  have hneg {t : ℂ} (ht : t.re < 0) : HasFDerivAt v (σ ∘L fderiv ℝ u (mirror t) ∘L
      (mirror.toContinuousLinearEquiv : ℂ →L[ℝ] ℂ)) t := by
    refine (σ.hasFDerivAt.comp t ((hu.differentiable one_ne_zero (mirror t)).hasFDerivAt.comp t
      (mirror.toContinuousLinearEquiv : ℂ →L[ℝ] ℂ).hasFDerivAt)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds ht] with z hz
    rw [hv, if_neg (not_le.2 hz)]
    rfl
  have hfold : ∀ᵐ t, fold σ f t = dbar (fderiv ℝ v t) := by
    filter_upwards [coeFn_fold σ f, ae_re_ne_zero, hf,
      mirror.measurePreserving.quasiMeasurePreserving.ae hf] with t h1 h2 h3 h4
    have hm : (mirror t).re = -t.re := by simp [mirror_apply]
    rw [h1]
    rcases h2.lt_or_gt with h | h
    · rw [(hneg h).fderiv, indicator_of_notMem fun h' => not_lt.2 h'.2 h, zero_sub]
      have h5 : halfDisc.indicator f (mirror t) = dbar (fderiv ℝ u (mirror t)) := by
        by_cases h6 : mirror t ∈ ball (0 : ℂ) 1
        · have h7 : mirror t ∈ halfDisc := ⟨h6, by linarith⟩
          rw [indicator_of_mem h7, h4 h7]
        · rw [indicator_of_notMem fun h7 => h6 h7.1,
            fderiv_of_notMem_tsupport ℝ fun h7 => h6 (hs h7), map_zero]
      have h8 : mirror (1 : ℂ) = -1 := by simp [mirror_apply]
      have h9 : mirror I = I := by simp [mirror_apply]
      rw [h5, dbar_apply, dbar_apply]
      simp [h8, h9, hσ, add_comm]
    · rw [(hpos h).fderiv_eq, indicator_of_notMem (a := mirror t) fun h' => by linarith [h'.2],
        map_zero, sub_zero]
      by_cases h6 : t ∈ ball (0 : ℂ) 1
      · have h7 : t ∈ halfDisc := ⟨h6, h.le⟩
        rw [indicator_of_mem h7, h3 h7]
      · rw [indicator_of_notMem fun h7 => h6 h7.1, fderiv_of_notMem_tsupport ℝ fun h7 => h6 (hs h7),
          map_zero]
  obtain ⟨h1, h2⟩ := potential_of_lipschitz hvL hvs hfold
  refine ⟨fun t ht => ?_, ?_⟩
  · rw [halfPotential, comp_apply, h1 t ht.1, hv, if_pos ht.2]
  · filter_upwards [h2, ae_re_ne_zero] with t h3 h4 ht
    rw [halfFDeriv, comp_apply, h3 ht.1, (hpos (lt_of_le_of_ne ht.2 h4.symm)).fderiv_eq]

end HolomorphicDisc
