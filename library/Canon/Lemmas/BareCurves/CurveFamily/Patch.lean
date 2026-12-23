/-
Half discs on a Riemann surface with boundary.
-/
import Canon.Lemmas.BareCurves.Linear.ChartForms
import Canon.Lemmas.BareCurves.Linear.Spaces

/-!
# Half discs on a surface

Each point of a Riemann surface with boundary has a holomorphic parametrisation of a neighbourhood
by an open set of the half disc `0 ≤ re t`, `|t| < 1`, with the boundary on the edge `re t = 0`.

## Main definitions

* `BareCurves.patch`: the parametrisation at a point.
* `BareCurves.patchVector`: its differential.
-/

open Metric Set SkeinCount
open scoped Manifold ContDiff Topology

noncomputable section

namespace BareCurves

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The imaginary part of the coordinate of a point is not negative. -/
theorem chartCoord_im_nonneg (q p : S) : 0 ≤ (chartCoord q p).im :=
  (chartAt (EuclideanHalfSpace 2) q p).2

variable [BorderedRiemannSurface S]

theorem exists_patchScale (q : S) :
    ∃ s : ℝ, 0 < s ∧ ∀ p ∈ tsupport (bump q), ‖chartCoord q p‖ < s := by
  obtain ⟨s, hs⟩ := (bump q).hasCompactSupport.exists_bound_of_continuousOn fun p hp =>
    (contMDiffAt_chartCoord ((bump q).tsupport_subset_extChartAt_source
      hp)).continuousAt.continuousWithinAt
  exact ⟨|s| + 1, by positivity, fun p hp =>
    ((hs p hp).trans (le_abs_self s)).trans_lt (lt_add_one _)⟩

/-- The size of the half disc at `q` in the coordinate of the chart. -/
def patchScale (q : S) : ℝ := (exists_patchScale q).choose

theorem patchScale_pos (q : S) : 0 < patchScale q := (exists_patchScale q).choose_spec.1

theorem patchScale_mul_I_ne_zero (q : S) : (patchScale q * Complex.I : ℂ) ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.2 (patchScale_pos q).ne') Complex.I_ne_zero

/-- The coordinate, in the chart at `q`, of a point of the half disc. -/
def patchCoord (q : S) (t : ℂ) : ℂ := patchScale q * Complex.I * t

theorem patchCoord_im (q : S) (t : ℂ) : (patchCoord q t).im = patchScale q * t.re := by
  simp [patchCoord]

/-- The domain of the parametrisation at `q`. -/
def patchSet (q : S) : Set ℂ := ball 0 1 ∩ patchCoord q ⁻¹' chartRegion q

theorem continuous_patchCoord (q : S) : Continuous (patchCoord q) := by
  unfold patchCoord
  fun_prop

theorem isOpen_patchSet (q : S) : IsOpen (patchSet q) :=
  isOpen_ball.inter ((isOpen_chartRegion q).preimage (continuous_patchCoord q))

/-- The point of the half disc that belongs to a point near `q`. -/
def patchInv (q p : S) : ℂ := chartCoord q p / (patchScale q * Complex.I)

theorem patchCoord_patchInv (q p : S) : patchCoord q (patchInv q p) = chartCoord q p :=
  mul_div_cancel₀ _ (patchScale_mul_I_ne_zero q)

theorem patchInv_re_nonneg (q p : S) : 0 ≤ (patchInv q p).re := by
  have h := patchCoord_im q (patchInv q p)
  rw [patchCoord_patchInv] at h
  exact nonneg_of_mul_nonneg_right (h ▸ chartCoord_im_nonneg q p) (patchScale_pos q)

/-- The points near `q` are in the half disc. -/
theorem patchInv_mem {q p : S} (hp : p ∈ tsupport (bump q)) : patchInv q p ∈ patchSet q := by
  refine ⟨mem_ball_zero_iff.2 ?_, ?_⟩
  · rw [patchInv, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (patchScale_pos q).le, div_lt_one (patchScale_pos q)]
    exact (exists_patchScale q).choose_spec.2 p hp
  · rw [mem_preimage, patchCoord_patchInv]
    exact chartCoord_mem ((bump q).tsupport_subset_extChartAt_source hp)

theorem patchInv_self_mem (q : S) : patchInv q q ∈ patchSet q :=
  patchInv_mem (subset_tsupport _ (by simp))

/-- The parametrisation of a neighbourhood of `q` by a part of the half disc. -/
def patch (q : S) (t : ℂ) : S := chartPoint q (patchCoord q t)

variable {q : S} {t : ℂ} (ht : t ∈ patchSet q) (h0 : 0 ≤ t.re)
include ht h0

theorem patch_aux : planeEquiv.symm (patchCoord q t) ∈ (extChartAt (𝓡∂ 2) q).target := by
  have h : 0 ≤ (patchCoord q t).im := by
    rw [patchCoord_im]
    exact mul_nonneg (patchScale_pos q).le h0
  rw [extChartAt_target, range_modelWithCornersEuclideanHalfSpace]
  refine ⟨?_, h⟩
  rw [mem_preimage, ← ofComplex_planeEquiv, ContinuousLinearEquiv.apply_symm_apply]
  exact ht.2

theorem patch_mem_source : patch q t ∈ (extChartAt (𝓡∂ 2) q).source :=
  (extChartAt (𝓡∂ 2) q).map_target (patch_aux ht h0)

theorem chartCoord_patch : chartCoord q (patch q t) = patchCoord q t := by
  rw [chartCoord, patch, chartPoint, (extChartAt (𝓡∂ 2) q).right_inv (patch_aux ht h0),
    ContinuousLinearEquiv.apply_symm_apply]

omit ht h0

theorem patch_patchInv {q p : S} (hp : p ∈ (extChartAt (𝓡∂ 2) q).source) :
    patch q (patchInv q p) = p := by
  rw [patch, patchCoord_patchInv, chartPoint_chartCoord hp]

/-- The parametrisation is smooth. -/
theorem contMDiffOn_patch (q : S) :
    ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (patch q) {t ∈ patchSet q | 0 ≤ t.re} := by
  have h : ContDiff ℝ ∞ fun t => planeEquiv.symm (patchCoord q t) :=
    planeEquiv.symm.contDiff.comp (by unfold patchCoord; fun_prop)
  exact (contMDiffOn_extChartAt_symm q).comp h.contMDiff.contMDiffOn fun t ht => patch_aux ht.1 ht.2

/-- The inverse of the parametrisation is smooth. -/
theorem contMDiffAt_patchInv {q p : S} (hp : p ∈ (extChartAt (𝓡∂ 2) q).source) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (patchInv q) p := by
  have h : ContDiff ℝ ∞ fun z : ℂ => z / (patchScale q * Complex.I) := by
    fun_prop
  exact h.contMDiff.contMDiffAt.comp p (contMDiffAt_chartCoord hp)

/-- The edge goes to the boundary. -/
theorem patch_mem_boundary (ht : t ∈ patchSet q) (h0 : t.re = 0) :
    patch q t ∈ (𝓡∂ 2).boundary S := by
  have h := patch_mem_source ht h0.ge
  rw [extChartAt_source] at h
  rw [← ModelWithCorners.compl_interior]
  intro h1
  have h2 := (BorderedRiemannSurface.isInteriorPoint_iff (chart_mem_atlas _ q) h).1 h1
  rw [toComplex_eq_chartCoord, chartCoord_patch ht h0.ge, patchCoord_im, h0, mul_zero] at h2
  exact lt_irrefl _ h2

/-- The differential of the parametrisation. -/
def patchVector (q : S) (t : ℂ) : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  tangentCoordChange (𝓡∂ 2) q (patch q t) (patch q t) ∘L planeEquiv.symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.mul ℝ ℂ (patchScale q * Complex.I)

theorem chartDeriv_patchVector (ht : t ∈ patchSet q) (h0 : 0 ≤ t.re) (ζ : ℂ) :
    chartDeriv q (patch q t) (patchVector q t ζ) = patchScale q * Complex.I * ζ := by
  have hp := patch_mem_source ht h0
  simp only [chartDeriv, patchVector, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [tangentCoordChange_comp ⟨⟨hp, mem_extChartAt_source _⟩, hp⟩, tangentCoordChange_self hp,
    ContinuousLinearEquiv.apply_symm_apply]
  rfl

theorem patchVector_I_mul (ht : t ∈ patchSet q) (h0 : 0 ≤ t.re) (ζ : ℂ) :
    patchVector q t (Complex.I * ζ) = turn (patchVector q t ζ) := by
  have hp := patch_mem_source ht h0
  refine chartDeriv_injective hp ?_
  rw [chartDeriv_patchVector ht h0, chartDeriv_turn hp, chartDeriv_patchVector ht h0]
  ring

theorem hasMFDerivAt_patch (ht : t ∈ patchSet q) (h0 : 0 < t.re) :
    HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡∂ 2) (patch q) t (patchVector q t) := by
  have hn : {t ∈ patchSet q | 0 ≤ t.re} ∈ 𝓝 t := by
    filter_upwards [(isOpen_patchSet q).mem_nhds ht,
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds h0] with s h1 h2
    exact ⟨h1, le_of_lt h2⟩
  let D : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) (patch q) t
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡∂ 2) (patch q) t D :=
    (((contMDiffOn_patch q).contMDiffAt hn).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : HasFDerivAt (chartCoord q ∘ patch q) (chartDeriv q (patch q t) ∘L D) t :=
    ((hasMFDerivAt_chartCoord (patch_mem_source ht h0.le)).comp t h1).hasFDerivAt
  let M : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (patchScale q * Complex.I)
  have h3 : HasFDerivAt (patchCoord q) M t := M.hasFDerivAt
  have h4 := h2.unique (h3.congr_of_eventuallyEq (by
    filter_upwards [hn] with s hs using chartCoord_patch hs.1 hs.2))
  have h5 : D = patchVector q t := ContinuousLinearMap.ext fun ζ =>
    chartDeriv_injective (patch_mem_source ht h0.le) ((congrArg (fun L : ℂ →L[ℝ] ℂ => L ζ) h4).trans
      (chartDeriv_patchVector ht h0.le ζ).symm)
  exact h5 ▸ h1

/-- The vectors of the parametrisation are smooth fields. -/
theorem contMDiffOn_patchVector (q : S) (ζ : ℂ) : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2).tangent ∞
    (fun t => (⟨patch q t, patchVector q t ζ⟩ : TangentBundle (𝓡∂ 2) S))
      {t ∈ patchSet q | 0 ≤ t.re} := by
  intro t ht
  have hp := patch_mem_source ht.1 ht.2
  refine (Bundle.Trivialization.contMDiffWithinAt_iff (e := trivializationAt
    (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡∂ 2)) q) ?_).2 ⟨contMDiffOn_patch q t ht, ?_⟩
  · rw [Bundle.Trivialization.mem_source]
    exact (extChartAt_source (𝓡∂ 2) q ▸ hp :)
  · refine (contMDiffWithinAt_const (c := planeEquiv.symm (patchScale q * Complex.I * ζ))).congr
      (fun s hs => ?_) ?_
    · exact planeEquiv.injective ((chartDeriv_patchVector hs.1 hs.2 ζ).trans
        (planeEquiv.apply_symm_apply _).symm)
    · exact planeEquiv.injective ((chartDeriv_patchVector ht.1 ht.2 ζ).trans
        (planeEquiv.apply_symm_apply _).symm)

end BareCurves
