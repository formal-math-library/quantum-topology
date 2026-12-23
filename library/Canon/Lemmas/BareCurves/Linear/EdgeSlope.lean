/-
The derivatives of functions on a surface with boundary at a point, along the boundary.
-/
import Canon.Lemmas.BareCurves.Linear.Bounds
import Canon.Lemmas.BareCurves.Linear.EdgeDerivative

/-!
# The derivative of a function at a point

In a chart of a compact Riemann surface with boundary, the derivative of a smooth function along the
edge of the half-plane is bounded at a point by the norm of the function and by the norm in `L⁴` of
the derivative along the edge of its image under a Cauchy-Riemann operator, near the point.

## Main definitions

* `BareCurves.edgeNorm`: the norm in `L⁴` of the derivative of a form along the edge.
* `BareCurves.edgeChart`, `BareCurves.edgeBall`: a chart at a point, and small parts of it.
* `BareCurves.edgeSlope`: the derivative of a function at the point along the edge.

## Main results

* `BareCurves.exists_norm_edgeSlope_le`: the bound.
* `BareCurves.mfderiv_eq_zero_of_edgeSlope`: with the value of `dw + i dw ∘ i` it determines the
  derivative.
-/

open Filter MeasureTheory Metric Set SkeinCount Topology
open scoped ContDiff ENNReal Manifold NNReal

noncomputable section

namespace BareCurves

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] {n : ℕ}

/-- The norm in `L⁴` of the derivative along the edge of a form, in a part of a chart. -/
def edgeNorm (x : S) (U : Set (ℝ × ℝ)) (f : antilinearForms S n) : ℝ≥0∞ :=
  eLpNorm (fun q => fderivWithin ℝ (component x f ∘ param x) halfPlane q (0, 1)) 4
    (volume.restrict U)

omit [CompactSpace S] in
theorem contDiffWithinAt_component (f : antilinearForms S n) {x : S} {q : ℝ × ℝ}
    (hq : q ∈ region x) : ContDiffWithinAt ℝ ∞ (component x f ∘ param x) halfPlane q :=
  (contDiffOn_comp_param (contMDiff_smul_apply_inward x f) x q hq).mono_of_mem_nhdsWithin
    (region_mem_nhdsWithin hq)

omit [CompactSpace S] in
theorem continuousOn_fderivWithin_component (f : antilinearForms S n) {x : S} {U : Set (ℝ × ℝ)}
    (hU : U ⊆ region x) : ContinuousOn (fun q => fderivWithin ℝ (component x f ∘ param x)
      halfPlane q (0, 1)) U := fun q hq =>
  (((contDiffWithinAt_component f (hU hq)).fderivWithin_right (m := ∞) uniqueDiffOn_halfPlane
    (by simp) (region_subset x (hU hq))).continuousWithinAt.clm_apply
      continuousWithinAt_const).mono (hU.trans (region_subset x))

omit [CompactSpace S] in
/-- The terms of order zero are bounded for the derivative along the edge. -/
theorem exists_edgeNorm_termForm_le (A : potentials S n) {x : S} {U : Set (ℝ × ℝ)}
    (hU : U ⊆ piece x) (hUm : MeasurableSet U) : ∃ C : ℝ≥0, ∀ (w : realFunctions S n) (M : ℝ≥0),
      (∀ q ∈ U, ‖w.1 (param x q)‖ ≤ M) →
      eLpNorm (fderivWithin ℝ (w.1 ∘ param x) halfPlane) 4 (volume.restrict U) ≤ M →
        edgeNorm x U (termForm A w) ≤ C * M := by
  have ha₀ : ContDiffOn ℝ ∞ (symbol x A ∘ param x) (region x) := contDiffOn_clm_apply.2 fun z =>
    contDiffOn_comp_param (contMDiff_smul_apply_inward x ⟨_, A.2 z⟩) x
  have ha : ∀ q ∈ piece x, ContDiffWithinAt ℝ ∞ (symbol x A ∘ param x) halfPlane q := fun q hq =>
    (ha₀ q (piece_subset x hq)).mono_of_mem_nhdsWithin (region_mem_nhdsWithin (piece_subset x hq))
  have hp : piece x ⊆ halfPlane := (piece_subset x).trans (region_subset x)
  obtain ⟨B, hB⟩ := (isCompact_piece x).exists_bound_of_continuousOn
    (f := symbol x A ∘ param x) fun q hq => (ha q hq).continuousWithinAt.mono hp
  obtain ⟨B', hB'⟩ := (isCompact_piece x).exists_bound_of_continuousOn
    (f := fderivWithin ℝ (symbol x A ∘ param x) halfPlane) fun q hq =>
      ((ha q hq).fderivWithin_right (m := ∞) uniqueDiffOn_halfPlane (by simp)
        (hp hq)).continuousWithinAt.mono hp
  have hUp : U ⊆ halfPlane := hU.trans hp
  obtain ⟨K, hK, hK'⟩ : ∃ K : ℝ≥0, B ≤ K ∧ B' ≤ K := ⟨max B.toNNReal B'.toNNReal,
    (Real.le_coe_toNNReal B).trans (by exact_mod_cast le_max_left _ _),
    (Real.le_coe_toNNReal B').trans (by exact_mod_cast le_max_right _ _)⟩
  have hf : volume U ≠ ⊤ := ((measure_mono hU).trans_lt (isCompact_piece x).measure_lt_top).ne
  refine ⟨K * ((volume U ^ (1 / 4 : ℝ)).toNNReal + 1), fun w M hw hM => ?_⟩
  have hv : ∀ q ∈ U, ContDiffWithinAt ℝ ∞ (w.1 ∘ param x) halfPlane q := fun q hq =>
    (contDiffOn_comp_param w.2.1 x q (piece_subset x (hU hq))).mono_of_mem_nhdsWithin
      (region_mem_nhdsWithin (piece_subset x (hU hq)))
  have h1 : ∀ q ∈ U, ‖fderivWithin ℝ (component x (termForm A w) ∘ param x) halfPlane q (0, 1)‖ ≤
      ‖(K : ℝ) * M + K * ‖fderivWithin ℝ (w.1 ∘ param x) halfPlane q‖‖ := fun q hq => by
    have h2 : component x (termForm A w) ∘ param x =
      fun q => (symbol x A ∘ param x) q ((w.1 ∘ param x) q) := rfl
    have h3 := fderivWithin_clm_apply (uniqueDiffOn_halfPlane q (hUp hq))
      ((ha q (hU hq)).differentiableWithinAt (by simp)) ((hv q hq).differentiableWithinAt (by simp))
    have h4 : ‖((0, 1) : ℝ × ℝ)‖ ≤ 1 := by simp
    have h5 : ‖(symbol x A ∘ param x) q (fderivWithin ℝ (w.1 ∘ param x) halfPlane q (0, 1))‖ ≤
        K * ‖fderivWithin ℝ (w.1 ∘ param x) halfPlane q‖ :=
      ContinuousLinearMap.le_of_opNorm_le_of_le _ ((hB q (hU hq)).trans hK)
        ((ContinuousLinearMap.le_opNorm_of_le _ h4).trans_eq (mul_one _))
    have h6 : ‖fderivWithin ℝ (symbol x A ∘ param x) halfPlane q (0, 1) ((w.1 ∘ param x) q)‖ ≤
        K * M :=
      ContinuousLinearMap.le_of_opNorm_le_of_le _ ((ContinuousLinearMap.le_of_opNorm_le_of_le _
        ((hB' q (hU hq)).trans hK') h4).trans_eq (mul_one _)) (hw q hq)
    rw [h2, h3, Real.norm_of_nonneg (by positivity), add_comm (_ * (M : ℝ))]
    exact (norm_add_le _ _).trans (add_le_add h5 h6)
  have hc : ContinuousOn (fderivWithin ℝ (w.1 ∘ param x) halfPlane) U := fun q hq =>
    ((hv q hq).fderivWithin_right (m := ∞) uniqueDiffOn_halfPlane (by simp)
      (hUp hq)).continuousWithinAt.mono hUp
  calc _ ≤ eLpNorm (fun q => (K : ℝ) * M + K * ‖fderivWithin ℝ (w.1 ∘ param x) halfPlane q‖) 4
        (volume.restrict U) := by
        refine eLpNorm_mono_ae ?_
        filter_upwards [ae_restrict_mem hUm] with q hq using h1 q hq
    _ ≤ eLpNorm (fun _ => (K : ℝ) * M) 4 (volume.restrict U) +
        eLpNorm (fun q => (K : ℝ) * ‖fderivWithin ℝ (w.1 ∘ param x) halfPlane q‖) 4
          (volume.restrict U) :=
        eLpNorm_add_le aestronglyMeasurable_const
          ((continuousOn_const.mul hc.norm).aestronglyMeasurable hUm) (by norm_num)
    _ ≤ K * M * (volume U ^ (1 / 4 : ℝ)) + K * M := by
        have h2 := eLpNorm_const_smul (K : ℝ)
          (fun q => ‖fderivWithin ℝ (w.1 ∘ param x) halfPlane q‖) 4 (volume.restrict U)
        have h3 : ‖(K : ℝ)‖ₑ = K := by simp
        have h4 : ‖(K : ℝ) * M‖ₑ = K * M := by simp [enorm_mul]
        rw [eLpNorm_norm, h3] at h2
        refine add_le_add (le_of_eq ?_) (h2.trans_le (mul_le_mul' le_rfl hM))
        rw [eLpNorm_const' _ (by norm_num) (by simp), h4, Measure.restrict_apply_univ]
        simp
    _ = _ := by
        push_cast
        rw [ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hf)]
        ring

omit [CompactSpace S] in
/-- The derivative of a function, where the cut-off function is one. -/
theorem gradient_param {x : S} {q : ℝ × ℝ} (hq : q ∈ region x) (h1 : bump x (param x q) = 1)
    (w : realFunctions S n) :
    gradient x w (param x q) = fderivWithin ℝ (w.1 ∘ param x) halfPlane q := by
  have h2 : gradient x w (param x q) = bump x (param x q) •
    fderivWithin ℝ (w.1 ∘ param x) halfPlane (coord x (param x q)) := rfl
  rw [h2, h1, one_smul, coord_param hq]

/-- The derivative in a part of a chart. -/
theorem eLpNorm_fderivWithin_comp_param_le {x : Centre S} {U : Set (ℝ × ℝ)} (hU : U ⊆ piece x.1)
    (hUm : MeasurableSet U) (h1 : ∀ q ∈ U, bump x.1 (param x.1 q) = 1) (w : realFunctions S n) :
    eLpNorm (fderivWithin ℝ (w.1 ∘ param x.1) halfPlane) 4 (volume.restrict U) ≤
      ‖ofMap S n w‖₊ := by
  have h0 : ‖pull x.1 (gradient x.1 w)‖₊ ≤ ‖ofMap S n w‖₊ := norm_chartGradient_le x (ofMap S n w)
  calc _ = eLpNorm (gradient x.1 w ∘ param x.1) 4 (volume.restrict U) := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [ae_restrict_mem hUm] with q hq
        exact (gradient_param (piece_subset x.1 (hU hq)) (h1 q hq) w).symm
    _ ≤ ‖pull x.1 (gradient x.1 w)‖ₑ := by
        rw [enorm_pull]
        exact eLpNorm_mono_measure _ (Measure.restrict_mono hU le_rfl)
    _ ≤ _ := by exact_mod_cast h0

/-- **The derivative along the edge** of a function at a point is bounded by the function and its
image. -/
theorem exists_norm_gradient_apply_le (A : potentials S n) {p : S} {x : Centre S} {r : ℝ}
    (hr : 0 < r) (hp : p ∈ (extChartAt (𝓡∂ 2) x.1).source)
    (hU : halfPlane ∩ ball (coord x.1 p) r ⊆ piece x.1)
    (h1 : ∀ q ∈ halfPlane ∩ ball (coord x.1 p) r, bump x.1 (param x.1 q) = 1) :
    ∃ C : ℝ≥0, ∀ (w : realFunctions S n) (M : ℝ≥0), ‖ofMap S n w‖ ≤ M →
      edgeNorm x.1 (halfPlane ∩ ball (coord x.1 p) r) (dbarForm w + termForm A w) ≤ M →
        ‖gradient x.1 w p (0, 1)‖ ≤ C * M := by
  obtain ⟨C₁, hC₁⟩ := exists_norm_fderivWithin_le n (coord_mem_halfPlane x.1 p) hr
  obtain ⟨U, hU'⟩ : ∃ U, U = halfPlane ∩ ball (coord x.1 p) r := ⟨_, rfl⟩
  have hq₀ : coord x.1 p ∈ U := hU' ▸ ⟨coord_mem_halfPlane x.1 p, mem_ball_self hr⟩
  have hUm : MeasurableSet U :=
    hU' ▸ isClosed_halfPlane.measurableSet.inter isOpen_ball.measurableSet
  rw [← hU'] at hU h1 hC₁ ⊢
  obtain ⟨C₂, hC₂⟩ := exists_edgeNorm_termForm_le A hU hUm
  refine ⟨C₁ * (1 + C₂), fun w M hw hM => ?_⟩
  have hUr := hU.trans (piece_subset x.1)
  have h2 := (eLpNorm_fderivWithin_comp_param_le hU hUm h1 w).trans
    (ENNReal.coe_le_coe.2 (show ‖ofMap S n w‖₊ ≤ M from hw))
  have h3 := hC₂ w M (fun q _ => ((toMap w).norm_coe_le_norm _).trans
    ((norm_inclusion_le (ofMap S n w)).trans hw)) h2
  have h4 := gradient_param (hUr hq₀) (h1 _ hq₀) w
  rw [param_coord hp] at h4
  rw [h4]
  have h5 := hC₁ (w.1 ∘ param x.1) ((1 + C₂) * M) ((contDiffOn_comp_param w.2.1 x.1).mono hUr)
    (fun t k ht => w.2.2 _ ((param_mem_boundary_iff (hUr (hU' ▸ ⟨le_refl (0 : ℝ), ht⟩))).2 rfl) k)
    (h2.trans (ENNReal.coe_le_coe.2 (le_mul_of_one_le_left M.2 le_self_add))) ?_
  · refine h5.trans_eq ?_
    push_cast
    ring
  have hUn : ∀ q ∈ U, U ∈ 𝓝[halfPlane] q := fun q hq => by
    rw [hU'] at hq ⊢
    exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hq.2))
  have h6 : ∀ q ∈ U, fderivWithin ℝ (w.1 ∘ param x.1) halfPlane q (1, 0) +
      Complex.I • fderivWithin ℝ (w.1 ∘ param x.1) halfPlane q (0, 1) =
        (component x.1 (dbarForm w + termForm A w) ∘ param x.1) q -
          (component x.1 (termForm A w) ∘ param x.1) q := fun q hq => by
    have h7 := congrArg (fun g : C(S, Fin n → ℂ) => g (param x.1 q)) (conjPart_gradient x.1 w)
    rw [map_add]
    refine Eq.trans ?_ (add_sub_cancel_right (component x.1 (dbarForm w) (param x.1 q)) _).symm
    refine Eq.trans ?_ h7
    rw [← gradient_param (hUr hq) (h1 q hq) w]
    rfl
  have hp' : ∀ q ∈ U, q ∈ halfPlane := fun q hq => region_subset x.1 (hUr hq)
  calc _ = eLpNorm ((fun q => fderivWithin ℝ (component x.1 (dbarForm w + termForm A w) ∘ param x.1)
          halfPlane q (0, 1)) - fun q => fderivWithin ℝ (component x.1 (termForm A w) ∘ param x.1)
            halfPlane q (0, 1)) 4 (volume.restrict U) := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [ae_restrict_mem hUm] with q hq
        have h7 := Filter.EventuallyEq.fderivWithin_eq (𝕜 := ℝ) (mem_of_superset (hUn q hq) h6)
          (h6 q hq)
        rw [h7, fderivWithin_fun_sub (uniqueDiffOn_halfPlane q (hp' q hq))
          ((contDiffWithinAt_component _ (hUr hq)).differentiableWithinAt (by simp))
          ((contDiffWithinAt_component _ (hUr hq)).differentiableWithinAt (by simp))]
        rfl
    _ ≤ _ := eLpNorm_sub_le ((continuousOn_fderivWithin_component _ hUr).aestronglyMeasurable hUm)
        ((continuousOn_fderivWithin_component _ hUr).aestronglyMeasurable hUm) (by norm_num)
    _ ≤ M + C₂ * M := add_le_add hM h3
    _ = _ := by
        push_cast
        ring

/-- A chart whose cut-off function is one near the point. -/
def edgeChart (p : S) : Centre S := (exists_ball_subset p).choose

/-- A part of this chart near the point. -/
def edgeBall (p : S) (ρ : ℝ) : Set (ℝ × ℝ) := halfPlane ∩ ball (coord (edgeChart p).1 p) ρ

omit [BorderedRiemannSurface S] in
theorem mem_edgeChart (p : S) : p ∈ (extChartAt (𝓡∂ 2) (edgeChart p).1).source :=
  (exists_ball_subset p).choose_spec.choose_spec.2.1

omit [BorderedRiemannSurface S] in
theorem measurableSet_edgeBall (p : S) (ρ : ℝ) : MeasurableSet (edgeBall p ρ) :=
  isClosed_halfPlane.measurableSet.inter isOpen_ball.measurableSet

omit [BorderedRiemannSurface S] in
theorem edgeBall_mem {p : S} {ρ : ℝ} {q : ℝ × ℝ} (hq : q ∈ edgeBall p ρ) :
    edgeBall p ρ ∈ 𝓝[halfPlane] q :=
  inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hq.2))

omit [BorderedRiemannSurface S] in
theorem coord_mem_edgeBall (p : S) {ρ : ℝ} (hρ : 0 < ρ) : coord (edgeChart p).1 p ∈ edgeBall p ρ :=
  ⟨coord_mem_halfPlane _ p, mem_ball_self hρ⟩

omit [BorderedRiemannSurface S] in
/-- Small parts of the chart at a point lie in a given neighbourhood, where the cut-off function is
one. -/
theorem exists_edgeBall_subset (p : S) {N : Set S} (hN : N ∈ 𝓝 p) : ∃ ρ > 0,
    edgeBall p ρ ⊆ piece (edgeChart p).1 ∧ ∀ q ∈ edgeBall p ρ,
      bump (edgeChart p).1 (param (edgeChart p).1 q) = 1 ∧ param (edgeChart p).1 q ∈ N := by
  obtain ⟨hr, hp, h1, h2⟩ := (exists_ball_subset p).choose_spec.choose_spec
  change halfPlane ∩ ball (coord (edgeChart p).1 p) _ ⊆ piece (edgeChart p).1 at h1
  obtain ⟨r, hr'⟩ : ∃ r, r = (exists_ball_subset p).choose_spec.choose := ⟨_, rfl⟩
  rw [← hr'] at hr h1 h2
  have h3 : param (edgeChart p).1 ⁻¹' N ∈ 𝓝[halfPlane] (coord (edgeChart p).1 p) := by
    have hp := coord_mem (mem_edgeChart p)
    have h := ((continuousOn_param (edgeChart p).1) _ hp).mono_of_mem_nhdsWithin
      (region_mem_nhdsWithin hp)
    rw [ContinuousWithinAt, param_coord (mem_edgeChart p)] at h
    exact h hN
  obtain ⟨ρ, hρ, hρN⟩ := Metric.mem_nhdsWithin_iff.1 h3
  have h4 : edgeBall p (min r ρ) ⊆ halfPlane ∩ ball (coord (edgeChart p).1 p) r :=
    inter_subset_inter_right _ (ball_subset_ball (min_le_left _ _))
  exact ⟨min r ρ, lt_min hr hρ, h4.trans h1, fun q hq => ⟨h2 q (h4 hq),
    hρN ⟨ball_subset_ball (min_le_right _ _) hq.2, hq.1⟩⟩⟩

/-- The derivative of a function at a point along the edge of a chart. -/
def edgeSlope (n : ℕ) (p : S) : realFunctions S n →ₗ[ℝ] Fin n → ℂ :=
  ((ContinuousLinearMap.apply ℝ (Fin n → ℂ) ((0 : ℝ), (1 : ℝ))).comp
    (ContinuousMap.evalCLM ℝ p)).toLinearMap ∘ₗ gradient (edgeChart p).1

/-- **The derivative at a point along the edge** is bounded by the norm of the function and by the
derivative along the edge of its image near the point. -/
theorem exists_norm_edgeSlope_le (A : potentials S n) (p : S) {N : Set S} (hN : N ∈ 𝓝 p) : ∃ ρ > 0,
    edgeBall p ρ ⊆ piece (edgeChart p).1 ∧
      (∀ q ∈ edgeBall p ρ, bump (edgeChart p).1 (param (edgeChart p).1 q) = 1 ∧
        param (edgeChart p).1 q ∈ N) ∧
      ∃ C : ℝ≥0, ∀ (w : realFunctions S n) (M : ℝ≥0), ‖ofMap S n w‖ ≤ M →
        edgeNorm (edgeChart p).1 (edgeBall p ρ) (dbarForm w + termForm A w) ≤ M →
          ‖edgeSlope n p w‖ ≤ C * M := by
  obtain ⟨ρ, hρ, h1, h2⟩ := exists_edgeBall_subset p hN
  exact ⟨ρ, hρ, h1, h2, exists_norm_gradient_apply_le A hρ (mem_edgeChart p) h1
    fun q hq => (h2 q hq).1⟩

/-- Forms that vanish in a part of a chart. -/
theorem edgeNorm_eq_zero {p : S} {ρ : ℝ} {f : antilinearForms S n}
    (hf : ∀ q ∈ edgeBall p ρ, f.1 (param (edgeChart p).1 q) = 0) :
    edgeNorm (edgeChart p).1 (edgeBall p ρ) f = 0 := by
  have h1 : ∀ q ∈ edgeBall p ρ, (component (edgeChart p).1 f ∘ param (edgeChart p).1) q = 0 :=
    fun q hq => (congrArg (fun η : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) =>
      bump (edgeChart p).1 (param (edgeChart p).1 q) •
        η (inward (edgeChart p).1 (param (edgeChart p).1 q))) (hf q hq)).trans (smul_zero _)
  refine (eLpNorm_congr_ae (g := fun _ => (0 : Fin n → ℂ)) ?_).trans eLpNorm_zero
  filter_upwards [ae_restrict_mem (measurableSet_edgeBall _ _)] with q hq
  rw [Filter.EventuallyEq.fderivWithin_eq (𝕜 := ℝ) (f := fun _ => (0 : Fin n → ℂ))
    (mem_of_superset (edgeBall_mem hq) h1) (h1 q hq)]
  simp

/-- The derivative at the point in the coordinates. -/
theorem edgeSlope_eq (p : S) (w : realFunctions S n) : edgeSlope n p w =
    fderivWithin ℝ (w.1 ∘ param (edgeChart p).1) halfPlane (coord (edgeChart p).1 p) (0, 1) := by
  obtain ⟨ρ, hρ, h1, h2⟩ := exists_edgeBall_subset p univ_mem
  have h3 := gradient_param (coord_mem (mem_edgeChart p)) (h2 _ (coord_mem_edgeBall p hρ)).1 w
  rw [param_coord (mem_edgeChart p)] at h3
  rw [← h3]
  rfl

/-- Functions that vanish near a point have no derivative there. -/
theorem edgeSlope_eq_zero {p : S} {w : realFunctions S n} (hw : w.1 =ᶠ[𝓝 p] 0) :
    edgeSlope n p w = 0 := by
  have hp := coord_mem (mem_edgeChart p)
  have h1 : w.1 ∘ param (edgeChart p).1 =ᶠ[𝓝[halfPlane] (coord (edgeChart p).1 p)] fun _ => 0 := by
    have h := ((continuousOn_param (edgeChart p).1) _ hp).mono_of_mem_nhdsWithin
      (region_mem_nhdsWithin hp)
    rw [ContinuousWithinAt, param_coord (mem_edgeChart p)] at h
    exact h.eventually hw
  rw [edgeSlope_eq, h1.fderivWithin_eq (h1.self_of_nhdsWithin (coord_mem_halfPlane _ p))]
  simp

/-- The derivative along the boundary is real. -/
theorem im_edgeSlope {p : S} (hp : p ∈ (𝓡∂ 2).boundary S) (w : realFunctions S n) (k : Fin n) :
    (edgeSlope n p w k).im = 0 := by
  have hs := coord_mem (mem_edgeChart p)
  have h1 : (coord (edgeChart p).1 p).1 = 0 := (param_mem_boundary_iff hs).1
    (by rwa [param_coord (mem_edgeChart p)])
  have h2 : coord (edgeChart p).1 p = (0, (coord (edgeChart p).1 p).2) := Prod.ext h1 rfl
  have h3 : Tendsto (fun τ : ℝ => ((0 : ℝ), τ)) (𝓝 (coord (edgeChart p).1 p).2)
      (𝓝[halfPlane] (coord (edgeChart p).1 p)) := tendsto_nhdsWithin_iff.2 ⟨by
    rw [h2]
    exact (Continuous.prodMk_right 0).tendsto _, Eventually.of_forall fun τ => le_refl (0 : ℝ)⟩
  have h4 := im_fderivWithin_eq_zero (v := w.1 ∘ param (edgeChart p).1)
    (h2 ▸ differentiableWithinAt_comp_param w.2.1 hs)
    ((h3.eventually (region_mem_nhdsWithin hs)).mono fun τ hτ k =>
      w.2.2 _ ((param_mem_boundary_iff hτ).2 rfl) k) k
  rw [edgeSlope_eq, h2]
  exact h4

/-- A function with derivative zero along the edge and image zero has derivative zero. -/
theorem mfderiv_eq_zero_of_edgeSlope {p : S} {w : realFunctions S n} (hs : edgeSlope n p w = 0)
    (hd : dbar w.1 p = 0) : mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) w.1 p = 0 := by
  have hp := mem_edgeChart p
  have hw := w.2.1.mdifferentiable (by simp)
  have h1 := dbar_inward (coord_mem hp) (hw (param (edgeChart p).1 (coord (edgeChart p).1 p)))
  have h2 := edgeSlope_eq p w
  have h3 := fderivWithin_comp_param (coord_mem hp)
    (hw (param (edgeChart p).1 (coord (edgeChart p).1 p)))
  rw [hs] at h2
  rw [← h2, smul_zero, add_zero] at h1
  rw [param_coord hp] at h1 h3
  rw [hd] at h1
  have h4 := h3 (1, 0)
  have h5 := h3 (0, 1)
  rw [planeCoord_symm_one] at h4
  rw [planeCoord_symm_I, tangentCoordChange_turn hp (mem_extChartAt_source _)] at h5
  have h6 : curveDeriv (E := Fin n → ℂ) w.1 p (inward (edgeChart p).1 p) = 0 :=
    h4.symm.trans h1.symm
  have h7 : curveDeriv (E := Fin n → ℂ) w.1 p (turn (inward (edgeChart p).1 p)) = 0 :=
    h5.symm.trans h2.symm
  refine ContinuousLinearMap.ext fun v => ?_
  change curveDeriv (E := Fin n → ℂ) w.1 p v = 0
  rw [eq_inward hp v, map_add, map_smul, map_smul, h6, h7, smul_zero, smul_zero, add_zero]

end BareCurves

end
