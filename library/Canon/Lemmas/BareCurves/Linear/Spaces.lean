/-
The Banach spaces of functions and of antilinear forms on a compact Riemann surface with boundary.
-/
import Canon.Lemmas.BareCurves.Linear.Forms

/-!
# Functions with derivative in `L⁴`

On a compact Riemann surface with boundary, the smooth functions with values in `ℂ ^ n` that are
real on the boundary lie densely in a Banach space of continuous functions whose derivatives in
finitely many charts have an integrable fourth power.  The smooth antilinear forms lie densely in a
Banach space of forms with integrable fourth power.

## Main definitions

* `BareCurves.bump`, `BareCurves.Centre`: cut-off functions of finitely many charts that cover.
* `BareCurves.MapSpace`, `BareCurves.ofMap`: the Banach space of functions.
* `BareCurves.FormSpace`, `BareCurves.ofForm`: the Banach space of forms.
* `BareCurves.inclusion`, `BareCurves.chartGradient`: the values and the derivatives of a function.

## Main results

* `BareCurves.denseRange_ofMap`, `BareCurves.denseRange_ofForm`: the smooth ones are dense.
* `BareCurves.ofForm_injective`: forms are determined by their classes.
-/

open Filter MeasureTheory Metric Set SkeinCount Topology
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace BareCurves

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- A cut-off function in the chart at `x`. -/
def bump (x : S) : SmoothBumpFunction (𝓡∂ 2) x :=
  Classical.choice inferInstance

/-- The coordinates of the support of the cut-off function. -/
def piece (x : S) : Set (ℝ × ℝ) :=
  coord x '' tsupport (bump x)

theorem bump_eq_zero {x p : S} (hp : p ∉ (extChartAt (𝓡∂ 2) x).source) : bump x p = 0 := by
  rw [extChartAt_source] at hp
  exact Function.notMem_support.1 fun h => hp ((bump x).support_subset_source h)

variable [BorderedRiemannSurface S]

theorem isCompact_piece (x : S) : IsCompact (piece x) :=
  (bump x).hasCompactSupport.image_of_continuousOn
    ((continuousOn_coord x).mono (bump x).tsupport_subset_extChartAt_source)

theorem piece_subset (x : S) : piece x ⊆ region x := by
  rintro _ ⟨p, hp, rfl⟩
  exact coord_mem ((bump x).tsupport_subset_extChartAt_source hp)

instance (x : S) : IsFiniteMeasure ((volume : Measure (ℝ × ℝ)).restrict (piece x)) :=
  ⟨by simpa using (isCompact_piece x).measure_lt_top⟩

variable {F G : Type} [NormedAddCommGroup F] [NormedAddCommGroup G]

theorem memLp_comp_param (x : S) (g : C(S, F)) :
    MemLp (g ∘ param x) 4 (volume.restrict (piece x)) := by
  have hc : ContinuousOn (g ∘ param x) (piece x) :=
    g.continuous.comp_continuousOn ((continuousOn_param x).mono (piece_subset x))
  obtain ⟨B, hB⟩ := (isCompact_piece x).exists_bound_of_continuousOn hc
  exact MemLp.of_bound (hc.aestronglyMeasurable (isCompact_piece x).measurableSet) B
    (ae_restrict_of_forall_mem (isCompact_piece x).measurableSet hB)

/-- The functions on the support of a cut-off function with integrable fourth power. -/
def ChartSpace (F : Type) [NormedAddCommGroup F] (x : S) : Type :=
  Lp F 4 ((volume : Measure (ℝ × ℝ)).restrict (piece x))

instance (x : S) : NormedAddCommGroup (ChartSpace F x) :=
  inferInstanceAs (NormedAddCommGroup (Lp F 4 _))

instance (x : S) [NormedSpace ℝ F] : NormedSpace ℝ (ChartSpace F x) :=
  inferInstanceAs (NormedSpace ℝ (Lp F 4 _))

instance (x : S) [CompleteSpace F] : CompleteSpace (ChartSpace F x) :=
  inferInstanceAs (CompleteSpace (Lp F 4 _))

variable [NormedSpace ℝ F] [NormedSpace ℝ G] [CompactSpace S]

/-- Continuous functions in coordinates. -/
def pull (x : S) : C(S, F) →L[ℝ] ChartSpace F x :=
  LinearMap.mkContinuous
    { toFun := fun g => (memLp_comp_param x g).toLp
      map_add' := fun g h => MemLp.toLp_add (memLp_comp_param x g) (memLp_comp_param x h)
      map_smul' := fun c g => MemLp.toLp_const_smul c (memLp_comp_param x g) }
    (measureUnivNNReal (volume.restrict (piece x)) ^ (4 : ℝ≥0∞).toReal⁻¹) fun g => by
      refine Lp.norm_le_of_ae_bound (norm_nonneg g) ?_
      filter_upwards [(memLp_comp_param x g).coeFn_toLp] with q hq
      exact (congrArg norm hq).trans_le (g.norm_coe_le_norm _)

theorem enorm_pull (x : S) (g : C(S, F)) :
    ‖pull x g‖ₑ = eLpNorm (g ∘ param x) 4 (volume.restrict (piece x)) :=
  Lp.enorm_toLp (hf := memLp_comp_param x g)

theorem norm_pull_le_norm_pull (x : S) {g : C(S, F)} {h : C(S, G)} (hgh : ∀ p, ‖g p‖ ≤ ‖h p‖) :
    ‖pull x g‖ ≤ ‖pull x h‖ := by
  have h1 : ‖pull x g‖ₑ ≤ ‖pull x h‖ₑ := by
    rw [enorm_pull, enorm_pull]
    exact eLpNorm_mono fun q => hgh _
  rw [enorm_eq_nnnorm, enorm_eq_nnnorm] at h1
  exact_mod_cast h1

/-- A continuous function that vanishes almost everywhere in a chart vanishes. -/
theorem eq_zero_of_pull_eq_zero {x p : S} {g : C(S, F)} (hg : pull x g = 0)
    (hp : p ∈ (extChartAt (𝓡∂ 2) x).source) {r : ℝ} (hr : 0 < r)
    (hpr : halfPlane ∩ ball (coord x p) r ⊆ piece x) : g p = 0 := by
  set V : Set (ℝ × ℝ) := {q | 0 < q.1} ∩ interior (ball (coord x p) r)
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_fst).inter isOpen_interior
  have hVp : V ⊆ piece x := fun q hq =>
    hpr ⟨show 0 ≤ q.1 from le_of_lt hq.1, interior_subset hq.2⟩
  have h1 := (memLp_comp_param x g).coeFn_toLp
  rw [show (memLp_comp_param x g).toLp = 0 from hg] at h1
  have h2 := Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset hVp
    (h1.symm.trans (Lp.coeFn_zero _ _ _))) hV ((g.continuous.comp_continuousOn
      ((continuousOn_param x).mono (piece_subset x))).mono hVp) continuousOn_const
  have h3 : ContinuousWithinAt (g ∘ param x) V (coord x p) :=
    (g.continuous.comp_continuousOn (continuousOn_param x) _ (coord_mem hp)).mono
      (hVp.trans (piece_subset x))
  have h4 := h3.mem_closure (mem_closure_interior (coord_mem_halfPlane x p) (ball_mem_nhds _ hr))
    (fun q hq => show (g ∘ param x) q ∈ ({0} : Set F) from h2 hq)
  simpa [param_coord hp] using h4

/-- A linear map applied to the values. -/
def postcomp (T : F →L[ℝ] G) (x : S) : ChartSpace F x →L[ℝ] ChartSpace G x :=
  T.compLpL 4 _

theorem postcomp_pull (T : F →L[ℝ] G) (x : S) (g : C(S, F)) :
    postcomp T x (pull x g) = pull x (T.compLeftContinuous ℝ S g) := by
  refine Lp.ext ((T.coeFn_compLpL _).trans ?_)
  filter_upwards [(memLp_comp_param x g).coeFn_toLp,
    (memLp_comp_param x (T.compLeftContinuous ℝ S g)).coeFn_toLp] with q h h'
  exact (congrArg T h).trans h'.symm

variable (S) in
omit [BorderedRiemannSurface S] in
theorem exists_centres : ∃ s : Finset S, ∀ p, ∃ x ∈ s, bump x =ᶠ[𝓝 p] 1 := by
  obtain ⟨s, -, hs⟩ := isCompact_univ.elim_nhds_subcover (fun x : S => {p | bump x =ᶠ[𝓝 p] 1})
    fun x _ => eventually_eventually_nhds.2 (bump x).eventuallyEq_one
  exact ⟨s, fun p => by simpa using hs (mem_univ p)⟩

variable (S) in
/-- Finitely many points whose cut-off functions are equal to one on open sets that cover the
surface. -/
abbrev Centre : Type := {x : S // x ∈ (exists_centres S).choose}

omit [BorderedRiemannSurface S] in
/-- Near a point the cut-off function of a chart is one. -/
theorem exists_ball_subset (p₀ : S) : ∃ (x : Centre S) (r : ℝ), 0 < r ∧
    p₀ ∈ (extChartAt (𝓡∂ 2) x.1).source ∧ halfPlane ∩ ball (coord x.1 p₀) r ⊆ piece x.1 ∧
      ∀ q ∈ halfPlane ∩ ball (coord x.1 p₀) r, bump x.1 (param x.1 q) = 1 := by
  obtain ⟨x, hx, h1⟩ := (exists_centres S).choose_spec p₀
  have hp₀ : p₀ ∈ (extChartAt (𝓡∂ 2) x).source := by
    by_contra h
    simpa [bump_eq_zero h] using h1.self_of_nhds
  have h2 : Tendsto (param x) (𝓝[halfPlane] (coord x p₀)) (𝓝 p₀) := by
    have h := ((continuousOn_param x) _ (coord_mem hp₀)).mono_of_mem_nhdsWithin
      (region_mem_nhdsWithin (coord_mem hp₀))
    rwa [ContinuousWithinAt, param_coord hp₀] at h
  obtain ⟨r, hr, hrx⟩ := Metric.mem_nhdsWithin_iff.1 (inter_mem (h2 h1)
    (region_mem_nhdsWithin (coord_mem hp₀)))
  rw [inter_comm] at hrx
  exact ⟨⟨x, hx⟩, r, hr, hp₀, fun q hq => ⟨param x q, subset_tsupport _ (by
    rw [Function.mem_support, show bump x (param x q) = 1 from (hrx hq).1]
    exact one_ne_zero), coord_param (hrx hq).2⟩, fun q hq => (hrx hq).1⟩

variable {n : ℕ}

omit [CompactSpace S] in
/-- The values of a form on the coordinate field `∂ₛ`, cut off, are smooth. -/
theorem contMDiff_smul_apply_inward (x : S) (η : antilinearForms S n) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ fun p => bump x p • η.1 p (inward x p) :=
  (bump x).contMDiff_smul fun p hp => (contMDiffAt_apply_inward η.2
    (by rwa [extChartAt_source])).contMDiffWithinAt

/-- The values of a form on the coordinate field `∂ₛ`, cut off. -/
def component (x : S) : antilinearForms S n →ₗ[ℝ] C(S, Fin n → ℂ) where
  toFun η := ⟨fun p => bump x p • η.1 p (inward x p), (contMDiff_smul_apply_inward x η).continuous⟩
  map_add' η θ := by ext p; simp
  map_smul' c η := by ext1 p; exact smul_comm (bump x p) c (η.1 p (inward x p))

omit [CompactSpace S] in
theorem differentiableWithinAt_comp_param {w : S → F} (hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ, F) ∞ w) {x : S}
    {q : ℝ × ℝ} (hq : q ∈ region x) : DifferentiableWithinAt ℝ (w ∘ param x) halfPlane q :=
  (hasFDerivWithinAt_comp_param hq (hw.mdifferentiable (by simp) _)).differentiableWithinAt

/-- A function that is real on the boundary, as a continuous map. -/
def toMap : realFunctions S n →ₗ[ℝ] C(S, Fin n → ℂ) where
  toFun w := ⟨w.1, w.2.1.continuous⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The derivative of a function in coordinates, cut off. -/
def gradient (x : S) : realFunctions S n →ₗ[ℝ] C(S, ℝ × ℝ →L[ℝ] Fin n → ℂ) where
  toFun w := ⟨fun p => bump x p • fderivWithin ℝ (w.1 ∘ param x) halfPlane (coord x p),
    ((bump x).contMDiff_smul fun p hp => by
      rw [← extChartAt_source (𝓡∂ 2)] at hp
      exact (contMDiffAt_comp_coord (((contDiffOn_comp_param w.2.1 x _
        (coord_mem hp)).mono_of_mem_nhdsWithin (region_mem_nhdsWithin
          (coord_mem hp))).fderivWithin_right (m := ∞) uniqueDiffOn_halfPlane (by simp)
            (coord_mem_halfPlane x p)) hp).contMDiffWithinAt).continuous⟩
  map_add' w u := by
    ext1 p
    by_cases hp : p ∈ (extChartAt (𝓡∂ 2) x).source
    · refine (congrArg (bump x p • ·) (fderivWithin_add (uniqueDiffOn_halfPlane _
        (coord_mem_halfPlane x p)) (differentiableWithinAt_comp_param w.2.1 (coord_mem hp))
          (differentiableWithinAt_comp_param u.2.1 (coord_mem hp)))).trans (smul_add _ _ _)
    · have h0 : ∀ T : ℝ × ℝ →L[ℝ] Fin n → ℂ, bump x p • T = 0 := fun T => by
        rw [bump_eq_zero hp]
        exact zero_smul ℝ T
      exact (h0 _).trans ((congrArg₂ (· + ·) (h0 _) (h0 _)).trans (add_zero 0)).symm
  map_smul' c w := by
    ext1 p
    by_cases hp : p ∈ (extChartAt (𝓡∂ 2) x).source
    · refine (congrArg (bump x p • ·) (fderivWithin_const_smul (uniqueDiffOn_halfPlane _
        (coord_mem_halfPlane x p)) (differentiableWithinAt_comp_param w.2.1 (coord_mem hp))
          c)).trans (smul_comm _ _ _)
    · have h0 : ∀ T : ℝ × ℝ →L[ℝ] Fin n → ℂ, bump x p • T = 0 := fun T => by
        rw [bump_eq_zero hp]
        exact zero_smul ℝ T
      exact (h0 _).trans ((congrArg (c • ·) (h0 _)).trans
        (smul_zero (A := ℝ × ℝ →L[ℝ] Fin n → ℂ) c)).symm

variable (S n) in
/-- Families of functions with integrable fourth power in the charts. -/
abbrev FormData : Type :=
  ∀ x : Centre S, ChartSpace (Fin n → ℂ) x.1

variable (S n) in
/-- Functions with families of derivatives with integrable fourth power in the charts. -/
abbrev MapData : Type :=
  C(S, Fin n → ℂ) × ∀ x : Centre S, ChartSpace (ℝ × ℝ →L[ℝ] Fin n → ℂ) x.1

variable (S n) in
/-- The values of a form in the charts. -/
def formData : antilinearForms S n →ₗ[ℝ] FormData S n :=
  LinearMap.pi fun x => (pull x.1).toLinearMap ∘ₗ component x.1

variable (S n) in
/-- A function with its derivatives in the charts. -/
def mapData : realFunctions S n →ₗ[ℝ] MapData S n :=
  LinearMap.prod toMap (LinearMap.pi fun x => (pull x.1).toLinearMap ∘ₗ gradient x.1)

variable (S n) in
/-- The Banach space of antilinear forms with integrable fourth power. -/
def FormSpace : Type :=
  (LinearMap.range (formData S n)).topologicalClosure

variable (S n) in
/-- The Banach space of functions that are real on the boundary and have a derivative with
integrable fourth power. -/
def MapSpace : Type :=
  (LinearMap.range (mapData S n)).topologicalClosure

instance : NormedAddCommGroup (FormSpace S n) :=
  Submodule.normedAddCommGroup _

instance : NormedSpace ℝ (FormSpace S n) :=
  Submodule.normedSpace _

instance : CompleteSpace (FormSpace S n) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

instance : NormedAddCommGroup (MapSpace S n) :=
  Submodule.normedAddCommGroup _

instance : NormedSpace ℝ (MapSpace S n) :=
  Submodule.normedSpace _

instance : CompleteSpace (MapSpace S n) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

variable (S n) in
/-- The smooth forms as elements of the Banach space. -/
def ofForm : antilinearForms S n →ₗ[ℝ] FormSpace S n :=
  (formData S n).codRestrict _ fun f => subset_closure (mem_range_self f)

variable (S n) in
/-- The smooth functions as elements of the Banach space. -/
def ofMap : realFunctions S n →ₗ[ℝ] MapSpace S n :=
  (mapData S n).codRestrict _ fun w => subset_closure (mem_range_self w)

/-- The values of a form in a chart. -/
def chartForm (x : Centre S) : FormSpace S n →L[ℝ] ChartSpace (Fin n → ℂ) x.1 :=
  (ContinuousLinearMap.proj x).comp (Submodule.subtypeL _)

/-- The derivative of a function in a chart. -/
def chartGradient (x : Centre S) : MapSpace S n →L[ℝ] ChartSpace (ℝ × ℝ →L[ℝ] Fin n → ℂ) x.1 :=
  ((ContinuousLinearMap.proj x).comp (ContinuousLinearMap.snd ℝ _ _)).comp (Submodule.subtypeL _)

variable (S n) in
/-- The inclusion in the continuous functions. -/
def inclusion : MapSpace S n →L[ℝ] C(S, Fin n → ℂ) :=
  (ContinuousLinearMap.fst ℝ _ _).comp (Submodule.subtypeL _)

variable (S n) in
theorem denseRange_ofForm : DenseRange (ofForm S n) := fun f =>
  closure_subtype.2 (closure_mono (by
    rintro _ ⟨g, rfl⟩
    exact ⟨_, mem_range_self g, rfl⟩) f.2)

variable (S n) in
theorem denseRange_ofMap : DenseRange (ofMap S n) := fun u =>
  closure_subtype.2 (closure_mono (by
    rintro _ ⟨w, rfl⟩
    exact ⟨_, mem_range_self w, rfl⟩) u.2)

theorem chartForm_ofForm (x : Centre S) (f : antilinearForms S n) :
    chartForm x (ofForm S n f) = pull x.1 (component x.1 f) := rfl

theorem chartGradient_ofMap (x : Centre S) (w : realFunctions S n) :
    chartGradient x (ofMap S n w) = pull x.1 (gradient x.1 w) := rfl

theorem inclusion_ofMap (w : realFunctions S n) : inclusion S n (ofMap S n w) = toMap w := rfl

/-- **A form is determined by its class.** -/
theorem ofForm_injective : Function.Injective (ofForm S n) := fun η θ h => by
  refine Subtype.ext (funext fun p => ?_)
  obtain ⟨x, r, hr, hp, hpr, h1⟩ := exists_ball_subset p
  have h2 : bump x.1 p = 1 := by
    rw [← param_coord hp]
    exact h1 _ ⟨coord_mem_halfPlane x.1 p, mem_ball_self hr⟩
  have h3 : pull x.1 (component x.1 η - component x.1 θ) = 0 := by
    rw [map_sub, ← chartForm_ofForm, ← chartForm_ofForm, h, sub_self]
  have h4 : bump x.1 p • η.1 p (inward x.1 p) - bump x.1 p • θ.1 p (inward x.1 p) = 0 :=
    eq_zero_of_pull_eq_zero h3 hp hr hpr
  rw [h2, one_smul, one_smul] at h4
  exact eq_of_apply_inward hp (η.2.2 p) (θ.2.2 p) (sub_eq_zero.1 h4)

theorem norm_form_le {f : FormSpace S n} {M : ℝ} (hM : 0 ≤ M) (h : ∀ x, ‖chartForm x f‖ ≤ M) :
    ‖f‖ ≤ M :=
  (pi_norm_le_iff_of_nonneg hM).2 h

theorem norm_chartForm_le (x : Centre S) (f : FormSpace S n) : ‖chartForm x f‖ ≤ ‖f‖ :=
  norm_le_pi_norm f.1 x

theorem norm_map_le {u : MapSpace S n} {M : ℝ} (hM : ‖inclusion S n u‖ ≤ M)
    (h : ∀ x, ‖chartGradient x u‖ ≤ M) : ‖u‖ ≤ M :=
  norm_prod_le_iff.2 ⟨hM, (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hM)).2 h⟩

theorem norm_inclusion_le (u : MapSpace S n) : ‖inclusion S n u‖ ≤ ‖u‖ :=
  norm_fst_le u.1

theorem norm_chartGradient_le (x : Centre S) (u : MapSpace S n) : ‖chartGradient x u‖ ≤ ‖u‖ :=
  (norm_le_pi_norm u.1.2 x).trans (norm_snd_le u.1)

end BareCurves

end
