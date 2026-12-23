/-
Closed one-forms and the maps to the circle that they integrate to.
-/
import Canon.Lemmas.Manifold.CircleLattice.Angle
import Canon.Lemmas.Manifold.LocalCohomology.Contraction
import Canon.Lemmas.Manifold.LocalCohomology.DiagonalNeighbourhood
import Canon.Lemmas.Manifold.MFDerivZero

/-!
# Maps to the circle with a given differential

A closed one-form has a smooth primitive near every point.  A map to the circle is an integral of
the form when it is a constant times `exp (2 π i f)` near every point, for a primitive `f`; it then
turns along a curve by the integral of the form.

## Main results

* `Checks.FibredForm.exists_isPrimitiveAt`: the Poincaré lemma.
* `Checks.FibredForm.IsIntegral.apply_eq`: the change along a curve.
* `Checks.FibredForm.isIntegral_angularForm`: a smooth map is an integral of its angular form.
-/

open Set Filter Topology
open scoped Manifold ContDiff Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace Checks.FibredForm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ} {c : ℝ → M}

variable (I η) in
/-- The function `f` is smooth near `x` with the form as its differential. -/
def IsPrimitiveAt (f : M → ℝ) (x : M) : Prop :=
  ∀ᶠ y in 𝓝 x, ContMDiffAt I 𝓘(ℝ) ∞ f y ∧ ∀ v, η y ![v] = mvfderiv I f y v

/-- The Poincaré lemma, at boundary points too. -/
theorem exists_isPrimitiveAt (hs : Manifold.IsSmoothForm I η) (hd : Manifold.extDeriv I η = 0)
    (x : M) : ∃ f, IsPrimitiveAt I η f x := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin (I := I) x)
  have hη : η ∈ Manifold.LocalCohomology.cocyclesOn (I := I)
      Manifold.LocalCohomology.unrestricted
      ((extChartAt I x).source ∩ extChartAt I x ⁻¹' Metric.ball (extChartAt I x x) r) 1 :=
    ⟨Manifold.LocalCohomology.IsSmoothForm.mem_smoothFormsOn_unrestricted hs _,
      fun y _ => congrFun hd y⟩
  have key := Manifold.LocalCohomology.exists_primitive_of_convex Metric.isOpen_ball
    (convex_ball _ _) hball hη (p := extChartAt I x x)
    ⟨Metric.mem_ball_self hr, mem_range_self _⟩
  set σ := Manifold.LocalCohomology.chartForm I x (ConvexPrimitive.conePrimitive (extChartAt I x x)
    (Manifold.formInChartB I x η))
  let f : M → ℝ := fun y => σ y ![]
  have hσf : σ = fun y =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) (f y) := by
    funext y
    ext v
    exact congrArg (σ y) (funext fun i => i.elim0)
  refine ⟨f, ?_⟩
  filter_upwards [extChartAt_source_mem_nhds (I := I) x,
    (continuousAt_extChartAt (I := I) x).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)]
    with y hy hy'
  obtain ⟨h, hdy⟩ := key y ⟨hy, hy'⟩
  have hf : ContMDiffAt I 𝓘(ℝ) ∞ f y := by
    rw [hσf, Manifold.formInChart_constOfIsEmpty] at h
    have h1 := ((ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)).symm.contDiff
      (n := ∞)).comp_contDiffWithinAt h
    rw [contMDiffAt_iff_source]
    exact contMDiffWithinAt_iff_contDiffWithinAt.2 (by simpa [Function.comp_def] using h1)
  refine ⟨hf, fun v => ?_⟩
  rw [← hdy, hσf]
  exact Manifold.extDeriv_constOfIsEmpty_apply f y (hf.mdifferentiableAt (by simp)) v

/-- Two primitives differ by a constant near the point. -/
theorem IsPrimitiveAt.eventually_sub_eq {f f' : M → ℝ} {x : M} (h : IsPrimitiveAt I η f x)
    (h' : IsPrimitiveAt I η f' x) : ∀ᶠ y in 𝓝 x, f y - f x = f' y - f' x := by
  obtain ⟨U, hU, hUo, hx⟩ := eventually_nhds_iff.1 (h.and h')
  have hd : ∀ y ∈ U, MDifferentiableAt I 𝓘(ℝ) f y ∧ MDifferentiableAt I 𝓘(ℝ) f' y := fun y hy =>
    ⟨(hU y hy).1.1.mdifferentiableAt (by simp), (hU y hy).2.1.mdifferentiableAt (by simp)⟩
  have hz : ∀ y ∈ U, mfderiv I 𝓘(ℝ) (fun y => f y - f' y) y = 0 := fun y hy => by
    refine (((hd y hy).1.hasMFDerivAt.sub (hd y hy).2.hasMFDerivAt).mfderiv).trans
      (sub_eq_zero.2 (ContinuousLinearMap.ext fun v => ?_))
    exact ((hU y hy).1.2 v).symm.trans ((hU y hy).2.2 v)
  filter_upwards [Manifold.eventually_eq_of_mfderiv_eq_zero hUo
    (fun y hy => (hd y hy).1.sub (hd y hy).2) hz hx] with y hy
  have hy' : f y - f' y = f x - f' x := hy
  linarith

variable (I η) in
/-- The value of the form on the velocity of a curve. -/
def speed (c : ℝ → M) (t : ℝ) : ℝ := η (c t) ![mfderiv 𝓘(ℝ) I c t (1 : ℝ)]

omit [IsManifold I ∞ M] in
/-- A primitive changes along a curve at the speed of the curve. -/
theorem hasDerivAt_comp {f : M → ℝ} (hc : ContMDiff 𝓘(ℝ) I ∞ c) {t : ℝ}
    (h : ContMDiffAt I 𝓘(ℝ) ∞ f (c t) ∧ ∀ v, η (c t) ![v] = mvfderiv I f (c t) v) :
    HasDerivAt (f ∘ c) (speed I η c t) t := by
  have h1 : DifferentiableAt ℝ (f ∘ c) t :=
    ((h.1.comp t (hc t)).contDiffAt).differentiableAt (by simp)
  have h2 := mvfderiv_comp_apply t (h.1.mdifferentiableAt (by simp))
    ((hc t).mdifferentiableAt (by simp)) (1 : ℝ)
  have h3 : speed I η c t = deriv (f ∘ c) t := by
    rw [speed, h.2, ← h2]
    show (show ℝ →L[ℝ] ℝ from mfderiv 𝓘(ℝ) 𝓘(ℝ) (f ∘ c) t) 1 = _
    rw [mfderiv_eq_fderiv]
    exact fderiv_apply_one_eq_deriv
  rw [h3]
  exact h1.hasDerivAt

omit [IsManifold I ∞ M] in
/-- The speed of a smooth curve is continuous. -/
theorem continuous_speed (hη : ∀ x, ∃ f, IsPrimitiveAt I η f x) (hc : ContMDiff 𝓘(ℝ) I ∞ c) :
    Continuous (speed I η c) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  obtain ⟨f, hf⟩ := hη (c t)
  have h := (hc.continuous.continuousAt (x := t)).eventually hf
  have h1 : ContDiffAt ℝ ∞ (f ∘ c) t := (h.self_of_nhds.1.comp t (hc t)).contDiffAt
  have h2 : ContinuousAt (fun s => fderiv ℝ (f ∘ c) s 1) t :=
    (h1.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const
  exact h2.congr (h.mono fun s hs => (hasDerivAt_comp hc hs).deriv)

omit [IsManifold I ∞ M] in
/-- The integral of the speed is the change of a primitive. -/
theorem eventually_integral_eq (hη : ∀ x, ∃ f, IsPrimitiveAt I η f x)
    (hc : ContMDiff 𝓘(ℝ) I ∞ c) {f : M → ℝ} {t : ℝ} (hf : IsPrimitiveAt I η f (c t)) :
    ∀ᶠ s in 𝓝 t, ∫ u in (0 : ℝ)..s, speed I η c u =
      (∫ u in (0 : ℝ)..t, speed I η c u) + (f (c s) - f (c t)) := by
  have hint := fun a b =>
    (continuous_speed hη hc).intervalIntegrable (μ := MeasureTheory.volume) a b
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hc.continuous.continuousAt (x := t)).eventually hf)
  filter_upwards [Metric.ball_mem_nhds t hr] with s hs
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f ∘ c) (a := t) (b := s)
    (fun u hu => hasDerivAt_comp hc (hball u
      ((convex_ball t r).ordConnected.uIcc_subset (Metric.mem_ball_self hr) hs hu))) (hint t s)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 t) (hint t s), h]
  rfl

variable (I η) in
/-- Near every point the map to the circle is a constant times `exp (2 π i f)`, for a primitive
`f` of the form. -/
def IsIntegral (g : M → Circle) : Prop :=
  ∀ x, ∃ f, IsPrimitiveAt I η f x ∧ ∀ᶠ y in 𝓝 x, g y = g x * Circle.exp (2 * π * (f y - f x))

namespace IsIntegral

variable {g : M → Circle}

omit [IsManifold I ∞ M] in
/-- Such a map is smooth. -/
theorem contMDiff (hg : IsIntegral I η g) : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ) := by
  intro x
  obtain ⟨f, hf, hgf⟩ := hg x
  have h2 : ContDiff ℝ ∞ fun r : ℝ => (g x * Circle.exp (2 * π * (r - f x)) : ℂ) := by
    simp only [Circle.coe_exp]
    exact contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul contDiff_const).cexp
  exact (h2.comp_contMDiffAt hf.self_of_nhds.1).congr_of_eventuallyEq
    (hgf.mono fun y hy => by simp only [hy, Circle.coe_mul]; rfl)

omit [IsManifold I ∞ M] in
/-- Along a smooth curve the map turns by the integral of the form. -/
theorem apply_eq (hg : IsIntegral I η g) (hc : ContMDiff 𝓘(ℝ) I ∞ c) (t : ℝ) :
    g (c t) = g (c 0) * Circle.exp (2 * π * ∫ u in (0 : ℝ)..t, speed I η c u) := by
  have hη : ∀ x, ∃ f, IsPrimitiveAt I η f x := fun x => (hg x).imp fun f hf => hf.1
  have hloc : IsLocallyConstant fun t =>
      g (c t) * (Circle.exp (2 * π * ∫ u in (0 : ℝ)..t, speed I η c u))⁻¹ := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
    obtain ⟨f, hf, hgf⟩ := hg (c t)
    filter_upwards [eventually_integral_eq hη hc hf,
      (hc.continuous.continuousAt (x := t)).eventually hgf] with s hs hs'
    rw [hs, hs', mul_add, Circle.exp_add, mul_inv_rev, mul_assoc, mul_inv_cancel_left]
  have h := hloc.apply_eq_of_preconnectedSpace t 0
  simp only [intervalIntegral.integral_same, mul_zero, Circle.exp_zero, inv_one, mul_one] at h
  exact mul_inv_eq_iff_eq_mul.1 h

end IsIntegral

omit [IsManifold I ∞ M] in
/-- A smooth map to the circle is such a map for its angular form. -/
theorem isIntegral_angularForm {g : M → Circle}
    (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y => (g y : ℂ)) :
    IsIntegral I (Manifold.angularForm I fun y => (g y : ℂ)) g := fun x => by
  obtain ⟨f, V, hV, hx, hf, hexp, hd⟩ :=
    CircleLattice.exists_angle hg (fun y => Circle.norm_coe _) x
  refine ⟨f, eventually_of_mem (hV.mem_nhds hx) fun y hy => ⟨hf y hy, hd y hy⟩,
    Eventually.of_forall fun y => Circle.ext ?_⟩
  have h : ∀ t : ℝ, CircleLattice.turn t = Circle.exp (2 * π * t) := fun t => by
    rw [CircleLattice.turn, Circle.coe_exp]
    push_cast
    rfl
  rw [Circle.coe_mul, hexp, hexp, h, h, ← Circle.coe_mul, ← Circle.exp_add]
  congr 2
  ring

end Checks.FibredForm
