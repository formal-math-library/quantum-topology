/-
The frames of values of a cover of the source.
-/
import Canon.Lemmas.BorderedFloer.CurveBootstrap.EndDecay
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.ModelFredholm
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.Readings
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.ValueFactor

/-!
# Frames of values

Let `L` be the changes of frame of sections and `K` fields of complex structures of the fibre
that they carry into each other.  The values of the equations of two charts then change by
`L (Re c - Im c · K)`, with `c` the derivative of the change of the coordinates: a frame again,
covariant for the leading coefficients `K`.

## Main definitions

* `BorderedFloer.Strips.SourceCover.changeDeriv`: the derivative of a change of coordinates.
* `BorderedFloer.Strips.SourceCover.IsFibreStructure`: the fields.
* `BorderedFloer.Strips.SourceCover.valueFrame`: the frames of values.

## Main results

* `BorderedFloer.Strips.SourceCover.isFrame_valueFrame`,
  `BorderedFloer.Strips.SourceCover.isCovariant_valueFrame`.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis StripCover

noncomputable section

namespace BorderedFloer.Strips

/-- The linear maps of the fibre. -/
private abbrev Fib := (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {r : ℝ}

namespace SourceCover

variable (C : SourceCover H u v Pm Pp E r)

/-- The derivative at a point of the change from the coordinate `i` to the coordinate `j`. -/
def changeDeriv (i j : Fin C.size) (q : X) : ℂ :=
  deriv (C.chartChange i j) ((C.chart i).toFun q)

/-- A chart changes to itself with derivative one. -/
@[simp]
theorem changeDeriv_self (i : Fin C.size) (q : X) : C.changeDeriv i i q = 1 := by
  rw [changeDeriv, C.chartChange_self]
  exact deriv_id _

/-- The change of coordinates is differentiable at a common point. -/
theorem hasDerivAt_chartChange {i j : Fin C.size} {q : X} (hi : q ∈ (C.chart i).source)
    (hj : q ∈ (C.chart j).source) :
    HasDerivAt (C.chartChange i j) (C.changeDeriv i j q) ((C.chart i).toFun q) :=
  ((C.chartChange_spec i j).1.differentiableAt ((C.chartChange i j).open_source.mem_nhds
    ((C.chartChange_spec i j).2.2.1 q ⟨hi, hj⟩).1)).hasDerivAt

/-- **The chain rule of the changes.** -/
theorem changeDeriv_mul {i j l : Fin C.size} {q : X} (hi : q ∈ (C.chart i).source)
    (hj : q ∈ (C.chart j).source) (hl : q ∈ (C.chart l).source) :
    C.changeDeriv i j q * C.changeDeriv j l q = C.changeDeriv i l q := by
  set z := (C.chart i).toFun q
  have hzs : z ∈ closedStrip := ((C.chart i).mem_region hi).2
  have hzj : C.chartChange i j z = (C.chart j).toFun q :=
    ((C.chartChange_spec i j).2.2.1 q ⟨hi, hj⟩).2
  have h1 := (C.hasDerivAt_chartChange hi hl).hasDerivWithinAt (s := closedStrip)
  have h3 := C.hasDerivAt_chartChange hj hl
  rw [← hzj] at h3
  have h2 := (h3.comp z (C.hasDerivAt_chartChange hi hj)).hasDerivWithinAt (s := closedStrip)
  have hev : C.chartChange i l =ᶠ[𝓝[closedStrip] z] C.chartChange j l ∘ C.chartChange i j := by
    have hreg : ∀ᶠ w in 𝓝[closedStrip] z, w ∈ (C.chart i).target := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        ((C.chart i).open_region.mem_nhds ((C.chart i).mem_region hi).1)] with w hw hwr
      exact (C.chart i).target_eq.symm.subset ⟨hwr, hw⟩
    have hin : ∀ᶠ w in 𝓝[(C.chart i).target] z,
        (C.chart i).invFun w ∈ (C.chart j).source ∩ (C.chart l).source := by
      refine ((C.chart i).continuousOn_invFun z ((C.chart i).map_source' hi)).eventually
        (p := fun p => p ∈ (C.chart j).source ∩ (C.chart l).source) ?_
      rw [(C.chart i).left_inv' hi]
      exact ((C.chart j).open_source.inter (C.chart l).open_source).mem_nhds ⟨hj, hl⟩
    filter_upwards [hreg, hin.filter_mono (le_inf inf_le_left (le_principal_iff.2 hreg))] with
      w hw hw'
    set p := (C.chart i).invFun w
    have hp : p ∈ (C.chart i).source := (C.chart i).map_target' hw
    rw [Function.comp_apply, ← (C.chart i).right_inv' hw,
      ((C.chartChange_spec i l).2.2.1 p ⟨hp, hw'.2⟩).2,
      ((C.chartChange_spec i j).2.2.1 p ⟨hp, hw'.1⟩).2,
      ((C.chartChange_spec j l).2.2.1 p ⟨hw'.1, hw'.2⟩).2]
  have huniq : UniqueDiffWithinAt ℂ closedStrip z := by
    refine (UniqueDiffOn.uniqueDiffWithinAt ?_ hzs).mono_field (𝕜 := ℝ)
    refine uniqueDiffOn_convex ((convex_Icc (0 : ℝ) 1).linear_preimage Complex.reLm) ⟨1 / 2, ?_⟩
    exact mem_interior.2 ⟨{w | 0 < w.re ∧ w.re < 1}, fun w hw => ⟨hw.1.le, hw.2.le⟩,
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const), by norm_num⟩
  rw [mul_comm]
  exact huniq.eq_deriv _ (h2.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin hzs)) h1

/-- The derivative of a change does not vanish. -/
theorem changeDeriv_ne_zero {i j : Fin C.size} {q : X} (hi : q ∈ (C.chart i).source)
    (hj : q ∈ (C.chart j).source) : C.changeDeriv i j q ≠ 0 := fun h => by
  simpa [h] using C.changeDeriv_mul hi hj hi

/-- At the boundary two charts are the projection, so their change has derivative one. -/
theorem changeDeriv_eq_one {i j : Fin C.size} {q : X} (hi : q ∈ (C.chart i).source)
    (hj : q ∈ (C.chart j).source) (hb : q ∈ (𝓡∂ 2).boundary X) : C.changeDeriv i j q = 1 := by
  rcases eq_or_ne i j with rfl | hij
  · exact C.changeDeriv_self i q
  have hkind : ∀ {l : Fin C.size}, q ∈ (C.chart l).source →
      EqOn (C.chart l).toFun v (C.chart l).source := fun {l} hl =>
    (C.chart l).kind.resolve_right fun h =>
      ((C.chart l).mem_boundary_iff q hl).1 hb (h ((C.chart l).mem_region hl).1)
  have hid : EqOn (C.chartChange i j) id (C.chartChange i j).source := by
    rw [chartChange, if_neg hij]
    exact ((C.chart i).exists_change (C.chart j)).choose_spec.2.2.2.2.2 (hkind hi) (hkind hj)
  have hev : (C.chartChange i j : ℂ → ℂ) =ᶠ[𝓝 ((C.chart i).toFun q)] id :=
    hid.eventuallyEq_of_mem ((C.chartChange i j).open_source.mem_nhds
      ((C.chartChange_spec i j).2.2.1 q ⟨hi, hj⟩).1)
  rw [changeDeriv, hev.deriv_eq, deriv_id]

/-- Complex structures of the fibre that the changes of frame carry into each other. -/
structure IsFibreStructure (L : Fin C.size → Fin C.size → X → Fib)
    (K : Fin C.size → X → Fib) : Prop where
  /-- They square to minus one. -/
  sq : ∀ i, ∀ q ∈ (C.chart i).source \ E, ∀ w, K i q (K i q w) = -w
  /-- The changes carry them into each other. -/
  intertwine : ∀ i j, i ≠ j → ∀ q ∈ ((C.chart i).source ∩ (C.chart j).source) \ E, ∀ w,
    K i q (L i j q w) = L i j q (K j q w)
  /-- They are smooth off east infinity. -/
  smooth : ∀ i, ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, Fib) ∞ (K i) ((C.chart i).source \ E)

/-- The change of values: the change of frame after `Re c - Im c · K`. -/
def valueFrame (L : Fin C.size → Fin C.size → X → Fib) (K : Fin C.size → X → Fib)
    (i j : Fin C.size) (q : X) : Fib :=
  if i = j then ContinuousLinearMap.id ℝ _ else (L i j q).comp
    ((C.changeDeriv i j q).re • ContinuousLinearMap.id ℝ _ - (C.changeDeriv i j q).im • K j q)

variable {C} {L : Fin C.size → Fin C.size → X → Fib} {K : Fin C.size → X → Fib}

/-- The change of values in formulas. -/
theorem valueFrame_apply (hL : C.IsFrame L) {i j : Fin C.size} {q : X}
    (hi : q ∈ (C.chart i).source) (w : Fin 1 → ℂ) :
    C.valueFrame L K i j q w =
      L i j q ((C.changeDeriv i j q).re • w - (C.changeDeriv i j q).im • K j q w) := by
  rcases eq_or_ne i j with rfl | hij
  · simp [valueFrame, hL.self i q hi]
  · simp [valueFrame, if_neg hij]

/-- **The changes of values are a frame.** -/
theorem isFrame_valueFrame (hv : IsStripMap v Pm Pp) (hL : C.IsFrame L)
    (hK : C.IsFibreStructure L K) : C.IsFrame (C.valueFrame L K) := by
  refine ⟨fun i q _ => if_pos rfl, fun a b c q hq => ?_, fun a b => ?_,
    fun a b q hq hb w hw => ?_⟩
  · obtain ⟨⟨⟨ha, hb⟩, hc⟩, hE⟩ := hq
    refine ContinuousLinearMap.ext fun w => ?_
    have hi : ∀ y, K b q (L b c q y) = L b c q (K c q y) := fun y => by
      rcases eq_or_ne b c with rfl | hbc
      · simp [hL.self b q hb]
      · exact hK.intertwine b c hbc q ⟨⟨hb, hc⟩, hE⟩ y
    have hcomp : ∀ y, L a b q (L b c q y) = L a c q y := fun y =>
      congrArg (fun M : Fib => M y) (hL.comp a b c q ⟨⟨⟨ha, hb⟩, hc⟩, hE⟩)
    rw [ContinuousLinearMap.comp_apply, valueFrame_apply hL ha, valueFrame_apply hL hb,
      valueFrame_apply hL ha, ← C.changeDeriv_mul ha hb hc]
    simp only [map_sub, map_smul, hi, hcomp, hK.sq c q ⟨hc, hE⟩, smul_sub, smul_smul, smul_neg,
      Complex.mul_re, Complex.mul_im, map_neg]
    module
  · rcases eq_or_ne a b with rfl | hab
    · exact contMDiffOn_const.congr fun q _ => if_pos rfl
    have hd : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (C.changeDeriv a b)
        (((C.chart a).source ∩ (C.chart b).source) \ E) := by
      have h1 : ContDiffOn ℝ ∞ (deriv (C.chartChange a b)) (C.chartChange a b).source :=
        (((C.chartChange_spec a b).1.deriv (C.chartChange a b).open_source).contDiffOn
          (C.chartChange a b).open_source).restrict_scalars ℝ
      exact (contMDiffOn_iff_contDiffOn.2 h1).comp ((contMDiffOn_stripChart hv (C.chart a)
        (C.disjoint_source a)).mono fun q hq => hq.1.1)
        fun q hq => ((C.chartChange_spec a b).2.2.1 q hq.1).1
    refine ((hL.smooth a b).clm_comp
      ((((Complex.reCLM.contDiff (n := ∞)).contMDiff.comp_contMDiffOn hd).smul
      (contMDiffOn_const (c := ContinuousLinearMap.id ℝ (Fin 1 → ℂ)))).sub
        (((Complex.imCLM.contDiff (n := ∞)).contMDiff.comp_contMDiffOn hd).smul
      ((hK.smooth b).mono fun q hq => ⟨hq.1.2, hq.2⟩)))).congr fun q _ => ?_
    simp [valueFrame, if_neg hab]
  · rw [valueFrame_apply hL hq.1.1, C.changeDeriv_eq_one hq.1.1 hq.1.2 hb]
    simpa using hL.real a b q hq hb w hw

/-- **The frames are covariant for leading coefficients that are the fields** on the supports of
the plateaus. -/
theorem isCovariant_valueFrame (hL : C.IsFrame L) (hK : C.IsFibreStructure L K)
    {J : Fin C.size → ℝ × ℝ → Fib}
    (hJ : ∀ i, ∀ q ∈ (C.chart i).source \ E, q ∈ tsupport (C.plateau i) →
      J i (Complex.equivRealProdCLM ((C.chart i).toFun q)) = K i q) :
    C.IsCovariant L (C.valueFrame L K) J := by
  intro i j hij q hq _ hpi hpj a b
  rw [hJ i q ⟨hq.1.1, hq.2⟩ hpi, hJ j q ⟨hq.1.2, hq.2⟩ hpj, valueFrame_apply hL hq.1.1,
    hK.intertwine i j hij q hq, ← map_add]
  change L i j q ((C.changeDeriv i j q).re • a + (C.changeDeriv i j q).im • b +
      K j q ((-(C.changeDeriv i j q).im) • a + (C.changeDeriv i j q).re • b)) = _
  congr 1
  simp only [map_add, map_smul, hK.sq j q ⟨hq.1.2, hq.2⟩]
  module

end SourceCover

end BorderedFloer.Strips
