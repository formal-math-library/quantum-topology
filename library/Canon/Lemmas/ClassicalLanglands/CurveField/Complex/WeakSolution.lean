/-
Weak solutions of divisors on a Riemann surface.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Forms
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.FormOrder
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Data.Finsupp.SMul

/-!
# Weak solutions of divisors

A weak solution of a divisor `D` on a Riemann surface is a function `f` that is, next to each
point, a power of the coordinate with exponent given by `D` times a smooth function `g` without
zero, together with the smooth form `σ` of type `(0, 1)` equal to `∂̄g / g`.  Weak solutions
multiply, may be changed by `exp` of a smooth function, and those with `σ = 0` are the
meromorphic functions with divisor `D`.

## Main definitions

* `CurveField.Complex.IsWeakSolution D f σ`.

## Main results

* `IsWeakSolution.mul`, `IsWeakSolution.inv`, `IsWeakSolution.exp_smul`.
* `IsWeakSolution.meromorphicOn`, `isWeakSolution_of_meromorphicOn`.
* `IsWeakSolution.exists_unit`, `IsWeakSolution.exists_unit_eq`: a weak solution of zero is a smooth
  function without zero.
-/

open Set Filter StableMappingClass.Moduli RiemannSurface
open scoped Topology ContDiff Manifold ComplexConjugate

noncomputable section

namespace CurveField.Complex

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- Next to `z₀` the function `F` of the plane is `(z - z₀) ^ n` times a smooth function without
zero whose logarithmic `∂̄` is `s`. -/
def IsLocalSolution (n : ℤ) (F s : ℂ → ℂ) (z₀ : ℂ) : Prop :=
  ∃ g : ℂ → ℂ, g z₀ ≠ 0 ∧ ContDiffAt ℝ ∞ g z₀ ∧ (∀ᶠ z in 𝓝 z₀, wirtingerBar g z = s z * g z) ∧
    ∀ᶠ z in 𝓝[≠] z₀, F z = (z - z₀) ^ n * g z

/-- A weak solution of a divisor with its logarithmic `∂̄`. -/
structure IsWeakSolution (D : X →₀ ℤ) (f : X → ℂ) (σ : atlas ℂ X → ℂ → ℂ) : Prop where
  /-- The logarithmic `∂̄` is a smooth form of type `(0, 1)`. -/
  mem : σ ∈ zeroOneForms X
  /-- The local form in the chart at each point. -/
  isLocal : ∀ p : X, IsLocalSolution (D p) (f ∘ (chartAt ℂ p).symm) (σ (chartMem p)) (chartAt ℂ p p)

/-- Smooth functions on the plane are differentiable near a point. -/
theorem eventually_differentiableAt {g : ℂ → ℂ} {z₀ : ℂ} (h : ContDiffAt ℝ ∞ g z₀) :
    ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ g z := by
  filter_upwards [(h.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)] with z hz
  exact hz.differentiableAt (by simp)

/-- The `∂̄` of an inverse. -/
theorem wirtingerBar_inv {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℝ g z) (h0 : g z ≠ 0) :
    wirtingerBar g⁻¹ z = -wirtingerBar g z / g z ^ 2 := by
  have h := (wirtinger_mul hg (hg.inv h0)).2
  have h1 : (g * g⁻¹) =ᶠ[𝓝 z] fun _ => 1 := by
    filter_upwards [hg.continuousAt.eventually_ne h0] with w hw
    simp [hw]
  simp only [show (fun w => g w * g⁻¹ w) = g * g⁻¹ from rfl] at h
  rw [(wirtinger_congr h1).2, (wirtinger_of_differentiableAt (differentiableAt_const _)).2] at h
  rw [Pi.inv_apply] at h
  field_simp at h ⊢
  linear_combination -h

/-- Local solutions multiply. -/
theorem IsLocalSolution.mul {n m : ℤ} {F G s t : ℂ → ℂ} {z₀ : ℂ}
    (h : IsLocalSolution n F s z₀) (h' : IsLocalSolution m G t z₀) :
    IsLocalSolution (n + m) (F * G) (s + t) z₀ := by
  obtain ⟨g, hg0, hgs, hgb, hgF⟩ := h
  obtain ⟨g', hg0', hgs', hgb', hgG⟩ := h'
  refine ⟨g * g', mul_ne_zero hg0 hg0', hgs.mul hgs', ?_, ?_⟩
  · filter_upwards [hgb, hgb', eventually_differentiableAt hgs,
      eventually_differentiableAt hgs'] with z h1 h2 h3 h4
    rw [show (g * g') = fun w => g w * g' w from rfl, (wirtinger_mul h3 h4).2, h1, h2]
    simp only [Pi.add_apply]
    ring
  · filter_upwards [hgF, hgG, self_mem_nhdsWithin] with z h1 h2 h3
    rw [Pi.mul_apply, h1, h2, zpow_add₀ (sub_ne_zero.2 h3), Pi.mul_apply]
    ring

/-- Local solutions invert. -/
theorem IsLocalSolution.inv {n : ℤ} {F s : ℂ → ℂ} {z₀ : ℂ} (h : IsLocalSolution n F s z₀) :
    IsLocalSolution (-n) F⁻¹ (-s) z₀ := by
  obtain ⟨g, hg0, hgs, hgb, hgF⟩ := h
  refine ⟨g⁻¹, inv_ne_zero hg0, hgs.inv hg0, ?_, ?_⟩
  · filter_upwards [hgb, eventually_differentiableAt hgs,
      hgs.continuousAt.eventually_ne hg0] with z h1 h2 h3
    rw [wirtingerBar_inv h2 h3, h1, Pi.neg_apply, Pi.inv_apply]
    field_simp
  · filter_upwards [hgF] with z h1
    rw [Pi.inv_apply, h1, Pi.inv_apply, mul_inv, ← zpow_neg]

/-- A local solution is read in another holomorphic coordinate. -/
theorem IsLocalSolution.comp {n : ℤ} {F F' s s' T : ℂ → ℂ} {w₀ : ℂ}
    (h : IsLocalSolution n F s (T w₀)) (hT : AnalyticAt ℂ T w₀) (hT' : deriv T w₀ ≠ 0)
    (hF : ∀ᶠ w in 𝓝[≠] w₀, F' w = F (T w))
    (hs : ∀ᶠ w in 𝓝 w₀, s' w = s (T w) * conj (deriv T w)) :
    IsLocalSolution n F' s' w₀ := by
  obtain ⟨g, hg0, hgs, hgb, hgF⟩ := h
  have hd : AnalyticAt ℂ (dslope T w₀) w₀ := by
    obtain ⟨p, hp⟩ := hT
    exact ⟨_, hp.has_fpower_series_dslope_fslope⟩
  have hd0 : dslope T w₀ w₀ ≠ 0 := by rwa [dslope_same]
  have hq : AnalyticAt ℂ (fun w => dslope T w₀ w ^ n) w₀ := hd.fun_zpow hd0
  have hTc : Tendsto T (𝓝 w₀) (𝓝 (T w₀)) := hT.continuousAt
  have hTne : Tendsto T (𝓝[≠] w₀) (𝓝[≠] (T w₀)) :=
    tendsto_nhdsWithin_iff.2 ⟨hTc.mono_left nhdsWithin_le_nhds, by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hd.continuousAt.eventually_ne hd0),
        self_mem_nhdsWithin] with w h1 h2
      intro he
      refine h1 ?_
      rw [dslope_of_ne _ h2, slope_def_field, he, sub_self, zero_div]⟩
  refine ⟨fun w => dslope T w₀ w ^ n * g (T w), mul_ne_zero (zpow_ne_zero _ hd0) hg0,
    (hq.contDiffAt.restrict_scalars ℝ).mul (hgs.comp w₀ (hT.contDiffAt.restrict_scalars ℝ)),
    ?_, ?_⟩
  · filter_upwards [hTc.eventually hgb, hTc.eventually (eventually_differentiableAt hgs),
      hq.eventually_analyticAt, hT.eventually_analyticAt, hs] with w h1 h2 h3 h4 h5
    have h6 : DifferentiableAt ℝ (fun y => g (T y)) w :=
      h2.comp w (h4.differentiableAt.restrictScalars ℝ)
    rw [(wirtinger_mul (h3.differentiableAt.restrictScalars ℝ) h6).2,
      (wirtinger_of_differentiableAt h3.differentiableAt).2,
      show (fun y => g (T y)) = g ∘ T from rfl,
      (wirtinger_comp_holomorphic h2 h4.differentiableAt).2, h1, h5]
    ring
  · filter_upwards [hTne.eventually hgF, hF, self_mem_nhdsWithin] with w h1 h2 h3
    have h4 : T w - T w₀ = (w - w₀) * dslope T w₀ w := by
      rw [← smul_eq_mul, sub_smul_dslope]
    rw [h2, h1, h4, mul_zpow]
    ring

variable {D D' : X →₀ ℤ} {f f' : X → ℂ} {σ σ' : atlas ℂ X → ℂ → ℂ}

/-- The local form holds in any chart about the point. -/
theorem isLocalSolution_chartAt [RiemannSurface X] (hσ : σ ∈ zeroOneForms X) {n : ℤ} {p : X}
    (e : atlas ℂ X) (hp : p ∈ e.1.source)
    (h : IsLocalSolution n (f ∘ e.1.symm) (σ e) (e.1 p)) :
    IsLocalSolution n (f ∘ (chartAt ℂ p).symm) (σ (chartMem p)) (chartAt ℂ p p) := by
  set T := (chartMem p).1.symm.trans e.1
  have hw : chartAt ℂ p p ∈ T.source := by
    simp [T, (chartAt ℂ p).left_inv (mem_chart_source ℂ p), hp]
  have hTp : T (chartAt ℂ p p) = e.1 p := by
    simp [T, (chartAt ℂ p).left_inv (mem_chart_source ℂ p)]
  rw [← hTp] at h
  refine h.comp (T := T) ((differentiableOn_transition e (chartMem p)).analyticAt
    (T.open_source.mem_nhds hw)) (deriv_transition_ne_zero e (chartMem p) hw) ?_ ?_
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (T.open_source.mem_nhds hw)] with w hw'
    simp only [Function.comp_apply, T, symm_transition e (chartMem p) hw']
  · filter_upwards [T.open_source.mem_nhds hw] with w hw'
    exact (hσ e (chartMem p)).2.2 w hw'

/-- The constant one is a weak solution of the zero divisor. -/
theorem isWeakSolution_one : IsWeakSolution (0 : X →₀ ℤ) 1 0 :=
  ⟨zero_mem _, fun _ => ⟨1, one_ne_zero, contDiffAt_const, Eventually.of_forall fun z => by
    rw [show (1 : ℂ → ℂ) = fun _ => 1 from rfl,
      (wirtinger_of_differentiableAt (differentiableAt_const _)).2]
    simp, Eventually.of_forall fun z => by simp⟩⟩

/-- Weak solutions multiply. -/
theorem IsWeakSolution.mul (h : IsWeakSolution D f σ) (h' : IsWeakSolution D' f' σ') :
    IsWeakSolution (D + D') (f * f') (σ + σ') :=
  ⟨add_mem h.mem h'.mem, fun p => (h.isLocal p).mul (h'.isLocal p)⟩

/-- Weak solutions invert. -/
theorem IsWeakSolution.inv (h : IsWeakSolution D f σ) : IsWeakSolution (-D) f⁻¹ (-σ) :=
  ⟨neg_mem h.mem, fun p => (h.isLocal p).inv⟩

variable [RiemannSurface X]

/-- The exponential of a smooth function is a weak solution of the zero divisor. -/
theorem isWeakSolution_exp {h : X → ℂ} (hh : IsSmoothFunction h) :
    IsWeakSolution (0 : X →₀ ℤ) (fun x => Complex.exp (h x)) (dbar h) := by
  refine ⟨dbar_mem hh, fun p => ⟨fun z => Complex.exp (h ((chartAt ℂ p).symm z)),
    Complex.exp_ne_zero _, ?_, ?_, Eventually.of_forall fun z => by simp⟩⟩
  · exact (((hh (chartMem p)).contDiffAt
      ((chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p))).cexp (𝕜 := ℝ))
  · filter_upwards [(chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p)] with z hz
    have hd := hh.differentiableAt (chartMem p) hz
    have h1 := (wirtinger_comp (f := Complex.exp) (g := h ∘ (chartAt ℂ p).symm) (z := z)
      ((Complex.differentiableAt_exp (𝕜 := ℂ)).restrictScalars ℝ) hd).2
    rw [(wirtinger_of_differentiableAt (Complex.differentiableAt_exp (𝕜 := ℂ))).2,
      (wirtinger_of_differentiableAt (Complex.differentiableAt_exp (𝕜 := ℂ))).1,
      Complex.deriv_exp] at h1
    rw [dbar, indicator_of_mem (show z ∈ (chartMem p).1.target from hz)]
    simpa [Function.comp_def, mul_comm] using h1

/-- A weak solution may be changed by the exponential of a smooth function. -/
theorem IsWeakSolution.exp_smul (h : IsWeakSolution D f σ) {u : X → ℂ}
    (hu : IsSmoothFunction u) :
    IsWeakSolution D (f * fun x => Complex.exp (u x)) (σ + dbar u) := by
  simpa using h.mul (isWeakSolution_exp hu)

/-- A meromorphic function is a weak solution of its divisor, with form zero. -/
theorem isWeakSolution_of_meromorphicOn (hf : RiemannSurface.MeromorphicOn f univ)
    (hD : ∀ x, RiemannSurface.order f x = (D x : ℤ)) : IsWeakSolution D f 0 := by
  refine ⟨zero_mem _, fun p => ?_⟩
  obtain ⟨g, hga, hg0, hgf⟩ := (meromorphicOrderAt_eq_int_iff (hf p trivial)).1 (hD p)
  refine ⟨g, hg0, hga.contDiffAt.restrict_scalars ℝ, ?_, hgf⟩
  filter_upwards [hga.eventually_analyticAt] with z hz
  simp [(wirtinger_of_differentiableAt hz.differentiableAt).2]

/-- A weak solution with form zero is meromorphic with the divisor as its orders. -/
theorem IsWeakSolution.meromorphicOn (h : IsWeakSolution D f 0) :
    RiemannSurface.MeromorphicOn f univ ∧ ∀ x, RiemannSurface.order f x = (D x : ℤ) := by
  have key : ∀ p : X, ∃ g : ℂ → ℂ, AnalyticAt ℂ g (chartAt ℂ p p) ∧ g (chartAt ℂ p p) ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p),
        (f ∘ (chartAt ℂ p).symm) z = (z - chartAt ℂ p p) ^ (D p) • g z := fun p => by
    obtain ⟨g, hg0, hgs, hgb, hgF⟩ := h.isLocal p
    refine ⟨g, ?_, hg0, hgF⟩
    refine Complex.analyticAt_iff_eventually_differentiableAt.2 ?_
    filter_upwards [hgb, eventually_differentiableAt hgs] with z h1 h2
    exact differentiableAt_of_wirtingerBar_eq_zero h2 (by simpa using h1)
  have hm : RiemannSurface.MeromorphicOn f univ := fun p _ => by
    obtain ⟨g, hga, -, hgf⟩ := key p
    exact ((((analyticAt_id.sub analyticAt_const).meromorphicAt.zpow _).smul
      hga.meromorphicAt)).congr (hgf.mono fun z hz => hz.symm)
  exact ⟨hm, fun p => (meromorphicOrderAt_eq_int_iff (hm p trivial)).2 (key p)⟩

/-- A weak solution of zero agrees next to each point with a smooth function without zero. -/
theorem IsWeakSolution.exists_unit_eq (h : IsWeakSolution (0 : X →₀ ℤ) f σ) :
    ∃ u : X → ℂ, IsSmoothFunction u ∧ (∀ x, u x ≠ 0) ∧
      (∀ (e : atlas ℂ X), ∀ z ∈ e.1.target, dbar u e z = σ e z * u (e.1.symm z)) ∧
      ∀ p : X, ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p),
        f ((chartAt ℂ p).symm z) = u ((chartAt ℂ p).symm z) := by
  choose g hg0 hgs hgb hgF using h.isLocal
  have hgF' : ∀ p, ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p), f ((chartAt ℂ p).symm z) = g p z := fun p => by
    filter_upwards [hgF p] with z hz
    simpa using hz
  let u : X → ℂ := fun p => g p (chartAt ℂ p p)
  -- near each point `u` is the local factor
  have hloc : ∀ p, ∀ᶠ z in 𝓝 (chartAt ℂ p p), u ((chartAt ℂ p).symm z) = g p z := by
    intro p
    filter_upwards [eventually_eventually_nhds.2 (eventually_nhdsWithin_iff.1 (hgF' p)),
      (eventually_differentiableAt (hgs p)),
      (chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p)] with z h1 h2 h3
    set q := (chartAt ℂ p).symm z with hq
    set T := (chartMem q).1.symm.trans (chartMem p).1
    have hw : chartAt ℂ q q ∈ T.source := by
      simp [T, (chartAt ℂ q).left_inv (mem_chart_source ℂ q)]
      exact (chartAt ℂ p).map_target h3
    have hTz : T (chartAt ℂ q q) = z := by
      simp [T, (chartAt ℂ q).left_inv (mem_chart_source ℂ q)]
      exact (chartAt ℂ p).right_inv h3
    rcases eq_or_ne z (chartAt ℂ p p) with rfl | hne
    · rw [show q = p from (chartAt ℂ p).left_inv (mem_chart_source ℂ p)]
    have hTc : Tendsto T (𝓝 (chartAt ℂ q q)) (𝓝 z) := by
      have := T.continuousAt hw
      rwa [ContinuousAt, hTz] at this
    have h4 : ∀ᶠ w in 𝓝[≠] (chartAt ℂ q q), g q w = g p (T w) := by
      filter_upwards [hgF' q, mem_nhdsWithin_of_mem_nhds (T.open_source.mem_nhds hw),
        mem_nhdsWithin_of_mem_nhds (hTc.eventually (isOpen_ne.mem_nhds hne)),
        mem_nhdsWithin_of_mem_nhds (hTc.eventually h1)] with w e1 e2 e3 e4
      rw [← e1, ← e4 e3]
      exact congrArg f (symm_transition (chartMem p) (chartMem q) e2).symm
    refine tendsto_nhds_unique
      ((hgs q).continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
        Tendsto (g q) (𝓝[≠] (chartAt ℂ q q)) (𝓝 (g q (chartAt ℂ q q)))) ?_
    refine Tendsto.congr' (h4.mono fun w hw => hw.symm) ?_
    exact h2.continuousAt.tendsto.comp (hTc.mono_left nhdsWithin_le_nhds)
  have hne : ∀ x, u x ≠ 0 := fun x => hg0 x
  have hchart : ∀ (e : atlas ℂ X), ∀ z ∈ e.1.target,
      (u ∘ e.1.symm) =ᶠ[𝓝 z] g (e.1.symm z) ∘ (e.1.symm.trans (chartAt ℂ (e.1.symm z))) ∧
        z ∈ (e.1.symm.trans (chartAt ℂ (e.1.symm z))).source := fun e z hz => by
    set p := e.1.symm z
    have hw : z ∈ (e.1.symm.trans (chartAt ℂ p)).source := ⟨hz, mem_chart_source ℂ p⟩
    refine ⟨?_, hw⟩
    filter_upwards [((e.1.symm.trans (chartAt ℂ p)).continuousAt hw).eventually
      (show ∀ᶠ w in 𝓝 ((e.1.symm.trans (chartAt ℂ p)) z),
        u ((chartAt ℂ p).symm w) = g p w from hloc p),
      (e.1.symm.trans (chartAt ℂ p)).open_source.mem_nhds hw] with w h1 h2
    rw [Function.comp_apply, Function.comp_apply, ← h1]
    exact congrArg u (symm_transition (chartMem p) e h2).symm
  have hsm : IsSmoothFunction u := fun e z hz => by
    obtain ⟨he, hw⟩ := hchart e z hz
    refine ContDiffAt.contDiffWithinAt (ContDiffAt.congr_of_eventuallyEq ?_ he)
    exact (hgs _).comp z (((differentiableOn_transition (chartMem (e.1.symm z)) e).contDiffOn
      (e.1.symm.trans (chartAt ℂ (e.1.symm z))).open_source).contDiffAt
        ((e.1.symm.trans (chartAt ℂ (e.1.symm z))).open_source.mem_nhds hw) |>.restrict_scalars ℝ)
  refine ⟨u, hsm, hne, fun e z hz => ?_, fun p => ?_⟩
  swap
  · filter_upwards [hgF' p, mem_nhdsWithin_of_mem_nhds (hloc p)] with z h1 h2
    exact h1.trans h2.symm
  obtain ⟨he, hw⟩ := hchart e z hz
  set p := e.1.symm z
  have hb : wirtingerBar (g p) ((e.1.symm.trans (chartMem p).1) z) =
      σ (chartMem p) ((e.1.symm.trans (chartMem p).1) z) * u p := (hgb p).self_of_nhds
  rw [dbar, indicator_of_mem hz, (wirtinger_congr he).2,
    (wirtinger_comp_holomorphic (u := g p)
      (eventually_differentiableAt (hgs p)).self_of_nhds
      (differentiableAt_transition (chartMem p) e hw)).2,
    hb, (h.mem (chartMem p) e).2.2 z hw]
  ring

/-- The form of a weak solution of zero is the logarithmic `∂̄` of a smooth function without
zero. -/
theorem IsWeakSolution.exists_unit (h : IsWeakSolution (0 : X →₀ ℤ) f σ) :
    ∃ u : X → ℂ, IsSmoothFunction u ∧ (∀ x, u x ≠ 0) ∧
      ∀ (e : atlas ℂ X), ∀ z ∈ e.1.target, dbar u e z = σ e z * u (e.1.symm z) := by
  obtain ⟨u, hu, h0, hd, -⟩ := h.exists_unit_eq
  exact ⟨u, hu, h0, hd⟩

end CurveField.Complex
