import Canon.Geometry.Manifold.RiemannSurface.AbelJacobi
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.RealDeriv

open Filter Set
open scoped Real Topology unitInterval

namespace RiemannSurfaceAbelJacobi.Sanity

open RiemannSurface

/-- A property holding at every point of `U` holds off a discrete subset of `U`. -/
theorem eventually_codiscreteWithin_of_forall {U : Set ℂ} {p : ℂ → Prop}
    (h : ∀ z ∈ U, p z) : ∀ᶠ z in codiscreteWithin U, p z :=
  Filter.mem_of_superset (self_mem_codiscreteWithin U) h

/-- The identity chart of `ℂ`, the only chart of its atlas. -/
noncomputable def chartC : atlas ℂ ℂ := ⟨OpenPartialHomeomorph.refl ℂ, chartedSpaceSelf_atlas.2 rfl⟩

/-- The unit circle `t ↦ exp(2πit)`, a loop at `1` in `ℂ`. -/
noncomputable def circleLoop : Path (1 : ℂ) 1 where
  toFun t := Complex.exp (2 * π * Complex.I * ((t : ℝ) : ℂ))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp [Complex.exp_two_pi_mul_I]

/-- Where a holomorphic `G` has derivative `f` (continuous) off a discrete subset of an open `U`,
it has derivative `f` on all of `U`. -/
theorem deriv_eqOn_of_codiscreteWithin {U : Set ℂ} (hU : IsOpen U) {G f : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G U) (hf : ContinuousOn f U)
    (h : ∀ᶠ z in codiscreteWithin U, deriv G z = f z) : EqOn (deriv G) f U := by
  intro z hz
  have hcont : ContinuousAt (deriv G) z :=
    ((hG.deriv hU).continuousOn).continuousAt (hU.mem_nhds hz)
  have hev : deriv G =ᶠ[𝓝[≠] z] f := by
    filter_upwards [disjoint_principal_right.1 ((mem_codiscreteWithin.1 h) z hz),
      mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hz)] with w hw hwU
    simpa [hwU] using hw
  exact tendsto_nhds_unique ((hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
    ((hf.continuousAt (hU.mem_nhds hz)).tendsto.mono_left nhdsWithin_le_nhds)

/-- Every chart of `ℂ` is the identity chart. -/
theorem eq_chartC (e : atlas ℂ ℂ) : e = chartC :=
  Subtype.ext (chartedSpaceSelf_atlas.1 e.2)

/-- The punctured plane `ℂ ∖ {0}`, an open subset of `ℂ`. -/
def puncturedPlane : TopologicalSpace.Opens ℂ := ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-- The point `1` of the punctured plane. -/
def onePunctured : puncturedPlane := ⟨1, one_ne_zero⟩

/-- The chart of the punctured plane at `1`, the restriction of the identity. -/
noncomputable def chartP : atlas ℂ puncturedPlane :=
  ⟨chartAt ℂ onePunctured, chart_mem_atlas ℂ onePunctured⟩

/-- Every chart of the punctured plane is the restriction of the identity at `1`. -/
theorem eq_chartP (e : atlas ℂ puncturedPlane) : e = chartP := by
  obtain ⟨x, hx⟩ := TopologicalSpace.Opens.chart_eq ⟨onePunctured⟩ e.2
  exact Subtype.ext hx

/-- The chart of the punctured plane is defined everywhere. -/
theorem chartP_source : chartP.1.source = univ := by
  change ((chartAt ℂ (1 : ℂ)).subtypeRestr ⟨onePunctured⟩).source = univ
  rw [OpenPartialHomeomorph.subtypeRestr_source, chartAt_self_eq]
  simp

/-- The chart of the punctured plane has image `ℂ ∖ {0}`. -/
theorem chartP_target : chartP.1.target = {z : ℂ | z ≠ 0} := by
  rw [← chartP.1.image_source_eq_target, chartP_source, image_univ]
  ext z
  exact ⟨fun ⟨x, hx⟩ => hx ▸ x.2, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩

/-- The unit circle `t ↦ exp(2πit)` in the punctured plane, a loop at `1`. -/
noncomputable def circleP : Path onePunctured onePunctured where
  toFun t := ⟨circleMap 0 1 (2 * π * t), circleMap_ne_center one_ne_zero⟩
  continuous_toFun := by fun_prop
  source' := by ext; simp [onePunctured, circleMap]
  target' := by ext; simp [onePunctured, circleMap, Complex.exp_two_pi_mul_I]

/-- The segment `t ↦ t` from `0` to `1` in `ℂ`. -/
noncomputable def segment01 : Path (0 : ℂ) 1 where
  toFun t := ((t : ℝ) : ℂ)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- `∫_γ z dz = (b² - a²)/2` along any path `γ` from `a` to `b` in `ℂ`. -/
theorem hasAbelianIntegral_id {a b : ℂ} (γ : Path a b) :
    HasAbelianIntegral (fun _ z => z) γ ((b ^ 2 - a ^ 2) / 2) := by
  refine ⟨fun s => γ s * γ s / 2, by simp only [Path.source, Path.target]; ring, fun t =>
    ⟨chartC, by simp [chartC], univ, by simp [chartC], isOpen_univ, mem_univ _,
      fun z => z * z / 2, by fun_prop, eventually_codiscreteWithin_of_forall fun z _ => ?_,
      Eventually.of_forall fun s => by simp [chartC]⟩⟩
  show deriv (fun z : ℂ => z * z / 2) z = z
  exact (((hasDerivAt_id' z).mul (hasDerivAt_id' z)).div_const 2).deriv.trans (by ring)

/-- Along a constant path every holomorphic differential has abelian integral `0` (on any `X`). -/
theorem hasAbelianIntegral_refl {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (ω : holomorphicOneForms X) (P : X) : HasAbelianIntegral ω.1 (Path.refl P) 0 := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (chartAt ℂ P).open_target (chartAt ℂ P P)
    ((chartAt ℂ P).map_source (mem_chart_source ℂ P))
  let e : atlas ℂ X := ⟨chartAt ℂ P, chart_mem_atlas ℂ P⟩
  obtain ⟨G, hG⟩ := ((ω.2 e e).1.mono hsub).isExactOn_ball
  exact ⟨fun _ => G (chartAt ℂ P P), sub_self _, fun _ => ⟨e, mem_chart_source ℂ P,
    Metric.ball (chartAt ℂ P P) r, hsub, Metric.isOpen_ball, Metric.mem_ball_self hr, G,
    fun z hz => (hG z hz).differentiableAt.differentiableWithinAt,
    eventually_codiscreteWithin_of_forall fun z hz => (hG z hz).deriv,
    Eventually.of_forall fun _ => rfl⟩⟩

/-- Exclusion: along a constant path every abelian integral is `0`, for every coefficient family
on every `X` (so the relation is not `True`). -/
theorem hasAbelianIntegral_refl_eq_zero {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (ω : atlas ℂ X → ℂ → ℂ) (P : X) {c : ℂ} (h : HasAbelianIntegral ω (Path.refl P) c) :
    c = 0 := by
  obtain ⟨F, hF, hloc⟩ := h
  have hlc : IsLocallyConstant F := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    obtain ⟨e, -, U, -, -, -, G, -, -, hG⟩ := hloc t
    have ht : F t = G (e.1 P) := by simpa using hG.self_of_nhds
    filter_upwards [hG] with s hs
    rw [ht]
    simpa using hs
  rw [← hF, hlc.apply_eq_of_preconnectedSpace 1 0, sub_self]

/-- Exclusion: `dz/z` has no abelian integral along the constant path at its pole `0`. -/
theorem not_hasAbelianIntegral_inv_refl_zero (c : ℂ) :
    ¬ HasAbelianIntegral (fun (_ : atlas ℂ ℂ) (z : ℂ) => z⁻¹) (Path.refl 0) c := by
  rintro ⟨F, -, hloc⟩
  obtain ⟨e, -, U, -, hU, h0, G, hG, hder, -⟩ := hloc 0
  rw [eq_chartC e] at h0
  change (0 : ℂ) ∈ U at h0
  have hcont : ContinuousAt (deriv G) 0 :=
    ((hG.deriv hU).continuousOn).continuousAt (hU.mem_nhds h0)
  have hev : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z * deriv G z = 1 := by
    filter_upwards [disjoint_principal_right.1 ((mem_codiscreteWithin.1 hder) 0 h0),
      mem_nhdsWithin_of_mem_nhds (hU.mem_nhds h0), self_mem_nhdsWithin] with z hz hzU hz0
    have hdz : deriv G z = z⁻¹ := by simpa [hzU] using hz
    rw [hdz, mul_inv_cancel₀ hz0]
  have ht : Tendsto (fun z => z * deriv G z) (𝓝[≠] (0 : ℂ)) (𝓝 (0 * deriv G 0)) :=
    (continuousAt_id.mul hcont).tendsto.mono_left nhdsWithin_le_nhds
  have h10 := tendsto_nhds_unique (ht.congr' hev) tendsto_const_nhds
  simp at h10

/-- Uniqueness on `ℂ`: if `H` is an entire primitive of the coefficient `f`, every abelian integral
of `f dz` along a path from `a` to `b` is `H(b) - H(a)`. -/
theorem hasAbelianIntegral_complex_eq {ω : atlas ℂ ℂ → ℂ → ℂ} {H : ℂ → ℂ}
    (hH : ∀ z, HasDerivAt H (ω chartC z) z) {a b : ℂ} {γ : Path a b} {c : ℂ}
    (h : HasAbelianIntegral ω γ c) : c = H b - H a := by
  obtain ⟨F, hF, hloc⟩ := h
  have hHd : Differentiable ℂ H := fun z => (hH z).differentiableAt
  have hf : Continuous (ω chartC) := by
    have : ω chartC = deriv H := funext fun z => (hH z).deriv.symm
    rw [this]
    exact continuousOn_univ.mp (hHd.differentiableOn.deriv isOpen_univ).continuousOn
  have hlc : IsLocallyConstant (fun s : I => F s - H (γ s)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    obtain ⟨e, -, U, -, hU, ht, G, hG, hder, hFG⟩ := hloc t
    rw [eq_chartC e] at ht hder hFG
    change γ t ∈ U at ht
    change ∀ᶠ s in 𝓝 t, F s = G (γ s) at hFG
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU (γ t) ht
    have hGH : EqOn (deriv G) (deriv H) (Metric.ball (γ t) r) := fun z hz => by
      rw [deriv_eqOn_of_codiscreteWithin hU hG hf.continuousOn hder (hsub hz), (hH z).deriv]
    obtain ⟨k, hk⟩ := Metric.isOpen_ball.exists_eq_add_of_deriv_eq
      (convex_ball (γ t) r).isPreconnected (hG.mono hsub) hHd.differentiableOn hGH
    have hγ : ∀ᶠ s in 𝓝 t, γ s ∈ Metric.ball (γ t) r :=
      γ.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr)
    filter_upwards [hFG, hγ] with s hs hsb
    rw [hs, hk hsb, hFG.self_of_nhds, hk (Metric.mem_ball_self hr)]
    ring
  have := hlc.apply_eq_of_preconnectedSpace 1 0
  simp only [Path.source, Path.target] at this
  linear_combination hF.symm + this

/-- Existence on `ℂ`: `H(b) - H(a)` is an abelian integral of `f dz` along every path from `a` to
`b`, for an entire primitive `H` of `f`. -/
theorem hasAbelianIntegral_complex_sub {ω : atlas ℂ ℂ → ℂ → ℂ} {H : ℂ → ℂ}
    (hH : ∀ z, HasDerivAt H (ω chartC z) z) {a b : ℂ} (γ : Path a b) :
    HasAbelianIntegral ω γ (H b - H a) := by
  refine ⟨fun s => H (γ s), by simp only [Path.source, Path.target], fun t => ⟨chartC,
    by simp [chartC], univ, by simp [chartC], isOpen_univ, mem_univ _, H,
    fun z _ => (hH z).differentiableAt.differentiableWithinAt, ?_,
    Eventually.of_forall fun s => rfl⟩⟩
  exact Filter.mem_of_superset (self_mem_codiscreteWithin _) fun z _ => (hH z).deriv

/-- `dz` is a holomorphic differential on `ℂ`. -/
theorem one_mem_holomorphicOneForms : (fun _ _ => (1 : ℂ)) ∈ holomorphicOneForms ℂ := by
  rintro ⟨e, he⟩ ⟨e', he'⟩
  rw [chartedSpaceSelf_atlas] at he he'
  subst he he'
  exact ⟨differentiableOn_const 1, fun z hz => by simp at hz, fun z _ => by simp⟩

/-- `dz/z` is not a holomorphic differential on `ℂ` (it has a pole at `0`). -/
theorem inv_notMem_holomorphicOneForms : (fun _ z => z⁻¹) ∉ holomorphicOneForms ℂ := by
  intro h
  have h0 := (h chartC chartC).1 0 (by simp [chartC])
  exact (differentiableAt_inv_iff.mp (h0.differentiableAt (by simp [chartC]))) rfl

/-- A holomorphic differential on `ℂ` has an entire coefficient. -/
theorem differentiable_of_mem (ω : holomorphicOneForms ℂ) : Differentiable ℂ (ω.1 chartC) :=
  fun z => ((ω.2 chartC chartC).1 z (by simp [chartC])).differentiableAt
    (by simp [chartC, Filter.univ_mem])

/-- A holomorphic differential on `ℂ` has an entire primitive. -/
theorem exists_primitive_of_mem (ω : holomorphicOneForms ℂ) :
    ∃ H : ℂ → ℂ, ∀ z, HasDerivAt H (ω.1 chartC z) z := by
  obtain ⟨H, hH⟩ := (differentiable_of_mem ω).isExactOn_univ
  exact ⟨H, fun z => hH z (mem_univ z)⟩

/-- `dz/z` is a holomorphic differential on the punctured plane (with Lean's `0⁻¹ = 0` it
vanishes off the chart target, as `holomorphicOneForms` requires). -/
theorem inv_mem_holomorphicOneForms_punctured :
    (fun _ z => z⁻¹) ∈ holomorphicOneForms puncturedPlane := by
  intro e e'
  rw [eq_chartP e, eq_chartP e']
  refine ⟨?_, fun z hz => ?_, fun z hz => ?_⟩
  · rw [chartP_target]
    exact fun z hz => (differentiableAt_inv hz).differentiableWithinAt
  · rw [chartP_target] at hz
    simp only [mem_compl_iff, mem_ofPred_eq, not_not] at hz
    simp [hz]
  · have hz' : z ∈ chartP.1.target := by
      simpa only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        OpenPartialHomeomorph.symm_symm] using hz.1
    have hw : (chartP.1.symm.trans chartP.1) =ᶠ[𝓝 z] id :=
      chartP.1.eventually_right_inverse hz'
    rw [hw.deriv_eq, deriv_id, mul_one, hw.self_of_nhds, id]

/-- A holomorphic differential on the punctured plane has a coefficient holomorphic on
`ℂ ∖ {0}`. -/
theorem differentiableOn_of_mem_punctured (ω : holomorphicOneForms puncturedPlane) :
    DifferentiableOn ℂ (ω.1 chartP) {z | z ≠ 0} :=
  chartP_target ▸ (ω.2 chartP chartP).1

/-- A holomorphic differential on the punctured plane is integrable on the unit circle. -/
theorem circleIntegrable_of_mem_punctured (ω : holomorphicOneForms puncturedPlane) :
    CircleIntegrable (ω.1 chartP) 0 1 :=
  ((differentiableOn_of_mem_punctured ω).continuousOn.mono fun _ hz =>
    Metric.ne_of_mem_sphere hz one_ne_zero).circleIntegrable zero_le_one

/-- The period of `dz/z` around the unit circle is `2πi`: the period vector of `circleLoop` for
the one-element family `(dz/z)` is `(2πi)`. -/
theorem hasPeriodVector_inv_circleLoop :
    HasPeriodVector (fun _ : Fin 1 => fun (_ : atlas ℂ ℂ) (z : ℂ) => z⁻¹) circleLoop
      (fun _ => 2 * π * Complex.I) := by
  intro _
  refine ⟨fun s => 2 * π * Complex.I * ((s : ℝ) : ℂ), by simp, fun t => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c, c = Complex.exp (-(2 * π * Complex.I * ((t : ℝ) : ℂ))) := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := hc ▸ Complex.exp_ne_zero _
  have hG : ∀ z ∈ {z : ℂ | z * c ∈ Complex.slitPlane}, HasDerivAt
      (fun z => Complex.log (z * c) + 2 * π * Complex.I * ((t : ℝ) : ℂ)) z⁻¹ z := by
    intro z hz
    refine (((Complex.hasDerivAt_log hz).comp z ((hasDerivAt_id' z).mul_const c)).add_const
      _).congr_deriv ?_
    rw [mul_inv, one_mul, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
  refine ⟨chartC, by simp [chartC], {z | z * c ∈ Complex.slitPlane}, by simp [chartC],
    Complex.isOpen_slitPlane.preimage (continuous_id.mul continuous_const), ?_,
    fun z => Complex.log (z * c) + 2 * π * Complex.I * ((t : ℝ) : ℂ),
    fun z hz => (hG z hz).differentiableAt.differentiableWithinAt,
    eventually_codiscreteWithin_of_forall fun z hz => (hG z hz).deriv, ?_⟩
  · show circleLoop t * c ∈ Complex.slitPlane
    rw [hc, show circleLoop t = Complex.exp (2 * π * Complex.I * ((t : ℝ) : ℂ)) from rfl,
      ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    exact Complex.one_mem_slitPlane
  · filter_upwards [Metric.ball_mem_nhds t (by norm_num : (0 : ℝ) < 1 / 2)] with s hs
    have hst : |(s : ℝ) - t| < 1 / 2 := by
      rwa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at hs
    obtain ⟨h1, h2⟩ := abs_lt.mp hst
    have hpi := Real.pi_pos
    show 2 * π * Complex.I * ((s : ℝ) : ℂ) = Complex.log (circleLoop s * c) +
      2 * π * Complex.I * ((t : ℝ) : ℂ)
    have hx : 2 * π * Complex.I * ((s : ℝ) : ℂ) + -(2 * π * Complex.I * ((t : ℝ) : ℂ)) =
        ((2 * π * ((s : ℝ) - t) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hc, show circleLoop s = Complex.exp (2 * π * Complex.I * ((s : ℝ) : ℂ)) from rfl,
      ← Complex.exp_add, hx, Complex.log_exp]
    · push_cast
      ring
    · simp only [Complex.mul_I_im, Complex.ofReal_re]
      nlinarith
    · simp only [Complex.mul_I_im, Complex.ofReal_re]
      nlinarith

/-- Degenerate: for the empty family of differentials every (empty) vector is a period vector. -/
theorem hasPeriodVector_of_isEmpty {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {ι : Type*} [IsEmpty ι] (ω : ι → atlas ℂ X → ℂ → ℂ) {P : X} (δ : Path P P) (v : ι → ℂ) :
    HasPeriodVector ω δ v :=
  fun i => isEmptyElim i

/-- Exclusion: the only period vector of a constant loop is `0`, for every family on every `X`. -/
theorem hasPeriodVector_refl_eq_zero {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {ι : Type*} (ω : ι → atlas ℂ X → ℂ → ℂ) (P : X) {v : ι → ℂ}
    (h : HasPeriodVector ω (Path.refl P) v) : v = 0 :=
  funext fun i => hasAbelianIntegral_refl_eq_zero _ P (h i)

/-- The period lattice of `ℂ` is `0`: on the simply connected plane every loop period of a
holomorphic differential vanishes. -/
theorem periodLattice_complex_eq_bot : periodLattice ℂ = ⊥ := by
  refine Submodule.span_eq_bot.2 ?_
  rintro φ ⟨P, δ, hδ⟩
  ext ω
  obtain ⟨H, hH⟩ := exists_primitive_of_mem ω
  simpa using hasAbelianIntegral_complex_eq hH (hδ ω)

/-- The period functional `ω ↦ ∮_{|z| = 1} ω` of the unit circle on the punctured plane. -/
noncomputable def circlePeriod : Module.Dual ℂ (holomorphicOneForms puncturedPlane) where
  toFun ω := ∮ z in C(0, 1), ω.1 chartP z
  map_add' ω ω' := circleIntegral.integral_add (circleIntegrable_of_mem_punctured ω)
    (circleIntegrable_of_mem_punctured ω')
  map_smul' c _ := circleIntegral.integral_smul c _ 0 1

/-- Around the unit circle every holomorphic differential `ω` of the punctured plane has abelian
integral `∮_{|z| = 1} ω`. -/
theorem hasAbelianIntegral_circleP (ω : holomorphicOneForms puncturedPlane) :
    HasAbelianIntegral ω.1 circleP (circlePeriod ω) := by
  set f := ω.1 chartP
  have hf := differentiableOn_of_mem_punctured ω
  set g : ℝ → ℂ := fun θ => deriv (circleMap 0 1) θ • f (circleMap 0 1 θ)
  have hg : Continuous g := by
    simp only [g, deriv_circleMap]
    refine (continuous_circleMap 0 1 |>.mul continuous_const).smul ?_
    exact hf.continuousOn.comp_continuous (continuous_circleMap 0 1) fun θ =>
      circleMap_ne_center one_ne_zero
  refine ⟨fun s => ∫ θ in (0 : ℝ)..2 * π * s, g θ, ?_, fun t => ?_⟩
  · simp [circlePeriod, circleIntegral, g, f]
  set z₀ := circleMap 0 1 (2 * π * t)
  have hball : Metric.ball z₀ 1 ⊆ {z | z ≠ 0} := by
    rintro z hz rfl
    simp [z₀] at hz
  obtain ⟨G, hG⟩ := (hf.mono hball).isExactOn_ball
  have hV : IsOpen {u : ℝ | circleMap 0 1 (2 * π * u) ∈ Metric.ball z₀ 1} :=
    Metric.isOpen_ball.preimage ((continuous_circleMap 0 1).comp (continuous_const_mul _))
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hV (t : ℝ) (Metric.mem_ball_self one_pos)
  have hΦ : ∀ u : ℝ, HasDerivAt (fun u : ℝ => ∫ θ in (0 : ℝ)..2 * π * u, g θ)
      ((2 * π) • g (2 * π * u)) u := fun u =>
    (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).scomp u
      ((hasDerivAt_id u).const_mul (2 * π) |>.congr_deriv (mul_one _))
  have hΨ : ∀ u ∈ Metric.ball (t : ℝ) δ, HasDerivAt (fun u : ℝ => G (circleMap 0 1 (2 * π * u)))
      (f (circleMap 0 1 (2 * π * u)) * ((2 * π) • (circleMap 0 1 (2 * π * u) * Complex.I))) u :=
    fun u hu => (hG _ (hsub hu)).comp u ((hasDerivAt_circleMap 0 1 (2 * π * u)).scomp u
      ((hasDerivAt_id u).const_mul (2 * π) |>.congr_deriv (mul_one _)))
  obtain ⟨k, hk⟩ := Metric.isOpen_ball.exists_eq_add_of_deriv_eq
    (convex_ball (t : ℝ) δ).isPreconnected
    (fun u _ => (hΦ u).differentiableAt.differentiableWithinAt)
    (fun u hu => (hΨ u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => by
      rw [(hΦ u).deriv, (hΨ u hu).deriv]
      simp only [g, deriv_circleMap, smul_eq_mul, Complex.real_smul]
      ring)
  refine ⟨chartP, by simp [chartP_source], Metric.ball z₀ 1, chartP_target ▸ hball,
    Metric.isOpen_ball, Metric.mem_ball_self one_pos, fun z => G z + k,
    fun z hz => ((hG z hz).differentiableAt.add_const k).differentiableWithinAt,
    Filter.mem_of_superset (self_mem_codiscreteWithin _) fun z hz =>
      ((hG z hz).add_const k).deriv, ?_⟩
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
    (Metric.ball_mem_nhds (t : ℝ) hδ)] with s hs
  exact hk hs

/-- The period functional of the unit circle lies in the period lattice of the punctured plane. -/
theorem circlePeriod_mem_periodLattice : circlePeriod ∈ periodLattice puncturedPlane :=
  Submodule.subset_span ⟨onePunctured, circleP, hasAbelianIntegral_circleP⟩

/-- The period lattice of the punctured plane contains the `ℤ`-span of the unit-circle period
functional: `Submodule.span` agrees with `periodLattice` on the generator `[|z| = 1]` of
`H₁(ℂ ∖ {0}, ℤ)`. -/
theorem span_circlePeriod_le_periodLattice :
    Submodule.span ℤ {circlePeriod} ≤ periodLattice puncturedPlane :=
  (Submodule.span_le).2 (Set.singleton_subset_iff.2 circlePeriod_mem_periodLattice)

/-- The unit-circle period of `dz/z` is `2πi`. -/
theorem circlePeriod_inv :
    circlePeriod ⟨_, inv_mem_holomorphicOneForms_punctured⟩ = 2 * π * Complex.I := by
  change ∮ z in C(0, 1), z⁻¹ = _
  simpa using circleIntegral.integral_sub_inv_of_mem_ball (c := 0) (w := 0) (R := 1)
    (Metric.mem_ball_self one_pos)

/-- The period lattice of the punctured plane is nonzero: it contains the unit-circle period
functional, which sends `dz/z` to `2πi`. -/
theorem periodLattice_punctured_ne_bot : periodLattice puncturedPlane ≠ ⊥ := by
  rw [Ne, Submodule.eq_bot_iff]
  intro h
  have h0 := congrArg (fun φ : Module.Dual ℂ _ =>
    φ ⟨_, inv_mem_holomorphicOneForms_punctured⟩) (h _ circlePeriod_mem_periodLattice)
  simp only [circlePeriod_inv, LinearMap.zero_apply] at h0
  simp [Real.pi_ne_zero, Complex.I_ne_zero] at h0

/-- In the Jacobian of the punctured plane the class of the unit-circle period functional is `0`,
although the functional itself is not (it sends `dz/z` to `2πi`). -/
theorem mk_circlePeriod_eq_zero :
    (QuotientAddGroup.mk circlePeriod : Jacobian puncturedPlane) = 0 ∧ circlePeriod ≠ 0 := by
  refine ⟨(QuotientAddGroup.eq_zero_iff _).2 circlePeriod_mem_periodLattice, fun h => ?_⟩
  have h0 := circlePeriod_inv
  rw [h, LinearMap.zero_apply] at h0
  simp [Real.pi_ne_zero, Complex.I_ne_zero] at h0

/-- The functional `ω ↦ ∫₀¹ ω` of the segment from `0` to `1` on `ℂ`. -/
noncomputable def integral01 : Module.Dual ℂ (holomorphicOneForms ℂ) where
  toFun ω := ∫ t in (0 : ℝ)..1, ω.1 chartC t
  map_add' ω ω' := by
    simp only [Submodule.coe_add, Pi.add_apply]
    exact intervalIntegral.integral_add
      (((differentiable_of_mem ω).continuous.comp Complex.continuous_ofReal).intervalIntegrable
        _ _)
      (((differentiable_of_mem ω').continuous.comp Complex.continuous_ofReal).intervalIntegrable
        _ _)
  map_smul' c ω := by
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    exact intervalIntegral.integral_const_mul c _

/-- `∫₀¹ ω = H(1) - H(0)` for an entire primitive `H` of the coefficient of `ω`. -/
theorem integral01_apply_eq {ω : holomorphicOneForms ℂ} {H : ℂ → ℂ}
    (hH : ∀ z, HasDerivAt H (ω.1 chartC z) z) : integral01 ω = H 1 - H 0 := by
  change ∫ t in (0 : ℝ)..1, ω.1 chartC t = H 1 - H 0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => H t)
    (fun t _ => (hH t).comp_ofReal)
    (((differentiable_of_mem ω).continuous.comp Complex.continuous_ofReal).intervalIntegrable _ _)]
  simp

/-- `∫₀¹ ω` is the abelian integral of `ω` along the segment from `0` to `1`. -/
theorem hasAbelianIntegral_segment01 (ω : holomorphicOneForms ℂ) :
    HasAbelianIntegral ω.1 segment01 (integral01 ω) := by
  obtain ⟨H, hH⟩ := exists_primitive_of_mem ω
  rw [integral01_apply_eq hH]
  exact hasAbelianIntegral_complex_sub hH segment01

/-- The Abel–Jacobi map sends the base point to `0`: `φ_P(P) = 0` in `J^an` (on any `X`). -/
theorem abelJacobi_self {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] (P : X) :
    abelJacobi P P =
      (QuotientAddGroup.mk (0 : Module.Dual ℂ (holomorphicOneForms X)) : Jacobian X) := by
  have hne : ∃ φ : Module.Dual ℂ (holomorphicOneForms X), ∃ γ : Path P P,
      ∀ ω : holomorphicOneForms X, HasAbelianIntegral ω.1 γ (φ ω) :=
    ⟨0, Path.refl P, fun ω => hasAbelianIntegral_refl ω P⟩
  obtain ⟨δ, hδ⟩ := Classical.epsilon_spec hne
  rw [QuotientAddGroup.mk_zero]
  exact (QuotientAddGroup.eq_zero_iff _).mpr (Submodule.subset_span ⟨P, δ, hδ⟩)

/-- `φ_P(P) = 0` on the test surface `ℂ`, at `P = 0`. -/
theorem abelJacobi_zero_zero :
    abelJacobi (0 : ℂ) 0 =
      (QuotientAddGroup.mk (0 : Module.Dual ℂ (holomorphicOneForms ℂ)) : Jacobian ℂ) :=
  abelJacobi_self 0

/-- Well-definedness on `ℂ` (independence of the choice): `φ_P(Q) = [φ]` for every path `γ` from
`P` to `Q` and every functional `φ` with `φ(ω) = ∫_γ ω` for all holomorphic `ω`. -/
theorem abelJacobi_complex_eq_mk {P Q : ℂ} (γ : Path P Q)
    (φ : Module.Dual ℂ (holomorphicOneForms ℂ))
    (h : ∀ ω : holomorphicOneForms ℂ, HasAbelianIntegral ω.1 γ (φ ω)) :
    abelJacobi P Q = (QuotientAddGroup.mk φ : Jacobian ℂ) := by
  obtain ⟨γ', hγ'⟩ := Classical.epsilon_spec (p := fun φ : Module.Dual ℂ (holomorphicOneForms ℂ) =>
    ∃ γ : Path P Q, ∀ ω : holomorphicOneForms ℂ, HasAbelianIntegral ω.1 γ (φ ω)) ⟨φ, γ, h⟩
  unfold abelJacobi
  congr 1
  ext ω
  obtain ⟨H, hH⟩ := exists_primitive_of_mem ω
  rw [hasAbelianIntegral_complex_eq hH (hγ' ω), hasAbelianIntegral_complex_eq hH (h ω)]

/-- `φ_0(1)` on `ℂ` is the class of the functional `ω ↦ ∫₀¹ ω`. -/
theorem abelJacobi_zero_one :
    abelJacobi (0 : ℂ) 1 = (QuotientAddGroup.mk integral01 : Jacobian ℂ) :=
  abelJacobi_complex_eq_mk segment01 integral01 hasAbelianIntegral_segment01

/-- `φ_0(1) ≠ 0` on `ℂ`: the Abel–Jacobi map is not the zero map. -/
theorem abelJacobi_zero_one_ne_zero : abelJacobi (0 : ℂ) 1 ≠ 0 := by
  rw [abelJacobi_zero_one, Ne, QuotientAddGroup.eq_zero_iff, Submodule.mem_toAddSubgroup,
    periodLattice_complex_eq_bot, Submodule.mem_bot]
  intro h
  have h1 := integral01_apply_eq (ω := ⟨_, one_mem_holomorphicOneForms⟩) (H := id)
    fun z => hasDerivAt_id z
  rw [h] at h1
  simp at h1

/-- The analytic Jacobian of `ℂ` is nontrivial (it is `Γ(ℂ, Ω¹)^∨`, the lattice being `0`). -/
theorem nontrivial_jacobian_complex : Nontrivial (Jacobian ℂ) :=
  ⟨⟨_, _, abelJacobi_zero_one_ne_zero⟩⟩

/-- The quotient map `Γ(X, Ω¹)^∨ → J^an` is continuous and open for the module topology of the
dual (on every `X`). -/
theorem continuous_isOpenMap_mk_jacobian {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] :
    letI := moduleTopology ℂ (Module.Dual ℂ (holomorphicOneForms X))
    Continuous (QuotientAddGroup.mk : Module.Dual ℂ (holomorphicOneForms X) → Jacobian X) ∧
      IsOpenMap (QuotientAddGroup.mk : Module.Dual ℂ (holomorphicOneForms X) → Jacobian X) := by
  let _ := moduleTopology ℂ (Module.Dual ℂ (holomorphicOneForms X))
  have : IsModuleTopology ℂ (Module.Dual ℂ (holomorphicOneForms X)) := ⟨rfl⟩
  have := IsModuleTopology.topologicalAddGroup ℂ (Module.Dual ℂ (holomorphicOneForms X))
  exact ⟨QuotientAddGroup.continuous_mk, QuotientAddGroup.isOpenMap_coe⟩

/-- The analytic Jacobian of `ℂ` is Hausdorff: the module topology of `Γ(ℂ, Ω¹)^∨` is separated
by the evaluations `φ ↦ φ(ω)`, and the lattice `0` is closed. -/
theorem t2Space_jacobian_complex : T2Space (Jacobian ℂ) := by
  let _ := moduleTopology ℂ (Module.Dual ℂ (holomorphicOneForms ℂ))
  have : IsModuleTopology ℂ (Module.Dual ℂ (holomorphicOneForms ℂ)) := ⟨rfl⟩
  have := IsModuleTopology.topologicalAddGroup ℂ (Module.Dual ℂ (holomorphicOneForms ℂ))
  have : T2Space (Module.Dual ℂ (holomorphicOneForms ℂ)) :=
    .of_injective_continuous DFunLike.coe_injective (continuous_pi fun ω =>
      IsModuleTopology.continuous_of_linearMap (LinearMap.applyₗ (R := ℂ) ω))
  have : IsClosed (((periodLattice ℂ).toAddSubgroup : AddSubgroup (Module.Dual ℂ _)) :
      Set (Module.Dual ℂ (holomorphicOneForms ℂ))) := by
    rw [periodLattice_complex_eq_bot]
    exact isClosed_singleton
  infer_instance

/-- The analytic Jacobian of `ℂ` is not discrete: `c ↦ [c · ∫₀¹]` is a continuous map from the
connected `ℂ`, so it would be constant, but `[∫₀¹] = φ_0(1) ≠ 0`. -/
theorem not_discreteTopology_jacobian_complex : ¬ DiscreteTopology (Jacobian ℂ) := by
  intro _
  let _ := moduleTopology ℂ (Module.Dual ℂ (holomorphicOneForms ℂ))
  have : ContinuousSMul ℂ (Module.Dual ℂ (holomorphicOneForms ℂ)) :=
    ModuleTopology.continuousSMul ℂ _
  have hc : Continuous fun c : ℂ => (QuotientAddGroup.mk (c • integral01) : Jacobian ℂ) :=
    QuotientAddGroup.continuous_mk.comp (continuous_id.smul continuous_const)
  have h := PreconnectedSpace.constant inferInstance hc (x := 0) (y := 1)
  simp only [zero_smul, one_smul, QuotientAddGroup.mk_zero] at h
  exact abelJacobi_zero_one_ne_zero (abelJacobi_zero_one.trans h.symm)

end RiemannSurfaceAbelJacobi.Sanity
