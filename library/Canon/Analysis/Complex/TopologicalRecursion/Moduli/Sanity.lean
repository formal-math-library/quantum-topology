import Canon.Analysis.Complex.TopologicalRecursion.Moduli
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Canon.Analysis.Complex.TopologicalRecursion.Diagram
import Canon.Probability.RandomMatrix.ExternalField.SpectralCurve
import Mathlib.Combinatorics.Enumerative.Catalan.Tree

open Complex Filter Set Topology Manifold Metric
open scoped ContDiff Real

noncomputable section

namespace TopologicalRecursion.ModuliSanity

open SpectralCurve

theorem extChartAt_complex (p : ℂ) : extChartAt 𝓘(ℂ) p = PartialEquiv.refl ℂ :=
  extChartAt_model_space_eq_id (𝕜 := ℂ) (E := ℂ) p

theorem coe_chart (p : ℂ) : (extChartAt 𝓘(ℂ) p : ℂ → ℂ) = id := by
  rw [extChartAt_complex]; rfl

theorem coe_chart_symm (p : ℂ) : ((extChartAt 𝓘(ℂ) p).symm : ℂ → ℂ) = id := by
  rw [extChartAt_complex]; rfl

theorem refl_mem_maximalAtlas :
    OpenPartialHomeomorph.refl ℂ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω ℂ := by
  simpa [chartAt_self_eq] using IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (0 : ℂ)

theorem deriv_two_mul (w : ℂ) : deriv (fun z : ℂ => 2 * z) w = 2 := by simp

theorem deriv_sq (w : ℂ) : deriv (fun z : ℂ => z ^ 2) w = 2 * w := by simp

/-- Cauchy: `Res_{w→0} g(w)/w² = g'(0)` for `g` holomorphic near `0`. -/
theorem residue_eq_deriv {f g : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hg : DifferentiableOn ℂ g (ball 0 ε)) (hf : ∀ w, w ≠ 0 → f w = g w / w ^ 2) :
    residue f 0 = deriv g 0 := by
  unfold residue
  apply Filter.Tendsto.limUnder_eq
  refine Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  have hcl : DiffContOnCl ℂ g (ball 0 r) := hg.diffContOnCl_ball (closedBall_subset_ball hr.2)
  have hfg : EqOn f (fun z => (1 / (z - 0) ^ 2) • g z) (sphere 0 r) := fun w hw => by
    rw [hf w (ne_of_mem_sphere hw hr.1.ne')]; simp only [smul_eq_mul, sub_zero]; ring
  rw [circleIntegral.integral_congr hr.1.le hfg, hcl.deriv_eq_smul_circleIntegral hr.1,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ two_pi_I_ne_zero, one_mul]

/-- The residue at `0` only depends on the germ at `0`. -/
theorem residue_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) : residue f 0 = residue g 0 := by
  obtain ⟨ε, hε, hfg⟩ := Metric.eventually_nhds_iff_ball.1 h
  have : (fun r : ℝ => (2 * π * I)⁻¹ * circleIntegral f 0 r) =ᶠ[𝓝[>] 0]
      fun r => (2 * π * I)⁻¹ * circleIntegral g 0 r := by
    filter_upwards [Ioo_mem_nhdsGT hε] with r hr
    rw [circleIntegral.integral_congr hr.1.le fun w hw =>
      hfg w ((mem_sphere.1 hw).trans_lt hr.2)]
  unfold residue limUnder
  rw [Filter.map_congr this]

/-- `ord_0 f = n` when `f = c zⁿ` off `0`, `c ≠ 0`. -/
theorem order_eq {f : ℂ → ℂ} (hf : MeromorphicAt f 0) {c : ℂ} (hc : c ≠ 0) (n : ℤ)
    (h : ∀ z, z ≠ 0 → f z = c * z ^ n) : meromorphicOrderAt f 0 = n :=
  (meromorphicOrderAt_eq_int_iff hf).2 ⟨fun _ => c, analyticAt_const, hc,
    eventually_nhdsWithin_of_forall fun z hz => by rw [h z hz, sub_zero, smul_eq_mul, mul_comm]⟩

theorem order_neg_inv_sq :
    meromorphicOrderAt (fun z : ℂ => -(z ^ 2)⁻¹) 0 = ((-2 : ℤ) : WithTop ℤ) :=
  order_eq (by fun_prop) (c := -1) (by norm_num) (-2) fun z _ => by
    rw [(by norm_num : (-2 : ℤ) = -((2 : ℕ) : ℤ)), zpow_neg, zpow_natCast]; ring

theorem extChart_comp (f : ℂ → ℂ) (p : ℂ) : f ∘ (extChartAt 𝓘(ℂ) p).symm = f := by
  rw [extChartAt_model_space_eq_id]; rfl

theorem extChart_self (p : ℂ) : extChartAt 𝓘(ℂ) p p = p := by
  rw [extChartAt_model_space_eq_id]; rfl

theorem extChart_symm_apply (p z : ℂ) : (extChartAt 𝓘(ℂ) p).symm z = z := by
  rw [extChartAt_model_space_eq_id]; rfl

/-- `1/(z - w)²` is analytic in `(z, w)` off the diagonal. -/
theorem analyticAt_inv_sq_sub {p q : ℂ} (hpq : p ≠ q) :
    AnalyticAt ℂ (fun u : ℂ × ℂ => ((u.1 - u.2) ^ 2)⁻¹) (p, q) :=
  ((analyticAt_fst.sub analyticAt_snd).pow 2).inv (pow_ne_zero 2 (sub_ne_zero.2 hpq))

/-- On `ℂ`, a kernel `b` against `dx ⊗ dx` that is `dz dw/(z - w)²` wherever `dx ≠ 0` has the
double pole of `SpectralCurve.bergman_diag`, with finite part `h = 0`. -/
theorem plane_bergman_diag {x : ℂ → ℂ} {b : ℂ → ℂ → ℂ}
    (hb : ∀ z w : ℂ, z ≠ w → deriv x z ≠ 0 → deriv x w ≠ 0 →
      b z w * deriv x z * deriv x w = ((z - w) ^ 2)⁻¹) (q : ℂ) :
    ∃ h : ℂ × ℂ → ℂ, AnalyticAt ℂ h (extChartAt 𝓘(ℂ) q q, extChartAt 𝓘(ℂ) q q) ∧
      ∀ᶠ u in 𝓝 (extChartAt 𝓘(ℂ) q q, extChartAt 𝓘(ℂ) q q), u.1 ≠ u.2 →
        deriv (x ∘ (extChartAt 𝓘(ℂ) q).symm) u.1 ≠ 0 →
          deriv (x ∘ (extChartAt 𝓘(ℂ) q).symm) u.2 ≠ 0 →
            b ((extChartAt 𝓘(ℂ) q).symm u.1) ((extChartAt 𝓘(ℂ) q).symm u.2) *
                deriv (x ∘ (extChartAt 𝓘(ℂ) q).symm) u.1 *
                deriv (x ∘ (extChartAt 𝓘(ℂ) q).symm) u.2 =
              ((u.1 - u.2) ^ 2)⁻¹ + h u := by
  refine ⟨fun _ => 0, analyticAt_const, Eventually.of_forall fun u hne h1 h2 => ?_⟩
  rw [extChart_comp] at h1 h2 ⊢
  rw [extChart_symm_apply, extChart_symm_apply, add_zero]
  exact hb _ _ hne h1 h2

/-- On `ℂ`, the same kernel has no pole off the diagonal (`SpectralCurve.bergman_offDiag`): there
it is `h = 1/(z - w)²` itself. -/
theorem plane_bergman_offDiag {x : ℂ → ℂ} {b : ℂ → ℂ → ℂ}
    (hb : ∀ z w : ℂ, z ≠ w → deriv x z ≠ 0 → deriv x w ≠ 0 →
      b z w * deriv x z * deriv x w = ((z - w) ^ 2)⁻¹) (p q : ℂ) (hpq : p ≠ q) :
    ∃ h : ℂ × ℂ → ℂ, AnalyticAt ℂ h (extChartAt 𝓘(ℂ) p p, extChartAt 𝓘(ℂ) q q) ∧
      ∀ᶠ u in 𝓝 (extChartAt 𝓘(ℂ) p p, extChartAt 𝓘(ℂ) q q),
        deriv (x ∘ (extChartAt 𝓘(ℂ) p).symm) u.1 ≠ 0 →
          deriv (x ∘ (extChartAt 𝓘(ℂ) q).symm) u.2 ≠ 0 →
            b ((extChartAt 𝓘(ℂ) p).symm u.1) ((extChartAt 𝓘(ℂ) q).symm u.2) *
                deriv (x ∘ (extChartAt 𝓘(ℂ) p).symm) u.1 *
                deriv (x ∘ (extChartAt 𝓘(ℂ) q).symm) u.2 = h u := by
  refine ⟨fun u => ((u.1 - u.2) ^ 2)⁻¹, ?_, ?_⟩
  · rw [extChart_self, extChart_self]
    exact analyticAt_inv_sq_sub hpq
  · rw [extChart_self, extChart_self]
    have hne : ∀ᶠ u : ℂ × ℂ in 𝓝 (p, q), u.1 - u.2 ≠ 0 :=
      (continuous_fst.sub continuous_snd).continuousAt.eventually_ne (sub_ne_zero.2 hpq)
    filter_upwards [hne] with u hu h1 h2
    rw [extChart_comp] at h1 ⊢
    rw [extChart_comp] at h2 ⊢
    rw [extChart_symm_apply, extChart_symm_apply]
    exact hb _ _ (sub_ne_zero.1 hu) h1 h2

/-- The kernel of the sphere `B = dz dw/(z - w)²` on the chart `ℂ`, written against
`dx(z) dx(w)` (junk value `0` on the diagonal and where `dx` is `0` or `x` has a pole). -/
def sphereKernel (x : ℂ → ℂ) (p q : ℂ) : ℂ := (deriv x p * deriv x q * (p - q) ^ 2)⁻¹

theorem sphereKernel_symm (x : ℂ → ℂ) (p q : ℂ) : sphereKernel x p q = sphereKernel x q p := by
  unfold sphereKernel
  rw [show (q - p) ^ 2 = (p - q) ^ 2 by ring, mul_comm (deriv x q)]

theorem sphereKernel_mul_deriv (x : ℂ → ℂ) (z w : ℂ) (hne : z ≠ w) (h1 : deriv x z ≠ 0)
    (h2 : deriv x w ≠ 0) :
    sphereKernel x z w * deriv x z * deriv x w = ((z - w) ^ 2)⁻¹ := by
  unfold sphereKernel
  have h3 : z - w ≠ 0 := sub_ne_zero.2 hne
  field_simp

/-- A test curve on `ℂ` without branch points: the given `x, y`, the kernel of the sphere, genus
zero. -/
def curve (x y : ℂ → ℂ) (hx : ∀ p, MeromorphicAt x p) (hy : ∀ p, MeromorphicAt y p)
    (hbr : ∀ p, ¬ (AnalyticAt ℂ x p ∧ deriv x p = 0)) : SpectralCurve ℂ Empty where
  x := x
  y := y
  meromorphicAt_x p := by rw [coe_chart_symm, Function.comp_id]; exact hx _
  meromorphicAt_y p := by rw [coe_chart_symm, Function.comp_id]; exact hy _
  branchPoint := Empty.elim
  branchPoint_injective i := i.elim
  mem_range_branchPoint p := by
    simp only [coe_chart_symm, coe_chart, Function.comp_id, id]
    exact ⟨fun ⟨i, _⟩ => i.elim, fun h => absurd h (hbr p)⟩
  branchChart i := i.elim
  analyticAt_y_branchPoint i := i.elim
  deriv_y_branchPoint_ne_zero i := i.elim
  bergman := sphereKernel x
  bergman_symm := sphereKernel_symm x
  bergman_diag := plane_bergman_diag (x := x) (b := sphereKernel x) (sphereKernel_mul_deriv x)
  bergman_offDiag :=
    plane_bergman_offDiag (x := x) (b := sphereKernel x) (sphereKernel_mul_deriv x)
  genus := 0
  holomorphicForm i := i.elim0
  holomorphicForm_analytic i := i.elim0
  primitive _ := 0
  hasDerivAt_primitive i := i.elim

/-- `x = 2z`, `y = 1/z`. -/
def tempCurve : SpectralCurve ℂ Empty :=
  curve (fun z => 2 * z) (fun z => z⁻¹) (fun _ => by fun_prop) (fun _ => by fun_prop)
    (fun p h => two_ne_zero ((deriv_two_mul p).symm.trans h.2))

/-- `x = 2z`, `y = 1`: `y dx = 2 dz` has no pole. -/
def regCurve : SpectralCurve ℂ Empty :=
  curve (fun z => 2 * z) (fun _ => 1) (fun _ => by fun_prop) (fun _ => by fun_prop)
    (fun p h => two_ne_zero ((deriv_two_mul p).symm.trans h.2))

/-- `x = z` with the given `y`. -/
def linCurve (y : ℂ → ℂ) (hy : ∀ p, MeromorphicAt y p) : SpectralCurve ℂ Empty :=
  curve (fun z => z) y (fun _ => by fun_prop) hy
    (fun p h => one_ne_zero (by rw [← congrFun deriv_id'' p]; exact h.2))

/-- The local parameter `z_α = 1/z` at `0` on `x = z` (normal form `x = x(0) + ζ`, `ζ = z`). -/
def linParam (y : ℂ → ℂ) (hy : ∀ p, MeromorphicAt y p) (h : (linCurve y hy).IsPoleOfYdx 0) :
    (linCurve y hy).PoleLocalParameter 0 where
  chart := OpenPartialHomeomorph.refl ℂ
  mem_maximalAtlas := refl_mem_maximalAtlas
  mem_source := by simp
  map_base := rfl
  isPoleOfYdx := h
  normalForm := Or.inr (Or.inl fun q _ => by show q = 0 + q; ring)

/-- `x = z`, `y = -1/z²`. -/
abbrev curve₁ : SpectralCurve ℂ Empty :=
  linCurve (fun z => -(z ^ 2)⁻¹) (fun _ => by fun_prop)

theorem isPoleOfYdx₁ : curve₁.IsPoleOfYdx 0 := by
  simp only [IsPoleOfYdx, curve₁, linCurve, curve, coe_chart_symm, coe_chart, Function.comp_id,
    id, deriv_id'', mul_one, order_neg_inv_sq]
  decide

/-- The local parameter of `curve₁` at `0`. -/
abbrev param₁ : curve₁.PoleLocalParameter 0 := linParam _ _ isPoleOfYdx₁

/-- `x = z`, `y = -2/z³`. -/
abbrev curve₂ : SpectralCurve ℂ Empty :=
  linCurve (fun z => -2 * (z ^ 3)⁻¹) (fun _ => by fun_prop)

theorem isPoleOfYdx₂ : curve₂.IsPoleOfYdx 0 := by
  simp only [IsPoleOfYdx, curve₂, linCurve, curve, coe_chart_symm, coe_chart, Function.comp_id,
    id, deriv_id'', mul_one]
  rw [order_eq (by fun_prop) (c := -2) (by norm_num) (-3) fun z _ => by
    rw [(by norm_num : (-3 : ℤ) = -((3 : ℕ) : ℤ)), zpow_neg, zpow_natCast]]
  decide

/-- The local parameter of `curve₂` at `0`. -/
abbrev param₂ : curve₂.PoleLocalParameter 0 := linParam _ _ isPoleOfYdx₂

theorem order_inv : meromorphicOrderAt (fun z : ℂ => z⁻¹) 0 = ((-1 : ℤ) : WithTop ℤ) :=
  order_eq (by fun_prop) one_ne_zero (-1) fun z _ => by rw [zpow_neg_one, one_mul]

/-- `x = 1/z` (a simple pole of `x` at `0`), `y = 1`. -/
def invCurve : SpectralCurve ℂ Empty :=
  curve (fun z => z⁻¹) (fun _ => 1) (fun _ => by fun_prop) (fun _ => by fun_prop)
    (fun p ⟨ha, hd⟩ => by
      rcases eq_or_ne p 0 with rfl | hp
      · have := ha.meromorphicOrderAt_nonneg
        rw [order_inv] at this
        exact absurd this (by decide)
      · rw [deriv_inv] at hd; simp [hp] at hd)

theorem isPoleOfYdx_inv : invCurve.IsPoleOfYdx 0 := by
  simp only [IsPoleOfYdx, invCurve, curve, coe_chart_symm, coe_chart, Function.comp_id, id,
    deriv_inv, one_mul, order_neg_inv_sq]
  decide

/-- Failing case: `y = 1/z³` in a square-root coordinate `z` has a pole at the branch point; no
spectral curve on `ℂ` whose square-root chart is the identity has it. This is the source's
branch point that is a pole of `y` (p. 19, (3-57)): `x = z²`, `y = 1/z³`, `y dx = 2 dz/z²`. -/
theorem sq_y_not_spectralCurve {ι : Type*} (S : SpectralCurve ℂ ι) (i : ι)
    (hc : (S.branchChart i).chart = OpenPartialHomeomorph.refl ℂ) :
    S.y ≠ fun z => (z ^ 3)⁻¹ := by
  intro hy
  have h := S.analyticAt_y_branchPoint i
  rw [hy, hc] at h
  have h' : AnalyticAt ℂ (fun z : ℂ => (z ^ 3)⁻¹) 0 := h
  have h0 := h'.meromorphicOrderAt_nonneg
  rw [order_eq (by fun_prop) (c := 1) one_ne_zero (-3) fun z _ => by
    rw [(by norm_num : (-3 : ℤ) = -((3 : ℕ) : ℤ)), zpow_neg, zpow_natCast, one_mul]] at h0
  exact absurd h0 (by decide)

/-- `y dx = 2 dz / z` on `x = 2z`, `y = 1/z` has temperature `t_0 = 2`
(not `Res y = 1`, not `-2`). -/
theorem temperature_tempCurve : tempCurve.temperature 0 = 2 := by
  unfold temperature
  simp only [coe_chart_symm, coe_chart, Function.comp_id, id]
  rw [residue_eq_deriv one_pos (g := fun w => 2 * w) (by fun_prop) ?_]
  · simp
  · intro w hw
    show w⁻¹ * deriv (fun z : ℂ => 2 * z) w = 2 * w / w ^ 2
    rw [deriv_two_mul]; field_simp

/-- Degenerate: where `y dx = 2 dz` is holomorphic the temperature is `0`. -/
theorem temperature_regCurve : regCurve.temperature 0 = 0 := by
  unfold temperature
  simp only [coe_chart_symm, coe_chart, Function.comp_id, id]
  rw [residue_eq_deriv one_pos (g := fun w => 2 * w ^ 2) (by fun_prop) ?_]
  · simp
  · intro w hw
    show 1 * deriv (fun z : ℂ => 2 * z) w = 2 * w ^ 2 / w ^ 2
    rw [deriv_two_mul]; field_simp

/-- Non-instance: where `y dx` has no pole there is no local parameter. -/
theorem isEmpty_poleLocalParameter_regCurve : IsEmpty (regCurve.PoleLocalParameter 0) := by
  refine ⟨fun L => ?_⟩
  have h := L.isPoleOfYdx
  simp only [IsPoleOfYdx, regCurve, curve, coe_chart_symm, coe_chart, Function.comp_id, id,
    deriv_two_mul] at h
  exact absurd (analyticAt_const (v := (1 : ℂ) * 2)).meromorphicOrderAt_nonneg (not_le.2 h)

/-- Case `x = x(α) + ζ`: on `x = z`, every local parameter at `0` is `z_α = 1/(x - x(0))` on its
chart (the other two normal forms are impossible there). -/
theorem param_linCurve (y : ℂ → ℂ) (hy : ∀ p, MeromorphicAt y p)
    (L : (linCurve y hy).PoleLocalParameter 0) (p : ℂ) (hp : p ∈ L.chart.source) :
    L.param p = ((linCurve y hy).x p - (linCurve y hy).x 0)⁻¹ := by
  have h0 : (0 : ℂ) ∈ L.chart.target := by
    have := L.chart.map_source L.mem_source; rwa [L.map_base] at this
  rcases L.normalForm with ⟨d, hd, h1⟩ | h2 | h3
  · exfalso
    have hc : ContinuousAt (fun q => q * L.chart q ^ d) 0 :=
      continuousAt_id.mul ((L.chart.continuousAt L.mem_source).pow d)
    have hlim : Tendsto (fun q => q * L.chart q ^ d) (𝓝[≠] 0) (𝓝 0) := by
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hone : Tendsto (fun q => q * L.chart q ^ d) (𝓝[≠] 0) (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (L.chart.open_source.mem_nhds L.mem_source)] with q hq hqs
      have e : q = (L.chart q ^ d)⁻¹ := h1 q hqs hq
      have hz : L.chart q ^ d ≠ 0 := fun h => hq (by rw [e, h, inv_zero]; exact Set.mem_singleton _)
      symm
      calc q * L.chart q ^ d = (L.chart q ^ d)⁻¹ * L.chart q ^ d := by rw [← e]
        _ = 1 := inv_mul_cancel₀ hz
    exact zero_ne_one (tendsto_nhds_unique hlim hone)
  · have e : p = 0 + L.chart p := h2 p hp
    show (L.chart p)⁻¹ = (p - 0)⁻¹
    rw [sub_zero, show L.chart p = p by linear_combination -e]
  · exfalso
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 L.chart.open_target 0 h0
    set w : ℂ := ((ε / 2 : ℝ) : ℂ) with hw_def
    have hwn : ‖w‖ < ε := by simp [w, abs_of_pos hε]; linarith
    have hw : w ∈ L.chart.target := hball (mem_ball_zero_iff.2 hwn)
    have hw' : -w ∈ L.chart.target := hball (mem_ball_zero_iff.2 (by rwa [norm_neg]))
    have e1 : L.chart.symm w = 0 + L.chart (L.chart.symm w) ^ 2 := h3 _ (L.chart.map_target hw)
    have e2 : L.chart.symm (-w) = 0 + L.chart (L.chart.symm (-w)) ^ 2 :=
      h3 _ (L.chart.map_target hw')
    rw [L.chart.right_inv hw] at e1
    rw [L.chart.right_inv hw'] at e2
    have hsymm : L.chart.symm w = L.chart.symm (-w) := by rw [e1, e2, neg_sq]
    have hww : w = -w := by
      have := congrArg L.chart hsymm; rwa [L.chart.right_inv hw, L.chart.right_inv hw'] at this
    have hw0 : w ≠ 0 := by
      rw [hw_def]; exact_mod_cast (by positivity : ε / 2 ≠ 0)
    exact hw0 (self_eq_neg.1 hww)

/-- Case `x = ζ^{-d}`: at the pole `0` of `x = 1/z` there is a local parameter, and it is
`z_α = x^{1/1} = x`. -/
theorem exists_param_invCurve :
    ∃ L : invCurve.PoleLocalParameter 0, ∀ p, p ≠ 0 → L.param p = invCurve.x p :=
  ⟨{ chart := OpenPartialHomeomorph.refl ℂ
     mem_maximalAtlas := refl_mem_maximalAtlas
     mem_source := by simp
     map_base := rfl
     isPoleOfYdx := isPoleOfYdx_inv
     normalForm := Or.inl ⟨1, one_pos, fun q _ _ => by show q⁻¹ = (q ^ 1)⁻¹; rw [pow_one]⟩ },
    fun _ _ => rfl⟩

theorem chart_symm₁ (w : ℂ) : param₁.chart.symm w = w := rfl
theorem chart₁ (w : ℂ) : param₁.chart w = w := rfl
theorem x_comp₁ : curve₁.x ∘ param₁.chart.symm = fun z => z := rfl
theorem y₁ (z : ℂ) : curve₁.y z = -(z ^ 2)⁻¹ := rfl
theorem chart_symm₂ (w : ℂ) : param₂.chart.symm w = w := rfl
theorem chart₂ (w : ℂ) : param₂.chart w = w := rfl
theorem x_comp₂ : curve₂.x ∘ param₂.chart.symm = fun z => z := rfl
theorem y₂ (z : ℂ) : curve₂.y z = -2 * (z ^ 3)⁻¹ := rfl

/-- For `y dx = -dz/z²` at `0`, `V_0(p) = Res -w⁻² ln(1 - z_0(p) w) dw = z_0(p)`. -/
theorem potential_param₁ (p : ℂ) : param₁.potential p = param₁.param p := by
  have hε : 0 < (‖p⁻¹‖ + 1)⁻¹ := by positivity
  have hslit : ∀ w ∈ ball (0 : ℂ) (‖p⁻¹‖ + 1)⁻¹, 1 - p⁻¹ * w ∈ slitPlane := fun w hw => by
    rw [sub_eq_add_neg]
    apply mem_slitPlane_of_norm_lt_one
    rw [norm_neg, norm_mul]
    rw [mem_ball_zero_iff] at hw
    calc ‖p⁻¹‖ * ‖w‖ ≤ ‖p⁻¹‖ * (‖p⁻¹‖ + 1)⁻¹ := by gcongr
      _ < 1 := by rw [mul_inv_lt_iff₀ (by positivity)]; linarith
  have hg : ∀ w ∈ ball (0 : ℂ) (‖p⁻¹‖ + 1)⁻¹, HasDerivAt (fun w => -log (1 - p⁻¹ * w))
      (-(-(p⁻¹ * 1) / (1 - p⁻¹ * w))) w := fun w hw =>
    ((((hasDerivAt_id' w).const_mul p⁻¹).const_sub 1).clog (hslit w hw)).neg
  show residue _ 0 = (p)⁻¹
  rw [residue_eq_deriv hε (g := fun w => -log (1 - p⁻¹ * w))
    (fun w hw => (hg w hw).differentiableAt.differentiableWithinAt) ?_]
  · rw [(hg 0 (mem_ball_self hε)).deriv]; simp
  · intro w hw
    simp only [PoleLocalParameter.param, chart_symm₁, chart₁, x_comp₁, y₁, deriv_id'']
    rw [div_inv_eq_mul]; ring

/-- `t_{0,1} = -Res_{w→0} (-w⁻²) w dw = 1` for `y dx = -dz/z²`. -/
theorem modulus_one₁ : param₁.modulus 1 = 1 := by
  unfold PoleLocalParameter.modulus
  rw [residue_eq_deriv one_pos (g := fun w => -w) (by fun_prop) ?_]
  · simp
  · intro w hw
    simp only [PoleLocalParameter.param, chart_symm₁, chart₁, x_comp₁, y₁, deriv_id'']
    field_simp

/-- `t_{0,2} = -(1/2) Res_{w→0} (-2w⁻³) w² dw = 1` for `y dx = -2dz/z³`: the `1/k` is there. -/
theorem modulus_two₂ : param₂.modulus 2 = 1 := by
  unfold PoleLocalParameter.modulus
  rw [residue_eq_deriv one_pos (g := fun w => -2 * w) (by fun_prop) ?_]
  · simp
  · intro w hw
    simp only [PoleLocalParameter.param, chart_symm₂, chart₂, x_comp₂, y₂, deriv_id'']
    field_simp

/-- `B_{0,2}(p) = -Res_{w→0} (p - w)⁻² w⁻² dw = -2/p³` for the kernel of the sphere
`B = dp dq/(p - q)²` on `x = z`. -/
theorem bergmanKernel_two₁ {p : ℂ} (hp : p ≠ 0) : param₁.bergmanKernel 2 p = -(2 / p ^ 3) := by
  unfold PoleLocalParameter.bergmanKernel
  have h1 : HasDerivAt (fun w : ℂ => p - w) (-1) 0 := (hasDerivAt_id' (0 : ℂ)).const_sub p
  have h2 : HasDerivAt (fun w : ℂ => ((p - w) ^ 2)⁻¹) (2 / p ^ 3) 0 := by
    refine ((h1.pow 2).inv (by simpa using hp)).congr_deriv ?_
    simp
    field_simp
  have hg : DifferentiableOn ℂ (fun w : ℂ => ((p - w) ^ 2)⁻¹) (ball 0 ‖p‖) := by
    intro w hw
    have hne : p - w ≠ 0 := by
      intro h
      have : w = p := by linear_combination -h
      rw [this] at hw
      simp at hw
    apply DifferentiableAt.differentiableWithinAt
    fun_prop (disch := simp [hne])
  rw [residue_eq_deriv (norm_pos_iff.2 hp) (g := fun w => ((p - w) ^ 2)⁻¹) hg ?_]
  · rw [h2.deriv]
  · intro w hw
    simp only [PoleLocalParameter.param, chart_symm₁, chart₁, x_comp₁, deriv_id'']
    show sphereKernel (fun z : ℂ => z) p w * (w⁻¹) ^ 2 * 1 = ((p - w) ^ 2)⁻¹ / w ^ 2
    simp only [sphereKernel, deriv_id'', one_mul, mul_one]
    rw [inv_pow, div_eq_mul_inv]

/-- Agreement with `poleModulusForm` of the covariant-variation module: on any curve, for the
unmodified kernel (`κ = 0`), `B_{α,k} = -poleModulusForm` in the coordinate of `z_α`. -/
theorem bergmanKernel_eq_neg_poleModulusForm {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] {ι : Type*} [Fintype ι] {S : SpectralCurve X ι} {α : X}
    (L : S.PoleLocalParameter α) (k : ℕ) (p : X) :
    L.bergmanKernel k p = -S.poleModulusForm 0 L.chart k p := by
  unfold PoleLocalParameter.bergmanKernel poleModulusForm
  congr 1
  apply residue_congr
  have h0 : (0 : ℂ) ∈ L.chart.target := by
    have := L.chart.map_source L.mem_source; rwa [L.map_base] at this
  filter_upwards [L.chart.open_target.mem_nhds h0] with w hw
  simp only [PoleLocalParameter.param, L.chart.right_inv hw, modifiedBergman, Matrix.zero_apply,
    mul_zero, zero_mul, Finset.sum_const_zero, add_zero]

theorem coeff_zero_exp_subst {b : PowerSeries ℂ} (hb : PowerSeries.constantCoeff b = 0) :
    PowerSeries.coeff 0 ((PowerSeries.exp ℂ).subst b : PowerSeries ℂ) = 1 := by
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hb),
    finsum_eq_single _ 0]
  · simp
  · intro d hd
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, hb, zero_pow hd, smul_zero]

theorem coeff_one_exp_subst {b : PowerSeries ℂ} (hb : PowerSeries.constantCoeff b = 0) :
    PowerSeries.coeff 1 ((PowerSeries.exp ℂ).subst b : PowerSeries ℂ) = PowerSeries.coeff 1 b := by
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hb),
    finsum_eq_single _ 1]
  · simp
  · intro d hd
    rcases Nat.lt_or_gt_of_ne hd with h | h
    · obtain rfl : d = 0 := by omega
      simp
    · rw [PowerSeries.coeff_of_lt_order 1 ((by exact_mod_cast h : ((1 : ℕ) : ℕ∞) < d).trans_le
        (PowerSeries.le_order_pow_of_constantCoeff_eq_zero d hb)), smul_zero]

theorem constantCoeff_tail (F : ℕ → ℂ) :
    PowerSeries.constantCoeff (PowerSeries.mk fun n => if n = 0 then (0 : ℂ) else F n) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, if_pos rfl]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  {ι : Type*} [Fintype ι]

/-- Leading order: the constant term of `Z_N(E)` is `e^{-N² F^{(0)} - F^{(1)}}`. -/
theorem coeff_zero_tauFunction (S : SpectralCurve X ι) (κ : Matrix (Fin S.genus) (Fin S.genus) ℂ)
    (τB F₀ N : ℂ) :
    PowerSeries.coeff 0 (S.tauFunction κ τB F₀ N) =
      cexp (-(N ^ 2 * F₀) - S.freeEnergy κ τB F₀ 1) := by
  rw [tauFunction, PowerSeries.coeff_C_mul, coeff_zero_exp_subst (constantCoeff_tail _), mul_one]

/-- Next order: `Z_N(E) = e^{-N² F^{(0)} - F^{(1)}} (1 - F^{(2)} N⁻² + O(N⁻⁴))`. -/
theorem coeff_one_tauFunction (S : SpectralCurve X ι) (κ : Matrix (Fin S.genus) (Fin S.genus) ℂ)
    (τB F₀ N : ℂ) : PowerSeries.coeff 1 (S.tauFunction κ τB F₀ N) =
      -S.freeEnergy κ τB F₀ 2 * cexp (-(N ^ 2 * F₀) - S.freeEnergy κ τB F₀ 1) := by
  rw [tauFunction, PowerSeries.coeff_C_mul, coeff_one_exp_subst (constantCoeff_tail _),
    PowerSeries.coeff_mk]
  simp only [one_ne_zero, ↓reduceIte, Nat.reduceAdd]
  ring

/-- The translation `ζ = z - c` as a chart of `ℂ`. -/
def shiftChart (c : ℂ) : OpenPartialHomeomorph ℂ ℂ :=
  (Homeomorph.subRight c).toOpenPartialHomeomorph

theorem shiftChart_apply (c z : ℂ) : shiftChart c z = z - c := rfl

theorem shiftChart_symm_apply (c z : ℂ) : (shiftChart c).symm z = z + c := rfl

theorem shiftChart_source (c : ℂ) : (shiftChart c).source = Set.univ := rfl

theorem shiftChart_target (c : ℂ) : (shiftChart c).target = Set.univ := rfl

/-- A translation is an analytic chart of the model space `ℂ`. -/
theorem shiftChart_mem_maximalAtlas (c : ℂ) :
    shiftChart c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω ℂ := by
  rw [IsManifold.mem_maximalAtlas_iff, mem_maximalAtlas_iff]
  intro e' he'
  rw [chartedSpaceSelf_atlas] at he'
  subst he'
  rw [OpenPartialHomeomorph.refl_symm]
  have h₁ : ContDiffOn ℂ ω (fun z : ℂ => z + c) Set.univ :=
    (contDiff_id.add contDiff_const).contDiffOn
  have h₂ : ContDiffOn ℂ ω (fun z : ℂ => z - c) Set.univ :=
    (contDiff_id.sub contDiff_const).contDiffOn
  constructor
  · rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    refine ⟨(h₁.mono (Set.subset_univ _)).congr fun x _ => ?_,
      (h₂.mono (Set.subset_univ _)).congr fun x _ => ?_⟩ <;>
      simp [shiftChart, mfld_simps]
  · rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    refine ⟨(h₂.mono (Set.subset_univ _)).congr fun x _ => ?_,
      (h₁.mono (Set.subset_univ _)).congr fun x _ => ?_⟩ <;>
      simp [shiftChart, mfld_simps]

/-- `ord_{z₀} f = n` when `f = c (z - z₀)ⁿ` off `z₀`, `c ≠ 0`. -/
theorem order_eq_at {f : ℂ → ℂ} {z₀ : ℂ} (hf : MeromorphicAt f z₀) {c : ℂ} (hc : c ≠ 0) (n : ℤ)
    (h : ∀ z, z ≠ z₀ → f z = c * (z - z₀) ^ n) : meromorphicOrderAt f z₀ = n :=
  (meromorphicOrderAt_eq_int_iff hf).2 ⟨fun _ => c, analyticAt_const, hc,
    eventually_nhdsWithin_of_forall fun z hz => by rw [h z hz, smul_eq_mul, mul_comm]⟩

theorem order_neg_inv_sq_one :
    meromorphicOrderAt (fun z : ℂ => -((z - 1) ^ 2)⁻¹) 1 = ((-2 : ℤ) : WithTop ℤ) :=
  order_eq_at (by fun_prop) (c := -1) (by norm_num) (-2) fun z _ => by
    rw [(by norm_num : (-2 : ℤ) = -((2 : ℕ) : ℤ)), zpow_neg, zpow_natCast]; ring

/-- `x = z`, `y = -1/(z - 1)²`: `y dx = -dz/(z - 1)²` has a double pole at `1`, a point
where `x` is regular and not a branch point (the second case of §3.4.2). -/
def shiftCurve : SpectralCurve ℂ Empty :=
  linCurve (fun z => -((z - 1) ^ 2)⁻¹) (fun _ => by fun_prop)

theorem isPoleOfYdx_shiftCurve : shiftCurve.IsPoleOfYdx 1 := by
  simp only [IsPoleOfYdx, shiftCurve, linCurve, curve, coe_chart_symm, coe_chart,
    Function.comp_id, id, deriv_id'', mul_one, order_neg_inv_sq_one]
  decide

/-- The local parameter `z_α = 1/(x - x(α)) = 1/(z - 1)` at the pole `α = 1` of
`y dx = -dz/(z - 1)²` on `x = z`: the chart `ζ = z - 1`, in which `x = x(α) + ζ` — the second
normal form of §3.4.2, Eq. (3-56), at a point other than the origin.
See more: eynard-orantin-topological-recursion, §3.4.2, Eq. (3-56), printed p. 18. -/
def shiftParam : shiftCurve.PoleLocalParameter 1 where
  chart := shiftChart 1
  mem_maximalAtlas := shiftChart_mem_maximalAtlas 1
  mem_source := by rw [shiftChart_source]; exact Set.mem_univ _
  map_base := by rw [shiftChart_apply, sub_self]
  isPoleOfYdx := isPoleOfYdx_shiftCurve
  normalForm := Or.inr (Or.inl fun q _ => by show q = 1 + (q - 1); ring)

theorem chart_shift (w : ℂ) : shiftParam.chart w = w - 1 := rfl
theorem chart_symm_shift (w : ℂ) : shiftParam.chart.symm w = w + 1 := rfl
theorem x_comp_shift : shiftCurve.x ∘ shiftParam.chart.symm = fun w => w + 1 := rfl
theorem y_shift (z : ℂ) : shiftCurve.y z = -((z - 1) ^ 2)⁻¹ := rfl

/-- `z_α = 1/(x - x(α))` on the whole chart (Eq. (3-56)). -/
theorem shiftParam_param (p : ℂ) : shiftParam.param p = (p - 1)⁻¹ := rfl

theorem shiftParam_param_eq_inv_sub (p : ℂ) :
    shiftParam.param p = (shiftCurve.x p - shiftCurve.x 1)⁻¹ := rfl

/-- The junk value of `z_α` at the pole itself. -/
theorem shiftParam_param_base : shiftParam.param 1 = 0 := by
  rw [shiftParam_param, sub_self, inv_zero]

/-- `z_α` does not vanish away from `α`. -/
theorem shiftParam_param_ne_zero {p : ℂ} (hp : p ≠ 1) : shiftParam.param p ≠ 0 := by
  rw [shiftParam_param]; exact inv_ne_zero (sub_ne_zero.2 hp)

/-- `z_α` has a simple pole at `α = 1`. -/
theorem order_shiftParam_param :
    meromorphicOrderAt shiftParam.param 1 = ((-1 : ℤ) : WithTop ℤ) := by
  have e : shiftParam.param = fun p => (p - 1)⁻¹ := funext shiftParam_param
  rw [e]
  exact order_eq_at (by fun_prop) one_ne_zero (-1) fun z _ => by rw [zpow_neg_one, one_mul]

theorem deriv_add_one (w : ℂ) : deriv (fun z : ℂ => z + 1) w = 1 :=
  ((hasDerivAt_id' (x := w)).add_const 1).deriv

/-- `t_{1,1} = -Res_{w→0} (-w⁻²) w dw = 1` for `y dx = -dζ/ζ²` in `ζ = z - 1`: the same modulus
as `param₁` at the origin, now read through the translated chart. -/
theorem modulus_one_shift : shiftParam.modulus 1 = 1 := by
  unfold PoleLocalParameter.modulus
  rw [residue_eq_deriv one_pos (g := fun w => -w) (by fun_prop) ?_]
  · simp
  · intro w hw
    simp only [PoleLocalParameter.param, chart_symm_shift, chart_shift, x_comp_shift, y_shift,
      deriv_add_one, add_sub_cancel_right]
    field_simp

/-- Agreement with Eq. (5-16): the loop insertion operator `D_{B(·,q)}` is the covariant variation
`δ_Ω + tr(κ δ_Ω τ κ ∂/∂κ)` along `Ω = B_κ(·, q)`, with `δ_Ω τ` given by Rauch's formula.
Catalogue: qt-con-loop-insertion-operator. -/
theorem loopInsertion_agreement (S : SpectralCurve X ι)
    (κ : Matrix (Fin S.genus) (Fin S.genus) ℂ) (q : X) (hq : q ∉ Set.range S.branchPoint)
    (E : S.Deformation (S.loopInsertionForm κ q))
    (F : ℂ → Matrix (Fin S.genus) (Fin S.genus) ℂ → ℂ) :
    S.loopInsertion κ q hq E F = deriv (fun t => F t κ) 0 +
      lineDeriv ℂ (F 0) κ (κ * S.rauchPeriodVariation (fun p => S.modifiedBergman κ p q) * κ) :=
  rfl

/-- In genus zero there is no period matrix to vary: on `tempCurve` the loop insertion operator is
the plain variation `δ_{B(·,q)}` at fixed `κ`.
Catalogue: qt-con-loop-insertion-operator. -/
theorem loopInsertion_tempCurve (κ : Matrix (Fin tempCurve.genus) (Fin tempCurve.genus) ℂ)
    (q : ℂ) (hq : q ∉ Set.range tempCurve.branchPoint)
    (E : tempCurve.Deformation (tempCurve.loopInsertionForm κ q))
    (F : ℂ → Matrix (Fin tempCurve.genus) (Fin tempCurve.genus) ℂ → ℂ) :
    tempCurve.loopInsertion κ q hq E F = deriv (fun t => F t κ) 0 := by
  rw [loopInsertion_agreement, show κ * _ * κ = 0 from Matrix.ext fun i => i.elim0,
    lineDeriv_zero, add_zero]

/-- Agreement with Definition 4.5: `G_{k+1}^{(g)}` is a finite set of graphs built on planar
binary trees with `2g + k - 1` trivalent vertices and `2g + k` free slots (the `k` leaves `p_i`
and the ends of the `g` inner edges); there is no graph for `W_2^{(0)}` (`g = 0`, `k = 1`).
Catalogue: qt-con-trivalent-graphs-and-feynman-like-weight-for-the-diagrammati. -/
theorem trivalentGraph_agreement (g k : ℕ) :
    Finite (TrivalentGraph g k) ∧ (trivalentGraphs g k).Finite ∧
      (∀ G : TrivalentGraph g k, G.skeleton.numNodes + 1 = 2 * g + k ∧
        G.skeleton.numLeaves = 2 * g + k) ∧ IsEmpty (TrivalentGraph 0 1) := by
  have hfin : Finite (TrivalentGraph g k) := by
    let f : TrivalentGraph g k → Σ t : {t : BinaryTree Unit //
        t ∈ BinaryTree.treesOfNumNodesEq (2 * g + k - 1)},
        (Fin t.1.numLeaves → Fin k ⊕ Fin t.1.numLeaves) := fun G =>
      ⟨⟨G.skeleton, BinaryTree.mem_treesOfNumNodesEq.2 (by have := G.numNodes_add_one; omega)⟩,
        G.slot⟩
    refine Finite.of_injective f ?_
    rintro ⟨s, _, _, σ, _, _⟩ ⟨s', _, _, σ', _, _⟩ h
    simp only [f, Sigma.mk.inj_iff, Subtype.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    cases eq_of_heq h
    rfl
  refine ⟨hfin, Set.toFinite _, fun G => ⟨G.numNodes_add_one, by
    rw [BinaryTree.numLeaves_eq_numNodes_succ, G.numNodes_add_one]⟩, ⟨fun G => ?_⟩⟩
  have h := G.numNodes_add_one
  have hne := G.skeleton_ne_nil
  cases hs : G.skeleton with
  | nil => exact hne hs
  | node _ l r => rw [hs, BinaryTree.numNodes] at h; omega

/-- Agreement with Definitions 4.2–4.3 and the remark after Theorem 4.7: `W_1^{(0)} = 0`,
`W_2^{(0)} = B_κ`, and `F^{(g)} = -W_0^{(g)}` for `g ≥ 2`.
Catalogue: qt-def-eynard-orantin-invariants. -/
theorem correlator_agreement (S : SpectralCurve X ι)
    (κ : Matrix (Fin S.genus) (Fin S.genus) ℂ) :
    (∀ p : Fin 1 → X, S.correlator κ 0 0 p = 0) ∧
      (∀ p : Fin 2 → X, S.correlator κ 0 1 p = S.modifiedBergman κ (p 0) (p 1)) ∧
      ∀ (τB F₀ : ℂ) (g : ℕ), S.freeEnergy κ τB F₀ (g + 2) =
        -S.zeroPointCorrelator κ (g + 2) (Nat.le_add_left 2 g) := by
  refine ⟨fun p => by rw [correlator], fun p => by rw [correlator], fun _ _ _ => ?_⟩
  simp [freeEnergy, zeroPointCorrelator]

/-- The `W_{k+1}^{(g)}` with `2g + k ≥ 2` are residues at the branch points only: on a curve
without branch points they all vanish.
Catalogue: qt-def-eynard-orantin-invariants. -/
theorem correlator_eq_zero_of_isEmpty [IsEmpty ι] (S : SpectralCurve X ι)
    (κ : Matrix (Fin S.genus) (Fin S.genus) ℂ) {g k : ℕ} (h : 2 ≤ 2 * g + k)
    (p : Fin (k + 1) → X) : S.correlator κ g k p = 0 := by
  rw [correlator.eq_3 S κ g k p (fun _ h1 h2 _ => by omega) (fun _ h1 h2 _ => by omega)]
  simp

/-- Agreement with Eq. (3-52): on `x = z`, over the cycle `A(t) = c + R e^{2πit}`, the filling
fraction is `(2πi)⁻¹ ∮_A y dx`, Mathlib's circle integral of `y`.
Catalogue: qt-def-filling-fractions. -/
theorem fillingFraction_circleMap (y : ℂ → ℂ) (c : ℂ) (R : ℝ) :
    RandomMatrix.fillingFraction id y (fun t => circleMap c R (2 * π * t)) =
      (2 * π * I)⁻¹ * ∮ z in C(c, R), y z := by
  unfold RandomMatrix.fillingFraction circleIntegral
  congr 1
  have hd : ∀ t : ℝ, deriv (id ∘ fun t : ℝ => circleMap c R (2 * π * t)) t =
      (2 * π : ℝ) • (circleMap 0 R (2 * π * t) * I) := fun t =>
    ((hasDerivAt_circleMap c R _).scomp t ((hasDerivAt_id t).const_mul (2 * π))).deriv.trans
      (by simp)
  simp_rw [hd]
  rw [show (∫ θ in (0 : ℝ)..2 * π, deriv (circleMap c R) θ • y (circleMap c R θ)) =
      ∫ θ in (2 * π) * 0..(2 * π) * 1, deriv (circleMap c R) θ • y (circleMap c R θ) by
        rw [mul_zero, mul_one],
    ← intervalIntegral.smul_integral_comp_mul_left, ← intervalIntegral.integral_smul]
  congr 1
  ext t
  simp only [deriv_circleMap, smul_eq_mul, Complex.real_smul]
  ring

/-- `y dx = dz/z` around the unit circle has filling fraction `ε = 1`.
Catalogue: qt-def-filling-fractions. -/
theorem fillingFraction_inv : RandomMatrix.fillingFraction id (fun z : ℂ => z⁻¹)
    (fun t => circleMap 0 1 (2 * π * t)) = 1 := by
  rw [fillingFraction_circleMap]
  have h := circleIntegral.integral_sub_inv_of_mem_ball (c := 0) (w := 0) (R := 1) (by simp)
  simp only [sub_zero] at h
  rw [h, inv_mul_cancel₀ two_pi_I_ne_zero]

end TopologicalRecursion.ModuliSanity
