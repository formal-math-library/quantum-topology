/-
The modes of the cycles of the square torus.
-/
import Canon.Lemmas.ComplementaryLemmas.TorusState.Functions

/-!
# The modes of the cycles of the square torus

The cycle `C = (m, n)` of the torus has the multivalued function `n z + (m + ni) ζ(z) / (2πi)`. Its
exponential is a function on the torus without zeros off the point `0`, and the other modes of `C`
differ from it by functions of `H⁰(Σ - Q)`.

## Main results

* `ComplementaryLemmas.TorusState.isMode_of_mem_integralCycleModes`: the expansions of the modes.
* `ComplementaryLemmas.TorusState.nonempty_integralCycleModes`: there are modes.
-/

open Complex EynardOrantin.Torus Filter Manifold Manifold.SquareTorus Set
open FurtherNotions.OddTheta TopologicalRecursion TopologicalRecursion.SquareTorusCurve
open scoped ContDiff Real Topology

noncomputable section

namespace ComplementaryLemmas.TorusState

attribute [local instance] EynardOrantin.Torus.riemannSurface

/-- The periods of a form on the torus with a primitive in the plane. -/
theorem integralAlong_torusLoop {η : SquareTorus → ℂ} {φ Φ : ℂ → ℂ} (hη : ∀ z, η (proj z) = φ z)
    (hφ : ContinuousOn φ periods.latticeᶜ) (hΦ : ∀ z ∉ periods.lattice, HasDerivAt Φ (φ z) z)
    (D : ℤ × ℤ) :
    integralAlong η (torusLoop D) = Φ (offset D + period D) - Φ (offset D) := by
  have h1 : ∀ t : ℝ, η (torusLoop D t) *
      deriv (extChartAt 𝓘(ℂ) (torusLoop D t) ∘ torusLoop D) t =
        φ (offset D + t * period D) * period D := fun t => by
    have h2 : (extChartAt 𝓘(ℂ) (torusLoop D t) : SquareTorus → ℂ) = chartAt ℂ (torusLoop D t) := by
      funext w
      simp
    rw [h2, torusLoop, deriv_chartAt_loop, loop, hη]
  have h2 : Continuous fun t : ℝ => offset D + t * period D := by fun_prop
  have h3 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Φ (offset D + t * period D))
      (φ (offset D + t * period D) * period D) t := fun t => by
    have h4 : HasDerivAt (fun t : ℝ => offset D + t * period D) (period D) t := by
      simpa using (((hasDerivAt_id t).ofReal_comp).mul_const (period D)).const_add (offset D)
    exact (hΦ _ (notMem_lattice_loop D t)).comp t h4
  have h4 : Continuous fun t : ℝ => φ (offset D + t * period D) * period D :=
    (hφ.comp_continuous h2 fun t => notMem_lattice_loop D t).mul continuous_const
  rw [integralAlong, intervalIntegral.integral_congr fun t _ => h1 t,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h3 t) (h4.intervalIntegrable _ _)]
  simp

/-- The logarithmic derivative of a function on the torus, as a form. -/
theorem logForm_proj (u : SquareTorus → ℂ) (z : ℂ) :
    deriv (u ∘ (extChartAt 𝓘(ℂ) (proj z)).symm) (extChartAt 𝓘(ℂ) (proj z) (proj z)) /
      (2 * π * I * u (proj z)) = deriv (u ∘ proj) z / (2 * π * I * u (proj z)) := by
  have h1 : ((extChartAt 𝓘(ℂ) (proj z)).symm : ℂ → SquareTorus) = proj := by
    funext w
    simp [chartAt_symm]
  obtain ⟨a, b, he⟩ := exists_int_of_proj_eq (z := z) (proj_point (proj z)).symm
  rw [point] at he
  have h2 : (fun w => (u ∘ proj) (w + ((a : ℂ) + b * I))) = u ∘ proj := funext fun w => by
    rw [Function.comp_apply, proj_add_int, Function.comp_apply]
  rw [h1, he, ← deriv_comp_add_const, h2]

/-- A constant does not change the kind of a series. -/
theorem IsMode.add_single {E G : LaurentSeries ℂ} {a γ : ℂ} (h : IsMode E a γ G) (c : ℂ) :
    IsMode E a γ (G + HahnSeries.single 0 c) := by
  obtain ⟨d, N, b, hb, rfl⟩ := h
  refine ⟨d + c, N, b, hb, ?_⟩
  rw [HahnSeries.single_add]
  abel

/-- A function on the torus, read in the plane, is differentiable where the function is. -/
theorem differentiableAt_comp_proj {u : SquareTorus → ℂ} {z : ℂ}
    (h : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) u (proj z)) : DifferentiableAt ℂ (u ∘ proj) z := by
  have hproj : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 proj :=
    isLocalHomeomorph_proj.contMDiff_of_chartedSpaceOfRightInverse proj_lift rfl (exists_deck 1)
  exact mdifferentiableAt_iff_differentiableAt.1
    (h.comp z (hproj.mdifferentiable one_ne_zero z))

/-- **The modes of a cycle** have the expansions of `n z + (m + ni) ζ(z) / (2πi)`, up to functions
of `H⁰(Σ - Q)`. -/
theorem isMode_of_mem_integralCycleModes {c : BoundaryCoordinates SquareTorus 1} {s : ℂ}
    (hs : s ≠ 0) (h0 : c.point 0 = 0) (hc : ∀ w, (c.coord 0).symm w = proj (s * w))
    {E : LaurentSeries ℂ} (hE : HasLaurentSeriesAt (fun w => thetaLogDeriv (s * w)) E 0)
    {C : ℤ × ℤ} {G : LaurentSeries ℂ}
    (hG : G ∈ RiemannSurface.integralCycleModes c intersection torusLoop C) :
    IsMode E (C.2 * s) (period C / (2 * π * I)) G := by
  obtain ⟨u, g, hu, ⟨hη, -, hper⟩, hg, hug⟩ := hG
  rw [h0] at hu
  have hpi : (2 * π * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have hproj : ∀ {z}, z ∉ periods.lattice → proj z ≠ 0 := fun hz h => hz (mem_lattice_iff.2 h)
  have hUd : ∀ z ∉ periods.lattice, DifferentiableAt ℂ (u ∘ proj) z := fun z hz =>
    differentiableAt_comp_proj (hu _ (hproj hz)).2
  have hUa : ∀ z ∉ periods.lattice, AnalyticAt ℂ (u ∘ proj) z := fun z hz =>
    DifferentiableOn.analyticAt (fun w hw => (hUd w hw).differentiableWithinAt)
      (periods.isClosed_lattice.isOpen_compl.mem_nhds hz)
  have hU0 : ∀ z ∉ periods.lattice, (u ∘ proj) z ≠ 0 := fun z hz => (hu _ (hproj hz)).1
  -- the form in the plane
  set φ : ℂ → ℂ := fun z => deriv (u ∘ proj) z / (2 * π * I * u (proj z)) with hφ
  have hφp : ∀ (a b : ℤ) z, φ (z + (a + b * I)) = φ z := fun a b z => by
    have h2 : (fun w => (u ∘ proj) (w + (a + b * I))) = u ∘ proj := funext fun w => by
      rw [Function.comp_apply, proj_add_int, Function.comp_apply]
    simp only [hφ, proj_add_int]
    rw [← deriv_comp_add_const, h2]
  have hφa : ∀ z ∉ periods.lattice, AnalyticAt ℂ φ z := fun z hz =>
    (hUa z hz).deriv.div (analyticAt_const.mul (hUa z hz)) (mul_ne_zero hpi (hU0 z hz))
  have hφm : MeromorphicAt φ 0 := by
    have h1 := hη 0
    rw [chartCoeff_torus, funext (logForm_proj u)] at h1
    have h2 : extChartAt 𝓘(ℂ) (0 : SquareTorus) 0 = 0 := by simp [chartAt_zero]
    rwa [h2] at h1
  obtain ⟨d, N, b, hb⟩ := exists_eq_add_sum (fun z _ => by simpa using hφp 1 0 z)
    (fun z _ => by simpa using hφp 0 1 z) hφa hφm
  -- its primitive
  let Φ : ℂ → ℂ := fun z => d * z + 0 + ∑ k ∈ Finset.range (N + 1), b k * deriv^[k] thetaLogDeriv z
  have hΦ : ∀ z ∉ periods.lattice, HasDerivAt Φ (φ z) z := fun z hz => by
    rw [hb z hz]
    have h1 : HasDerivAt (fun z => d * z + 0) d z := by
      simpa using ((hasDerivAt_id z).const_mul d)
    refine h1.add (HasDerivAt.fun_sum fun k _ => ?_)
    have h2 := (analyticAt_iterate_deriv hz k).differentiableAt.hasDerivAt
    rw [← Function.iterate_succ_apply' deriv k thetaLogDeriv] at h2
    exact h2.const_mul (b k)
  have hint : ∀ D, Φ (offset D + period D) - Φ (offset D) = intersection D C := fun D => by
    have h1 := integralAlong_torusLoop (η := fun p => deriv (u ∘ (extChartAt 𝓘(ℂ) p).symm)
      (extChartAt 𝓘(ℂ) p p) / (2 * π * I * u p)) (φ := φ) (logForm_proj u)
      (fun z hz => (hφa z hz).continuousAt.continuousWithinAt) hΦ D
    rw [← h1, hper]
    simp
  -- the periods determine the coefficients
  have hoff : ∀ D, offset D ∉ periods.lattice := fun D => by
    simpa using notMem_lattice_loop D 0
  have hshift : ∀ {l a : ℂ}, (∀ z ∉ periods.lattice, thetaLogDeriv (z + l) = thetaLogDeriv z + a) →
      ∀ z ∉ periods.lattice, Φ (z + l) - Φ z = d * l + b 0 * a := fun h z hz => by
    simp only [Φ, Finset.sum_range_succ' _ N, iterate_deriv_add h _ z hz, Function.iterate_zero, id,
      h z hz]
    ring
  have hd : d = C.2 := by
    have h1 := hint (1, 0)
    have h2 := hshift (l := 1) (a := 0) (fun z _ => by rw [thetaLogDeriv_add_one, add_zero]) _
      (hoff (1, 0))
    rw [show period (1, 0) = 1 by simp [period], h2] at h1
    simpa [intersection_apply] using h1
  have hb0 : b 0 = period C / (2 * π * I) := by
    have h1 := hint (0, 1)
    have h2 := hshift (l := I) (a := -(2 * π * I)) (fun z hz => by
      rw [thetaLogDeriv_add_I hz, sub_eq_add_neg]) _ (hoff (0, 1))
    rw [show period (0, 1) = I by simp [period], h2, hd] at h1
    rw [eq_div_iff hpi, period]
    simp [intersection_apply] at h1
    linear_combination -h1
  -- the expansion
  obtain ⟨L, hL, hLm⟩ := exists_isMode hs hE (Φ := Φ) fun z _ => rfl
  have h1 : deriv g =ᶠ[𝓝[≠] 0] deriv fun w => Φ (s * w) := by
    have h2 : (fun w => (u ∘ proj) (s * w)) =ᶠ[𝓝[≠] 0] fun w => cexp (2 * π * I * g w) := by
      filter_upwards [hug] with w hw
      rw [← hw, hc, Function.comp_apply]
    filter_upwards [h2, h2.nhdsNE_deriv, (Laurent.meromorphicAt hg).eventually_analyticAt,
      (tendsto_mul_nhdsNE hs).eventually (FloerAnalysis.PairFunction.eventually_notMem_lattice 0)]
      with w h3 h4 h5 h6
    have h7 := h5.differentiableAt.hasDerivAt.const_mul (2 * π * I) |>.cexp
    have h8 := hU0 _ h6
    rw [h7.deriv, deriv_comp_mul_left, smul_eq_mul, ← h3] at h4
    have h9 := (hΦ _ h6).deriv
    rw [deriv_comp_mul_left, smul_eq_mul, h9, hφ]
    replace h8 : u (proj (s * w)) ≠ 0 := h8
    replace h4 : s * deriv (u ∘ proj) (s * w) = u (proj (s * w)) * (2 * π * I * deriv g w) := h4
    field_simp
    linear_combination -h4
  have h2 := Laurent.eq_add_single_of_derivative_eq (Laurent.eq_of_hasLaurentSeriesAt
    (Laurent.hasLaurentSeriesAt_deriv hg) (Laurent.hasLaurentSeriesAt_deriv hL) h1)
  rw [h2, ← hb0, ← hd]
  exact hLm.add_single _

/-- The multivalued function `n z + (m + ni) ζ(z) / (2πi)` of the cycle `(m, n)`. -/
def cycleFunction (C : ℤ × ℤ) (z : ℂ) : ℂ := C.2 * z + period C / (2 * π * I) * thetaLogDeriv z

/-- Its values after the shift by a period. -/
theorem cycleFunction_add_int (C : ℤ × ℤ) {z : ℂ} (hz : z ∉ periods.lattice) (m n : ℤ) :
    cycleFunction C (z + (m + n * I)) = cycleFunction C z + intersection (m, n) C := by
  have hpi : (2 * π * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  rw [cycleFunction, cycleFunction, thetaLogDeriv_add_int hz, intersection_apply, period, mul_sub,
    div_mul_eq_mul_div _ _ (2 * π * I * n), mul_left_comm _ (2 * π * I),
    mul_div_cancel_left₀ _ hpi]
  push_cast
  ring

/-- Its derivative. -/
theorem hasDerivAt_cycleFunction (C : ℤ × ℤ) {z : ℂ} (hz : z ∉ periods.lattice) :
    HasDerivAt (cycleFunction C) (C.2 + period C / (2 * π * I) * deriv thetaLogDeriv z) z := by
  have h := ((hasDerivAt_id z).const_mul (C.2 : ℂ)).fun_add
    ((analyticAt_thetaLogDeriv hz).differentiableAt.hasDerivAt.const_mul (period C / (2 * π * I)))
  rw [mul_one] at h
  exact h

/-- Its exponential on the torus. -/
def cycleUnit (C : ℤ × ℤ) (q : SquareTorus) : ℂ := cexp (2 * π * I * cycleFunction C (lift q))

/-- Its values in the plane. -/
theorem cycleUnit_proj (C : ℤ × ℤ) {z : ℂ} (hz : z ∉ periods.lattice) :
    cycleUnit C (proj z) = cexp (2 * π * I * cycleFunction C z) := by
  obtain ⟨a, b, he⟩ := exists_int_of_proj_eq (z := z) (proj_lift (proj z)).symm
  rw [cycleUnit, he, cycleFunction_add_int C hz, mul_add, Complex.exp_add,
    mul_comm _ ((intersection (a, b) C : ℤ) : ℂ), Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Its logarithmic derivative. -/
theorem logForm_cycleUnit (C : ℤ × ℤ) {z : ℂ} (hz : z ∉ periods.lattice) :
    deriv (cycleUnit C ∘ proj) z / (2 * π * I * cycleUnit C (proj z)) =
      C.2 + period C / (2 * π * I) * deriv thetaLogDeriv z := by
  have hpi : (2 * π * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have h1 : cycleUnit C ∘ proj =ᶠ[𝓝 z] fun z => cexp (2 * π * I * cycleFunction C z) := by
    filter_upwards [periods.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
      using cycleUnit_proj C hw
  rw [h1.deriv_eq, ((hasDerivAt_cycleFunction C hz).const_mul _).cexp.deriv, cycleUnit_proj C hz,
    mul_comm (cexp _), mul_div_mul_right _ _ (Complex.exp_ne_zero _), mul_div_cancel_left₀ _ hpi]

/-- **Every cycle has modes.** -/
theorem nonempty_integralCycleModes {c : BoundaryCoordinates SquareTorus 1} {s : ℂ}
    (hs : s ≠ 0) (h0 : c.point 0 = 0) (hc : ∀ w, (c.coord 0).symm w = proj (s * w)) (C : ℤ × ℤ) :
    (RiemannSurface.integralCycleModes c intersection torusLoop C).Nonempty := by
  have hm : ∀ z, MeromorphicAt thetaLogDeriv z := fun z =>
    (differentiable_deriv.analyticAt z).meromorphicAt.div
      (differentiable_oddTheta.analyticAt z).meromorphicAt
  -- the form
  set η : SquareTorus → ℂ := fun p => deriv (cycleUnit C ∘ (extChartAt 𝓘(ℂ) p).symm)
    (extChartAt 𝓘(ℂ) p p) / (2 * π * I * cycleUnit C p) with hη
  have hηp : ∀ z ∉ periods.lattice, η (proj z) =
      C.2 + period C / (2 * π * I) * deriv thetaLogDeriv z := fun z hz =>
    (logForm_proj (cycleUnit C) z).trans (logForm_cycleUnit C hz)
  have hηa : ∀ z ∉ periods.lattice, AnalyticAt ℂ (fun z => η (proj z)) z := fun z hz => by
    have h1 := (analyticAt_thetaLogDeriv hz).deriv
    have h2 : AnalyticAt ℂ (fun z => C.2 + period C / (2 * π * I) * deriv thetaLogDeriv z) z := by
      fun_prop
    refine h2.congr ?_
    filter_upwards [periods.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
      using (hηp w hw).symm
  obtain ⟨G, hG⟩ := Laurent.exists_hasLaurentSeriesAt (x := 0)
    (f := fun w => cycleFunction C (s * w)) (by
      have h1 : MeromorphicAt (cycleFunction C) (s * 0) :=
        (by fun_prop : AnalyticAt ℂ (fun z => (C.2 : ℂ) * z) (s * 0)).meromorphicAt.add
          ((MeromorphicAt.const _ _).mul (hm _))
      exact h1.comp_analyticAt (g := (s * ·)) (by fun_prop))
  refine ⟨G, cycleUnit C, _, fun p hp => ⟨Complex.exp_ne_zero _, ?_⟩, ⟨fun p => ?_, fun p hp => ?_,
    fun D => ?_⟩, hG, ?_⟩
  · rw [h0] at hp
    have h1 : chartAt ℂ p p ∉ periods.lattice := fun h =>
      hp ((proj_chartAt_self p).symm.trans (mem_lattice_iff.1 h))
    have h2 : DifferentiableAt ℂ (fun z => cexp (2 * π * I * cycleFunction C z)) (chartAt ℂ p p) :=
      ((hasDerivAt_cycleFunction C h1).const_mul _).cexp.differentiableAt
    have h3 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ p) p :=
      mdifferentiableAt_atlas (chart_mem_atlas ℂ p) (mem_chart_source ℂ p)
    refine (h2.mdifferentiableAt.comp p h3).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p),
      isOpen_compl_singleton.mem_nhds hp] with q hq hq0
    have h4 : proj (chartAt ℂ p q) = q := by rw [← chartAt_symm p, (chartAt ℂ p).left_inv hq]
    have h5 := cycleUnit_proj C (z := chartAt ℂ p q) fun h =>
      hq0 (h4.symm.trans (mem_lattice_iff.1 h))
    rwa [h4] at h5
  · rw [chartCoeff_torus]
    refine ((MeromorphicAt.const (C.2 : ℂ) _).add
      ((MeromorphicAt.const (period C / (2 * π * I)) _).mul (hm _).deriv)).congr ?_
    filter_upwards [FloerAnalysis.PairFunction.eventually_notMem_lattice _] with z hz
      using (hηp z hz).symm
  · rw [h0] at hp
    rw [chartCoeff_torus]
    exact (hηa _ fun h =>
      hp ((proj_point p).symm.trans (mem_lattice_iff.1 h))).meromorphicOrderAt_nonneg
  · rw [integralAlong_torusLoop (φ := fun z => η (proj z)) (Φ := cycleFunction C) (fun z => rfl)
      (fun z hz => (hηa z hz).continuousAt.continuousWithinAt) fun z hz => by
        rw [hηp z hz]
        exact hasDerivAt_cycleFunction C hz]
    have h1 : offset D ∉ periods.lattice := by simpa using notMem_lattice_loop D 0
    rw [period, cycleFunction_add_int C h1, add_sub_cancel_left]
    simp
  · filter_upwards [(tendsto_mul_nhdsNE hs).eventually
      (FloerAnalysis.PairFunction.eventually_notMem_lattice 0)] with w hw
    rw [hc, cycleUnit_proj C hw]

end ComplementaryLemmas.TorusState

end
