import Canon.Lemmas.Supplements.RamifiedRoot.PolarForm

/-!
# The Bergman kernel is a form on the square of the surface

A normalised Bergman kernel is defined by conditions on each variable. By Hartogs' theorem it is
the same as a symmetric form in two points that is holomorphic in both together, off the diagonal,
with a double pole of leading coefficient `1` on the diagonal in every coordinate, no residue, and
vanishing integrals over the `A` cycles.

## Main results

* `Checks.BergmanBidifferential.isNormalised_iff`: the two descriptions agree.
-/

noncomputable section

open Filter Set Metric TopologicalRecursion StableMappingClass.Moduli
open FurtherTheory.RiemannRelations Supplements Supplements.RamifiedRoot
open scoped Topology Manifold

namespace Checks.BergmanBidifferential

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {g : ℕ} {A B : Fin g → ℝ → X} {h : IsMarking A B} {K : X → X → ℂ}

omit [RiemannSurface X] [CompactSpace X] [ConnectedSpace X] in
/-- Pairs of different points, in two charts, form an open set. -/
theorem isOpen_offDiagonal [T2Space X] (e e' : atlas ℂ X) :
    IsOpen {x : ℂ × ℂ | x.1 ∈ e.1.target ∧ x.2 ∈ e'.1.target ∧ e.1.symm x.1 ≠ e'.1.symm x.2} := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro ⟨z, w⟩ ⟨hz, hw, hzw⟩
  obtain ⟨U, V, hU, hV, hzU, hwV, hUV⟩ := t2_separation hzw
  filter_upwards [prod_mem_nhds ((e.1.isOpen_inter_preimage_symm hU).mem_nhds ⟨hz, hzU⟩)
    ((e'.1.isOpen_inter_preimage_symm hV).mem_nhds ⟨hw, hwV⟩)] with x hx
  exact ⟨hx.1.1, hx.2.1, hUV.ne_of_mem hx.1.2 hx.2.2⟩

/-- Off the diagonal the kernel is holomorphic in both points together. -/
theorem differentiableOn_kernelCoeff (hK : IsNormalised h K) (e e' : atlas ℂ X) :
    DifferentiableOn ℂ (Function.uncurry (kernelCoeff K e e'))
      {x | x.1 ∈ e.1.target ∧ x.2 ∈ e'.1.target ∧ e.1.symm x.1 ≠ e'.1.symm x.2} := by
  rintro ⟨z, w⟩ ⟨hz, hw, hzw⟩
  obtain ⟨U, V, hU, hV, hzU, hwV, hUV⟩ := t2_separation hzw
  have hU' := e.1.isOpen_inter_preimage_symm hU
  have hV' := e'.1.isOpen_inter_preimage_symm hV
  refine ((SeveralVariables.differentiableOn_uncurry hU' hV' (fun w hw z hz =>
    (differentiableAt_kernelCoeff hK hz.1 hw.1 (hUV.ne_of_mem hz.2 hw.2)).differentiableWithinAt)
    fun z hz w hw => ?_).differentiableAt (prod_mem_nhds (hU'.mem_nhds ⟨hz, hzU⟩)
      (hV'.mem_nhds ⟨hw, hwV⟩))).differentiableWithinAt
  rw [funext fun w => kernelCoeff_comm hK.symm e e' z w]
  exact (differentiableAt_kernelCoeff hK hw.1 hz.1
    (hUV.ne_of_mem hz.2 hw.2).symm).differentiableWithinAt

/-- In every coordinate the kernel is its double pole plus a holomorphic function of both
points. -/
theorem exists_kernelCoeff_eq (hK : IsNormalised h K) (e : atlas ℂ X) : ∃ E : ℂ → ℂ → ℂ,
    DifferentiableOn ℂ (Function.uncurry E) (e.1.target ×ˢ e.1.target) ∧
      ∀ z ∈ e.1.target, ∀ w ∈ e.1.target, z ≠ w →
        kernelCoeff K e e z w = 1 / (z - w) ^ 2 + E z w := by
  classical
  let F (z w : ℂ) : ℂ := kernelCoeff K e e z w - 1 / (z - w) ^ 2
  let E (z w : ℂ) : ℂ := if z = w then limUnder (𝓝[≠] w) (F · w) else F z w
  refine ⟨E, ?_, fun z _ w _ hzw => by simp [E, F, hzw]⟩
  rintro ⟨z, w⟩ ⟨hz, hw⟩
  refine DifferentiableAt.differentiableWithinAt ?_
  by_cases hzw : z = w
  · obtain rfl : z = w := hzw
    obtain ⟨ρ, hρ, G, -, h1, h2, h3⟩ := exists_differentiableOn_kernelCoeff hK hz
    have hG := SeveralVariables.differentiableOn_uncurry isOpen_ball isOpen_ball h1 h2
    have hb : ball z ρ ×ˢ ball z ρ ∈ 𝓝 (z, z) :=
      prod_mem_nhds (ball_mem_nhds z hρ) (ball_mem_nhds z hρ)
    refine (hG.differentiableAt hb).congr_of_eventuallyEq ?_
    filter_upwards [hb] with x hx
    obtain ⟨a, b⟩ := x
    have h4 : ∀ a ∈ ball z ρ, ∀ b ∈ ball z ρ, a ≠ b → F a b = G a b := fun a ha b hb hab => by
      rw [← add_sub_cancel_left (1 / (a - b) ^ 2) (G a b), ← h3 a ha b hb hab]
    by_cases hab : a = b
    · obtain rfl : a = b := hab
      simp only [E, Function.uncurry_apply_pair, if_true]
      refine Tendsto.limUnder_eq ?_
      have h5 : Tendsto (fun y => G y a) (𝓝[≠] a) (𝓝 (G a a)) :=
        ((h1 a hx.1).differentiableAt (isOpen_ball.mem_nhds hx.1)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      refine h5.congr' ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hx.1)]
        with y hy hyb
      exact (h4 y hyb a hx.1 hy).symm
    · simp only [E, Function.uncurry_apply_pair, if_neg hab]
      exact h4 a hx.1 b hx.2 hab
  · have h1 := (differentiableOn_kernelCoeff hK e e).differentiableAt
      ((isOpen_offDiagonal e e).mem_nhds (x := (z, w))
        ⟨hz, hw, fun h => hzw (e.1.symm.injOn hz hw h)⟩)
    have h2 : DifferentiableAt ℂ (fun x : ℂ × ℂ => ((x.1 - x.2) ^ 2)⁻¹) (z, w) :=
      DifferentiableAt.fun_inv (by fun_prop) (pow_ne_zero 2 (sub_ne_zero.2 hzw))
    refine (h1.fun_sub h2).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hzw] with x hx
    simp [E, F, Function.uncurry, show x.1 ≠ x.2 from hx]

omit [CompactSpace X] [ConnectedSpace X] in
/-- The coefficient of the kernel with its second point at the centre of a chart. -/
theorem kernelCoeff_self (hs : ∀ p q, K p q = K q p) (p q : X) {z : ℂ}
    (hz : z ∈ (chartAt ℂ p).target) :
    kernelCoeff K (chartMem p) (chartMem q) z (chartAt ℂ q q) = chartCoeff (K q) p z := by
  rw [← formOf_eq_chartCoeff _ hz, kernelCoeff]
  exact congrArg (fun η => formOf η (chartMem p) z)
    (funext fun p' => (formOf_self (K p') q).trans (hs p' q))

/-- **A normalised Bergman kernel is a form on the square of the surface**: it is symmetric and
holomorphic in both points together off the diagonal, in every coordinate it is a double pole on the
diagonal with the coefficient `1` plus a holomorphic function of both points, and its integrals over
the `A` cycles vanish. -/
theorem isNormalised_iff : IsNormalised h K ↔ (∀ p q, K p q = K q p) ∧
    (∀ e e' : atlas ℂ X, DifferentiableOn ℂ (Function.uncurry (kernelCoeff K e e'))
      {x | x.1 ∈ e.1.target ∧ x.2 ∈ e'.1.target ∧ e.1.symm x.1 ≠ e'.1.symm x.2}) ∧
    (∀ e : atlas ℂ X, ∃ E : ℂ → ℂ → ℂ,
      DifferentiableOn ℂ (Function.uncurry E) (e.1.target ×ˢ e.1.target) ∧
        ∀ z ∈ e.1.target, ∀ w ∈ e.1.target, z ≠ w →
          kernelCoeff K e e z w = 1 / (z - w) ^ 2 + E z w) ∧
    ∀ i, ∀ p ∉ range (A i), integralAlong (K p) (A i) = 0 := by
  refine ⟨fun hK => ⟨hK.symm, differentiableOn_kernelCoeff hK, exists_kernelCoeff_eq hK,
    hK.integralAlong_eq_zero⟩, fun ⟨hs, hd, hp, hA⟩ => ⟨hs, fun p q hpq => ?_, fun q => ?_, hA⟩⟩
  · refine Complex.analyticAt_iff_eventually_differentiableAt.2 ?_
    have hopen := isOpen_offDiagonal (chartMem p) (chartMem q)
    have hcont : Continuous fun z : ℂ => (z, chartAt ℂ q q) := by fun_prop
    have h0 : (chartAt ℂ p p, chartAt ℂ q q) ∈ {x : ℂ × ℂ | x.1 ∈ (chartMem p).1.target ∧
        x.2 ∈ (chartMem q).1.target ∧ (chartMem p).1.symm x.1 ≠ (chartMem q).1.symm x.2} :=
      ⟨mem_chart_target ℂ p, mem_chart_target ℂ q, by
        rwa [show (chartMem p).1.symm (chartAt ℂ p p) = p from
          (chartAt ℂ p).left_inv (mem_chart_source ℂ p),
          show (chartMem q).1.symm (chartAt ℂ q q) = q from
          (chartAt ℂ q).left_inv (mem_chart_source ℂ q)]⟩
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (hopen.mem_nhds h0)] with z hz
    have h1 : DifferentiableAt ℂ
        (fun z => kernelCoeff K (chartMem p) (chartMem q) z (chartAt ℂ q q)) z :=
      ((hd (chartMem p) (chartMem q)).differentiableAt (hopen.mem_nhds hz)).comp
        (f := fun z : ℂ => (z, chartAt ℂ q q)) z (by fun_prop)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt ℂ p).open_target.mem_nhds hz.1] with y hy
    exact (kernelCoeff_self hs p q hy).symm
  · obtain ⟨E, hE, h1⟩ := hp (chartMem q)
    have hq := mem_chart_target ℂ q
    have hT : ∀ z ∈ (chartAt ℂ q).target,
        DifferentiableAt ℂ (fun z => E z (chartAt ℂ q q)) z := fun z hz =>
      (hE.differentiableAt (prod_mem_nhds ((chartAt ℂ q).open_target.mem_nhds hz)
        ((chartAt ℂ q).open_target.mem_nhds hq))).comp
          (f := fun z : ℂ => (z, chartAt ℂ q q)) z (by fun_prop)
    refine ⟨fun z => E z (chartAt ℂ q q), Complex.analyticAt_iff_eventually_differentiableAt.2 ?_,
      ?_⟩
    · filter_upwards [(chartAt ℂ q).open_target.mem_nhds hq] with z hz using hT z hz
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds ((chartAt ℂ q).open_target.mem_nhds hq)] with z hzq hz
      rw [← kernelCoeff_self hs q q hz]
      exact h1 z hz _ hq hzq

end Checks.BergmanBidifferential
