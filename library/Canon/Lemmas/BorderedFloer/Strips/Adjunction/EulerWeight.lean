/-
The damped turns of a domain along the pairing of an adapted height with an angular field.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.EulerHeight
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.EulerTurns
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Metrizable.Urysohn

/-!
# The turns of a domain

A weight is one on the curves away from their vertices and vanishes where the square of the
pairing of the gradient of the height with the field is not in the slit plane.  With it the turns
of the square, to the power of the multiplicity of a domain, make a function of length one on the
surface that is continuous away from the vertices and from the zeros of the gradient and of the
field.

## Main definitions

* `BorderedFloer.Strips.Adjunction.domainTurn`: the function.

## Main results

* `BorderedFloer.Strips.Adjunction.exists_weight`: the weight.
* `BorderedFloer.Strips.Adjunction.continuousAt_domainTurn`: where the function is continuous.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Filter Metric HeegaardFloer BorderedFloer.DomainFiniteness
open FloerAnalysis FloerAnalysis.RegionIndex FloerAnalysis.TransverseField

noncomputable section

namespace BorderedFloer.Strips.Adjunction

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {V : H.Surface → ℂ} {h : H.Surface → ℝ} {C : Finset H.Surface}
  {ψ : H.Surface → OpenPartialHomeomorph H.Surface ℂ} {ε₁ ε₂ : H.Surface → ℝ}
  {φ : H.Surface → ℝ} {n : H.Surface → ℤ}

/-- The pairing with a smooth height is continuous. -/
theorem IsAdaptedHeight.continuous_gradientPairing (hh : IsAdaptedHeight H V h C ψ ε₁ ε₂)
    (hV : IsContinuousField V) : Continuous (gradientPairing h V) :=
  continuousOn_univ.1
    (continuousOn_gradientPairing hV isOpen_univ (hh.smooth.of_le (by simp)).contMDiffOn)

/-- Off the curves it vanishes at the critical points and at the zeros of the field. -/
theorem IsAdaptedHeight.gradientPairing_eq_zero (hh : IsAdaptedHeight H V h C ψ ε₁ ε₂)
    {p : H.Surface} (hp : p ∉ H.alphaSet ∪ H.betaSet) :
    gradientPairing h V p = 0 ↔ p ∈ C ∨ V p = 0 := by
  rw [gradientPairing, mul_eq_zero, map_eq_zero, hh.critical p hp]

/-- A number whose real part is not zero has its square in the slit plane. -/
theorem sq_mem_slitPlane {q : ℂ} (hq : q.re ≠ 0) : q ^ 2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : q.im = 0
  · left
    rw [sq, Complex.mul_re, him, mul_zero, sub_zero]
    exact mul_self_pos.2 hq
  · right
    rw [sq, Complex.mul_im]
    intro h0
    exact mul_ne_zero hq him (by linarith)

/-- **The weight.**  It is one on the curves away from the vertices and vanishes near the other
points at which the square of the pairing is not in the slit plane. -/
theorem exists_weight (hh : IsAdaptedHeight H V h C ψ ε₁ ε₂) (hV : IsContinuousField V) :
    ∃ φ : H.Surface → ℝ, ContinuousOn φ (vertices H)ᶜ ∧
      (∀ p ∈ H.alphaSet ∪ H.betaSet, φ p = 1) ∧
      ∀ p ∉ H.alphaSet ∪ H.betaSet,
        gradientPairing h V p ^ 2 ∈ Complex.slitPlane ∨ ∀ᶠ y in 𝓝 p, φ y = 0 := by
  classical
  have : T2Space H.Surface := inferInstance
  have : SecondCountableTopology H.Surface :=
    ChartedSpace.secondCountable_of_sigmaCompact ℂ H.Surface
  have : TopologicalSpace.MetrizableSpace H.Surface :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable H.Surface
  let : MetricSpace H.Surface := TopologicalSpace.metrizableSpaceMetric H.Surface
  set q := gradientPairing h V
  set K := H.alphaSet ∪ H.betaSet with hK
  have hKc : IsClosed K := (isClosed_alphaSet H).union (isClosed_betaSet H)
  have hqc : Continuous q := hh.continuous_gradientPairing hV
  set D := closure ({p | p ∉ K ∧ q p ^ 2 ∉ Complex.slitPlane} ∪ vertices H) with hD
  have hXne : D.Nonempty := ⟨H.puncture, subset_closure (Or.inr (Or.inr rfl))⟩
  have hKne : K.Nonempty := ⟨H.puncture, vertices_subset (Or.inr rfl)⟩
  -- the two closed sets meet only in the vertices
  have hsep : ∀ p ∈ K, p ∈ D → p ∈ vertices H := by
    intro p hp hpD
    rw [hD, closure_union, (finite_vertices H).isClosed.closure_eq] at hpD
    by_cases hv : p ∈ vertices H
    · exact hv
    refine hpD.resolve_left fun hcl => ?_
    simp only [vertices, mem_union, mem_singleton_iff, not_or] at hv
    obtain ⟨y, hy, hyS⟩ := mem_closure_iff_nhds.1 hcl _ (hh.slope p hp hv.1 hv.2)
    refine hyS.2 (sq_mem_slitPlane ?_)
    rw [re_gradientPairing]
    exact hy hyS.1
  refine ⟨fun p => max 0 (1 - 2 * infDist p K / (infDist p K + infDist p D)), ?_,
    fun p hp => by simp [infDist_zero_of_mem hp], fun p hp => ?_⟩
  · intro p hp
    have hpos : infDist p K + infDist p D ≠ 0 := by
      intro h0
      obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg infDist_nonneg infDist_nonneg).1 h0
      exact hp (hsep p ((hKc.mem_iff_infDist_zero hKne).2 h1)
        ((isClosed_closure.mem_iff_infDist_zero hXne).2 h2))
    have h1 : ContinuousAt
        (fun p => 1 - 2 * infDist p K / (infDist p K + infDist p D)) p :=
      continuousAt_const.sub ((continuousAt_const.mul (continuous_infDist_pt K).continuousAt).div
        ((continuous_infDist_pt K).add (continuous_infDist_pt D)).continuousAt hpos)
    exact ContinuousAt.continuousWithinAt
      ((continuousAt_const (y := (0 : ℝ))).sup h1)
  · by_cases hs : q p ^ 2 ∈ Complex.slitPlane
    · exact Or.inl hs
    have h2 : infDist p D = 0 := infDist_zero_of_mem (subset_closure (Or.inl ⟨hp, hs⟩))
    have h1 : infDist p D < infDist p K := by
      rw [h2]
      exact (hKc.notMem_iff_infDist_pos hKne).1 hp
    refine Or.inr ?_
    filter_upwards [(continuous_infDist_pt D).continuousAt.eventually_lt
      (continuous_infDist_pt K).continuousAt h1] with y hy
    have hD0 : 0 ≤ infDist y D := infDist_nonneg
    rw [max_eq_left_iff, sub_nonpos, one_le_div (by linarith)]
    linarith

variable (H) in
open Classical in
/-- The turns of the square of the pairing to the power of the multiplicity, off the curves; one
on them. -/
def domainTurn (V : H.Surface → ℂ) (h φ : H.Surface → ℝ) (n : H.Surface → ℤ) (p : H.Surface) : ℂ :=
  if p ∈ H.alphaSet ∪ H.betaSet then 1 else turnPower (n p) (φ p) (gradientPairing h V p)

/-- It has length one. -/
theorem norm_domainTurn (p : H.Surface) : ‖domainTurn H V h φ n p‖ = 1 := by
  rw [domainTurn]
  split_ifs
  exacts [norm_one, norm_turnPower _ _ _]

/-- A function that is constant on the regions is locally constant off the curves. -/
theorem eventually_eq_of_notMem
    (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a)
    {p : H.Surface} (hp : p ∉ H.alphaSet ∪ H.betaSet) :
    ∀ᶠ y in 𝓝 p, y ∉ H.alphaSet ∪ H.betaSet ∧ n y = n p := by
  have : LocallyConnectedSpace H.Surface := ChartedSpace.locallyConnectedSpace ℂ H.Surface
  have hO := ((isClosed_alphaSet H).union (isClosed_betaSet H)).isOpen_compl
  filter_upwards [hO.connectedComponentIn.mem_nhds (mem_connectedComponentIn hp)] with y hy
  exact ⟨connectedComponentIn_subset _ _ hy, hn p hp y hy⟩

/-- Near a point off the curves at which the weight vanishes the turns are those of the weight
zero. -/
theorem domainTurn_eventuallyEq
    (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a)
    {p : H.Surface} (hp : p ∉ H.alphaSet ∪ H.betaSet) (h0 : ∀ᶠ y in 𝓝 p, φ y = 0) :
    ∀ᶠ y in 𝓝 p, domainTurn H V h φ n y = turnPower (n p) 0 (gradientPairing h V y) := by
  filter_upwards [eventually_eq_of_notMem hn hp, h0] with y hy hy0
  rw [domainTurn, if_neg hy.1, hy.2, hy0]

/-- The turns without weight are powers of the direction of the square. -/
theorem turnPower_zero (m : ℤ) {q : ℂ} (hq : q ≠ 0) :
    turnPower m 0 q = (q ^ 2 / ‖q ^ 2‖) ^ m := by
  rw [← HeegaardFloer.ModelDisk.exp_arg_mul_I (pow_ne_zero 2 hq), ← Complex.exp_int_mul,
    turnPower]
  congr 1
  push_cast
  ring

/-- **Continuity of the turns.** -/
theorem continuousAt_domainTurn (hh : IsAdaptedHeight H V h C ψ ε₁ ε₂) (hV : IsContinuousField V)
    (hφc : ContinuousOn φ (vertices H)ᶜ) (hφ1 : ∀ p ∈ H.alphaSet ∪ H.betaSet, φ p = 1)
    (hφ0 : ∀ p ∉ H.alphaSet ∪ H.betaSet,
      gradientPairing h V p ^ 2 ∈ Complex.slitPlane ∨ ∀ᶠ y in 𝓝 p, φ y = 0)
    (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a)
    {p : H.Surface} (hp : p ∉ vertices H)
    (hz : p ∉ H.alphaSet ∪ H.betaSet → p ∉ C ∧ V p ≠ 0) :
    ContinuousAt (domainTurn H V h φ n) p := by
  classical
  have hqc := (hh.continuous_gradientPairing hV).continuousAt (x := p)
  have hφp : ContinuousAt φ p :=
    hφc.continuousAt ((finite_vertices H).isClosed.isOpen_compl.mem_nhds hp)
  by_cases hK : p ∈ H.alphaSet ∪ H.betaSet
  · obtain ⟨B, hB, -, hmeet⟩ := exists_finite_meetsEveryRegion H
    set N : ℝ := ∑ z ∈ hB.toFinset, |(n z : ℝ)|
    have hN : ∀ y ∉ H.alphaSet ∪ H.betaSet, |(n y : ℝ)| ≤ N := fun y hy => by
      obtain ⟨z, hz, hzc⟩ := hmeet y hy
      rw [← hn y hy z hzc]
      exact Finset.single_le_sum (f := fun z => |(n z : ℝ)|) (fun z _ => abs_nonneg _)
        (hB.mem_toFinset.2 hz)
    have hN0 : 0 ≤ N := Finset.sum_nonneg fun z _ => abs_nonneg _
    set A : H.Surface → ℝ := fun y => if y ∈ H.alphaSet ∪ H.betaSet then 0 else
      (n y : ℝ) * ((1 - φ y) * Complex.arg (gradientPairing h V y ^ 2)) with hA
    have hW : domainTurn H V h φ n = fun y => Complex.exp ((A y : ℂ) * Complex.I) := by
      funext y
      simp only [domainTurn, hA]
      split_ifs with hy
      · simp
      · rfl
    rw [hW]
    refine Complex.continuous_exp.continuousAt.comp
      ((Complex.continuous_ofReal.continuousAt.comp ?_).mul continuousAt_const)
    rw [ContinuousAt, show A p = 0 from if_pos hK]
    refine squeeze_zero_norm (a := fun y => N * (|1 - φ y| * π)) (fun y => ?_) ?_
    · by_cases hy : y ∈ H.alphaSet ∪ H.betaSet
      · rw [hA]
        simp only [if_pos hy, norm_zero]
        positivity
      · rw [hA]
        simp only [if_neg hy, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hN y hy)
          (mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) (abs_nonneg _))
          (by positivity) hN0
    · simpa [hφ1 p hK] using ((((tendsto_const_nhds (x := (1 : ℝ))).sub hφp.tendsto).abs.mul_const
        π).const_mul N)
  · have hq0 : gradientPairing h V p ≠ 0 := fun h0 => by
      rcases (hh.gradientPairing_eq_zero hK).1 h0 with h1 | h1
      exacts [(hz hK).1 h1, (hz hK).2 h1]
    rcases hφ0 p hK with hs | h0
    · refine ContinuousAt.congr (f := fun y => Complex.exp
        ((((n p : ℝ) * ((1 - φ y) * Complex.arg (gradientPairing h V y ^ 2)) : ℝ) : ℂ) *
          Complex.I)) ?_ ?_
      · exact Complex.continuous_exp.continuousAt.comp
          ((Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.mul
            ((continuousAt_const.sub hφp).mul ((Complex.continuousAt_arg hs).comp
              (f := fun y => gradientPairing h V y ^ 2) (hqc.pow 2))))).mul continuousAt_const)
      · filter_upwards [eventually_eq_of_notMem hn hK] with y hy
        rw [domainTurn, if_neg hy.1, hy.2]
        rfl
    · refine ContinuousAt.congr
        (f := fun y => (gradientPairing h V y ^ 2 / ‖gradientPairing h V y ^ 2‖) ^ n p) ?_ ?_
      · have hne : (‖gradientPairing h V p ^ 2‖ : ℂ) ≠ 0 := by simp [hq0]
        exact ((hqc.pow 2).div (Complex.continuous_ofReal.continuousAt.comp (hqc.pow 2).norm)
          hne).zpow₀ _ (Or.inl (div_ne_zero (pow_ne_zero 2 hq0) hne))
      · filter_upwards [domainTurn_eventuallyEq hn hK h0, hqc.eventually_ne hq0] with y hy hy0
        rw [hy, turnPower_zero _ hy0]

end BorderedFloer.Strips.Adjunction

end
