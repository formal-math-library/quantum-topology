/-
Two sections of the fourth power of the tangent lines that do not turn against each other.
-/
import Canon.Lemmas.FloerAnalysis.CLS.SectionDegree

/-!
# Sections that do not turn against each other

Let two sections of the fourth power of the tangent lines of a closed surface have finitely many
zeros.  If along each of finitely many curves one is the other times a positive function and a
phase that comes back to itself, then the windings of the two at their zeros, weighted by a
function that jumps only across these curves, have equal sums.

## Main results

* `FloerAnalysis.exists_hasWinding_section`, `FloerAnalysis.hasWinding_section_zero`: the winding
  of a section along a coordinate circle.
* `FloerAnalysis.sum_winding_mul_eq`: the comparison.
-/

noncomputable section

namespace FloerAnalysis

open Set Filter Topology Metric HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ModelDisk
open scoped Manifold ContDiff Real

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {σ τ : S → ℂ}
  (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
    ContinuousOn (IND.quarticComponent σ φ) φ.source)
  (hτ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
    ContinuousOn (IND.quarticComponent τ φ) φ.source)

include hσ hτ in
/-- The quotient of two sections is continuous where the first has no zero. -/
theorem continuousAt_section_div {p : S} (hp : σ p ≠ 0) :
    ContinuousAt (fun x => τ x / σ x) p := by
  set c := chartAt ℂ p
  have hs : c.source ∈ 𝓝 p := c.open_source.mem_nhds (mem_chart_source ℂ p)
  have hd : ∀ x ∈ c.source, deriv (c ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0 := fun x hx =>
    ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas x)
      (IsManifold.chart_mem_maximalAtlas p) (mem_chart_source ℂ x) hx
  refine (((hτ c (IsManifold.chart_mem_maximalAtlas p)).continuousAt hs).div
    ((hσ c (IsManifold.chart_mem_maximalAtlas p)).continuousAt hs)
    (mul_ne_zero (pow_ne_zero _ (hd p (mem_chart_source ℂ p))) hp)).congr ?_
  filter_upwards [hs] with x hx
  exact mul_div_mul_left _ _ (pow_ne_zero _ (hd x hx))

include hσ in
/-- A section without zeros on a coordinate circle winds along it. -/
theorem exists_hasWinding_section {q : S} {r : ℝ} (hr : 0 < r)
    (hball : closedBall (chartAt ℂ q q) r ⊆ (chartAt ℂ q).target)
    (h0 : ∀ z : ℂ, ‖z‖ = 1 → σ ((chartAt ℂ q).symm (chartAt ℂ q q + r * z)) ≠ 0) :
    ∃ n, HasWinding (fun z => IND.quarticComponent σ (chartAt ℂ q)
      ((chartAt ℂ q).symm (chartAt ℂ q q + r * z))) n := by
  set c := chartAt ℂ q
  have hm : MapsTo (fun z : ℂ => c q + r * z) (sphere 0 1) (closedBall (c q) r) := fun z hz => by
    simp [dist_eq_norm, mem_sphere_zero_iff_norm.1 hz, abs_of_pos hr]
  refine exists_hasWinding ((hσ c (IsManifold.chart_mem_maximalAtlas q)).comp
    ((c.continuousOn_symm.mono hball).comp (by fun_prop) hm)
    fun z hz => c.map_target (hball (hm hz))) fun z hz => ?_
  exact mul_ne_zero (pow_ne_zero _ (ChartChange.deriv_ne_zero
    (IsManifold.chart_mem_maximalAtlas _) (IsManifold.chart_mem_maximalAtlas q)
    (mem_chart_source ℂ _) (c.map_target (hball (hm (mem_sphere_zero_iff_norm.2 hz))))))
    (h0 z hz)

include hσ in
/-- A section without zeros on a coordinate disc does not wind along its circle. -/
theorem hasWinding_section_zero {q : S} {r : ℝ} (hr : 0 < r)
    (hball : closedBall (chartAt ℂ q q) r ⊆ (chartAt ℂ q).target)
    (h0 : ∀ x ∈ (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) r, σ x ≠ 0) :
    HasWinding (fun z => IND.quarticComponent σ (chartAt ℂ q)
      ((chartAt ℂ q).symm (chartAt ℂ q q + r * z))) 0 := by
  set c := chartAt ℂ q
  have hm : MapsTo (fun z : ℂ => c q + r * z) (closedBall 0 1) (closedBall (c q) r) := fun z hz => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 hz)
  exact hasWinding_zero_of_forall_ne_zero ((hσ c (IsManifold.chart_mem_maximalAtlas q)).comp
    ((c.continuousOn_symm.mono hball).comp (by fun_prop) hm)
    fun z hz => c.map_target (hball (hm hz))) fun z hz =>
    mul_ne_zero (pow_ne_zero _ (ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas _)
      (IsManifold.chart_mem_maximalAtlas q) (mem_chart_source ℂ _)
      (c.map_target (hball (hm hz))))) (h0 _ (mem_image_of_mem _ (hm hz)))

include hσ hτ in
open scoped Classical in
/-- **No turns.**  Two sections that differ along the curves by a positive function and a phase
have the same windings at their zeros, weighted by a function that jumps only across the
curves. -/
theorem sum_winding_mul_eq [CompactSpace S] {ι : Type*} [Fintype ι] {c : ι → Circle → S}
    (hc : IsArrangement c) {g : S → ℤ} (hg : ∀ p ∉ ⋃ i, range (c i), ∀ᶠ z in 𝓝 p, g z = g p)
    {A : ι → ℤ}
    (hA : ∀ i θ, (∀ j, j ≠ i → c i (Circle.exp θ) ∉ range (c j)) → HasJump g (c i) θ (A i))
    {P : Finset S} (hσ0 : ∀ p ∉ P, σ p ≠ 0) (hτ0 : ∀ p ∉ P, τ p ≠ 0) {r : S → ℝ}
    (hr : ∀ q ∈ P, 0 < r q ∧ closedBall (chartAt ℂ q q) (r q) ⊆ (chartAt ℂ q).target)
    (hdisj : (P : Set S).PairwiseDisjoint
      fun q => (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (r q))
    (hdc : ∀ q ∈ P, ∀ i,
      Disjoint ((chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (r q)) (range (c i)))
    {n m : S → ℤ}
    (hn : ∀ q ∈ P, HasWinding (fun z => IND.quarticComponent σ (chartAt ℂ q)
      ((chartAt ℂ q).symm (chartAt ℂ q q + r q * z))) (n q))
    (hm : ∀ q ∈ P, HasWinding (fun z => IND.quarticComponent τ (chartAt ℂ q)
      ((chartAt ℂ q).symm (chartAt ℂ q q + r q * z))) (m q))
    (hφ : ∀ i, ∃ φ : Circle → ℝ, Continuous φ ∧ ∀ t, σ (c i t) ≠ 0 ∧
      ∃ ρ : ℝ, 0 < ρ ∧ τ (c i t) = ρ * Complex.exp (φ t * Complex.I) * σ (c i t)) :
    ∑ q ∈ P, n q * g q = ∑ q ∈ P, m q * g q := by
  set h : S → ℂ := fun x => τ x / σ x
  have hh : ContinuousOn h (P : Set S)ᶜ := fun p hp =>
    (continuousAt_section_div hσ hτ (hσ0 p hp)).continuousWithinAt
  have h0 : ∀ p ∉ P, h p ≠ 0 := fun p hp => div_ne_zero (hτ0 p hp) (hσ0 p hp)
  have hcirc : ∀ q ∈ P, ∀ z : ℂ, ‖z‖ = 1 →
      (chartAt ℂ q).symm (chartAt ℂ q q + r q * z) ∉ P := by
    intro q hq z hz hP
    set e := chartAt ℂ q
    have hmem : e q + r q * z ∈ closedBall (e q) (r q) := by
      simp [dist_eq_norm, hz, abs_of_pos (hr q hq).1]
    have he : e.symm (e q + r q * z) = q := by
      by_contra hne
      exact Set.disjoint_left.1 (hdisj hP hq hne)
        ⟨_, mem_closedBall_self (hr _ hP).1.le, (chartAt ℂ _).left_inv (mem_chart_source ℂ _)⟩
        ⟨_, hmem, rfl⟩
    have := congrArg e he
    rw [e.right_inv ((hr q hq).2 hmem), add_eq_left, mul_eq_zero,
      or_iff_right (Complex.ofReal_ne_zero.2 (hr q hq).1.ne')] at this
    simp [this] at hz
  have hwind : ∀ q ∈ P, HasWinding
      (fun z => h ((chartAt ℂ q).symm (chartAt ℂ q q + r q * z))) (m q - n q) := by
    intro q hq
    set e := chartAt ℂ q
    have hmem : MapsTo (fun z : ℂ => e q + r q * z) (sphere 0 1) (closedBall (e q) (r q)) :=
      fun z hz => by simp [dist_eq_norm, mem_sphere_zero_iff_norm.1 hz, abs_of_pos (hr q hq).1]
    obtain ⟨k, hk⟩ := exists_hasWinding (g := fun z => h (e.symm (e q + r q * z)))
      (hh.comp ((e.continuousOn_symm.mono (hr q hq).2).comp (by fun_prop) hmem)
        fun z hz => hcirc q hq z (mem_sphere_zero_iff_norm.1 hz))
      fun z hz => h0 _ (hcirc q hq z hz)
    have he := (((hn q hq).mul hk).congr fun z hz => ?_).unique (hm q hq)
    · rwa [show k = m q - n q by linarith] at hk
    · simp only [h, IND.quarticComponent]
      rw [mul_assoc, mul_div_cancel₀ _ (hσ0 _ (hcirc q hq z hz))]
  have hN : ∀ i, ∃ ϑ : ℝ → ℝ, Continuous ϑ ∧ (∀ θ, Complex.exp (ϑ θ * Complex.I) =
      h (c i (Circle.exp θ)) / ‖h (c i (Circle.exp θ))‖) ∧
      ϑ (2 * π) - ϑ 0 = 2 * π * ((0 : ℤ) : ℝ) := by
    intro i
    obtain ⟨φ, hφc, hφe⟩ := hφ i
    refine ⟨fun θ => φ (Circle.exp θ), hφc.comp Circle.exp.continuous, fun θ => ?_, by simp⟩
    obtain ⟨hne, ρ, hρ, he⟩ := hφe (Circle.exp θ)
    simp only [h, he, mul_div_assoc, div_self hne, mul_one, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hρ.le, Complex.norm_exp_ofReal_mul_I]
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hρ.ne')]
  have hs := sum_winding_mul_eq_sum_turn hc hg hA hh h0 hr hdisj hdc hwind hN
  simp only [mul_zero, Finset.sum_const_zero, sub_mul, Finset.sum_sub_distrib] at hs
  linarith

end FloerAnalysis
