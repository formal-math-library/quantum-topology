/-
A regluing along solid tori into a Hausdorff manifold: the new solid tori have the period of the
angle.
-/
import Canon.Clasper.FramedSurgery
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The new solid tori of a regluing are periodic

In the relation `Clasper.IsTubeRegluing` the new solid tori `ν x` have period `2π` in the angle.
Off the cores this follows from the exchange of the two angular coordinates, and in a Hausdorff
manifold it follows on the cores by continuity.  So, to present a Hausdorff manifold as reglued
along solid tori, it is enough that points of the new open solid tori with the same image agree
up to the period (`Clasper.isTubeRegluing_of_t2`).
-/

open scoped Manifold ContDiff

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' 1 M']

/-- A map and new solid tori which satisfy the conditions of a regluing along solid tori, with
injectivity of the new solid tori up to the period of the angle in place of the description of
their fibres, present a Hausdorff manifold as reglued: there the new solid tori are periodic. -/
theorem isTubeRegluing_of_t2 [T2Space M'] {ι : Type*} {o : Manifold.Orientation I M}
    {κ : ι → ℝ × ℂ → M} {o' : Manifold.Orientation I' M'} {f : M → M'} {ν : ι → ℝ × ℂ → M'}
    (h : ContMDiffOn I I' ∞ f (GraphClasper.tubeCores κ)ᶜ ∧
      Set.InjOn f (GraphClasper.tubeCores κ)ᶜ ∧
      (∀ p ∈ (GraphClasper.tubeCores κ)ᶜ, o.PreservesAt o' f p) ∧
      (∀ x, ContMDiffOn 𝓘(ℝ, ℝ × ℂ) I' ∞ (ν x) (Set.univ ×ˢ Metric.ball (0 : ℂ) 1)) ∧
      (∀ x, ∀ q ∈ Set.univ ×ˢ Metric.ball (0 : ℂ) 1,
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
          Manifold3.stdOrientationRealComplex).PreservesAt o' (ν x) q) ∧
      (∀ x x', ∀ q ∈ Set.univ ×ˢ Metric.ball (0 : ℂ) 1, ∀ q' ∈ Set.univ ×ˢ Metric.ball (0 : ℂ) 1,
        ν x q = ν x' q' → x = x' ∧ q.2 = q'.2 ∧
          Complex.exp ((q.1 : ℂ) * Complex.I) = Complex.exp ((q'.1 : ℂ) * Complex.I)) ∧
      (∀ x (s : ℝ), ν x (s, 0) ∉ f '' (GraphClasper.tubeCores κ)ᶜ) ∧
      (f '' (GraphClasper.tubeCores κ)ᶜ ∪ ⋃ x, ν x '' (Set.univ ×ˢ Metric.ball (0 : ℂ) 1)) =
        Set.univ ∧
      ∀ (x : ι) (t φ r : ℝ), r ∈ Set.Ioo (0 : ℝ) 1 →
        f (κ x (t, (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) =
          ν x (-φ, (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))) :
    IsTubeRegluing o κ o' f ν := by
  obtain ⟨hf, hinj, hor, hν, hνor, hνinj, hcore, hcover, hswap⟩ := h
  refine ⟨hf, hinj, hor, hν, hνor, fun x x' q hq q' hq' => ⟨hνinj x x' q hq q' hq', ?_⟩, hcore,
    hcover, hswap⟩
  rintro ⟨rfl, hv, hang⟩
  obtain ⟨s, v⟩ := q
  obtain ⟨s', v'⟩ := q'
  have hv' : v = v' := hv
  subst hv'
  have hang' : Complex.exp ((s : ℂ) * Complex.I) = Complex.exp ((s' : ℂ) * Complex.I) := hang
  have hneg : ∀ a : ℝ, Complex.exp (((-a : ℝ) : ℂ) * Complex.I) =
      (Complex.exp ((a : ℂ) * Complex.I))⁻¹ := fun a => by
    rw [← Complex.exp_neg]
    push_cast
    ring_nf
  have key : ∀ w : ℂ, w ≠ 0 → ‖w‖ < 1 → ν x (s, w) = ν x (s', w) := by
    intro w hw0 hw1
    have hr : ‖w‖ ∈ Set.Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.2 hw0, hw1⟩
    have h1 := hswap x (Complex.arg w) (-s) ‖w‖ hr
    have h2 := hswap x (Complex.arg w) (-s') ‖w‖ hr
    rw [neg_neg, Complex.norm_mul_exp_arg_mul_I] at h1 h2
    rw [← h1, ← h2, hneg, hneg, hang']
  by_cases hv0 : v = 0
  · subst hv0
    have hne : (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by norm_num)]
      exact ⟨le_rfl, zero_le_one⟩
    have hc : ∀ a : ℝ, ContinuousWithinAt (fun ρ : ℝ => ν x (a, (ρ : ℂ))) (Set.Ioo 0 1) 0 := by
      intro a
      have h1 : ContinuousOn (fun ρ : ℝ => ν x (a, (ρ : ℂ))) (Set.Ioo (-1) 1) := by
        refine (hν x).continuousOn.comp
          (continuous_const.prodMk Complex.continuous_ofReal).continuousOn fun ρ hρ => ?_
        refine ⟨Set.mem_univ _, ?_⟩
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        exact hρ
      exact (h1.continuousWithinAt (x := 0) ⟨by norm_num, by norm_num⟩).mono
        fun ρ hρ => ⟨by linarith [hρ.1], hρ.2⟩
    have h5 := tendsto_nhds_unique_of_eventuallyEq (hc s) (hc s')
      (Filter.eventually_of_mem self_mem_nhdsWithin fun ρ hρ => key (ρ : ℂ)
        (Complex.ofReal_ne_zero.2 hρ.1.ne')
        (by rw [Complex.norm_real, Real.norm_of_nonneg hρ.1.le]; exact hρ.2))
    simpa using h5
  · exact key v hv0 (mem_ball_zero_iff.1 hq.2)

end Clasper
