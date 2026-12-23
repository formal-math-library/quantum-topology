/-
Increasing smooth functions on an interval extended to the line.
-/
import Canon.Lemmas.RibbonGraph.SmoothStep
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Extending increasing smooth functions

A smooth function with positive derivative on an open interval agrees on every closed subinterval
with a smooth function with positive derivative on the whole line.  Two such functions on two
intervals, the first lower, are pieces of one.

## Main results

* `Real.exists_increasing_extend`: the extension of one function.
* `Real.exists_increasing_join`: the common extension of two.
-/

open Set MeasureTheory
open scoped ContDiff

namespace Real

/-- A smooth function with positive derivative on `(p, q)` agrees on `[a, b] ⊆ (p, q)` with one
defined on the line. -/
theorem exists_increasing_extend {f : ℝ → ℝ} {p q a b : ℝ} (hf : ContDiffOn ℝ ∞ f (Ioo p q))
    (hf' : ∀ t ∈ Ioo p q, 0 < deriv f t) (hpa : p < a) (hab : a ≤ b) (hbq : b < q) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ t, 0 < deriv h t) ∧ ∀ t ∈ Icc a b, h t = f t := by
  obtain ⟨φ, hφ, hφ1, hφ0⟩ := RibbonGraphB.exists_contDiff_cutoff (E := ℝ)
    (isCompact_Icc (a := a) (b := b)) (Z := (Ioo p q)ᶜ) isOpen_Ioo.isClosed_compl
    (disjoint_compl_right_iff_subset.2 (Icc_subset_Ioo hpa hbq))
  -- the derivative of the extension, kept between `f'` and `1`
  set θ : ℝ → ℝ := fun t => φ t ^ 2 * deriv f t + (1 - φ t) ^ 2 with hθ
  have hθs : ContDiff ℝ ∞ θ := by
    rw [hθ]
    refine contDiff_iff_contDiffAt.2 fun t => ?_
    by_cases ht : t ∈ Ioo p q
    · have h1 : ContDiffAt ℝ ∞ (deriv f) t :=
        ((hf.deriv_of_isOpen isOpen_Ioo (by simp)).contDiffAt (isOpen_Ioo.mem_nhds ht))
      exact ((hφ.contDiffAt.pow 2).mul h1).add ((contDiffAt_const.sub hφ.contDiffAt).pow 2)
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hφ0 t ht] with s hs
      simp [hs]
  have hθpos : ∀ t, 0 < θ t := by
    intro t
    by_cases ht : φ t = 0
    · simp [hθ, ht]
    · have htI : t ∈ Ioo p q := by
        by_contra hc
        exact ht (hφ0 t hc).self_of_nhds
      have h1 : 0 < φ t ^ 2 * deriv f t := mul_pos (by positivity) (hf' t htI)
      have h2 : 0 ≤ (1 - φ t) ^ 2 := sq_nonneg _
      simp only [hθ]
      linarith
  have hθf : ∀ t ∈ Icc a b, θ t = deriv f t := fun t ht => by
    simp [hθ, (hφ1 t ht).self_of_nhds]
  set h : ℝ → ℝ := fun t => f a + ∫ s in a..t, θ s with hh
  have hd : ∀ t, HasDerivAt h (θ t) t := fun t =>
    ((hθs.continuous.integral_hasStrictDerivAt a t).hasDerivAt).const_add (f a)
  refine ⟨h, ?_, fun t => by rw [(hd t).deriv]; exact hθpos t, fun t ht => ?_⟩
  · refine contDiff_infty_iff_deriv.2 ⟨fun t => (hd t).differentiableAt, ?_⟩
    rw [show deriv h = θ from funext fun t => (hd t).deriv]
    exact hθs
  · have hsub : uIcc a t ⊆ Icc a b := by
      rw [uIcc_of_le ht.1]
      exact Icc_subset_Icc le_rfl ht.2
    have hfd : ∀ s ∈ uIcc a t, HasDerivAt f (θ s) s := fun s hs => by
      rw [hθf s (hsub hs)]
      exact ((hf.contDiffAt (isOpen_Ioo.mem_nhds
        (Icc_subset_Ioo hpa hbq (hsub hs)))).differentiableAt (by simp)).hasDerivAt
    simp only [hh]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hfd
      (hθs.continuous.intervalIntegrable a t)]
    ring

/-- Two smooth functions with positive derivatives on two intervals, the first lower at the right
end of a closed subinterval than the second at the left end of a later one, agree on these
subintervals with one smooth function with positive derivative. -/
theorem exists_increasing_join {f g : ℝ → ℝ} {p q p' q' a₀ a b b₀ : ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioo p q)) (hf' : ∀ t ∈ Ioo p q, 0 < deriv f t)
    (hg : ContDiffOn ℝ ∞ g (Ioo p' q')) (hg' : ∀ t ∈ Ioo p' q', 0 < deriv g t)
    (hpa : p < a₀) (ha : a₀ ≤ a) (haq : a < q) (hab : a < b) (hpb : p' < b) (hb : b ≤ b₀)
    (hbq : b₀ < q') (hfg : f a < g b) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ t, 0 < deriv h t) ∧ (∀ t ∈ Icc a₀ a, h t = f t) ∧
      ∀ t ∈ Icc b b₀, h t = g t := by
  obtain ⟨F, hF, hF', hFf⟩ := exists_increasing_extend hf hf' hpa ha haq
  obtain ⟨G, hG, hG', hGg⟩ := exists_increasing_extend hg hg' hpb hb hbq
  obtain ⟨h, hh, hh', hl, hr⟩ := RibbonGraphB.exists_smooth_increasing_glue hF hG hF' hG' hab
    (by rw [hFf a ⟨ha, le_rfl⟩, hGg b ⟨le_rfl, hb⟩]; exact hfg)
  exact ⟨h, hh, hh', fun t ht => (hl t ht.2).trans (hFf t ht),
    fun t ht => (hr t ht.1).trans (hGg t ht)⟩

end Real
