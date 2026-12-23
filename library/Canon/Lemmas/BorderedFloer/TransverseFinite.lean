/-
Transverse closed curves in the punctured torus cross finitely often.
-/
import Canon.BorderedFloer.DecoratedCurve
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-!
# Transverse curves cross finitely often

The pairs of parameters in a closed period at which two transverse immersed closed curves meet in the
torus are isolated in a compact square, so there are finitely many.

This file contains a lemma only.

## Main results

* `BorderedFloer.finite_crossings_of_transverse`: finitely many crossings in a closed period.
-/

open Set Filter
open scoped Topology

namespace BorderedFloer

/-- Immersed closed curves with independent velocities wherever their images in the torus meet
have finitely many pairs of parameters in a closed period at which they meet. -/
theorem finite_crossings_of_transverse {γ γ' : ℝ → ℝ × ℝ} (h : IsImmersedCurve γ)
    (h' : IsImmersedCurve γ')
    (ht : ∀ s t p, γ s = γ' t + latticePoint p →
      (deriv γ s).1 * (deriv γ' t).2 - (deriv γ s).2 * (deriv γ' t).1 ≠ 0) :
    {x : ℝ × ℝ | x.1 ∈ Icc 0 1 ∧ x.2 ∈ Icc 0 1 ∧ ∃ p, γ x.1 = γ' x.2 + latticePoint p}.Finite := by
  by_contra hinf
  obtain ⟨x, -, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf
    (isCompact_Icc.prod isCompact_Icc) (fun y hy => ⟨hy.1, hy.2.1⟩)
  let G : ℝ × ℝ → ℝ × ℝ := fun y => γ y.1 - γ' y.2
  have hG : Continuous G := (h.1.1.comp continuous_fst).sub (h'.1.1.comp continuous_snd)
  have hfreq : ∃ᶠ y in 𝓝[≠] x, ∃ p, G y = latticePoint p := by
    refine (accPt_iff_frequently_nhdsNE.1 hx).mono fun y hy => ?_
    obtain ⟨p, hp⟩ := hy.2.2
    exact ⟨p, by simp [G, hp]⟩
  have hsmall : ∀ᶠ y in 𝓝[≠] x, dist (G y) (G x) < 1 / 2 :=
    nhdsWithin_le_nhds (hG.continuousAt.eventually (Metric.ball_mem_nhds _ (by norm_num)))
  obtain ⟨p₀, hp₀⟩ : ∃ p₀, G x = latticePoint p₀ := by
    have hcl : IsClosed (range latticePoint) := by
      rw [show latticePoint = Prod.map (Int.cast : ℤ → ℝ) Int.cast from rfl, Set.range_prodMap]
      exact Int.isClosedEmbedding_coe_real.isClosed_range.prod
        Int.isClosedEmbedding_coe_real.isClosed_range
    have : x ∈ closure (G ⁻¹' range latticePoint) :=
      mem_closure_iff_frequently.2 ((hfreq.filter_mono nhdsWithin_le_nhds).mono
        fun y ⟨p, hp⟩ => ⟨p, hp.symm⟩)
    rw [(hcl.preimage hG).closure_eq] at this
    obtain ⟨p, hp⟩ := this
    exact ⟨p, hp.symm⟩
  let a := deriv γ x.1
  let b := deriv γ' x.2
  have hab : a.1 * b.2 - a.2 * b.1 ≠ 0 := ht x.1 x.2 p₀ (eq_add_of_sub_eq' hp₀)
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a -
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b
  have hL : HasFDerivAt G L x :=
    ((((h.2.1.differentiable (by simp)) x.1).hasDerivAt.hasFDerivAt).comp x hasFDerivAt_fst).sub
      ((((h'.2.1.differentiable (by simp)) x.2).hasDerivAt.hasFDerivAt).comp x hasFDerivAt_snd)
  have hinj : LinearMap.ker (L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun z hz => ?_
    have h1 := congrArg Prod.fst hz
    have h2 := congrArg Prod.snd hz
    simp [L] at h1 h2
    have e1 : z.1 * (a.1 * b.2 - a.2 * b.1) = 0 := by linear_combination b.2 * h1 - b.1 * h2
    have e2 : z.2 * (a.1 * b.2 - a.2 * b.1) = 0 := by linear_combination a.2 * h1 - a.1 * h2
    exact Prod.ext ((mul_eq_zero.1 e1).resolve_right hab) ((mul_eq_zero.1 e2).resolve_right hab)
  obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith _ hinj
  have hne : ∀ᶠ y in 𝓝[≠] x, G y ≠ latticePoint p₀ :=
    hL.eventually_ne ⟨K, hK⟩
  obtain ⟨y, ⟨p, hp⟩, hd, hn⟩ := (hfreq.and_eventually (hsmall.and hne)).exists
  rw [hp, hp₀] at hd
  refine hn (hp.trans (congrArg latticePoint ?_))
  simp only [latticePoint, Prod.dist_eq, Int.dist_cast_real, max_lt_iff] at hd
  have key : ∀ m n : ℤ, dist m n < 1 / 2 → m = n := fun m n h => by
    by_contra hmn
    rw [Int.dist_eq] at h
    have : (1 : ℝ) ≤ |((m - n : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hmn)
    push_cast at this
    linarith
  exact Prod.ext (key _ _ hd.1) (key _ _ hd.2)

end BorderedFloer
