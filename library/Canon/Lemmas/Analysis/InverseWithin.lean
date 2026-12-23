/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-!
# Smoothness of an inverse up to the boundary

The inverse function theorem gives a smooth inverse near a point of an open set.  For a map that
is smooth within a set `s` which is not a neighbourhood of the point, such as a closed half-space
or a closed triangle, the existence of a local inverse is a separate matter, but its smoothness
is not: if `g` is a continuous left inverse of `f` on a set `t`, with values in `s`, and `f` is
`n` times continuously differentiable within `s` with invertible derivatives, then `g` is `n`
times continuously differentiable within `t`.  No extension of `f` beyond `s` is used: the
derivative of `g` within `t` is the inverse of that of `f`, and one argues by induction on the
order.

## Main results

* `ContDiffOn.of_leftInverse`: the statement above.
-/

open scoped Topology ContDiff
open Filter Set

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace E] {f : E → F}
  {g : F → E} {s : Set E} {t : Set F}

/-- A continuous left inverse, on a set `t` and with values in `s`, of a map that is `n` times
continuously differentiable within `s` with invertible derivatives is `n` times continuously
differentiable within `t`, for every natural number `n`. -/
theorem ContDiffOn.of_leftInverse_nat (hs : UniqueDiffOn 𝕜 s)
    (hinv : ∀ x ∈ s, ∃ A : E ≃L[𝕜] F, HasFDerivWithinAt f (A : E →L[𝕜] F) s x)
    (hg : ContinuousOn g t) (hmaps : MapsTo g t s) (hfg : ∀ y ∈ t, f (g y) = y) :
    ∀ n : ℕ, ContDiffOn 𝕜 n f s → ContDiffOn 𝕜 n g t
  | 0, _ => contDiffOn_zero.2 hg
  | n + 1, hf => by
    have ih : ContDiffOn 𝕜 n g t :=
      ContDiffOn.of_leftInverse_nat hs hinv hg hmaps hfg n (hf.of_le (by norm_cast; omega))
    have hcast : ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 := by norm_cast
    rw [hcast] at hf ⊢
    rw [contDiffOn_succ_iff_hasFDerivWithinAt (by simp)]
    intro y hy
    refine ⟨t, ?_, by simp,
      fun z => ContinuousLinearMap.inverse (fderivWithin 𝕜 f s (g z)), ?_, ?_⟩
    · rw [insert_eq_of_mem hy]
      exact self_mem_nhdsWithin
    · intro z hz
      obtain ⟨A, hA⟩ := hinv (g z) (hmaps hz)
      beta_reduce
      rw [hA.fderivWithin (hs _ (hmaps hz)), ContinuousLinearMap.inverse_equiv]
      refine HasFDerivWithinAt.of_local_left_inverse ?_ hA hz ?_
      · exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hg z hz)
          (eventually_mem_nhdsWithin.mono fun w hw => hmaps hw)
      · exact eventually_mem_nhdsWithin.mono fun w hw => hfg w hw
    · have h1 : ContDiffOn 𝕜 n (fderivWithin 𝕜 f s) s := hf.fderivWithin hs le_rfl
      have h2 : ContDiffOn 𝕜 n (fun z => fderivWithin 𝕜 f s (g z)) t := h1.comp ih hmaps
      intro z hz
      obtain ⟨A, hA⟩ := hinv (g z) (hmaps hz)
      have h3 : ContDiffAt 𝕜 n ContinuousLinearMap.inverse (fderivWithin 𝕜 f s (g z)) := by
        rw [hA.fderivWithin (hs _ (hmaps hz))]
        exact contDiffAt_map_inverse A
      exact h3.comp_contDiffWithinAt z (h2 z hz)

/-- **Smoothness of an inverse up to the boundary.**  Let `f` be `n` times continuously
differentiable within a set `s` of unique differentiability, with invertible derivative within
`s` at every point of `s`, and let `g` be continuous on `t`, map `t` into `s` and satisfy
`f (g y) = y` on `t`.  Then `g` is `n` times continuously differentiable within `t`. -/
theorem ContDiffOn.of_leftInverse {n : ℕ∞} (hf : ContDiffOn 𝕜 n f s) (hs : UniqueDiffOn 𝕜 s)
    (hinv : ∀ x ∈ s, ∃ A : E ≃L[𝕜] F, HasFDerivWithinAt f (A : E →L[𝕜] F) s x)
    (hg : ContinuousOn g t) (hmaps : MapsTo g t s) (hfg : ∀ y ∈ t, f (g y) = y) :
    ContDiffOn 𝕜 n g t := by
  rw [contDiffOn_iff_forall_nat_le]
  intro m hm
  exact ContDiffOn.of_leftInverse_nat hs hinv hg hmaps hfg m (hf.of_le (by exact_mod_cast hm))
