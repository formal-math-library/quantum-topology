/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Checks.Knot.CassonGordonWitt
import Canon.Lemmas.Manifold.DeRhamPeriods.Comparison
import Canon.Lemmas.Manifold.LocalCohomology.Relative

/-!
# When the Casson–Gordon invariant is zero

The Casson–Gordon invariant of a character is the element of `ℚ ⊗ W(ℂ(t))` formed from the twisted
and the ordinary intersection form of a bounding pair.  Every bounding pair has both forms, so the
condition that the invariant is zero needs no choice but the pair.

## Main results

* `Checks.CassonGordonTau.hasZero_iff_exists_tau_eq_zero`: the invariant is zero in the sense of the
  library exactly when the element of some bounding pair is zero.
-/

open scoped LaurentPolynomial Manifold ContDiff
open AlgebraicTopology Metric Manifold
open SingularHomology (integralH1)
open Knot (Link IsSmoothCyclicBranchedCover IsCassonGordonBoundingPair IsTwistedIntersectionMatrix
  HasZeroCassonGordonTau)

noncomputable section

namespace Checks.CassonGordonTau

/-- The ordinary intersection form of a compact four-manifold has a matrix. -/
theorem exists_isOrdinaryMatrix_of_compactSpace {W : Type} [TopologicalSpace W] [T2Space W]
    [CompactSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    {oW : Manifold.Orientation (𝓡∂ 4) W} {z : singularChain W 4}
    (hz : Manifold.IsFundamentalCycle oW z) :
    ∃ (l : ℕ) (S : Matrix (Fin l) (Fin l) ℝ), IsOrdinaryMatrix z S := by
  have hb : IsClosed ((𝓡∂ 4).boundary W) := (𝓡∂ 4).isClosed_boundary (n := ∞) (by simp)
  have hR : ∀ x ∈ (𝓡∂ 4).boundary W,
      ∀ᶠ y in nhds x, y ∈ (𝓡∂ 4).boundary W → y ∈ (𝓡∂ 4).boundary W := fun _ _ =>
    .of_forall fun _ h => h
  obtain ⟨e, -⟩ := DeRhamPeriods.exists_relativeDeRham_equiv hb subset_rfl hR (2 * 1)
  have := LocalCohomology.finiteDimensional_relative hb subset_rfl hR (2 * 1)
  have : Module.Finite ℝ (relativeCohomology ℝ W ℝ ((𝓡∂ 4).boundary W) (2 * 1)) :=
    Module.Finite.equiv e
  exact exists_isOrdinaryMatrix hz

/-- **The invariant `τ` is zero exactly when its element of `ℚ ⊗ W(ℂ(t))` is.**  The element is
formed from the twisted and the ordinary intersection form of a bounding pair, for a cover of prime
power degree and a character of prime power order; by `Checks.CassonGordonTau.tau_eq_of_pairs` it
does not depend on these choices. -/
theorem hasZero_iff_exists_tau_eq_zero {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {m : ℕ}
    {χ : integralH1 M →+ ZMod m} :
    HasZeroCassonGordonTau K o p χ ↔
      ∃ (n : ℕ) (hn : IsPrimePow n) (hm : IsPrimePow m) (hc : IsSmoothCyclicBranchedCover n K o p)
        (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
        (_ : IsManifold (𝓡∂ 4) ∞ W) (oW : Manifold.Orientation (𝓡∂ 4) W) (r : ℕ)
        (z : singularChain W 4) (a : singularCochain W (ZMod m × ℤ) 1)
        (h : IsCassonGordonBoundingPair K o p χ oW r z a)
        (k : ℕ) (A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]) (hA : IsTwistedIntersectionMatrix oW a z A)
        (l : ℕ) (S : Matrix (Fin l) (Fin l) ℝ) (hS : IsOrdinaryMatrix z S),
        tau (twistedForm hn hm hc h hA) (ordinaryForm hS) r = 0 := by
  constructor
  · intro h0
    obtain ⟨⟨n, hn, hc⟩, hm, W, _, _, _, oW, r, z, a, k, A, -, -, h, hA, -⟩ := id h0
    have := h.2.2.1
    have := h.2.2.2.1
    obtain ⟨l, S, hS⟩ := exists_isOrdinaryMatrix_of_compactSpace hA.2.2.1
    exact ⟨n, hn, hm, hc, W, _, _, _, oW, r, z, a, h, k, A, hA, l, S, hS,
      (hasZero_iff_tau_eq_zero hn hm hc h hA hS).1 h0⟩
  · rintro ⟨n, hn, hm, hc, W, _, _, _, oW, r, z, a, h, k, A, hA, l, S, hS, h0⟩
    exact (hasZero_iff_tau_eq_zero hn hm hc h hA hS).2 h0

end Checks.CassonGordonTau
