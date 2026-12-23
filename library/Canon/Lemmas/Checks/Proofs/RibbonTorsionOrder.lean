/-
The torsion orders of the two ends of a knot cobordism and of a ribbon concordance.
-/
import Canon.KnotFloer.TorsionCobordism.Proofs.Cobordism
import Canon.Lemmas.Checks.RibbonCobordism

/-!
# Torsion orders and ribbon concordances

The bound for the torsion orders of the ends of a knot cobordism, read from the other end, counts
local minima in place of local maxima.  So if there is a ribbon concordance from `K₀` to `K₁` with
`b` saddles, then `Ord_v(K₀) ≤ Ord_v(K₁) ≤ max (b, Ord_v(K₀))`.

## Main results

* `Checks.RibbonConcordance.torsionOrder_le_of_minima`: the bound that counts minima.
* `Checks.RibbonConcordance.torsionOrder_le_and_le`: the bounds for ribbon concordances.
-/

open Metric Knot KnotFloer
open scoped Manifold

namespace Checks.RibbonConcordance

variable {K₀ K₁ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **The other end.**  For a connected knot cobordism of genus `g` from `K₀` to `K₁` whose height
is a Morse function with `m` local minima, `Ord_v(K₁) ≤ max (m, Ord_v(K₀)) + 2 g`. -/
theorem torsionOrder_le_of_minima (S : SphereCobordism K₀ K₁) {g : ℕ} (hg : S.HasGenus g)
    (hM : S.IsMorse) :
    torsionOrder K₁ ≤ max {p ∈ S.carrier | 0 < p.2 ∧ p.2 < 1 ∧
      IsLocalMinOn Prod.snd S.carrier p}.encard (torsionOrder K₀) + 2 * (g : ℕ∞) := by
  have h := torsionOrder_le_max_maxima_add_two_mul_genus_proved.2 K₁ K₀
    (CobordismReversal.reverse S) g ((CobordismReversal.hasGenus_reverse_iff S g).2 hg)
    ((CobordismReversal.isMorse_reverse_iff S).2 hM)
  rwa [CobordismReversal.maxima_reverse, timeFlip.injective.injOn.encard_image] at h

/-- **Torsion orders of the ends of a ribbon concordance.**  If there is a ribbon concordance from
`K₀` to `K₁` with `b` saddles, the torsion order of `K₀` is at most that of `K₁`, which is at most
the larger of `b` and the torsion order of `K₀`. -/
theorem torsionOrder_le_and_le {F : ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ} {b : ℕ}
    (h : IsRibbonConcordanceWith K₀ K₁ F b) :
    torsionOrder K₀ ≤ torsionOrder K₁ ∧ torsionOrder K₁ ≤ max (b : ℕ∞) (torsionOrder K₀) := by
  obtain ⟨S, -, hg, hM, hmax, hmin⟩ := exists_sphereCobordism h
  constructor
  · have h1 := torsionOrder_le_max_maxima_add_two_mul_genus_proved.2 K₀ K₁ S 0 hg hM
    simpa [hmax] using h1
  · have h1 := torsionOrder_le_max_maxima_add_two_mul_genus_proved.2 K₁ K₀
      (CobordismReversal.reverse S) 0 ((CobordismReversal.hasGenus_reverse_iff S 0).2 hg)
      ((CobordismReversal.isMorse_reverse_iff S).2 hM)
    simpa [hmin] using h1

end Checks.RibbonConcordance
