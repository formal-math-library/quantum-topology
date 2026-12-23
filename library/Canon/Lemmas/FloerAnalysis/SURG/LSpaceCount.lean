/-
Counting the hooks of a knot with an L-space surgery.
-/
import Canon.Lemmas.FloerAnalysis.ALG.StaircaseHypothesis
import Canon.Lemmas.FloerAnalysis.SURG.ClassSplitting
import Canon.Lemmas.FloerAnalysis.SURG.HookWindow
import Canon.Lemmas.FloerAnalysis.SURG.LSpaceEndgame
import Mathlib.Algebra.Order.Group.Unbundled.Int

/-!
# From an L-space surgery to hooks of rank one

If the total rank of the surgery of slope `p` is at most `p` and grows by at most one with the
slope, then it is at most `n` for every slope `n ≥ p`.  By the large surgery formula it is the sum
of the odd ranks of the hooks in the window of `n`, so every hook has rank one.

## Main results

* `FloerAnalysis.Surgery.total_le_slope`.
* `FloerAnalysis.Surgery.IsStaircaseOf.of_slopeWindow`: a staircase from the large surgery formula.
-/

open HeegaardFloer KnotFloer Finsupp Module

open scoped Manifold

namespace FloerAnalysis.Surgery

/-- A total that is at most the slope at one slope and grows by at most one per step stays at
most the slope. -/
theorem total_le_slope {T : ℤ → ℕ} {p : ℤ} (hp : (T p : ℤ) ≤ p)
    (hstep : ∀ n, p ≤ n → T (n + 1) ≤ T n + 1) : ∀ n, p ≤ n → (T n : ℤ) ≤ n := by
  intro n hn
  induction n, hn using Int.leInduction with
  | base => exact hp
  | succ n hn ih =>
    have := hstep n hn
    omega

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {G : Type} [Fintype G] {D : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2)} {A M : G → ℤ}

/-- **A staircase from the large surgery formula.**  The full complex of a knot is a staircase
when the total ranks `T` of the surgeries are at most `p` at the slope `p`, grow by at most one
with the slope and, for large slopes, are the sums of the ranks of the hooks over the window. -/
theorem IsStaircaseOf.of_slopeWindow (sq : D ∘ₗ D = 0)
    (fil : ∀ p q, D (single p 1) q ≠ 0 → q.2 ≤ p.2 ∧ q.2 + A q.1 ≤ p.2 + A p.1)
    (shift : ∀ x y a b, D (single (x, a + 1) 1) (y, b + 1) = D (single (x, a) 1) (y, b))
    (deg : ∀ p q, D (single p 1) q ≠ 0 → M q.1 + 2 * q.2 = M p.1 + 2 * p.2 - 1)
    (model : GridConcordance.IsHatKnotComplex K (columnComplex D A M sq fil deg))
    {T : ℤ → ℕ} {p N : ℤ} (hp : (T p : ℤ) ≤ p) (hstep : ∀ n, p ≤ n → T (n + 1) ≤ T n + 1)
    (hlarge : ∀ n, N ≤ n →
      T n = ∑ s ∈ slopeWindow n, regionRank D A {p : ℤ × ℤ | max p.1 (p.2 - s) = 0}) :
    IsStaircaseOf K D A M where
  sq := sq
  fil := fil
  shift := shift
  deg := deg
  model := model
  hook s := by
    set n := max (max p N) (2 * |s| + 1) with hn
    have hT := total_le_slope hp hstep n ((le_max_left p N).trans (le_max_left _ _))
    have hs : 2 * |s| + 1 ≤ n := le_max_right _ _
    have := le_abs_self s
    have := neg_abs_le s
    refine regionRank_max_eq_one_of_sum_le sq fil (sum_negOnePow_of_model model) (slopeWindow n) ?_
      (mem_slopeWindow.2 (by omega))
    rw [← hlarge n ((le_max_right p N).trans (le_max_left _ _))]
    have := card_slopeWindow (show 0 < n by omega)
    omega

end FloerAnalysis.Surgery
