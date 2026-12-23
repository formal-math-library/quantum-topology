/-
Rectangles that are regular in every turn in which their height is not small.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleSetting
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTurnedClass

/-!
# Regularity in the turned frames

Chart families along rectangles exist from a height on.  A rectangle turned `n` times has its
height for even `n` and the dual height for odd `n`, and one of the two is at least a fifth; each
vertex is at an infinite end in two turns of different parity.  So a rectangle is asked to be
regular in each of the four turns in which its height is not small.

## Main definitions

* `FloerAnalysis.IsRegularInFrames`: regular in every turn in which its height is at least a fifth.

## Main results

* `FloerAnalysis.fifth_le_or_fifth_le_dualHeight`: a height or its dual is at least a fifth.
* `FloerAnalysis.IsRegularInFrames.regular_or_turned`: it is regular in one of two frames.
-/

open Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal Real

noncomputable section

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- The rectangle `q` is regular in each of its four turns in which its height is at least a
fifth, so that every vertex is at an infinite end in one of them. -/
def IsRegularInFrames (a b c e : Fin d → Circle → S) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (J : RectangleFields S d)
    (q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) : Prop :=
  (1 / 5 ≤ q.1 → IsRegularRectangle a b c e p J q ∧
    IsRegularRectangle c e a b p (turnedFamily (turnedFamily J)) (turnPair (turnPair q))) ∧
  (1 / 5 ≤ dualHeight q.1 → IsRegularRectangle b c e a p (turnedFamily J) (turnPair q) ∧
    IsRegularRectangle e a b c p (turnedFamily (turnedFamily (turnedFamily J)))
      (turnPair (turnPair (turnPair q))))

/-- A height or its dual is at least a fifth. -/
theorem fifth_le_or_fifth_le_dualHeight {h : ℝ} (hh : 0 < h) :
    1 / 5 ≤ h ∨ 1 / 5 ≤ dualHeight h := by
  by_contra! hlt
  have hd := exp_neg_dualHeight hh
  have hπ : π * (1 / 5) < Real.log 2 := by
    linarith [Real.pi_lt_d2, Real.log_two_gt_d9]
  have key : ∀ r < (1 / 5 : ℝ), 1 / 2 < Real.exp (-(π * r)) := fun r hr => by
    rw [← Real.exp_log (show (0 : ℝ) < 1 / 2 by norm_num), Real.exp_lt_exp, one_div,
      Real.log_inv]
    linarith [mul_lt_mul_of_pos_left hr Real.pi_pos]
  linarith [key h hlt.1, key _ hlt.2]

/-- A rectangle regular in all turns is regular in one of two frames. -/
theorem IsRegularInFrames.regular_or_turned {a b c e : Fin d → Circle → S} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {J : RectangleFields S d}
    {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hreg : IsRegularInFrames a b c e p J q) (hq : 0 < q.1) :
    (1 / 5 ≤ q.1 ∧ IsRegularRectangle a b c e p J q) ∨
      IsRegularRectangle b c e a p (turnedFamily J) (turnPair q) :=
  (fifth_le_or_fifth_le_dualHeight hq).imp (fun h => ⟨h, (hreg.1 h).1⟩) fun h => (hreg.2 h).1

end FloerAnalysis
