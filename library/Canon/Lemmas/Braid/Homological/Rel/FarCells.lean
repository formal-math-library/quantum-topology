import Canon.Lemmas.Braid.Homological.Rel.CellMaps
import Canon.Lemmas.Braid.Homological.Rel.RigidStandard

/-!
# Half twists away from a cell

The half twist `σ_i` of the disc with the standard punctures moves only the points at distance
less than `2 / (n + 1)` from the midpoint of `p_i` and `p_{i+1}`.  The edge from `p_a` to
`p_{a+1}` stays away from that disc as soon as `a` and `i` differ by at least two, so the lift of
`σ_i` fixes every point of the lower section above a pair of points of such edges, and the map
that it induces on relative homology fixes the classes of the cells of these edges.

## Main results

* `Braid.LKCover.lift_halfTwist_lowerSec_of_le`: the lift of a half twist fixes the lower section
  above pairs of points outside the twist.
* `Braid.LKCover.relMap_lift_halfTwist_triCell_of_far`: the half twists far from the cell of an
  edge fix its class.
-/

open Metric AlgebraicTopology

namespace Braid

namespace LKCover

variable {n : ℕ}

/-- The lift of the half twist `σ_i` fixes the lower section above a pair of points at distance
at least `2 / (n + 1)` from the midpoint of `p_i` and `p_{i+1}`. -/
theorem lift_halfTwist_lowerSec_of_le (i : Fin (n - 1)) {x y : ℂ}
    (h : IsLowerPair (standardPunctures n) x y)
    (hx : 2 / ((n : ℝ) + 1) ≤ ‖x - (standardMid n i : ℂ)‖)
    (hy : 2 / ((n : ℝ) + 1) ≤ ‖y - (standardMid n i : ℂ)‖) :
    lift (standardPunctures n) (halfTwist n i) (lowerSec h) = lowerSec h :=
  lift_halfTwist_of_le i h.left_notMem h.right_notMem
    (fun hxy => h.ne (congrArg Subtype.val hxy)) hx hy (lowerSec h) (proj_lowerSec h)

/-- A real number between `p_a` and `p_{a+1}` is at distance at least `2 / (n + 1)` from the
midpoint of `p_i` and `p_{i+1}` when `a` and `i` differ by at least two. -/
theorem le_norm_sub_standardMid_of_far {a i : ℕ} (hia : a + 1 < i ∨ i + 1 < a) {x : ℝ}
    (h1 : standardCoord n a < x) (h2 : x < standardCoord n (a + 1)) :
    2 / ((n : ℝ) + 1) ≤ ‖(x : ℂ) - (standardMid n i : ℂ)‖ := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hmid : standardMid n i = standardCoord n i + 1 / ((n : ℝ) + 1) := by
    rw [standardMid, standardCoord]
    field_simp
    ring
  have h2u : (2 : ℝ) / ((n : ℝ) + 1) = 2 * (1 / ((n : ℝ) + 1)) := by ring
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  rw [h2u, hmid]
  rcases hia with hia | hia
  · have h3 : standardCoord n (a + 1) ≤ standardCoord n (i - 1) :=
      standardCoord_le_standardCoord n (by omega)
    have h4 := standardCoord_succ n (i - 1)
    rw [show i - 1 + 1 = i by omega, h2u] at h4
    rw [abs_sub_comm, abs_of_pos (by linarith)]
    linarith
  · have h3 : standardCoord n (i + 2) ≤ standardCoord n a :=
      standardCoord_le_standardCoord n (by omega)
    have h4 := standardCoord_succ n i
    have h5 := standardCoord_succ n (i + 1)
    rw [h2u] at h4 h5
    rw [abs_of_pos (by linarith)]
    linarith

variable (n) (a : Fin (n - 1)) {η : ℝ} (hη : 0 < η) (hη' : 3 * η < 2 / ((n : ℝ) + 1))
  {δ δ' : ℝ}

/-- **The half twists away from an edge fix its triangle cell.**  If `a` and `i` differ by at
least two, the map induced by the lift of `σ_i` carries the class of the triangle cell of the
edge from `p_a` to `p_{a+1}` to the class of the same cell. -/
theorem relMap_lift_halfTwist_triCell_of_far (i : Fin (n - 1))
    (hia : (a : ℕ) + 1 < i ∨ (i : ℕ) + 1 < a)
    (hB : Set.MapsTo (lift (standardPunctures n) (halfTwist n i))
      (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ))
      (over (standardPunctures n) (PairConfig.badSet (standardPunctures n) 2 δ')))
    (hηδ : η < δ) :
    relMap (standardPunctures n)
        ((lift (standardPunctures n) (halfTwist n i) :
          LKCover (standardPunctures n) ≃ₜ LKCover (standardPunctures n)) :
          C(LKCover (standardPunctures n), LKCover (standardPunctures n)))
        (lift_deck (standardPunctures n) (halfTwist n i)) hB 2 (triCell n a δ hη hη') =
      triCell n a δ' hη hη' := by
  rw [relMap_triCell n a hη hη' _ _ hB hηδ, triCell_eq]
  congr 1
  ext z
  exact lift_halfTwist_lowerSec_of_le i (isLowerPair_of_mem_cellDom z.2)
    (le_norm_sub_standardMid_of_far hia z.2.1 z.2.2.1)
    (le_norm_sub_standardMid_of_far hia z.2.2.2.1 z.2.2.2.2.1)

end LKCover

end Braid
