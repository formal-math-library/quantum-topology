/-
The form of the tropical seed after a flip.
-/
import Canon.Lemmas.Cluster.FlipGram.Boundary
import Canon.Lemmas.Cluster.FlipGram.Segment
import Canon.Lemmas.Cluster.FlipGram.SingleVertex

/-!
# The quiver after a flip

The form of the vectors after the flip (`Cluster.FlipSeed.Kind`) is that of the two triangles
glued along the other diagonal: the pull-back of `Cluster.FlipSeed.quadForm` along a quarter turn.

* `Cluster.FlipSeed.kindPairing_eq_quadForm`: the form of the vectors after the flip.
* `Cluster.FlipSeed.quadForm_skew`: the form is antisymmetric.
-/

namespace Cluster

namespace FlipSeed

variable {m : ℤ} {p r : ℤ × ℤ}

/-- The form of the vectors after the flip is that of the flipped quadrilateral, read in the
order in which a boundary vertex with a segment comes second unless both are such. -/
theorem kindPairing_eq_quadForm (hp : InQuad m p) (hr : InQuad m r)
    (hpr : Kind.of m p = .grown → Kind.of m r = .grown) :
    partsPairing m p r ((Kind.of m p).parts m p) ((Kind.of m r).parts m r) =
      quadForm m (turn p) (turn r) := by
  cases hk : Kind.of m p
  · exact partsPairing_east hp hr hk
  · exact partsPairing_west hp hr hk
  · exact partsPairing_diagonal hp hr hk
  · rw [hpr hk]
    exact partsPairing_grown hp hr hk (hpr hk)
  · exact partsPairing_fixed hp hr hk

/-- The arrows of the quadrilateral are antisymmetric. -/
theorem pairing_skew (u v : ℤ × ℤ) : pairing u v = -pairing v u := by
  simp only [pairing, ind]
  rcases (by omega : v.1 = u.1 ∨ v.1 = u.1 + 2 ∨ v.1 = u.1 - 2 ∨
    (v.1 ≠ u.1 ∧ v.1 ≠ u.1 + 2 ∧ v.1 ≠ u.1 - 2)) with h | h | h | h
  all_goals (try simp (disch := omega) only [if_neg])
  all_goals (try split_ifs)
  all_goals omega

/-- The form of the quadrilateral is antisymmetric. -/
theorem quadForm_skew (m : ℤ) (u v : ℤ × ℤ) : quadForm m u v = -quadForm m v u := by
  have h : OnOneSide m u v ↔ OnOneSide m v u := by simp only [OnOneSide]; omega
  simp only [quadForm, h, pairing_skew u v]
  split_ifs <;> ring

end FlipSeed

end Cluster
