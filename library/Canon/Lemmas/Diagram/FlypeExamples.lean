/-
Diagrams of the knots 6_3 and 8_17 and of the unknot that differ by flypes.
-/
import Canon.Lemmas.Diagram.TurnOver

/-!
# Diagrams of the knots `6_3` and `8_17` and of the unknot for tests of flypes

The knot `6_3` is the closure of the braid `σ₂⁻² σ₁² σ₂⁻¹ σ₁` on three strands.  Its closed braid
diagram has six crossings and is alternating: the crossings `0`, `1` come from `σ₂⁻²`, the
crossings `2`, `3` from `σ₁²`, the crossing `4` from `σ₂⁻¹` and the crossing `5` from `σ₁`.  At
every crossing the dart `0` is the incoming end of the under strand.

The knot `8_17` is the closure of the braid `σ₁² σ₂⁻¹ σ₁ σ₂⁻¹ σ₁ σ₂⁻²` on three strands; its
closed braid diagram has eight crossings, numbered along the braid, and is alternating.

The closure of the braid `σ₁ σ₂⁻¹ σ₃` on four strands is a diagram of the unknot with three
crossings, each of them nugatory.

The diagram `twoCurls` consists of two separate diagrams of the unknot with one crossing each; it
is a diagram in two pieces.

The diagram `threeKinksHopf` consists of the diagram with three nugatory crossings and, beside it,
the standard diagram of the Hopf link; `threeKinksFlypedHopf` and `threeKinksFlypedHopfTurned`
have the second diagram with three nugatory crossings in place of the first, the Hopf link being
seen from one side of the sphere or from the other.

The diagram `kinksAndCurl` consists of the diagram with three nugatory crossings and, apart from
it, a diagram of the unknot with one crossing; in `kinksAndCurlCrossed` the middle kink of the
first piece has gone over to the second piece.

The diagrams `twoKinksCircle` and `threeKinksCircle` consist of a diagram of the unknot with two or
three nugatory crossings and, apart from it, a circle without crossings.  The diagram
`curlAndKinks` consists of a diagram of the unknot with one crossing and one with two.

This file lists the arc tables of these diagrams and of diagrams obtained from them by flypes, for
use in tests.  The tables are written out entry by entry and do not mention flypes.

* `Diagram.FlypeExample.not_iso_sixThree_sixThreeFlyped`: the closed braid diagram of `6_3` and
  the second diagram of `6_3` differ by no relabelling.
* `Diagram.FlypeExample.iso_sixThreeFlyped_turnOver`: the second diagram of `6_3` is the closed
  braid diagram seen from the other side of the sphere, up to a relabelling.
* `Diagram.FlypeExample.not_iso_threeKinks_threeKinksFlyped`: the two diagrams of the unknot with
  three nugatory crossings differ by no relabelling.
* `Diagram.FlypeExample.not_iso_threeKinks_threeKinksTwice`: nor do the first and the fourth.
-/

namespace Diagram

namespace FlypeExample

/-- The arcs of the closed braid diagram of `σ₂⁻² σ₁² σ₂⁻¹ σ₁`. -/
def sixThreeEdge : Fin 6 × ZMod 4 → Fin 6 × ZMod 4
  | (0, 0) => (5, 1)
  | (0, 1) => (4, 2)
  | (0, 2) => (1, 1)
  | (0, 3) => (1, 0)
  | (1, 0) => (0, 3)
  | (1, 1) => (0, 2)
  | (1, 2) => (4, 1)
  | (1, 3) => (2, 0)
  | (2, 0) => (1, 3)
  | (2, 1) => (3, 0)
  | (2, 2) => (3, 3)
  | (2, 3) => (5, 2)
  | (3, 0) => (2, 1)
  | (3, 1) => (4, 0)
  | (3, 2) => (5, 3)
  | (3, 3) => (2, 2)
  | (4, 0) => (3, 1)
  | (4, 1) => (1, 2)
  | (4, 2) => (0, 1)
  | (4, 3) => (5, 0)
  | (5, 0) => (4, 3)
  | (5, 1) => (0, 0)
  | (5, 2) => (2, 3)
  | (5, 3) => (3, 2)

instance : Fact (Diagram.IsPlanarPairing sixThreeEdge) := ⟨by decide +kernel⟩

/-- `sixThreeEdge` exchanges the two ends of every arc. -/
theorem sixThreeEdge_edge : ∀ d, sixThreeEdge (sixThreeEdge d) = d := by decide

/-- The two ends of an arc of `sixThreeEdge` are different darts. -/
theorem sixThreeEdge_ne : ∀ d, sixThreeEdge d ≠ d := by decide

/-- The closed braid diagram of `σ₂⁻² σ₁² σ₂⁻¹ σ₁`, a diagram of the knot `6_3` with six
crossings. -/
abbrev sixThree : PD :=
  ⟨6, sixThreeEdge, sixThreeEdge_edge, sixThreeEdge_ne, PD.overOfOdd fun _ => true,
    PD.overOfOdd_rot _, 0⟩

/-- The darts of `sixThree` along which the knot leaves the crossings, for the direction in which
the braid is read. -/
def sixThreeOut : Fin 6 × ZMod 4 → Bool
  | (0, 0) => true
  | (0, 1) => true
  | (0, 2) => false
  | (0, 3) => false
  | (1, 0) => true
  | (1, 1) => true
  | (1, 2) => false
  | (1, 3) => false
  | (2, 0) => true
  | (2, 1) => false
  | (2, 2) => false
  | (2, 3) => true
  | (3, 0) => true
  | (3, 1) => false
  | (3, 2) => false
  | (3, 3) => true
  | (4, 0) => true
  | (4, 1) => true
  | (4, 2) => false
  | (4, 3) => false
  | (5, 0) => true
  | (5, 1) => false
  | (5, 2) => false
  | (5, 3) => true

/-- The direction of `sixThree` in which the braid is read. -/
def sixThreeOrientation : sixThree.Orientation :=
  ⟨sixThreeOut, by decide, by decide, fun _ => true⟩

/-- The arcs of the diagram obtained from `sixThree` by carrying the crossing `4` across the tangle
formed by the crossings `0` and `1`, which is turned over. -/
def sixThreeFlypedEdge : Fin 6 × ZMod 4 → Fin 6 × ZMod 4
  | (0, 0) => (4, 0)
  | (0, 1) => (1, 0)
  | (0, 2) => (1, 3)
  | (0, 3) => (3, 1)
  | (1, 0) => (0, 1)
  | (1, 1) => (4, 3)
  | (1, 2) => (5, 0)
  | (1, 3) => (0, 2)
  | (2, 0) => (4, 1)
  | (2, 1) => (3, 0)
  | (2, 2) => (3, 3)
  | (2, 3) => (5, 2)
  | (3, 0) => (2, 1)
  | (3, 1) => (0, 3)
  | (3, 2) => (5, 3)
  | (3, 3) => (2, 2)
  | (4, 0) => (0, 0)
  | (4, 1) => (2, 0)
  | (4, 2) => (5, 1)
  | (4, 3) => (1, 1)
  | (5, 0) => (1, 2)
  | (5, 1) => (4, 2)
  | (5, 2) => (2, 3)
  | (5, 3) => (3, 2)

instance : Fact (Diagram.IsPlanarPairing sixThreeFlypedEdge) := ⟨by decide +kernel⟩

/-- `sixThreeFlypedEdge` exchanges the two ends of every arc. -/
theorem sixThreeFlypedEdge_edge : ∀ d, sixThreeFlypedEdge (sixThreeFlypedEdge d) = d := by decide

/-- The two ends of an arc of `sixThreeFlypedEdge` are different darts. -/
theorem sixThreeFlypedEdge_ne : ∀ d, sixThreeFlypedEdge d ≠ d := by decide

/-- The diagram obtained from `sixThree` by carrying the crossing `4` across the tangle formed by
the crossings `0` and `1`; these two crossings are changed. -/
abbrev sixThreeFlyped : PD :=
  ⟨6, sixThreeFlypedEdge, sixThreeFlypedEdge_edge, sixThreeFlypedEdge_ne,
    PD.overOfOdd fun c => decide (2 ≤ c.val), PD.overOfOdd_rot _, 0⟩

/-- The darts of `sixThreeFlyped` along which the knot leaves the crossings, for the direction that
agrees with `sixThreeOut` at the crossings `2`, `3` and `5`. -/
def sixThreeFlypedOut : Fin 6 × ZMod 4 → Bool
  | (0, 0) => true
  | (0, 1) => false
  | (0, 2) => false
  | (0, 3) => true
  | (1, 0) => true
  | (1, 1) => false
  | (1, 2) => false
  | (1, 3) => true
  | (2, 0) => true
  | (2, 1) => false
  | (2, 2) => false
  | (2, 3) => true
  | (3, 0) => true
  | (3, 1) => false
  | (3, 2) => false
  | (3, 3) => true
  | (4, 0) => false
  | (4, 1) => false
  | (4, 2) => true
  | (4, 3) => true
  | (5, 0) => true
  | (5, 1) => false
  | (5, 2) => false
  | (5, 3) => true

/-- The direction of `sixThreeFlyped` that agrees with `sixThreeOrientation` at the crossings `2`,
`3` and `5`. -/
def sixThreeFlypedOrientation : sixThreeFlyped.Orientation :=
  ⟨sixThreeFlypedOut, by decide, by decide, fun _ => true⟩

/-- The arcs of the diagram `sixThree` seen from the other side of the sphere, with the darts of the
crossing `0` renumbered by a quarter turn. -/
def sixThreeTurnedEdge : Fin 6 × ZMod 4 → Fin 6 × ZMod 4
  | (0, 0) => (1, 0)
  | (0, 1) => (1, 3)
  | (0, 2) => (4, 2)
  | (0, 3) => (5, 3)
  | (1, 0) => (0, 0)
  | (1, 1) => (2, 0)
  | (1, 2) => (4, 3)
  | (1, 3) => (0, 1)
  | (2, 0) => (1, 1)
  | (2, 1) => (5, 2)
  | (2, 2) => (3, 1)
  | (2, 3) => (3, 0)
  | (3, 0) => (2, 3)
  | (3, 1) => (2, 2)
  | (3, 2) => (5, 1)
  | (3, 3) => (4, 0)
  | (4, 0) => (3, 3)
  | (4, 1) => (5, 0)
  | (4, 2) => (0, 2)
  | (4, 3) => (1, 2)
  | (5, 0) => (4, 1)
  | (5, 1) => (3, 2)
  | (5, 2) => (2, 1)
  | (5, 3) => (0, 3)

instance : Fact (Diagram.IsPlanarPairing sixThreeTurnedEdge) := ⟨by decide +kernel⟩

/-- `sixThreeTurnedEdge` exchanges the two ends of every arc. -/
theorem sixThreeTurnedEdge_edge : ∀ d, sixThreeTurnedEdge (sixThreeTurnedEdge d) = d := by decide

/-- The two ends of an arc of `sixThreeTurnedEdge` are different darts. -/
theorem sixThreeTurnedEdge_ne : ∀ d, sixThreeTurnedEdge d ≠ d := by decide

/-- The diagram `sixThree` seen from the other side of the sphere: the cyclic order of the darts
at every crossing is reversed and every crossing is changed.  The darts of the crossing `0` are
renumbered by a quarter turn, which exchanges the names of its two strands. -/
abbrev sixThreeTurned : PD :=
  ⟨6, sixThreeTurnedEdge, sixThreeTurnedEdge_edge, sixThreeTurnedEdge_ne,
    PD.overOfOdd fun c => decide (c.val = 0), PD.overOfOdd_rot _, 0⟩

/-- The arcs of the closed braid diagram of `σ₁² σ₂⁻¹ σ₁ σ₂⁻¹ σ₁ σ₂⁻²`. -/
def eightSeventeenEdge : Fin 8 × ZMod 4 → Fin 8 × ZMod 4
  | (0, 0) => (7, 3)
  | (0, 1) => (1, 0)
  | (0, 2) => (1, 3)
  | (0, 3) => (5, 2)
  | (1, 0) => (0, 1)
  | (1, 1) => (2, 0)
  | (1, 2) => (3, 3)
  | (1, 3) => (0, 2)
  | (2, 0) => (1, 1)
  | (2, 1) => (7, 2)
  | (2, 2) => (4, 1)
  | (2, 3) => (3, 0)
  | (3, 0) => (2, 3)
  | (3, 1) => (4, 0)
  | (3, 2) => (5, 3)
  | (3, 3) => (1, 2)
  | (4, 0) => (3, 1)
  | (4, 1) => (2, 2)
  | (4, 2) => (6, 1)
  | (4, 3) => (5, 0)
  | (5, 0) => (4, 3)
  | (5, 1) => (6, 0)
  | (5, 2) => (0, 3)
  | (5, 3) => (3, 2)
  | (6, 0) => (5, 1)
  | (6, 1) => (4, 2)
  | (6, 2) => (7, 1)
  | (6, 3) => (7, 0)
  | (7, 0) => (6, 3)
  | (7, 1) => (6, 2)
  | (7, 2) => (2, 1)
  | (7, 3) => (0, 0)

instance : Fact (Diagram.IsPlanarPairing eightSeventeenEdge) := ⟨by decide +kernel⟩

/-- `eightSeventeenEdge` exchanges the two ends of every arc. -/
theorem eightSeventeenEdge_edge : ∀ d, eightSeventeenEdge (eightSeventeenEdge d) = d := by decide

/-- The two ends of an arc of `eightSeventeenEdge` are different darts. -/
theorem eightSeventeenEdge_ne : ∀ d, eightSeventeenEdge d ≠ d := by decide

/-- The closed braid diagram of `σ₁² σ₂⁻¹ σ₁ σ₂⁻¹ σ₁ σ₂⁻²`, a diagram of the knot `8_17` with
eight crossings. -/
abbrev eightSeventeen : PD :=
  ⟨8, eightSeventeenEdge, eightSeventeenEdge_edge, eightSeventeenEdge_ne,
    PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩

/-- The arcs of the diagram `eightSeventeen` seen from the other side of the sphere, with the darts
of the crossing `0` renumbered by a quarter turn. -/
def eightSeventeenTurnedEdge : Fin 8 × ZMod 4 → Fin 8 × ZMod 4
  | (0, 0) => (5, 2)
  | (0, 1) => (1, 1)
  | (0, 2) => (1, 0)
  | (0, 3) => (7, 1)
  | (1, 0) => (0, 2)
  | (1, 1) => (0, 1)
  | (1, 2) => (3, 1)
  | (1, 3) => (2, 0)
  | (2, 0) => (1, 3)
  | (2, 1) => (3, 0)
  | (2, 2) => (4, 3)
  | (2, 3) => (7, 2)
  | (3, 0) => (2, 1)
  | (3, 1) => (1, 2)
  | (3, 2) => (5, 1)
  | (3, 3) => (4, 0)
  | (4, 0) => (3, 3)
  | (4, 1) => (5, 0)
  | (4, 2) => (6, 3)
  | (4, 3) => (2, 2)
  | (5, 0) => (4, 1)
  | (5, 1) => (3, 2)
  | (5, 2) => (0, 0)
  | (5, 3) => (6, 0)
  | (6, 0) => (5, 3)
  | (6, 1) => (7, 0)
  | (6, 2) => (7, 3)
  | (6, 3) => (4, 2)
  | (7, 0) => (6, 1)
  | (7, 1) => (0, 3)
  | (7, 2) => (2, 3)
  | (7, 3) => (6, 2)

instance : Fact (Diagram.IsPlanarPairing eightSeventeenTurnedEdge) := ⟨by decide +kernel⟩

/-- `eightSeventeenTurnedEdge` exchanges the two ends of every arc. -/
theorem eightSeventeenTurnedEdge_edge :
    ∀ d, eightSeventeenTurnedEdge (eightSeventeenTurnedEdge d) = d := by decide

/-- The two ends of an arc of `eightSeventeenTurnedEdge` are different darts. -/
theorem eightSeventeenTurnedEdge_ne : ∀ d, eightSeventeenTurnedEdge d ≠ d := by decide

/-- The diagram `eightSeventeen` seen from the other side of the sphere: the cyclic order of the
darts at every crossing is reversed and every crossing is changed.  The darts of the crossing `0`
are renumbered by a quarter turn, which exchanges the names of its two strands. -/
abbrev eightSeventeenTurned : PD :=
  ⟨8, eightSeventeenTurnedEdge, eightSeventeenTurnedEdge_edge, eightSeventeenTurnedEdge_ne,
    PD.overOfOdd fun c => decide (c.val = 0), PD.overOfOdd_rot _, 0⟩

/-- The two diagrams `sixThree` and `sixThreeFlyped` differ by no relabelling.  At the crossing
`0` of `sixThree` a face with two sides, a face with four sides and a face with three sides follow
one another counterclockwise; this happens at no crossing of `sixThreeFlyped`. -/
theorem not_iso_sixThree_sixThreeFlyped : ¬ sixThree.Iso sixThreeFlyped := by
  rw [PD.iso_iff]
  rintro ⟨e, r, h⟩
  have hn : ∀ (n : ℕ) (d : sixThree.Dart),
      (fun x => sixThreeFlyped.rot (sixThreeFlyped.edge x))^[n] (h.dartEquiv d) =
        h.dartEquiv ((fun x => sixThree.rot (sixThree.edge x))^[n] d) := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro d
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, h.edge_dartEquiv,
        h.rot_dartEquiv, ih]
  have h1 : ∀ d : sixThreeFlyped.Dart,
      ¬ ((fun x => sixThreeFlyped.rot (sixThreeFlyped.edge x))^[2] d = d ∧
        (fun x => sixThreeFlyped.rot (sixThreeFlyped.edge x))^[4] (sixThreeFlyped.rot d) =
          sixThreeFlyped.rot d ∧
        (fun x => sixThreeFlyped.rot (sixThreeFlyped.edge x))^[2] (sixThreeFlyped.rot d) ≠
          sixThreeFlyped.rot d ∧
        (fun x => sixThreeFlyped.rot (sixThreeFlyped.edge x))^[3]
          (sixThreeFlyped.rot (sixThreeFlyped.rot d)) =
          sixThreeFlyped.rot (sixThreeFlyped.rot d)) := by decide
  have h2 := h1 (h.dartEquiv (0, 3))
  rw [h.rot_dartEquiv, h.rot_dartEquiv, hn, hn, hn, hn] at h2
  simp only [EmbeddingLike.apply_eq_iff_eq, ne_eq] at h2
  exact h2 (by decide)

/-- The diagram `sixThreeFlyped` is the diagram `sixThree` seen from the other side of the sphere,
up to a relabelling: the crossings `0` and `1` exchange their names, and so do the crossings `2`
and `3`. -/
theorem iso_sixThreeFlyped_turnOver : sixThreeFlyped.Iso sixThree.turnOver :=
  ⟨rfl, (Equiv.swap 0 1).trans (Equiv.swap 2 3), fun c => if c.val < 2 then 2 else 3, by decide,
    by decide⟩

/-- The diagram `sixThree` and the same diagram seen from the other side of the sphere differ by
no relabelling. -/
theorem not_iso_sixThree_turnOver : ¬ sixThree.Iso sixThree.turnOver := fun h =>
  not_iso_sixThree_sixThreeFlyped (h.trans iso_sixThreeFlyped_turnOver.symm)

/-- The arcs of a diagram of the unknot with one crossing: one arc joins the darts `0` and `1`,
the other the darts `2` and `3`. -/
def curlEdge : Fin 1 × ZMod 4 → Fin 1 × ZMod 4
  | (0, 0) => (0, 1)
  | (0, 1) => (0, 0)
  | (0, 2) => (0, 3)
  | (0, 3) => (0, 2)

instance : Fact (Diagram.IsPlanarPairing curlEdge) := ⟨by decide⟩

/-- The arcs of the same diagram with the darts of its crossing renumbered by a quarter turn: one
arc joins the darts `1` and `2`, the other the darts `3` and `0`. -/
def curlRotatedEdge : Fin 1 × ZMod 4 → Fin 1 × ZMod 4
  | (0, 0) => (0, 3)
  | (0, 1) => (0, 2)
  | (0, 2) => (0, 1)
  | (0, 3) => (0, 0)

instance : Fact (Diagram.IsPlanarPairing curlRotatedEdge) := ⟨by decide⟩

/-- A diagram of the unknot with one crossing; the strand through the darts `1` and `3` is the
overcrossing. -/
abbrev curl : PD := ⟨1, curlEdge, by decide, by decide, PD.overOfOdd fun _ => true,
  PD.overOfOdd_rot _, 0⟩

/-- The diagram `curl` with the darts of its crossing renumbered by a quarter turn: the same
picture, in which the overcrossing strand now passes through the darts `0` and `2`. -/
abbrev curlRotated : PD := ⟨1, curlRotatedEdge, by decide, by decide, PD.overOfOdd fun _ => false,
  PD.overOfOdd_rot _, 0⟩

/-- The diagram `curl` with a circle beside it: a diagram of the unlink of two components with one
crossing and one component without crossings. -/
abbrev curlCircle : PD := ⟨1, curlEdge, by decide, by decide, PD.overOfOdd fun _ => true,
  PD.overOfOdd_rot _, 1⟩

/-- The arcs of the closed braid diagram of `σ₁ σ₂⁻¹ σ₃` on four strands: the crossing `0` has a
kink at its darts `2`, `3`, the crossing `2` a kink at its darts `0`, `1`, and the crossing `1`
lies between them. -/
def threeKinksEdge : Fin 3 × ZMod 4 → Fin 3 × ZMod 4
  | (0, 0) => (1, 3)
  | (0, 1) => (1, 0)
  | (0, 2) => (0, 3)
  | (0, 3) => (0, 2)
  | (1, 0) => (0, 1)
  | (1, 1) => (2, 2)
  | (1, 2) => (2, 3)
  | (1, 3) => (0, 0)
  | (2, 0) => (2, 1)
  | (2, 1) => (2, 0)
  | (2, 2) => (1, 1)
  | (2, 3) => (1, 2)

instance : Fact (Diagram.IsPlanarPairing threeKinksEdge) := ⟨by decide⟩

/-- The closed braid diagram of `σ₁ σ₂⁻¹ σ₃` on four strands, an alternating diagram of the unknot
with three crossings, each of them nugatory. -/
abbrev threeKinks : PD :=
  ⟨3, threeKinksEdge, by decide, by decide, PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩

/-- The arcs of the diagram obtained from `threeKinks` when the part with the crossing `2` is
turned over, the crossing `1` is undone, and the arc that joined the darts `(0, 1)` and `(1, 0)`
gets a kink instead, at the new crossing `1`, whose darts `0` and `3` are joined. -/
def threeKinksFlypedEdge : Fin 3 × ZMod 4 → Fin 3 × ZMod 4
  | (0, 0) => (2, 2)
  | (0, 1) => (1, 2)
  | (0, 2) => (0, 3)
  | (0, 3) => (0, 2)
  | (1, 0) => (1, 3)
  | (1, 1) => (2, 1)
  | (1, 2) => (0, 1)
  | (1, 3) => (1, 0)
  | (2, 0) => (2, 3)
  | (2, 1) => (1, 1)
  | (2, 2) => (0, 0)
  | (2, 3) => (2, 0)

instance : Fact (Diagram.IsPlanarPairing threeKinksFlypedEdge) := ⟨by decide⟩

/-- A second diagram of the unknot with three nugatory crossings: the diagram `threeKinks` with the
part at the crossing `2` turned over and the crossing `1` carried to a kink on another arc. -/
abbrev threeKinksFlyped : PD :=
  ⟨3, threeKinksFlypedEdge, by decide, by decide, PD.overOfOdd fun c => decide (c.val < 2),
    PD.overOfOdd_rot _, 0⟩

/-- The arcs of the diagram obtained from `threeKinks` when the part with the crossing `0` is
turned over, the crossing `1` is undone, and the arc that joined the darts `(0, 1)` and `(1, 0)`
gets a kink instead, at the new crossing `1`, whose darts `3` and `0` are joined. -/
def threeKinksInnerEdge : Fin 3 × ZMod 4 → Fin 3 × ZMod 4
  | (0, 0) => (2, 2)
  | (0, 1) => (0, 2)
  | (0, 2) => (0, 1)
  | (0, 3) => (1, 1)
  | (1, 0) => (1, 3)
  | (1, 1) => (0, 3)
  | (1, 2) => (2, 3)
  | (1, 3) => (1, 0)
  | (2, 0) => (2, 1)
  | (2, 1) => (2, 0)
  | (2, 2) => (0, 0)
  | (2, 3) => (1, 2)

instance : Fact (Diagram.IsPlanarPairing threeKinksInnerEdge) := ⟨by decide⟩

/-- A third diagram of the unknot with three nugatory crossings: the diagram `threeKinks` with the
part at the crossing `0` turned over and the crossing `1` carried to a kink on an arc of that
part. -/
abbrev threeKinksInner : PD :=
  ⟨3, threeKinksInnerEdge, by decide, by decide, PD.overOfOdd fun c => decide (0 < c.val),
    PD.overOfOdd_rot _, 0⟩

/-- The diagrams `threeKinks` and `threeKinksFlyped` differ by no relabelling: the second has three
kinks, arcs with both ends at one crossing, and the first has two. -/
theorem not_iso_threeKinks_threeKinksFlyped : ¬ threeKinks.Iso threeKinksFlyped := by
  decide

/-- The arcs of the diagram obtained from `threeKinksFlyped` when the crossing `0` is undone and
the arc that joined the darts `(2, 3)` and `(2, 0)`, the kink at the crossing `2`, gets a kink
instead, at the new crossing `0`, whose darts `0` and `1` are joined; no part of the diagram is
turned over.  The crossing `1` keeps its kink at the darts `0`, `3`, and the crossing `2` now lies
between the other two. -/
def threeKinksTwiceEdge : Fin 3 × ZMod 4 → Fin 3 × ZMod 4
  | (0, 0) => (0, 1)
  | (0, 1) => (0, 0)
  | (0, 2) => (2, 0)
  | (0, 3) => (2, 3)
  | (1, 0) => (1, 3)
  | (1, 1) => (2, 1)
  | (1, 2) => (2, 2)
  | (1, 3) => (1, 0)
  | (2, 0) => (0, 2)
  | (2, 1) => (1, 1)
  | (2, 2) => (1, 2)
  | (2, 3) => (0, 3)

instance : Fact (Diagram.IsPlanarPairing threeKinksTwiceEdge) := ⟨by decide⟩

/-- A fourth diagram of the unknot with three nugatory crossings: the diagram `threeKinksFlyped`
with its crossing `0` carried to a kink on the kink at the crossing `2`. -/
abbrev threeKinksTwice : PD :=
  ⟨3, threeKinksTwiceEdge, by decide, by decide, PD.overOfOdd fun c => decide (c.val < 2),
    PD.overOfOdd_rot _, 0⟩

/-- The diagrams `threeKinks` and `threeKinksTwice` differ by no relabelling. -/
theorem not_iso_threeKinks_threeKinksTwice : ¬ threeKinks.Iso threeKinksTwice := by
  decide

/-- The arcs of a diagram in two pieces: at either of its two crossings one arc joins the darts
`0` and `1`, the other the darts `2` and `3`. -/
def twoCurlsEdge : Fin 2 × ZMod 4 → Fin 2 × ZMod 4
  | (c, 0) => (c, 1)
  | (c, 1) => (c, 0)
  | (c, 2) => (c, 3)
  | (c, 3) => (c, 2)

instance : Fact (Diagram.IsPlanarPairing twoCurlsEdge) := ⟨by decide⟩

/-- Two copies of the diagram `curl` of the unknot side by side: a diagram of the unlink of two
components with two crossings, in two pieces. -/
abbrev twoCurls : PD := ⟨2, twoCurlsEdge, by decide, by decide, PD.overOfOdd fun _ => true,
  PD.overOfOdd_rot _, 0⟩

/-- The arcs of a diagram in two pieces: the crossings `0`, `1`, `2` with the arcs of `threeKinks`,
and beside them the crossings `3`, `4` with the arcs of the standard diagram of the Hopf link. -/
def threeKinksHopfEdge : Fin 5 × ZMod 4 → Fin 5 × ZMod 4
  | (0, 0) => (1, 3)
  | (0, 1) => (1, 0)
  | (0, 2) => (0, 3)
  | (0, 3) => (0, 2)
  | (1, 0) => (0, 1)
  | (1, 1) => (2, 2)
  | (1, 2) => (2, 3)
  | (1, 3) => (0, 0)
  | (2, 0) => (2, 1)
  | (2, 1) => (2, 0)
  | (2, 2) => (1, 1)
  | (2, 3) => (1, 2)
  | (3, 0) => (4, 3)
  | (3, 1) => (4, 2)
  | (3, 2) => (4, 1)
  | (3, 3) => (4, 0)
  | (4, 0) => (3, 3)
  | (4, 1) => (3, 2)
  | (4, 2) => (3, 1)
  | (4, 3) => (3, 0)

instance : Fact (Diagram.IsPlanarPairing threeKinksHopfEdge) := ⟨by decide +kernel⟩

/-- The diagram `threeKinks` of the unknot with the standard diagram of the Hopf link beside it: a
diagram in two pieces with five crossings. -/
abbrev threeKinksHopf : PD :=
  ⟨5, threeKinksHopfEdge, by decide, by decide, PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩

/-- The arcs of `threeKinksFlyped` at the crossings `0`, `1`, `2`, and beside them the arcs of the
standard diagram of the Hopf link at the crossings `3`, `4`. -/
def threeKinksFlypedHopfEdge : Fin 5 × ZMod 4 → Fin 5 × ZMod 4
  | (0, 0) => (2, 2)
  | (0, 1) => (1, 2)
  | (0, 2) => (0, 3)
  | (0, 3) => (0, 2)
  | (1, 0) => (1, 3)
  | (1, 1) => (2, 1)
  | (1, 2) => (0, 1)
  | (1, 3) => (1, 0)
  | (2, 0) => (2, 3)
  | (2, 1) => (1, 1)
  | (2, 2) => (0, 0)
  | (2, 3) => (2, 0)
  | (3, 0) => (4, 3)
  | (3, 1) => (4, 2)
  | (3, 2) => (4, 1)
  | (3, 3) => (4, 0)
  | (4, 0) => (3, 3)
  | (4, 1) => (3, 2)
  | (4, 2) => (3, 1)
  | (4, 3) => (3, 0)

instance : Fact (Diagram.IsPlanarPairing threeKinksFlypedHopfEdge) := ⟨by decide +kernel⟩

/-- The diagram `threeKinksFlyped` with the standard diagram of the Hopf link beside it. -/
abbrev threeKinksFlypedHopf : PD :=
  ⟨5, threeKinksFlypedHopfEdge, by decide, by decide, PD.overOfOdd fun c => decide (c.val ≠ 2),
    PD.overOfOdd_rot _, 0⟩

/-- The arcs of `threeKinksFlyped` at the crossings `0`, `1`, `2`, and beside them the arcs of the
standard diagram of the Hopf link seen from the other side of the sphere, at the crossings `3`,
`4`: the dart `a` of these two crossings has taken the name `-a`. -/
def threeKinksFlypedHopfTurnedEdge : Fin 5 × ZMod 4 → Fin 5 × ZMod 4
  | (0, 0) => (2, 2)
  | (0, 1) => (1, 2)
  | (0, 2) => (0, 3)
  | (0, 3) => (0, 2)
  | (1, 0) => (1, 3)
  | (1, 1) => (2, 1)
  | (1, 2) => (0, 1)
  | (1, 3) => (1, 0)
  | (2, 0) => (2, 3)
  | (2, 1) => (1, 1)
  | (2, 2) => (0, 0)
  | (2, 3) => (2, 0)
  | (3, 0) => (4, 1)
  | (3, 1) => (4, 0)
  | (3, 2) => (4, 3)
  | (3, 3) => (4, 2)
  | (4, 0) => (3, 1)
  | (4, 1) => (3, 0)
  | (4, 2) => (3, 3)
  | (4, 3) => (3, 2)

instance : Fact (Diagram.IsPlanarPairing threeKinksFlypedHopfTurnedEdge) := ⟨by decide +kernel⟩

/-- The diagram `threeKinksFlyped` with the standard diagram of the Hopf link beside it, the Hopf
link being seen from the other side of the sphere: its two crossings are changed. -/
abbrev threeKinksFlypedHopfTurned : PD :=
  ⟨5, threeKinksFlypedHopfTurnedEdge, by decide, by decide,
    PD.overOfOdd fun c => decide (c.val < 2), PD.overOfOdd_rot _, 0⟩

/-- The diagrams `threeKinksHopf` and `threeKinksFlypedHopf` differ by no relabelling: the second
has three kinks, arcs with both ends at one crossing, and the first has two. -/
theorem not_iso_threeKinksHopf_threeKinksFlypedHopf :
    ¬ threeKinksHopf.Iso threeKinksFlypedHopf := by
  rw [PD.iso_iff]
  rintro ⟨e, r, h⟩
  have hk : ∀ d : threeKinksHopf.Dart,
      (threeKinksFlypedHopf.edge (h.dartEquiv d)).1 = (h.dartEquiv d).1 ↔
        (threeKinksHopf.edge d).1 = d.1 := fun d => by
    rw [h.edge_dartEquiv, h.dartEquiv_apply, h.dartEquiv_apply]
    exact e.apply_eq_iff_eq
  have hc : Fintype.card {d : threeKinksHopf.Dart // (threeKinksHopf.edge d).1 = d.1} =
      Fintype.card {d : threeKinksFlypedHopf.Dart // (threeKinksFlypedHopf.edge d).1 = d.1} :=
    Fintype.card_congr (h.dartEquiv.subtypeEquiv fun d => (hk d).symm)
  exact absurd hc (by decide)

/-- The Hopf link diagram seen from the other side of the sphere is the same diagram: the codes
`threeKinksFlypedHopf` and `threeKinksFlypedHopfTurned` differ by a relabelling. -/
theorem iso_threeKinksFlypedHopf_turned : threeKinksFlypedHopf.Iso threeKinksFlypedHopfTurned :=
  ⟨rfl, Equiv.refl _, fun c => if c.val < 3 then 0 else 1, by decide, by decide⟩

/-- The arcs of a diagram in two pieces: the crossings `0`, `1`, `2` and their arcs are those of
`threeKinks`, and the crossing `3` is that of a separate diagram of the unknot with one crossing,
one arc joining its darts `0` and `1`, the other its darts `2` and `3`. -/
def kinksAndCurlEdge : Fin 4 × ZMod 4 → Fin 4 × ZMod 4
  | (0, 0) => (1, 3)
  | (0, 1) => (1, 0)
  | (0, 2) => (0, 3)
  | (0, 3) => (0, 2)
  | (1, 0) => (0, 1)
  | (1, 1) => (2, 2)
  | (1, 2) => (2, 3)
  | (1, 3) => (0, 0)
  | (2, 0) => (2, 1)
  | (2, 1) => (2, 0)
  | (2, 2) => (1, 1)
  | (2, 3) => (1, 2)
  | (3, 0) => (3, 1)
  | (3, 1) => (3, 0)
  | (3, 2) => (3, 3)
  | (3, 3) => (3, 2)

instance : Fact (Diagram.IsPlanarPairing kinksAndCurlEdge) := ⟨by decide⟩

/-- The diagram `threeKinks` of the unknot and, apart from it, a diagram of the unknot with one
crossing: a diagram of the unlink of two components with four crossings, in two pieces. -/
abbrev kinksAndCurl : PD :=
  ⟨4, kinksAndCurlEdge, by decide, by decide, PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩

/-- The arcs of a diagram in two pieces in which the crossings `0` and `2` are joined by two arcs
and have a loop each, and so are the crossings `1` and `3`: the first piece of `kinksAndCurl`
without its middle kink, and the second piece with one kink more. -/
def kinksAndCurlCrossedEdge : Fin 4 × ZMod 4 → Fin 4 × ZMod 4
  | (0, 0) => (2, 2)
  | (0, 1) => (2, 1)
  | (0, 2) => (0, 3)
  | (0, 3) => (0, 2)
  | (1, 0) => (1, 3)
  | (1, 1) => (3, 1)
  | (1, 2) => (3, 0)
  | (1, 3) => (1, 0)
  | (2, 0) => (2, 3)
  | (2, 1) => (0, 1)
  | (2, 2) => (0, 0)
  | (2, 3) => (2, 0)
  | (3, 0) => (1, 2)
  | (3, 1) => (1, 1)
  | (3, 2) => (3, 3)
  | (3, 3) => (3, 2)

instance : Fact (Diagram.IsPlanarPairing kinksAndCurlCrossedEdge) := ⟨by decide⟩

/-- A diagram in two pieces, each a diagram of the unknot with two kinks: the middle kink of the
first piece of `kinksAndCurl` has gone over to the second piece, and the crossing `2` is changed. -/
abbrev kinksAndCurlCrossed : PD :=
  ⟨4, kinksAndCurlCrossedEdge, by decide, by decide, PD.overOfOdd fun c => decide (c.val ≠ 2),
    PD.overOfOdd_rot _, 0⟩

/-- The arcs of a diagram of the unknot with two crossings: the crossings are joined by two arcs and
have a loop each, at their darts `2` and `3`. -/
def twoKinksEdge : Fin 2 × ZMod 4 → Fin 2 × ZMod 4
  | (0, 0) => (1, 1)
  | (0, 1) => (1, 0)
  | (0, 2) => (0, 3)
  | (0, 3) => (0, 2)
  | (1, 0) => (0, 1)
  | (1, 1) => (0, 0)
  | (1, 2) => (1, 3)
  | (1, 3) => (1, 2)

instance : Fact (Diagram.IsPlanarPairing twoKinksEdge) := ⟨by decide⟩

/-- A diagram of the unknot with two nugatory crossings and a circle apart from it: a diagram of the
unlink of two components. -/
abbrev twoKinksCircle : PD := ⟨2, twoKinksEdge, by decide, by decide, PD.overOfOdd fun _ => true,
  PD.overOfOdd_rot _, 1⟩

/-- The diagram `threeKinks` of the unknot and a circle apart from it. -/
abbrev threeKinksCircle : PD :=
  ⟨3, threeKinksEdge, by decide, by decide, PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 1⟩

/-- The arcs of a diagram in two pieces: the crossing `1` with two loops, and the crossings `0` and
`2`, joined by two arcs and with a loop each. -/
def curlAndKinksEdge : Fin 3 × ZMod 4 → Fin 3 × ZMod 4
  | (0, 0) => (2, 2)
  | (0, 1) => (2, 1)
  | (0, 2) => (0, 3)
  | (0, 3) => (0, 2)
  | (1, 0) => (1, 3)
  | (1, 1) => (1, 2)
  | (1, 2) => (1, 1)
  | (1, 3) => (1, 0)
  | (2, 0) => (2, 3)
  | (2, 1) => (0, 1)
  | (2, 2) => (0, 0)
  | (2, 3) => (2, 0)

instance : Fact (Diagram.IsPlanarPairing curlAndKinksEdge) := ⟨by decide⟩

/-- A diagram of the unknot with one crossing and, apart from it, a diagram of the unknot with two
nugatory crossings. -/
abbrev curlAndKinks : PD :=
  ⟨3, curlAndKinksEdge, by decide, by decide, PD.overOfOdd fun c => decide (c.val ≠ 2),
    PD.overOfOdd_rot _, 0⟩

end FlypeExample

end Diagram
