/-
Graph manifolds: not being an L-space and carrying a taut foliation.
-/
import Canon.HeegaardFloer.LSpaceConjecture.Proofs.GraphManifold
import Canon.Lemmas.FurtherProofs.GraphManifold.OrderFoliation
import Canon.Lemmas.FurtherProofs.GraphManifold.Proofs.TautSlopes

/-!
# Taut foliations of graph manifolds

An irreducible graph manifold that is a rational homology sphere is glued from solid tori, pairs of
pants times a circle and their quotients along a tree.  Its fundamental group is left-orderable
exactly if slopes on the tori of the tree fit together.  A left order gives a taut foliation, piece
by piece, and a taut foliation gives slopes, which are read off the action of the fundamental group
on the leaves of the universal cover.

## Main results

* `HeegaardFloer.not_isLSpace_iff_topologicallyTaut_of_isGraphManifold_proved`
-/

open FurtherProofs.GraphManifold Topology.Pseudogroup
open scoped Manifold ContDiff

namespace HeegaardFloer

universe u

/-- **Graph manifolds: taut foliations.**  A closed, connected, orientable, irreducible graph
manifold with finite first homology fails to be an L-space exactly when it carries a continuous
co-orientable taut foliation.

Route: the published proof finds a foliation on a manifold that is no L-space from slopes on the
tori of its decomposition. They come from the gluing theorem of Hanselman and Watson and of
Rasmussen and Rasmussen; the foliations of the pieces and their gluing from Boyer and Clay; Seifert
manifolds from Lisca and Stipsicz and from Boyer, Gordon and Watson. Here L-spaces are compared with
left orders first (`not_isLSpace_iff_leftOrderable_of_isGraphManifold_proved`), with the pairing
theorem of bordered Floer homology `Code.HasCurves.exists_isHatHomology`, the interval of L-space
slopes `Code.fillingSlopes_interval` and the Seifert manifolds `noLSpace_small_iff`. The gluing
theorem is proved where one side is a pair of pants times the circle with two solid tori
(`noLSpace_leaf_iff`), and the recursion `IsFloerProperty.iff_hasSlopes` does the rest. The
equivalence of left orders and foliations, after Boyer and Clay: a left order gives a foliation
piece by piece (`ClosedCode.Realises.exists_codimensionFoliation`), and a foliation gives the slopes
of a left order (`ClosedCode.Realises.hasSlopes`): by Novikov's theorem
(`nullLoopsClosed_of_isTopologicallyTaut`) the leaves of the universal cover are ordered, and the
fundamental group acts on them.
Departures: that a foliation excludes an L-space follows from both; the contact structures of
Bowden, Kazez and Roberts and Ozsváth and Szabó's theorem on them are not used. The pieces are not
filled by twisted interval bundles over the Klein bottle, whose Floer homology the source takes from
Boyer, Gordon and Watson: the slopes of a tree of pieces are compared directly. Gabai's theorem is
not needed, since the first homology is finite. -/
theorem not_isLSpace_iff_topologicallyTaut_of_isGraphManifold_proved (Y : Type u)
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] (hor : Manifold.IsOrientableB (𝓡 3) Y)
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) (hirr : Manifold3.IsIrreducible Y)
    (hgraph : Manifold3.IsGraphManifold Y) :
    ¬ IsLSpace Y ↔ ∃ F : CodimensionFoliation 3 1 Y, IsCoorientable F ∧ IsTopologicallyTaut F := by
  obtain ⟨c, hc, hcY⟩ := exists_isReduced_realises hor hY hirr hgraph
  obtain ⟨-, -, _, -, _, hfin⟩ := id hY
  have : LocallyPathConnectedSpace Y :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  have : PathConnectedSpace Y := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have : SecondCountableTopology Y :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  obtain ⟨x⟩ := ‹ConnectedSpace Y›.toNonempty
  have : Finite (Abelianization (FundamentalGroup Y x)) :=
    Nat.finite_of_card_ne_zero (firstHomologyOrder_eq_card Y x ▸ Nat.card_pos.ne')
  rw [not_isLSpace_iff_leftOrderable_of_isGraphManifold_proved Y hor hY hirr hgraph x]
  refine ⟨fun ⟨_, h⟩ => hcY.exists_codimensionFoliation hc x h, fun ⟨F, hco, hF⟩ => ?_⟩
  exact ((hcY.isGroup x).leftOrderable_iff hc).2 (hcY.hasSlopes hc hor hirr x hco hF)

end HeegaardFloer
