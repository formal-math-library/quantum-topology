/-
Proof that graph manifolds fail to be L-spaces exactly when their groups are left-orderable.
-/
import Canon.HeegaardFloer.LSpaceConjecture.Statements
import Canon.Lemmas.FurtherProofs.GraphManifold.CodeGroup
import Canon.Lemmas.FurtherProofs.GraphManifold.CodeOrder
import Canon.Lemmas.FurtherProofs.GraphManifold.FloerRecursion
import Canon.Lemmas.FurtherProofs.GraphManifold.LSpaceInvariance
import Canon.Lemmas.FurtherProofs.GraphManifold.Proofs.CodeOfManifold
import Canon.Lemmas.FurtherProofs.GraphManifold.Proofs.LSpaceLaws

/-!
# Graph manifolds: L-spaces and left-orderability

An irreducible graph manifold with finite first homology is cut along tori into a tree of pieces.
Both the lack of an L-space and the left-orderability of the fundamental group say that slopes on
these tori fit together.

## Main result

* `HeegaardFloer.not_isLSpace_iff_leftOrderable_of_isGraphManifold_proved`: the proof.
-/

open scoped Manifold ContDiff
open FurtherProofs.GraphManifold

universe u

namespace HeegaardFloer

/-- **Graph manifolds: left-orderability.**

Route: as published, both sides are compared with slopes on the tori of a tree of pieces
(`exists_isReduced_realises`). Slopes of left orders, after Boyer and Clay:
`ClosedCode.IsGroup.leftOrderable_iff`. Curves for the bordered Floer homology:
`Code.exists_hasCurves`. The pairing theorem: `Code.HasCurves.exists_isHatHomology`. The interval of
L-space fillings, after Rasmussen and Rasmussen: `Code.fillingSlopes_interval`. Seifert manifolds
over the sphere, after Lisca and Stipsicz and Boyer, Gordon and Watson: `noLSpace_small_iff`.
Departure: no taut foliations occur, so that neither their detection by slopes nor the contact
structures near them are used. Gluing along a torus, after Hanselman and Watson, is proved only
where one side is a pair of pants times the circle with two solid tori (`noLSpace_leaf_iff`). The
recursion `IsFloerProperty.iff_hasSlopes` does the rest, in place of fillings with the twisted
interval bundle over the Klein bottle. -/
theorem not_isLSpace_iff_leftOrderable_of_isGraphManifold_proved (Y : Type u) [TopologicalSpace Y]
    [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (hor : Manifold.IsOrientableB (𝓡 3) Y) (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (hirr : Manifold3.IsIrreducible Y) (hgraph : Manifold3.IsGraphManifold Y) (x : Y) :
    ¬ IsLSpace Y ↔
      Nontrivial (FundamentalGroup Y x) ∧ Group.LeftOrderable (FundamentalGroup Y x) := by
  obtain ⟨c, hred, hc⟩ := exists_isReduced_realises hor hY hirr hgraph
  obtain ⟨-, -, -, -, hconn, hfin⟩ := hY
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  have := pathConnectedSpace_iff_connectedSpace.2 hconn
  have : Finite (Abelianization (FundamentalGroup Y x)) :=
    Nat.finite_of_card_ne_zero (firstHomologyOrder_eq_card Y x ▸ Nat.card_pos.ne')
  exact (hc.noLSpace_iff.symm.trans (isFloerProperty_noLSpace.iff_hasSlopes hred)).trans
    ((hc.isGroup x).leftOrderable_iff hred).symm

end HeegaardFloer
