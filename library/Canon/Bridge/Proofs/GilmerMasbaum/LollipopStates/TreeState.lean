/-
The stable tangle below the holes of a state of a lollipop tree.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.DiagramBridge
import Canon.Bridge.Proofs.GilmerMasbaum.TreeShape
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.StableTangle
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.StrandVertex

/-!
# States below the holes

Choose a Temperley–Lieb diagram on every edge of a lollipop tree drawn as two trees over an edge.
Below the holes the state is a product: the diagrams of the edges read upwards, at a vertex the
only crossingless joining without turnbacks, at a loop the diagram of the loop on the left leg,
and under both trees the diagram of their common edge bent into a cup.

## Main definitions

* `Canon.EdgeTree.body`: the part of a tree above its root edge;
* `Canon.EdgeTree.rootState`: the two trees over their common edge.
-/

noncomputable section

namespace Canon.EdgeTree

open TemperleyLiebB.Diagram (toMatching)

variable {K : Type*} [Field K] (δ : K) {nE g : ℕ} (loop : Fin g → Fin nE) (σ : Fin nE → ℕ)
  (D : ∀ e, TemperleyLiebB.Diagram (σ e) (σ e))

/-- The diagram of an edge as a stable tangle. -/
def edgeState (e : Fin nE) : TL.StableTangle δ :=
  TL.stableOf (TL.diagram δ (toMatching (D e)))

/-- The crossingless vertex from `c` strands to bundles of `a` and `b`, without turnbacks. -/
def forkState (a b c : ℕ) : TL.StableTangle δ :=
  (TL.stableStrands δ).sh ((a + c - b) / 2) ((TL.stableStrands δ).arcCup ((a + b - c) / 2))

/-- The part of a tree above its root edge. -/
def body : EdgeTree nE g → TL.StableTangle δ
  | .leaf h i => edgeState δ σ D (loop i) * forkState δ (σ (loop i)) (σ (loop i)) (σ h.1)
  | .node h l r => body l * edgeState δ σ D l.label.1 *
      (TL.stableStrands δ).sh (σ l.label.1) (body r * edgeState δ σ D r.label.1) *
      forkState δ (σ l.label.1) (σ r.label.1) (σ h.1)

/-- The two trees over their common edge, read from the root of the left one to that of the right
one. -/
def rootState (L R : EdgeTree nE g) : TL.StableTangle δ :=
  body δ loop σ D L * (TL.stableStrands δ).sh (σ L.label.1) (body δ loop σ D R) *
    TL.stableOf (TL.diagram δ (toMatching (D L.label.1)).reflect) *
    (TL.stableStrands δ).arcCup (σ L.label.1)

end Canon.EdgeTree

end
