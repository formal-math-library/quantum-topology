/-
The Kirby calculus of closed 4-manifolds: statement.
-/
import Canon.HandleCalculus.KirbyMove
import Canon.Manifold.OrientedDiffeomorphic

/-!
# The Kirby calculus of closed 4-manifolds

* `HandleCalculus.kirby_calculus_closed_fourManifolds`: closed diagrams present closed
  4-manifolds, one up to diffeomorphism each, all are presented, and two closed diagrams present
  the same one exactly when the moves relate them.
-/

open scoped Manifold ContDiff

namespace HandleCalculus

/-- **Kirby calculus for closed smooth 4-manifolds** (Cerf, Laudenbach–Poénaru, César de Sá).
(1) A closed Kirby diagram presents a closed connected oriented smooth 4-manifold, and any two
that it presents, by whatever cappings, are orientation-preservingly diffeomorphic.  (2) Every
closed connected oriented smooth 4-manifold is presented by a closed diagram.  (3) Manifolds
presented by two closed diagrams are orientation-preservingly diffeomorphic if and only if the
diagrams are related by isotopies, slides, cancelling pairs of a dotted and a framed circle and
distant `0`-framed unknots.

Catalogue: qt-thm-w-step-kirby-calculus-for-closed-four-manifolds -/
theorem kirby_calculus_closed_fourManifolds :
    (∀ D : KirbyDiagram, D.IsClosed →
      (∃ X : Manifold.OrientedManifold.{0} (𝓡 4),
        CompactSpace X.carrier ∧ ConnectedSpace X.carrier ∧
          D.Presents X.carrier X.orientation) ∧
        ∀ X X' : Manifold.OrientedManifold.{0} (𝓡 4), D.Presents X.carrier X.orientation →
          D.Presents X'.carrier X'.orientation → X.orientation.Diffeomorphic X'.orientation) ∧
    (∀ X : Manifold.OrientedManifold.{0} (𝓡 4), CompactSpace X.carrier →
      ConnectedSpace X.carrier →
        ∃ D : KirbyDiagram, D.IsClosed ∧ D.Presents X.carrier X.orientation) ∧
    ∀ D D' : KirbyDiagram, D.IsClosed → D'.IsClosed →
      ∀ X X' : Manifold.OrientedManifold.{0} (𝓡 4), D.Presents X.carrier X.orientation →
        D'.Presents X'.carrier X'.orientation →
          (X.orientation.Diffeomorphic X'.orientation ↔ KirbyDiagram.MoveEquivalent D D') :=
  sorry

end HandleCalculus
