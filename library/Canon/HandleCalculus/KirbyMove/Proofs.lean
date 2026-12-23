/-
Proof of the Kirby calculus of closed 4-manifolds.
-/
import Canon.HandleCalculus.KirbyMove.Statements
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Assembly
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.SameManifold

/-!
# Proof of the Kirby calculus of closed 4-manifolds

* `HandleCalculus.kirby_calculus_closed_fourManifolds_proved`
-/

open scoped Manifold ContDiff

namespace HandleCalculus

/-- **Kirby calculus for closed smooth 4-manifolds**, proved.

Route: `Cerf.eqvGen_isMove_of_isNodeOf` is Cerf's theory, for nodes, which carry the part of
index at most one and the attaching tubes of the 2-handles; `moveEquivalent_of_nodes` reads its
moves on diagrams.  `boundaryMapsExtend` is the theorem of Laudenbach and Poénaru; with it
`diffeomorphic_of_areSlideRelated` makes nodes with corresponding levels give one manifold, and
`areSlideRelated_of_isSlide` and `exists_birth_node` bring the moves to such levels.  In place of
César de Sá's treatment and of Laudenbach's generators of the mapping class group of connected sums
of copies of `S¹ × S²`, `IsReading.moveEquivalent` compares two readings of one node by exchanges
of systems of spheres.  `KirbyDiagram.exists_capping` glues by a diffeomorphism of the boundary,
which `Manifold3.munkresWhitehead_nonempty_diffeomorph_proved` makes from a homeomorphism, and
`isClosed_iff_of_move` shows that the moves keep diagrams closed.  Every manifold has a diagram
by `exists_isClosed_presents`: `Kirby.exists_isDottedPresentation` reads one off a Morse function
with one minimum, one maximum and the values ordered by the index. -/
theorem kirby_calculus_closed_fourManifolds_proved :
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
  ⟨fun _ hD => ⟨KirbyDiagram.exists_capping hD, fun _ _ => diffeomorphic_of_presents⟩,
    fun X _ _ => exists_isClosed_presents X.orientation,
    fun _ _ _ _ _ _ h h' => ⟨moveEquivalent_of_diffeomorphic h h',
      fun hm => diffeomorphic_of_moveEquivalent hm h h'⟩⟩

end HandleCalculus
