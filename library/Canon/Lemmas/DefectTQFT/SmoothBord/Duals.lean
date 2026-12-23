/-
Decorated duals with smooth strata.
-/
import Canon.DefectTQFT.Orbifold.Theory
import Canon.Lemmas.DefectTQFT.Orbifold.DualMove
import Canon.Lemmas.DefectTQFT.SmoothBord.Equivalence

/-!
# Decorated duals with smooth strata

Labels `A` decorate the Poincaré dual of every ordered triangulation. A decorated manifold with
smooth strata, or a bordism of such, is a decorated dual of the triangulation when the dual complex
triangulates it. This file states the two conditions on labels and on a theory over decorated
manifolds with smooth strata that make it possible to orbifold the theory: the duals have smooth
strata, and the theory takes one value on duals that differ by an oriented Pachner move.

## Main definitions

* `DefectTQFT.OrbifoldLabels.Decoration.HasSmoothStrata`: the duals have smooth strata.
* `DefectTQFT.OrbifoldLabels.IsMoveInvariant`: invariance under the moves.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace DefectTQFT

universe u v w

namespace OrbifoldLabels

variable {m : ℕ} {D : DefectData.{u} (m + 1)} {F : (adjacencyLevel.{u} (m + 1)).Maps D.Label}
  {A : OrbifoldLabels D}

/-- The decorated duals have smooth strata with neighbourhoods that `F` allows: the decorated dual
of a triangulated closed manifold triangulates a decorated manifold with smooth strata, that of a
triangulated bordism a decorated bordism between any two such manifolds at its ends, and so does
every decorated dual that differs by the dual of an oriented Pachner move from one that does. In
dimension at most three it is so for every decoration when `D` and `F` allow the same spheres
(`DefectTQFT.OrbifoldLabels.Decoration.hasSmoothStrata`). -/
structure Decoration.HasSmoothStrata (Δ : A.Decoration)
    (F : (adjacencyLevel.{u} (m + 1)).Maps D.Label) : Prop where
  exists_triangulation : ∀ {X : BordismB.ClosedOrientedManifold m} (τ : OrderedTriangulation X),
    ∃ S : DecoratedClosed F, Nonempty (Triangulation (Δ.obj τ) S)
  exists_triangulates : ∀ {X Y : BordismB.ClosedOrientedManifold m} {W : BordismB X Y}
    {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y} (t : BordismTriangulation W τ₁ τ₂)
    {S T : DecoratedClosed F} (a : Triangulation (Δ.obj τ₁) S) (b : Triangulation (Δ.obj τ₂) T),
    ∃ g, Triangulates a b (Δ.bordism t).toHom g
  exists_of_move : ∀ {M N : DefectObj D} {S T : DecoratedClosed F} {a : Triangulation M S}
    {b : Triangulation N T} {f f' : M ⟶ N} {g : S ⟶ T}, A.Move f f' → Triangulates a b f g →
    ∃ g', Triangulates a b f' g'

variable (A) in
/-- A functor on decorated bordisms with smooth strata is invariant under the moves of `A` when it
takes the same value on any two decorated duals with smooth strata, relative to given ends, that
differ by the dual of an oriented Pachner move. The two duals contain the balls that the move
exchanges, so a functor with the same value on the two balls has it on them too. -/
def IsMoveInvariant {C : Type v} [Category.{w} C] (Z : DecoratedClosed F ⥤ C) : Prop :=
  ∀ {M N : DefectObj D} {S T : DecoratedClosed F} {a : Triangulation M S} {b : Triangulation N T}
    {f f' : M ⟶ N} {g g' : S ⟶ T}, A.Move f f' → Triangulates a b f g → Triangulates a b f' g' →
    Z.map g = Z.map g'

end OrbifoldLabels

end DefectTQFT

end
