import Canon.Export.CGP.SpaceGraph

/-!
# Planar diagrams of a framed link and a ribbon graph

Statement that a framed link and a closed ribbon graph disjoint from it have a planar diagram
with marked surgery components.
-/

open CategoryTheory MonoidalCategory Set

universe v u

namespace Export

/-- **Planar diagrams exist.** Fix a monoidal category `C` with duals as labelling data.  For a
framed link `L` in space and a closed `C`-coloured ribbon graph `G` disjoint from it, and any
colours `c i` to be carried by the surgery components, there is a planar diagram `E`, drawn as a
graph `D` with annuli `κ i` marked as surgery components in bijection with the components of `L`,
that depicts the pair `(L, G)`.

Catalogue: qt-thm-w-export-exists-depicts
Convention: space, or the 3-sphere less a point off link and graph, is the open cube `(0,1)³`; a surgery component carries a colour `c i` beside its mark, any choice allowed. -/
theorem exists_depicts {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    {n : ℕ} (G : RibbonGraphB.Diagram (∅ : RibbonGraphB.Boundary C) ∅)
    (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n)
    (hdisj : IsDisjointFrom G L)
    (c : Fin n → C) :
    ∃ (E : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
      (D : RibbonGraphB.Diagram (∅ : RibbonGraphB.Boundary C) ∅)
      (κ : Fin n → Fin D.graph.ribbons), Depicts E D κ G L c := sorry

end Export
