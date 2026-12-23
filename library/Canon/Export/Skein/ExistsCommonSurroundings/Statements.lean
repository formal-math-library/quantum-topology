/-
Ribbon graphs that differ only in a cube have common surroundings.
-/
import Canon.Export.CGP.SpaceGraph

/-!
# Common surroundings of ribbon graphs that differ in a cube

The statement that closed ribbon graphs in space which agree outside a cube, and are drawn inside
it by diagrams between the same two sequences of ends, are closed up outside by the same two
diagrams.
-/

open CategoryTheory

universe v u

namespace Export

/-- **Ribbon graphs differing in a cube have common surroundings.**  Let the closed coloured
ribbon graphs `G i`, at least one of them, coincide outside a cube, inside which `G i` is drawn
by the sliced diagram `D i` from the sequence `s` of ends to the sequence `t`.  Then there are
two diagrams shared by all of them, `b` from the empty sequence to `s` followed by the turned
ends of `s`, which are `s` backwards with every direction reversed, and `a` from `t` followed by
these turned ends to the empty sequence, such that every `G i` is isotopic to a drawing of
`b ∘ (D i ⊗ id) ∘ a`, read from the bottom: that drawing depicts `G i` together with the
link that has no components.

Catalogue: qt-thm-w-export-exists-common-surroundings
Convention: space is the open cube and the cube in it any oriented embedded one; straight vertical ends at common places are part of being drawn in the cube; diagrams are composed from left to right; a sequence is a row bracketed to the right and closed by the empty row. -/
theorem exists_common_surroundings {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {n : ℕ} (hn : 0 < n)
    (G : Fin n → RibbonGraphB.Diagram (∅ : RibbonGraphB.Boundary C) ∅) (s t : List (C × Bool))
    (ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ)
    (D : Fin n → RibbonDiagramB C
      (s.foldr (fun e X => (FreeMonoidalCategory.of e).tensor X) FreeMonoidalCategory.unit)
      (t.foldr (fun e X => (FreeMonoidalCategory.of e).tensor X) FreeMonoidalCategory.unit))
    (hG : IsDrawnInSpaceCube ε D G) :
    ∃ (b : RibbonDiagramB C FreeMonoidalCategory.unit
        ((s.foldr (fun e X => (FreeMonoidalCategory.of e).tensor X)
            FreeMonoidalCategory.unit).tensor
          ((s.reverse.map fun e => (e.1, !e.2)).foldr
            (fun e X => (FreeMonoidalCategory.of e).tensor X) FreeMonoidalCategory.unit)))
      (a : RibbonDiagramB C
        ((t.foldr (fun e X => (FreeMonoidalCategory.of e).tensor X)
            FreeMonoidalCategory.unit).tensor
          ((s.reverse.map fun e => (e.1, !e.2)).foldr
            (fun e X => (FreeMonoidalCategory.of e).tensor X) FreeMonoidalCategory.unit))
        FreeMonoidalCategory.unit),
      ∀ i, ∃ (G' : RibbonGraphB.Diagram (∅ : RibbonGraphB.Boundary C) ∅)
          (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 0),
        Depicts ((b.comp ((D i).tensor (RibbonDiagramB.id _))).comp a) G' Fin.elim0 (G i) L
          Fin.elim0 :=
  sorry

end Export
