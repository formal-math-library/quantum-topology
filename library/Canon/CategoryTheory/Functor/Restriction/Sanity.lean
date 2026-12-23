import Canon.CategoryTheory.Functor.Restriction
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.CategoryTheory.Limits.Shapes.SplitCoequalizer
import Canon.Aliases.CategoryE

universe w w' u v₁ u₁ v₂ u₂

open CategoryTheory Limits

namespace CategoryTheory.DirectedGraph

/-- The directed graph with the single edge `() : false → true`. -/
def arrowGraph : DirectedGraph.{0} :=
  parallelPair (↾fun _ : Unit => false) (↾fun _ : Unit => true)

/-- The directed graph with two parallel edges `false → true`, named by `Bool`. -/
def twoArrowGraph : DirectedGraph.{0} :=
  parallelPair (↾fun _ : Bool => false) (↾fun _ : Bool => true)

/-- The directed graph presented by `s, t : X ⇉ Y` has source map `s` and target map `t`. -/
theorem src_tgt_parallelPair {X Y : Type u} (s t : X → Y) :
    DirectedGraph.src (parallelPair (↾s) (↾t)) = s ∧
      DirectedGraph.tgt (parallelPair (↾s) (↾t)) = t :=
  ⟨rfl, rfl⟩

/-- In the one-edge graph `false → true` there is an arrow `false ⟶ true` and none
`true ⟶ false`. -/
theorem arrowGraph_hom :
    Nonempty (Quiver.Hom (V := arrowGraph.vertices) false true) ∧
      IsEmpty (Quiver.Hom (V := arrowGraph.vertices) true false) :=
  ⟨⟨(⟨(), rfl, rfl⟩ :
      {e : arrowGraph.edges // arrowGraph.src e = false ∧ arrowGraph.tgt e = true})⟩,
    ⟨fun e => Bool.false_ne_true (Subtype.property e).1⟩⟩

/-- Directed graphs may have parallel edges: in the graph with two edges `false → true` there
are two distinct arrows `false ⟶ true`. -/
theorem twoArrowGraph_parallel :
    ∃ e₁ e₂ : Quiver.Hom (V := twoArrowGraph.vertices) false true, e₁ ≠ e₂ :=
  ⟨(⟨false, rfl, rfl⟩ :
      {e : twoArrowGraph.edges // twoArrowGraph.src e = false ∧ twoArrowGraph.tgt e = true}),
    (⟨true, rfl, rfl⟩ :
      {e : twoArrowGraph.edges // twoArrowGraph.src e = false ∧ twoArrowGraph.tgt e = true}),
    fun h => Bool.false_ne_true (congr_arg Subtype.val h)⟩

end CategoryTheory.DirectedGraph

namespace CategoryTheory.Limits

/-- (Riehl, Lemma 8.3.1): the colimit `F(t)` of a diagram `F` whose indexing category has a
terminal object `t` is absolute. -/
theorem isAbsoluteColimit_coconeOfDiagramTerminal {J : Type u₁} [Category.{v₁} J]
    {C : Type u₂} [Category.{v₂} C] {X : J} (tX : IsTerminal X) (F : J ⥤ C) :
    Cocone.IsAbsoluteColimit.{w', w} (coconeOfDiagramTerminal tX F) :=
  ⟨⟨colimitOfDiagramTerminal tX F⟩, fun _ _ G => ⟨colimitOfDiagramTerminal tX (F ⋙ G)⟩⟩

/-- A split coequalizer is an absolute colimit. -/
theorem isAbsoluteColimit_splitCoequalizer {C : Type u₂} [Category.{v₂} C] {X Y Z : C}
    {f g : X ⟶ Y} {π : Y ⟶ Z} (q : IsSplitCoequalizer f g π) :
    Cocone.IsAbsoluteColimit.{w', w} q.asCofork :=
  ⟨⟨q.isCoequalizer⟩, fun _ _ G =>
    ⟨(isColimitMapCoconeCoforkEquiv G q.condition).symm (q.map G).isCoequalizer⟩⟩

/-- The initial object `∅` of `Type` (the empty colimit) is a colimit but not an absolute one:
the constant functor at a point sends it to a point, which is not initial. -/
theorem not_isAbsoluteColimit_empty :
    ¬ Cocone.IsAbsoluteColimit.{0, 1} (asEmptyCocone (PEmpty : Type)) := by
  rintro ⟨-, h⟩
  obtain ⟨hc⟩ := h (Type) ((Functor.const (Type)).obj PUnit)
  let c : Cocone (Functor.empty.{0} (Type) ⋙ (Functor.const (Type)).obj PUnit) :=
    { pt := PEmpty
      ι := { app := fun j => j.as.elim, naturality := fun j _ _ => j.as.elim } }
  exact PEmpty.elim (hc.desc c PUnit.unit)

/-- The cocone `() ↦ true` on the one-point diagram in `Type`, with vertex `Bool`. -/
def boolCocone : Cocone ((Functor.const (Discrete PUnit.{1})).obj (PUnit.{1} : Type)) where
  pt := Bool
  ι := { app := fun _ => ↾fun _ => true }

/-- A cocone that is not a colimit is not absolute, even over a diagram with a terminal object
(all of whose colimits are preserved by every functor). -/
theorem not_isAbsoluteColimit_boolCocone :
    ¬ Cocone.IsAbsoluteColimit.{w', w} boolCocone := by
  rintro ⟨⟨hc⟩, -⟩
  have h := hc.hom_ext (f := 𝟙 Bool) (f' := ↾fun _ => true) (fun _ => by ext; rfl)
  exact Bool.false_ne_true (congr_arg (fun φ : Bool ⟶ Bool => φ false) h)

end CategoryTheory.Limits

namespace AliasAgreement.CategoryE
universe v
open CategoryTheory MonoidalCategory Limits Opposite MonoidalOpposite ZeroObject

/-- Agreement with Mathlib, restated from `Canon/Aliases`.
Node: ht-def-natural-transformation. -/
theorem natTrans_value (a b : ℝ) :
    (∃ η : NatTrans (ComposableArrows.mk₁ (TopCat.ofHom ⟨fun x : ℝ => -x, continuous_neg⟩))
        (ComposableArrows.mk₁ (TopCat.ofHom ⟨fun x : ℝ => -x, continuous_neg⟩)),
      η.app 0 = TopCat.ofHom ⟨fun x : ℝ => a * x + b, by fun_prop⟩ ∧
      η.app 1 = TopCat.ofHom ⟨fun x : ℝ => a * x + b, by fun_prop⟩) ↔ b = 0 := by
  first
  | exact Aliases.CategoryE.natTrans_value
      (a := a)
      (b := b)
  | exact Aliases.CategoryE.natTrans_value
      (a := a)
      (b := b) ..
  | (apply Aliases.CategoryE.natTrans_value <;> assumption)

end AliasAgreement.CategoryE

namespace CategoryTheory.DirectedGraph

/-- A directed graph may have infinitely many vertices: the infinite path, with vertex set `ℕ`
and one edge `n → n + 1` for every `n`, is a directed graph whose vertex set is `ℕ`.
Catalogue: ht-def-directed-graph. -/
theorem exists_vertices_equiv_nat : ∃ G : DirectedGraph.{0}, Nonempty (G.vertices ≃ ℕ) :=
  ⟨parallelPair (↾fun n : ℕ => n) (↾fun n : ℕ => n + 1), ⟨Equiv.refl ℕ⟩⟩

end CategoryTheory.DirectedGraph
