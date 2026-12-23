import Canon.Other.Proofs.Category.ScalarEnd
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationTurn
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.LinkImage
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Union
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.ClosedDrawing

/-!
# Values of closed coloured graphs in space in a ribbon category

A closed graph in space coloured by a ribbon category with scalar endomorphisms of the unit has as
value the evaluation of a drawing of an isotopic graph. Drawings of isotopic graphs are of
equivalent diagrams, so the value depends on the isotopy class alone. Framed loops added to a graph
may be coloured by weighted families of colours, over which the value is expanded linearly.

## Main definitions

* `Canon.RibbonValue.value`: the value of a closed graph in space.
* `Canon.RibbonValue.withLoops`, `Canon.RibbonValue.valueWithLoops`

## Main results

* `Canon.RibbonValue.value_eq_of_isDrawing`
* `Canon.RibbonValue.value_eq_of_isIsotopic`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff

namespace Canon.RibbonValue

open Skein Skein.RibbonLevel

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [RibbonCategory C]
  [HasScalarEnd_o k (𝟙_ C)]

/-- The scalar of the evaluation of a closed diagram, its coupons standing for their colours. -/
def diagramValue (d : ClosedRibbonGraphDiagram C) : k :=
  endScalar k (X := 𝟙_ C) (d.eval _root_.id fun _ _ f => f)

/-- The value of a closed graph in space: that of a drawing of an isotopic graph. -/
def value (G : ClosedGraph C) : k :=
  diagramValue k (exists_isIsotopic_isDrawing G).choose_spec.choose

variable {k}

omit [Preadditive C] [Linear k C] [HasScalarEnd_o k (𝟙_ C)] in
/-- Equivalent closed diagrams have one evaluation. -/
theorem eval_eq_of_equivalent_closed {d d' : ClosedRibbonGraphDiagram C}
    (h : SlicedTangle.Equivalent d d') :
    d.eval _root_.id (fun _ _ f => f) = d'.eval _root_.id (fun _ _ f => f) :=
  SlicedTangle.eval_eq_of_equivalent (SlicedTangle.respectsCouponMoves _root_.id fun _ _ f => f) h

/-- The value of a graph is that of every drawing of an isotopic graph. -/
theorem value_eq_of_isDrawing {G G' : ClosedGraph C} {d : ClosedRibbonGraphDiagram C}
    (h : G.IsIsotopic G') (hd : IsDrawing (RibbonPicture.ofGraph G'.1) d) :
    value k G = diagramValue k d := by
  obtain ⟨hiso, hdraw⟩ := (exists_isIsotopic_isDrawing G).choose_spec.choose_spec
  exact congrArg (endScalar k) (eval_eq_of_equivalent_closed
    (equivalent_of_isIsotopic_of_isDrawing (.trans _ _ _ (.symm _ _ hiso) h) hdraw hd))

/-- Isotopic graphs have the same value. -/
theorem value_eq_of_isIsotopic {G G' : ClosedGraph C} (h : G.IsIsotopic G') :
    value k G = value k G' := by
  obtain ⟨T, d, hiso, hd⟩ := exists_isIsotopic_isDrawing G'
  rw [value_eq_of_isDrawing (.trans _ _ _ h hiso) hd, value_eq_of_isDrawing hiso hd]

omit [BraidedCategory C] [RibbonCategory C] [Preadditive C] in
/-- The graph with a disjoint framed link, coloured by `c`, added to it. -/
def withLoops (G : ClosedGraph C) (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (c : Fin L.numComponents → C) (h : Disjoint L.image G.1.image) : ClosedGraph C :=
  ⟨(L.toRibbonGraph c).1.union G.1 (by rwa [FramedLink.image_toRibbonGraph]), by
    change (L.toRibbonGraph c).1.numEnds + G.1.numEnds = 0
    rw [(L.toRibbonGraph c).2, G.2]⟩

omit [BraidedCategory C] [RibbonCategory C] [Preadditive C] in
/-- A graph with loops covers the loops and the graph. -/
theorem image_withLoops (G : ClosedGraph C) (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (c : Fin L.numComponents → C) (h : Disjoint L.image G.1.image) :
    (withLoops G L c h).1.image = L.image ∪ G.1.image := by
  show ((L.toRibbonGraph c).1.union G.1 (by rwa [FramedLink.image_toRibbonGraph])).image = _
  rw [EmbeddedRibbonGraph.image_union, FramedLink.image_toRibbonGraph]

variable (k) in
open scoped Classical in
/-- The value of a graph with a framed link whose component `i` carries the colours `col a` with
the weights `w i a`, expanded linearly; zero if the link meets the graph. -/
def valueWithLoops {ι : Type*} [Fintype ι] (G : ClosedGraph C)
    (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (col : ι → C)
    (w : Fin L.numComponents → ι → k) : k :=
  if h : Disjoint L.image G.1.image then
    ∑ f : Fin L.numComponents → ι, (∏ i, w i (f i)) * value k (withLoops G L (col ∘ f) h)
  else 0

/-- The value with loops off the graph is the weighted sum over their colours. -/
theorem valueWithLoops_of_disjoint {ι : Type*} [Fintype ι] {G : ClosedGraph C}
    {L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))} (h : Disjoint L.image G.1.image)
    (col : ι → C) (w : Fin L.numComponents → ι → k) :
    valueWithLoops k G L col w =
      ∑ f : Fin L.numComponents → ι, (∏ i, w i (f i)) * value k (withLoops G L (col ∘ f) h) := by
  classical
  exact dif_pos h

end Canon.RibbonValue

end
