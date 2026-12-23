import Canon.Lemmas.BordismPresentation.StringNet.Cells.DualGraph
import Canon.Lemmas.BordismPresentation.StringNet.Marked.Arc

/-!
# The data of a dual graph with marked points

The dual graph of a cell decomposition with marked faces has the centres of the faces and the
marked points as vertices, and as edges the paths across the edges of the decomposition and the
straight edges from the marked points to the centres.

## Main definitions

* `BordismPresentation.StringNets.markedDualData`: the data of this graph.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u t

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {D V E F : Type t} [Finite D]
  {σ : SurfaceOrientation S} {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}

/-- A numbering of the vertices: the centres of the faces and the marked points. -/
noncomputable def markedVertexNumber (M : CombinatorialMapB D V E F) (Φ : Set F) :
    F ⊕ Φ ≃ Fin (Nat.card (F ⊕ Φ)) :=
  haveI : Finite F := Finite.of_surjective _ M.face_surjective
  Finite.equivFin _

/-- A numbering of the edges: those across the edges of the decomposition and those from the marked
points. -/
noncomputable def markedEdgeNumber (M : CombinatorialMapB D V E F) (Φ : Set F) :
    E ⊕ Φ ≃ Fin (Nat.card (E ⊕ Φ)) :=
  haveI : Finite E := Finite.of_surjective _ M.edge_surjective
  haveI : Finite F := Finite.of_surjective _ M.face_surjective
  Finite.equivFin _

open scoped Classical in
/-- The half-edges at a vertex: at the centre of a face the edge from the marked point, if the face
is marked, and those across the sides; at a marked point the edge to the centre. -/
noncomputable def markedHalfEdges (base : {b : F → D // ∀ f, M.face (b f) = f})
    (o : _root_.StringNet.Orientation M) (Φ : Set F) : F ⊕ Φ → List ((E ⊕ Φ) × Bool)
  | .inl f => (if h : f ∈ Φ then [(.inr ⟨f, h⟩, false)] else []) ++
      (_root_.StringNet.walk M (base.1 f)).map fun d => (.inl (M.edge d), o.1 d)
  | .inr f => [(.inr f, true)]

variable {C : Type u} {Φ : Set F}

/-- The signed colours of the half-edges at a centre. -/
theorem map_markedHalfEdges (o : _root_.StringNet.Orientation M) (A : E → C) (Y : Φ → C) (f : F) :
    ((markedHalfEdges base o Φ (.inl f)).map fun a => (Sum.elim A Y a.1, a.2)) =
      faceEnds base o Y A f := by
  by_cases h : f ∈ Φ <;> simp [markedHalfEdges, faceEnds, markEnds, h, Function.comp_def]

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Preadditive C]
  (Δ : CellDecomposition σ M base) (o : _root_.StringNet.Orientation M) (A : E → C) (Y : Φ → C)
  (ψ : ∀ f, 𝟙_ C ⟶ lineObj (faceEnds base o Y A f))

variable {o A Y} in
/-- The colour of a vertex: `ψ` at the centres and none at the marked points. -/
noncomputable def markedVertexColour : ∀ x : F ⊕ Φ, 𝟙_ C ⟶
    lineObj ((markedHalfEdges base o Φ x).map fun a => (Sum.elim A Y a.1, a.2))
  | .inl f => ψ f ≫ castLine (map_markedHalfEdges o A Y f).symm
  | .inr _ => 0

/-- The data of the dual graph with marked points. -/
noncomputable def markedDualData : GraphData C S where
  numVertices := Nat.card (F ⊕ Φ)
  numEdges := Nat.card (E ⊕ Φ)
  vertex i := Sum.elim (fun f => Δ.cell f squareCentre) (fun f => markedArc Δ f 0)
    ((markedVertexNumber M Φ).symm i)
  edge i := Sum.elim (fun e => (centralPlaces M).crossPath Δ (positiveDart o e)) (markedArc Δ)
    ((markedEdgeNumber M Φ).symm i)
  source i := markedVertexNumber M Φ (Sum.elim (fun e => .inl (M.face (positiveDart o e))) .inr
    ((markedEdgeNumber M Φ).symm i))
  target i := markedVertexNumber M Φ (Sum.elim
    (fun e => .inl (M.face (M.flip (positiveDart o e)))) (fun f => .inl f.1)
    ((markedEdgeNumber M Φ).symm i))
  colour i := Sum.elim A Y ((markedEdgeNumber M Φ).symm i)
  halfEdges i := (markedHalfEdges base o Φ ((markedVertexNumber M Φ).symm i)).map fun a =>
    (markedEdgeNumber M Φ a.1, a.2)
  vertexColour i := markedVertexColour ψ ((markedVertexNumber M Φ).symm i) ≫
    castLine (by simp [Function.comp_def])

end BordismPresentation.StringNets
