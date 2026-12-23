/-
Coloured graphs as figures in the sphere.
-/
import Canon.CategoryTheory.Monoidal.Spherical.GraphEvaluation
import Canon.Topology.Isotopy
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Segment
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Coloured graphs as figures in the sphere

A drawing cut into layers is a figure in the plane. The ends of its `h`-th row are the points
`0 + h i, 1 + h i, 2 + h i, …`; half way between two rows lies the piece of the layer, as a point,
and beside it the strands. The plane with one more point is the sphere.

Two drawings are isotopic when a deformation of the sphere carries one figure to the other: the
strands to strands, with their colours and directions, and the vertices to vertices, with their ends
and vectors.

## Main definitions

* `CategoryTheory.PivotalCategoryB.strandGerms`: the strands of a drawing on the sphere.
* `CategoryTheory.PivotalCategoryB.vertexStars`: its vertices on the sphere.
* `CategoryTheory.PivotalCategoryB.IsotopicDrawings`: one drawing is deformed to another.
-/

open CategoryTheory MonoidalCategory StringDiagram Topology

universe t v u

namespace CategoryTheory.PivotalCategoryB

/-- Where the `i`-th strand passes half way to a piece that has `p` strands on its left and takes
`m` strands: the piece is at `p`. -/
def midPlace (p m i : ℕ) : ℕ :=
  if i < p then i else if i < p + m then p else i + 1 - m

/-- The germ at `u` of the segment from `u` to `q`, as a filter on the sphere. -/
noncomputable def segmentGerm (u q : ℂ) : Filter (OnePoint ℂ) :=
  (𝓝[openSegment ℝ u q] u).map (↑)

/-- The segments from `f i` to `g i` for the ends `i` of a row: the colour of each, its start and
its end in the direction of the strand. -/
def rowArrows {L : Type t} (a : List (L × Bool)) (f g : ℕ → ℂ) : Set (L × ℂ × ℂ) :=
  {s | ∃ (i : ℕ) (e : L × Bool), a[i]? = some e ∧
    s = (e.1, bif e.2 then (f i, g i) else (g i, f i))}

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {L : Type t}
  {obj : L → C} (K : Empty → SignedCoupon obj)

/-- The strands of a drawing in the plane, as segments with their colours, in the direction of the
strands. -/
noncomputable def drawnArrows {a : Drawings K} : ∀ {b : Drawings K}, (a ⟶ b) → Set (L × ℂ × ℂ)
  | _, .nil => ∅
  | c, .cons (b := b) d l => drawnArrows d ∪
      rowArrows b (fun i => ⟨i, d.length⟩)
        (fun i => ⟨midPlace l.1.1.length (pieceDom K l.1.2.1).length i, d.length + 1 / 2⟩) ∪
      rowArrows c
        (fun i => ⟨midPlace l.1.1.length (pieceCod K l.1.2.1).length i, d.length + 1 / 2⟩)
        (fun i => ⟨i, d.length + 1⟩)

/-- The strands of a drawing on the sphere: at each point of a strand its colour and the germ of the
part in front of that point. -/
def strandGerms (D : drawingRow K [] ⟶ drawingRow K []) : Set (L × Filter (OnePoint ℂ)) :=
  {s | ∃ a ∈ drawnArrows K D, ∃ u ∈ segment ℝ a.2.1 a.2.2, u ≠ a.2.2 ∧
    s = (a.1, segmentGerm u a.2.2)}

/-- The vertices of a drawing on the sphere: the place of each, its ends with its vector, and the
germs of the strands at these ends. -/
noncomputable def drawnStars {a : Drawings K} : ∀ {b : Drawings K}, (a ⟶ b) → List (OnePoint ℂ ×
    (Σ a : List (L × Bool), (𝟙_ C ⟶ rowObj (endRow obj a))) × List (Filter (OnePoint ℂ)))
  | _, .nil => []
  | _, .cons d ⟨(p, .inl v, _), _⟩ => drawnStars d ++
      [(((⟨p.length, d.length + 1 / 2⟩ : ℂ) : OnePoint ℂ), v, v.1.mapIdx fun j _ =>
        segmentGerm ⟨p.length, d.length + 1 / 2⟩ ⟨p.length + j, d.length + 1⟩)]
  | _, .cons d ⟨(_, .inr _, _), _⟩ => drawnStars d

variable [PivotalCategoryB C]

/-- A vertex with its first end moved to the last place, its vector moved by the cyclic
isomorphism. -/
def turnStar : (Σ a : List (L × Bool), (𝟙_ C ⟶ rowObj (endRow obj a))) →
    Σ a : List (L × Bool), (𝟙_ C ⟶ rowObj (endRow obj a))
  | ⟨[], φ⟩ => ⟨[], φ⟩
  | ⟨(x, b) :: l, φ⟩ => ⟨l ++ [(x, b)], (denote K).map (bendVertex K x b l φ)⟩

/-- The vertices of a drawing on the sphere, each read from every first end. -/
def vertexStars (D : drawingRow K [] ⟶ drawingRow K []) : Set (OnePoint ℂ ×
    (Σ a : List (L × Bool), (𝟙_ C ⟶ rowObj (endRow obj a))) × List (Filter (OnePoint ℂ))) :=
  {s | ∃ t ∈ drawnStars K D, ∃ n : ℕ, s = (t.1, (turnStar K)^[n] t.2.1, t.2.2.rotate n)}

/-- A homeomorphism of the sphere carries the graph of one drawing to that of the other: the strands
with their colours and directions, and the vertices with their ends in cyclic order and their
vectors. -/
def CarriesDrawing (φ : OnePoint ℂ ≃ₜ OnePoint ℂ) (D D' : drawingRow K [] ⟶ drawingRow K []) :
    Prop :=
  _root_.Prod.map id (Filter.map φ) '' strandGerms K D = strandGerms K D' ∧
    _root_.Prod.map φ (_root_.Prod.map id (List.map (Filter.map φ))) '' vertexStars K D =
      vertexStars K D'

/-- Two drawings show graphs on the sphere that are isotopic. -/
def IsotopicDrawings (D D' : drawingRow K [] ⟶ drawingRow K []) : Prop :=
  ∃ φ : OnePoint ℂ ≃ₜ OnePoint ℂ, (Homeomorph.refl _).IsotopicB φ ∧ CarriesDrawing K φ D D'

end CategoryTheory.PivotalCategoryB
