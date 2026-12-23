import Canon.BordismPresentation.StringNet.Space
import Canon.Lemmas.BordismPresentation.StringNet.Words.LinePairing
import Mathlib.CategoryTheory.Monoidal.Center

/-!
# String nets with marked points

On a closed surface with marked points `v a 0`, arcs `v a` that start there and a colour for
every marked point, the coloured graphs with one uncoloured one-valent vertex at every marked
point, whose edge begins along the arc, span the string nets of the marked surface. They are
taken modulo the null combinations of the discs off a finite set `P` that contains the marked
points, and then modulo the relation that a strand is pulled across a marked point and crosses
the edge from it by the half-braiding.

## Main definitions

* `BordismPresentation.StringNets.IsMarkedGraph`: a graph that leaves the marked points.
* `BordismPresentation.StringNets.MarkedSpace`: the string nets with marked points off `P`.
* `BordismPresentation.StringNets.letterCrossing`: the colour of a crossing with the edge from a
  marked point.
* `BordismPresentation.StringNets.IsPullAcross`: a strand on the two sides of a marked point.
* `BordismPresentation.StringNets.ExtendedSpace`: the string nets of the extended surface.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set
open _root_.BordismPresentation.StringNet

universe w s v u a

/-- The colour of the vertex at which a strand crosses the edge from a marked point with the colour
`y`: the half-braiding of `y`, with the two incoming ends turned round. The half-edges are the edge
from the marked point, the strand on the right with the letter `a`, the edge going on and the strand
on the left. -/
def letterCrossing {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
    [PivotalCategoryB C] (y : Center C) (a : C × Bool) :
    𝟙_ C ⟶ lineObj [(y.1, false), a, (y.1, true), opposite a] :=
  turnOn (y.1, false) ≫ insertLine [(y.1, false), (y.1, true)] [] (turnOn a) ≫
    (y.1ᘁ : C) ◁ ((α_ y.1 (lineLetter a) (lineObj [opposite a])).inv ≫
      (y.2.β (lineLetter a)).hom ▷ lineObj [opposite a] ≫
        (α_ (lineLetter a) y.1 (lineObj [opposite a])).hom)

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} {A : Type a}

/-- The graph leaves the marked points `v a 0` and misses the other points of `P`: at every marked
point there is a one-valent vertex without a colour, which is stored as the morphism zero, and the
edge there is coloured by `V a`, is stored from this vertex on and begins along the arc `v a`. -/
structure IsMarkedGraph (P : Set S) (v : A → ℝ → S) (V : A → C) (G : GraphData C S) : Prop where
  /-- The vertex and the edge at a marked point. -/
  leg : ∀ a, ∃ (p : Fin G.numVertices) (e : Fin G.numEdges), G.vertex p = v a 0 ∧
    G.halfEdges p = [(e, true)] ∧ G.vertexColour p = 0 ∧ G.colour e = V a ∧
    ∃ ε ∈ Ioc (0 : ℝ) 1, ∃ ψ : ℝ → ℝ, ψ 0 = 0 ∧ StrictMonoOn ψ (Icc 0 ε) ∧
      ContinuousOn ψ (Icc 0 ε) ∧ MapsTo ψ (Icc 0 ε) (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) ε, G.edge e (ψ t) = v a t
  /-- The graph meets `P` in the marked points. -/
  mem_range : ∀ x ∈ P, x ∈ G.support → ∃ a, v a 0 = x

open scoped Manifold

variable [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]

/-- The coloured graphs on the surface that leave the marked points and miss the other points
of `P`. -/
abbrev MarkedGraph (σ : SurfaceOrientation S) (P : Set S) (v : A → ℝ → S) (V : A → C) :
    Type max s v u :=
  {G : ColouredGraph C σ univ // IsMarkedGraph P v V G.toGraphData}

variable (k : Type w) [Field k] [Linear k C] [PivotalCategoryB C] (σ : SurfaceOrientation S)
  (P : Set S) (v : A → ℝ → S) (V : A → C)

/-- The subspace spanned by the combinations of graphs with marked points that agree outside an
embedded disc off `P` and whose values in the disc add up to zero with the coefficients. -/
noncomputable def markedNull : Submodule k (MarkedGraph σ P v V →₀ k) :=
  Submodule.span k {c | ∃ (n : ℕ) (x : Fin n → k) (G : Fin n → MarkedGraph σ P v V)
    (L : List (Leg C)) (h : ℂ → S) (y : Fin n → (𝟙_ C ⟶ legsObj L)),
    IsEmbeddedDisc σ Pᶜ h ∧ (∀ i, HasValue (G i).1.toGraphData h unitSquare L (y i)) ∧
    (∀ i j, (G i).1.AgreeOutside (G j).1.toGraphData (h '' unitSquare)) ∧
    ∑ i, x i • y i = 0 ∧ c = ∑ i, Finsupp.single (G i) (x i)}

/-- The string nets with marked points off the points `P`: the combinations of graphs that leave
the marked points modulo the null combinations of the discs off `P`. -/
abbrev MarkedSpace : Type max w s v u :=
  (MarkedGraph σ P v V →₀ k) ⧸ markedNull k σ P v V

variable {σ P v V}

/-- The class of a graph with marked points. -/
noncomputable def markedMk (G : MarkedGraph σ P v V) : MarkedSpace k σ P v V :=
  (markedNull k σ P v V).mkQ (Finsupp.single G 1)

/-- The two sides of Figure 18 at the marked point `p`, with the colour `y`: outside a disc with
centre `p` the graphs `G` and `G'` coincide, in the disc the edge from `p` runs straight up and one
more strand, coloured `Z`, passes from the right to the left, below `p` in `G`, and in `G'` above
`p`, where it crosses the edge from `p` at a vertex coloured by the half-braiding. -/
def IsPullAcross (σ : SurfaceOrientation S) (P : Set S) (y : Center C) (p : S)
    (G G' : GraphData C S) : Prop :=
  ∃ (g : ℂ → S) (Z : C), IsEmbeddedDisc σ univ g ∧ g ⟨1 / 2, 1 / 2⟩ = p ∧
    g '' unitSquare ∩ P = {p} ∧ G.AgreeOutside G' (g '' unitSquare) ∧
    (∀ w, G.vertex w ∈ g '' unitSquare → G.vertex w = p) ∧
    G.support ∩ g '' unitSquare ⊆ g ''
      (segment ℝ ⟨1 / 2, 1 / 2⟩ ⟨1 / 2, 1⟩ ∪ segment ℝ ⟨0, 1 / 4⟩ ⟨1, 1 / 4⟩) ∧
    (∃ (e : Fin G.numEdges) (φ : ℝ → ℝ), G.colour e = Z ∧ StrictMonoOn φ (Icc 0 1) ∧
      ContinuousOn φ (Icc 0 1) ∧ MapsTo φ (Icc 0 1) (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, G.edge e (φ t) = g ⟨1 - t, 1 / 4⟩) ∧
    ∃ w : Fin G'.numVertices, G'.IsStar g (unitSquare \ {⟨1 / 2, 1 / 2⟩}) w ⟨1 / 2, 3 / 4⟩
        [⟨1 / 2, 1 / 2⟩, ⟨1, 1 / 4⟩, ⟨1 / 2, 1⟩, ⟨0, 1 / 4⟩] ∧
      ∃ he : G'.ends w = [(y.1, false), (Z, false), (y.1, true), (Z, true)],
        G'.vertexColour w ≫ castLine he = letterCrossing y (Z, false)

variable (σ v) in
/-- The string nets of the surface with the marked points `v a 0`, the directions `v a` and the
colours `Y a`: those off the marked points modulo the relation of Figure 18. -/
abbrev ExtendedSpace (Y : A → Center C) : Type max w s v u :=
  MarkedSpace k σ (range fun a => v a 0) v (fun a => (Y a).1) ⧸
    Submodule.span k {x | ∃ (a : A) (G G' : MarkedGraph σ (range fun a => v a 0) v
      fun a => (Y a).1), IsPullAcross σ (range fun a => v a 0) (Y a) (v a 0) G.1.toGraphData
        G'.1.toGraphData ∧ x = markedMk k G - markedMk k G'}

end BordismPresentation.StringNets
