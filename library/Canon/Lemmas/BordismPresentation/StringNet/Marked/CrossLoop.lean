import Canon.Lemmas.BordismPresentation.StringNet.Cells.Rim
import Canon.Lemmas.BordismPresentation.StringNet.Marked.Basic
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.StarDisc

/-!
# A loop round a marked point

Round a marked point, the centre of a disc in which the edge from it is a ray, a small loop crosses
this edge once, at a vertex coloured by the half-braiding.

## Main definitions

* `BordismPresentation.StringNets.IsCrossLoop`: a graph with a loop round a marked point added.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set
open _root_.BordismPresentation.StringNet

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s}

/-- The disc `h` made smaller by the factor `r` towards its centre. -/
noncomputable abbrev shrunkDisc (h : ℂ → S) (r : ℝ) : ℂ → S :=
  h ∘ AffineMap.homothety squareCentre r

/-- The graph `G'` is the graph `G` with a loop coloured `A` round the marked point at the centre
of the disc `h`: the loop runs counterclockwise along the rim of the disc made smaller by the
factor `r`, from the place `τ` of the rim at which the edge from the marked point, coloured `y`,
leaves the small disc, and there it passes from the right of this edge to its left at a vertex
coloured by the half-braiding. In the small disc there is nothing else, and outside it the graphs
coincide. -/
structure IsCrossLoop (h : ℂ → S) (τ r : ℝ) (y : Center C) (A : C) (G G' : GraphData C S) :
    Prop where
  /-- Outside the small disc the graphs coincide. -/
  agree : G.AgreeOutside G' (shrunkDisc h r '' unitSquare)
  /-- In the small disc there are the edge from the marked point and the loop. -/
  support_subset : G'.support ∩ shrunkDisc h r '' unitSquare ⊆
    shrunkDisc h r '' (segment ℝ squareCentre (rim τ) ∪ rim '' Icc 0 1)
  /-- The edge `e` from the marked point `p`, the vertex `q` on the loop `l` and the edge `e'` that
  goes on. -/
  exists_loop : ∃ (p q : Fin G'.numVertices) (e l e' : Fin G'.numEdges),
    G'.vertex p = h squareCentre ∧ G'.vertex q = shrunkDisc h r (rim τ) ∧
    (∀ w, G'.vertex w ∈ shrunkDisc h r '' unitSquare → w = p ∨ w = q) ∧
    G'.halfEdges p = [(e, true)] ∧
    G'.halfEdges q = [(e, false), (l, false), (e', true), (l, true)] ∧
    (∀ t ∈ Icc (0 : ℝ) 1,
      G'.edge e t = shrunkDisc h r (AffineMap.lineMap squareCentre (rim τ) t) ∧
      G'.edge l t = shrunkDisc h r (rim (Int.fract (τ + t)))) ∧
    ∃ he : G'.ends q = [(y.1, false), (A, false), (y.1, true), (A, true)],
      G'.vertexColour q ≫ castLine he = letterCrossing y (A, false)

end BordismPresentation.StringNets
