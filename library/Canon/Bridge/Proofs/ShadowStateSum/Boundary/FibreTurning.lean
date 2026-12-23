/-
Turnings of pairs of points in the fibres of the triangles along edge isotopies.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.VertexPair.Corner
import Canon.Lemmas.Topology.LogChange
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Turning of the pairs along edges

The fibre of a triangle is a circle with angle coordinates.  An isotopy of the fibre of an edge from the
halves of the chart at one end to those at the other carries, in each triangle at the edge, the two
points in the plane of the first chart to those of the second.  The product of their angles turns
along it.

## Main definitions

* `Canon.ShadowRow.IsEdgeIsotopy`: isotopies of the fibre of an edge between the halves.
* `Canon.ShadowRow.sideTurns`: the turns of the pairs of a triangle along a side.
-/

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines
open scoped Real

noncomputable section

namespace Canon.ShadowRow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- An isotopy `Ψ` of the fibre of the edge `v w` that keeps the part in the piece of each
triangle and carries the halves of `A` at `v` to those at `w`, as they are or exchanged. -/
structure IsEdgeIsotopy (K : SimplicialComplex ℝ E) (X : Set E) (A : E → Bool → Set E) (v w : E)
    (Ψ : ℝ → E → E) : Prop where
  continuousOn : ContinuousOn (fun p : ℝ × E => Ψ p.1 p.2) (Icc 0 1 ×ˢ levelFibre K X {v, w})
  bijOn : ∀ τ ∈ Icc (0 : ℝ) 1, BijOn (Ψ τ) (levelFibre K X {v, w}) (levelFibre K X {v, w})
  zero : ∀ y ∈ levelFibre K X {v, w}, Ψ 0 y = y
  keeps : ∀ t ∈ facesAt K X v 3, w ∈ t → ∀ τ ∈ Icc (0 : ℝ) 1,
    MapsTo (Ψ τ) (levelFibre K X {v, w} ∩ levelPiece K X t) (levelPiece K X t)
  halves : ∃ swap : Bool, ∀ b,
    Ψ 1 '' (levelFibre K X {v, w} ∩ A v b) = levelFibre K X {v, w} ∩ A w (xor b swap)

/-- The pair of points of the piece of `t` over the middle of the side `v w` in the plane at `v`. -/
def planePair (K : SimplicialComplex ℝ E) (X : Set E) (A : E → Bool → Set E) (v w : E)
    (t : Finset E) : Set E :=
  levelFibre K X {v, w} ∩ levelPiece K X t ∩ (A v true ∩ A v false)

/-- The product of the angles, in the coordinate `ν` on the fibre of `t`, of the pair of `t` at
the stage `τ` of the isotopy `Ψ`. -/
def pairAngle (K : SimplicialComplex ℝ E) (X : Set E) (A : E → Bool → Set E) (ν : E → Circle)
    (Ψ : ℝ → E → E) (v w : E) (t : Finset E) (τ : ℝ) : Circle :=
  ∏ᶠ y ∈ planePair K X A v w t, ν (fibrePoint K t (Ψ τ y))

/-- The turns of the pair of `t` along the side from `v` to `w`. -/
def sideTurns (K : SimplicialComplex ℝ E) (X : Set E) (A : E → Bool → Set E) (ν : E → Circle)
    (Ψ : ℝ → E → E) (v w : E) (t : Finset E) : ℝ :=
  (Complex.logChange fun τ : unitInterval => (pairAngle K X A ν Ψ v w t τ : ℂ)).im / (2 * π)

end Canon.ShadowRow

end
