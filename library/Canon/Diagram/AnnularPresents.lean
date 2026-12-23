/-
When the code of an annular diagram is read off curves in the punctured plane.
-/
import Canon.Diagram.AnnularCode
import Canon.Diagram.Presents
import Canon.Knot.AnnularLink

/-!
# Annular diagrams of annular links

The interior of the annulus is the plane minus the origin `X`.  The code of a diagram there is
the code of the plane diagram together with the arcs that a straight ray from the origin meets,
ordered by their distance from the origin.

## Main definitions

* `Diagram.AnnularPD.Presents`: a code is read off a plane diagram that avoids the origin.
* `Diagram.AnnularPD.IsDiagramOf`: a code is a diagram on the annulus of an annular link.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Diagram

namespace AnnularPD

variable {k : ℕ}

/-- The point at distance `r` from the origin in the direction of the angle `α`. -/
def rayPoint (α r : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[r * Real.cos α, r * Real.sin α]

/-- The meeting of the ray with the `i`-th curve of `P` at the parameter `t` is recorded by the
side `σ`: the side from which the ray, running away from the origin, reaches the curve.  The ray
passes from the right of the curve to its left exactly when `planeDet P' P` is positive.  For an
arc between crossings the dart `d` at which the curve enters the arc is found from the marking
`comp`, `par`; for a curve without crossings the side `false` is the one to the right. -/
def IsMeeting (A : AnnularPD) (o : A.toPD.Orientation) (P : PlaneDiagram k)
    (comp : A.toPD.Dart → Fin k) (par : A.toPD.Dart → ℝ) (loop : Fin A.toPD.loops → Fin k)
    (i : Fin k) (t : ℝ) : A.toPD.Side → Prop
  | .inl d =>
    let d' := if 0 < planeDet (deriv (P i) t) (P i t) then d else A.toPD.edge d
    o.out d' = true ∧ comp d' = i ∧ ∃ θ > 0, SameParam i (comp d') t (par d' + θ) ∧
      ∀ τ ∈ Set.Ioc 0 θ, P (comp d') (par d' + τ) ∉ P.crossings
  | .inr (l, b) => loop l = i ∧ (b = false ↔ 0 < planeDet (deriv (P i) t) (P i t))

/-- The oriented annular code `(A, o)` is read off the plane diagram `P`, which avoids the origin
`X`: its plane code is read off `P`, its loops are the curves without crossings, and for some
direction `α` the list `A.gamma` is exactly the list of the meetings of `P` with the open ray of
that direction, all transversal, ordered by distance from the origin, each recorded by the side
from which the ray comes.

See more: glw-annular-khovanov-homology p.8
See more: glw-annular-khovanov-homology p.16
Convention: the interior of the annulus is the plane minus X = 0, with O at infinity, and the path γ is a straight ray; a diagram has such a ray in almost every direction; as for `Diagram.PD.Presents`, the direction bit of a loop is not compared. -/
def Presents (A : AnnularPD) (o : A.toPD.Orientation) (P : PlaneDiagram k) : Prop :=
  (∀ i t, P i t ≠ 0) ∧
    ∃ (comp : A.toPD.Dart → Fin k) (par : A.toPD.Dart → ℝ) (loop : Fin A.toPD.loops → Fin k),
      A.toPD.IsMarking o P comp par ∧
      (Function.Injective loop ∧ ∀ l t, P (loop l) t ∉ P.crossings) ∧
      ∃ (α : ℝ) (hitComp : Fin A.gamma.length → Fin k) (hitPar : Fin A.gamma.length → ℝ),
        (StrictMono fun m => ‖P (hitComp m) (hitPar m)‖) ∧
        (∀ m, ∃ r > 0, P (hitComp m) (hitPar m) = rayPoint α r) ∧
        (∀ i t, (∃ r > 0, P i t = rayPoint α r) → ∃ m, SameParam i (hitComp m) t (hitPar m)) ∧
        (∀ m, planeDet (deriv (P (hitComp m)) (hitPar m)) (P (hitComp m) (hitPar m)) ≠ 0) ∧
        ∀ m, A.IsMeeting o P comp par loop (hitComp m) (hitPar m) (A.gamma.get m)

/-- The oriented annular code `(A, o)` is a diagram on the annulus of the annular link `L`: it is
read off the vertical projection to `A` of an annular link that is annularly isotopic to `L`, the
higher branch passing over at each crossing; at the crossings `o` records the directions of `L`.
The direction bit that `o` keeps for a curve without crossings is not compared.

See more: glw-annular-khovanov-homology p.8
Convention: a link stands for its annular isotopy class, so the projected link is any generic representative, as in the source; the projection is along the interval factor, seen from above. -/
def IsDiagramOf (A : AnnularPD) (o : A.toPD.Orientation)
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) : Prop :=
  ∃ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) (P : PlaneDiagram k),
    L.AnnularIsotopic K ∧ P.IsProjectionOf K ∧ A.Presents o P

end AnnularPD

end Diagram
