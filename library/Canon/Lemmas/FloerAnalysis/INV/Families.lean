/-
Pointed families of circles, their steps, and towers of free stabilisations.
-/
import Canon.Lemmas.FloerAnalysis.BP.FreeStabilisation
import Canon.Lemmas.FloerAnalysis.INV.Families.Basic

/-!
# Pointed families and free towers

One side of a pointed diagram is a family of circles in whose complement every component holds
one basepoint.  Isotopies and handleslides off the basepoints lead from one such family to
another.  A free tower over a diagram is what finitely many free stabilisations in small discs
make of it, up to diffeomorphism; every admissible diagram with several basepoints of a rational
homology sphere is one, up to moves.

## Main definitions

* `FloerAnalysis.INV.IsFamilyStep w γ γ'`.
* `FloerAnalysis.INV.IsFreeTower D F`.
-/

open Set
open scoped Manifold ContDiff

namespace FloerAnalysis.INV

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {k d : ℕ}

/-- One isotopy or handleslide off the basepoints between pointed families. -/
def IsFamilyStep (w : Fin k → S) (γ γ' : Fin d → Circle → S) : Prop :=
  IsPointedFamily w γ ∧ IsPointedFamily w γ' ∧
    (IsSmoothCircleIsotopy (range w) γ γ' ∨ IsSmoothHandleslide (range w) γ γ')

/-- The diagram `E'` is a free stabilisation of `E` up to diffeomorphism. -/
def IsFreeStep (E E' : PointedDiagram) : Prop :=
  ∃ (p : E.Surface) (ψ : ℂ → E.Surface) (O : Set ℂ) (h : BP.IsFreeDisc E ∅ p ψ O),
    PointedDiagram.AreDiffeomorphic h.stabilised ∅ E' ∅

/-- The diagram `F` is obtained from `D` by free stabilisations, up to diffeomorphisms. -/
def IsFreeTower (D F : PointedDiagram) : Prop :=
  Relation.ReflTransGen IsFreeStep D F

end FloerAnalysis.INV
