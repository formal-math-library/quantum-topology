import Canon.CobordismSingularities.Collar.Proofs.ConfigProduct
import Canon.CobordismSingularities.Collar.Proofs.PointDatum
import Canon.CobordismSingularities.Structured.Proofs.Collar.ClassConfig
import Canon.CobordismSingularities.Structured.Proofs.Excision.Band

/-!
# The shadow of a collar family

A collar family records at each point over the collar of the deepest stratum the class of a frame
of its bundle and of the vectors of the point of the collar below, and the deepest stratum has
such classes as values.  A family of classes over the frames is the shadow of a collar family when,
its coordinates and vectors moved near the deepest stratum, it consists of these two kinds of
classes: forgetting the identifications with the links takes a collar family to its shadow.

## Main definitions

* `CobordismSingularities.Collar.collarFrameClass r`: the frame and vectors of a representative.
* `CobordismSingularities.Collar.movedLift σ β c`: the moved strata of codimension `c` of classes.
* `CobordismSingularities.Collar.topShadow τ β`, `collarShadow τ β`: the recorded classes.
* `CobordismSingularities.Collar.IsShadow σ τ`: `σ` is the shadow of `τ`.
-/

open CategoryTheory Set Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Excision (collarPoint)
open CobordismSingularities.Structured.Excision (ConfigShape StratumRep mkValue forgetCollar
  collarType)

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k l : ℕ}

/-- The orthogonal group of the fibres acts on the frames of the deepest bundle. -/
instance topFrameAction (X : ConfigShape n (k + 1)) :
    MulAction (Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ) (X.Frame (Fin.last k).succ) :=
  X.action (Fin.last k).succ

variable {X : ConfigShape n (k + 1)}

/-- The frame and the vectors of a representative at the deepest stratum. -/
def collarFrameClass (r : StratumRep X (Fin.last k).succ) :
    (Fin n → Ambient n) × X.Frame (Fin.last k).succ :=
  (r.vec, r.frame)

variable {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}

/-- The folded points of codimension `c` of a part of a family of classes, with every
representative, moved near the deepest stratum. -/
def movedLift (σ : StructuredFamily
      (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a)
    (β : Fin m) (c : ℕ) :
    Set (Point n a.len × ((Fin n → Ambient n) × X.Frame (Fin.last k).succ)) :=
  {z | ∃ zS ∈ liftStrata σ β, Excision.codim zS.2.1 = c ∧
    z.1 = ((collarMove k zS.1.1.1, zS.1.1.2), zS.1.2) ∧
    z.2 = (moveFrame k zS.2.1.2, zS.2.2)}

/-- The folded points of the deepest stratum of a part of a collar family with the frames and the
vectors of their representatives. -/
def topShadow (τ : StructuredFamily (fieldStructure (collarType X)) m K a) (β : Fin m) :
    Set (Point n a.len × ((Fin n → Ambient n) × X.Frame (Fin.last k).succ)) :=
  {z | ∃ r : StratumRep X (Fin.last k).succ, collarFrameClass r = z.2 ∧
    (z.1, mkValue (Fin.last k).succ r) ∈ Structured.Excision.strata (forgetCollar τ) β}

/-- The points of the collar below the points of a part of a collar family with the frames and the
vectors of the recorded representatives. -/
def collarShadow (τ : StructuredFamily (fieldStructure (collarType X)) m K a) (β : Fin m) :
    Set (Point n a.len × ((Fin n → Ambient n) × X.Frame (Fin.last k).succ)) :=
  {z | ∃ (p : Point n a.len) (h : p ∈ τ.family.part β) (r : StratumRep X (Fin.last k).succ),
    (value τ ⟨p, τ.family.mem_total_of_mem_part h⟩).2.get = some (Quotient.mk _ r) ∧
      collarFrameClass r = z.2 ∧ collarPoint k p = z.1}

/-- The family of classes `σ` is the shadow of the collar family `τ`: it has the same intervals
and, moved near the deepest stratum, its wall is the deepest stratum of `τ` and its other stratum
the recorded collar.

* (`top`) the wall;
* (`collar`) the stratum next to it. -/
structure IsShadow
    (σ : StructuredFamily
      (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a)
    (τ : StructuredFamily (fieldStructure (collarType X)) m K a) : Prop where
  intervals_eq : τ.family.intervals = σ.family.intervals
  top : ∀ β, movedLift σ β (k + 1) = topShadow τ β
  collar : ∀ β, movedLift σ β k = collarShadow τ β

end CobordismSingularities.Collar
