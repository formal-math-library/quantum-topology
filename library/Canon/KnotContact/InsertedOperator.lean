/-
Operators inserted at boundary points at a scale, and changes of complex frame.
-/
import Canon.KnotContact.CauchyRiemann

/-!
# Insertion of operators and changes of frame

An operator with one end is inserted at a real point `x` at the scale `ε` through the coordinate
`(z - x) / ε ^ 2`; its equations are moved there with it.  A change of complex frame acts on terms
of order zero.

## Main definitions

* `KnotContact.insertedCoord`, `KnotContact.insertedPoint`, `KnotContact.insertedPotential`: the
  insertion.
* `KnotContact.gaugePotential`, `KnotContact.IsIdFarOut`: changes of frame.
* `KnotContact.frameField`: a velocity in the complex frame.
* `KnotContact.IsPositiveOn`: three equations oriented by three vectors.
-/

noncomputable section

namespace KnotContact

/-- The operator with the term of order zero `P`, in the frame `Φ`, as a term of order zero. -/
def gaugePotential (Φ : ℂ → Vec →L[ℂ] Vec) (P : ℂ → Vec →L[ℝ] Vec) (z : ℂ) : Vec →L[ℝ] Vec :=
  (((Φ z).inverse).restrictScalars ℝ).comp
    ((fderivWithin ℝ (fun w => (Φ w).restrictScalars ℝ) upperHalf z 1 +
      Complex.I • fderivWithin ℝ (fun w => (Φ w).restrictScalars ℝ) upperHalf z Complex.I) +
      (P z).comp ((Φ z).restrictScalars ℝ))

/-- The coordinate of a point `z` at the scale `ε` about the real point `x`. -/
def insertedCoord (x ε : ℝ) (z : ℂ) : ℂ :=
  (ε ^ 2)⁻¹ • (z - x)

/-- The point with the coordinate `ζ` at the scale `ε` about the real point `x`. -/
def insertedPoint (x ε : ℝ) (ζ : ℂ) : ℂ :=
  x + ε ^ 2 • ζ

/-- A term of order zero moved to the real point `x` at the scale `ε`. -/
def insertedPotential (x ε : ℝ) (B : ℂ → Vec →L[ℝ] Vec) (z : ℂ) : Vec →L[ℝ] Vec :=
  (ε ^ 2)⁻¹ • B (insertedCoord x ε z)

/-- A change of frame is the identity far out. -/
def IsIdFarOut (Φ : ℂ → Vec →L[ℂ] Vec) : Prop :=
  ∃ R : ℝ, ∀ z ∈ upperHalf, R ≤ ‖z‖ → Φ z = ContinuousLinearMap.id ℂ Vec

open Classical in
/-- A velocity along the map `u` of the set `S` in the complex frame of `J`, zero off the set. -/
def frameField (J : Phase → Phase →L[ℝ] Phase) (u : ℂ → Phase) (S : Set ℂ) (V : ℂ → Phase)
    (z : ℂ) : Vec :=
  if z ∈ S then (complexFrame J (u z)).inverse (V z) else 0

/-- The three equations `Q` are positive on the three vectors `v`, in this order. -/
def IsPositiveOn {U : Type*} (Q : Fin 3 → U → ℝ) (v : Fin 3 → U) : Prop :=
  0 < (Matrix.of fun i j => Q i (v j)).det

end KnotContact

end
