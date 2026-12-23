/-
Potentials glued at the three corners of the triangle and systems of signs of their normal forms.
-/
import Canon.FloerApplications.ContactIndependence.TriangleOrientation
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.Potentials
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.Turn
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.ModelSign

/-!
# Gluing signs of normal forms on the triangle

A potential on the strip is glued to one on the triangle at each of the three corners.  A system
of signs of the normal forms on the triangle is multiplicative under the three gluings for one
system on the strip, with the signs of reordering and with the degree at the first corner that is
read from its angles, and is invariant under the turns.

## Main definitions

* `FarFloer.Signs.incomingField`, `FarFloer.Signs.outgoingField`, `FarFloer.Signs.cornerGlueField`:
  the glued potentials.
* `FarFloer.Signs.cornerModelBorder`: a border of the strip read at the middle corner.
* `FarFloer.Signs.endParity`: the degree of an end modulo two.
* `FarFloer.Signs.IsIncomingSign`, `FarFloer.Signs.IsOutgoingSign`, `FarFloer.Signs.IsCornerSign`:
  the sign by which a gluing multiplies orientations.
* `FarFloer.Signs.IsTriangleSignSystem`: the systems of signs.

This file contains definitions only.
-/

open scoped ComplexConjugate
open Set HeegaardFloer SingularInstanton FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip triangleWeight cornerPoint cornerCoordinate
  cornerDerivative scaleBy)
open FarFloer.ContactIndependence.TriangleOrientation (stripPointAtCorner incomingBorder
  outgoingBorder)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- `S'`, moved down to the time `-2 T`, in front of `S` at the first corner. -/
def incomingField (S' S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (T : ℝ) (p : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  if p.2 ≤ -T then S' (p.1, p.2 + 2 * T) else S p

/-- `S` followed at the last corner by `S'`, moved up to the time `2 T`. -/
def outgoingField (S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (T : ℝ) (p : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  if T ≤ p.2 then S' (p.1, p.2 - 2 * T) else S p

/-- `S` with `S'` at the middle corner, read in the coordinates of the triangle. -/
def cornerGlueField (S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (T : ℝ) (p : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  if (cornerCoordinate p).2 ≤ -T then
    (scaleBy (conj (cornerDerivative (cornerCoordinate p)))⁻¹ (FloerAnalysis.Gauge.mulI d)).comp
      (S' (stripPointAtCorner T p))
  else S p

/-- The border `f` of a normal form on the strip read on the triangle at the middle corner. -/
def cornerModelBorder (f : StripBorder d) (T : ℝ) : StripBorder d :=
  f.transport
    (fun v => triangleStrip.indicator fun p =>
      (Real.smoothTransition (-1 - (cornerCoordinate p).2) * triangleWeight p) •
        scaleBy (conj (cornerDerivative (cornerCoordinate p)))⁻¹ (FloerAnalysis.Gauge.mulI d)
          (v (stripPointAtCorner T p)))
    (fun ξ q => ξ (cornerPoint (q.1, q.2 - 2 * T)))

/-- The number of half turns of the angles, modulo two. -/
def endParity (a : Fin d → ℝ) : ZMod 2 :=
  ((∑ k, ⌊a k / Real.pi⌋ : ℤ) : ZMod 2)

/-- The type of the sign functions on normal forms. -/
abbrev SignFunction (d : ℕ) :=
  (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ

/-- `κ` is the sign by which gluing at the first corner multiplies `s` and `sgn` into `sgn'`,
next to the sign of reordering. -/
def IsIncomingSign (a' a b c : Fin d → ℝ) (s sgn sgn' : SignFunction d) (κ : ℤ) : Prop :=
  ∀ (R : ℝ) (S' S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (f' f : StripBorder d),
    IsPotential a' a S' → IsStatic a' a R S' → IsTrianglePotential a b c S →
    IsTriangleStaticPotential a b c R S → IsModelFraming f' S' → IsTriangleFraming f S →
      ∃ T₀ : ℝ, ∀ T ≥ T₀,
        IsTriangleFraming ((incomingBorder f' T).append f) (incomingField S' S T) ∧
        sgn' (incomingField S' S T) ((incomingBorder f' T).append f) =
          κ * ((-1) ^ (f'.m * (f.m + f.n)) * (s S' f' * sgn S f))

/-- `κ` is the sign by which gluing at the last corner multiplies `sgn` and `s` into `sgn'`, next
to the sign of reordering. -/
def IsOutgoingSign (a b c c' : Fin d → ℝ) (sgn s sgn' : SignFunction d) (κ : ℤ) : Prop :=
  ∀ (R : ℝ) (S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (f f' : StripBorder d),
    IsTrianglePotential a b c S → IsTriangleStaticPotential a b c R S → IsPotential c c' S' →
    IsStatic c c' R S' → IsTriangleFraming f S → IsModelFraming f' S' →
      ∃ T₀ : ℝ, ∀ T ≥ T₀,
        IsTriangleFraming (f.append (outgoingBorder f' T)) (outgoingField S S' T) ∧
        sgn' (outgoingField S S' T) (f.append (outgoingBorder f' T)) =
          κ * ((-1) ^ (f.m * (f'.m + f'.n)) * (sgn S f * s S' f'))

/-- `κ` is the sign by which gluing at the middle corner multiplies `s` and `sgn` into `sgn'`,
next to the sign of reordering and that of passing the first corner. -/
def IsCornerSign (b' b a c : Fin d → ℝ) (s sgn sgn' : SignFunction d) (κ : ℤ) : Prop :=
  ∀ (R : ℝ) (S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (f f' : StripBorder d),
    IsTrianglePotential a b c S → IsTriangleStaticPotential a b c R S → IsPotential b' b S' →
    IsStatic b' b R S' → IsTriangleFraming f S → IsModelFraming f' S' →
      ∃ T₀ : ℝ, ∀ T ≥ T₀,
        IsTriangleFraming ((cornerModelBorder f' T).append f) (cornerGlueField S S' T) ∧
        sgn' (cornerGlueField S S' T) ((cornerModelBorder f' T).append f) =
          κ * ((-1) ^ (f'.m * (f.m + f.n)) *
            ((-1) ^ ((endParity a).val * (f'.m + f'.n)) * (s S' f' * sgn S f)))

/-- Orientations of all normal forms on the triangle with generic ends, multiplicative under the
gluings at the three corners for the system `s` on the strip, and invariant under the turn at the
two ends and under the turn at the middle corner and the right end. -/
structure IsTriangleSignSystem (s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d)
    (sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d) : Prop where
  isModelSign : ∀ a b c, IsGeneric a → IsGeneric b → IsGeneric c →
    IsTriangleModelSign a b c (sgn a b c)
  incoming : ∀ a' a b c, IsGeneric a' → IsGeneric a → IsGeneric b → IsGeneric c →
    IsIncomingSign a' a b c (s a' a) (sgn a b c) (sgn a' b c) 1
  outgoing : ∀ a b c c', IsGeneric a → IsGeneric b → IsGeneric c → IsGeneric c' →
    IsOutgoingSign a b c c' (sgn a b c) (s c c') (sgn a b c') 1
  corner : ∀ b' b a c, IsGeneric b' → IsGeneric b → IsGeneric a → IsGeneric c →
    IsCornerSign b' b a c (s b' b) (sgn a b c) (sgn a b' c) 1
  turn_sides : ∀ a b c, IsGeneric a → IsGeneric b → IsGeneric c →
    ∀ (S) (f : StripBorder d) (k : ℤ), IsTrianglePotential a b c S → IsTriangleFraming f S →
      sgn (shiftEnd k a) b (shiftEnd k c) (phasePotential sidePhase k S)
          (f.transport (fieldMul (phaseField sidePhase (-k)))
            (fieldMul (phaseField sidePhase k))) = sgn a b c S f
  turn_middle : ∀ a b c, IsGeneric a → IsGeneric b → IsGeneric c →
    ∀ (S) (f : StripBorder d) (k : ℤ), IsTrianglePotential a b c S → IsTriangleFraming f S →
      sgn a (shiftEnd k b) (shiftEnd k c) (phasePotential middlePhase k S)
          (f.transport (fieldMul (phaseField middlePhase (-k)))
            (fieldMul (phaseField middlePhase k))) = sgn a b c S f

end FarFloer.Signs
