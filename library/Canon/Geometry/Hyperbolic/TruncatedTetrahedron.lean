import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Canon.Analysis.SpecialFunctions.Dilogarithm
import Canon.Geometry.Hyperbolic.Hyperboloid
import Canon.Geometry.Hyperbolic.IdealTetrahedron

noncomputable section

open scoped OnePoint Real
open Complex

namespace UpperHalfSpace

def minkowskiPairing (x y : Fin 4 → ℝ) : ℝ := x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3

def toMinkowski (p : UpperHalfSpace) : Fin 4 → ℝ :=
  ![(p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 + 1) / (2 * p.1 2), p.1 0 / p.1 2, p.1 1 / p.1 2,
    (p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 - 1) / (2 * p.1 2)]

structure TruncatedTetrahedron where
  normal : Fin 4 → Fin 4 → ℝ
  vertex : Fin 4 → Fin 4 → ℝ
  normal_spacelike : ∀ i, minkowskiPairing (normal i) (normal i) < 0
  vertex_orthogonal : ∀ i t, i ≠ t → minkowskiPairing (vertex t) (normal i) = 0
  vertex_pairing_pos : ∀ t, 0 < minkowskiPairing (vertex t) (normal t)
  vertex_hyperideal : ∀ t, minkowskiPairing (vertex t) (vertex t) < 0
  nonempty : ∃ p : UpperHalfSpace, ∀ i, 0 ≤ minkowskiPairing (toMinkowski p) (normal i)
  faces_meet : ∀ i j, i ≠ j → ∃ w : Fin 4 → ℝ, w ≠ 0 ∧ 0 ≤ minkowskiPairing w w ∧
    minkowskiPairing w (normal i) = 0 ∧ minkowskiPairing w (normal j) = 0 ∧
    ∀ k, 0 ≤ minkowskiPairing w (normal k)
  truncations_disjoint : ∀ i j, i ≠ j → ∀ p : UpperHalfSpace,
    ¬(minkowskiPairing (toMinkowski p) (vertex i) = 0 ∧
      minkowskiPairing (toMinkowski p) (vertex j) = 0)

namespace TruncatedTetrahedron

variable (T : TruncatedTetrahedron)

def toSet : Set UpperHalfSpace :=
  {p | ∀ i, 0 ≤ minkowskiPairing (toMinkowski p) (T.normal i) ∧
    0 ≤ minkowskiPairing (toMinkowski p) (T.vertex i)}

def face (i : Fin 4) : Set UpperHalfSpace :=
  {p ∈ T.toSet | minkowskiPairing (toMinkowski p) (T.normal i) = 0}

def truncationFace (i : Fin 4) : Set UpperHalfSpace :=
  {p ∈ T.toSet | minkowskiPairing (toMinkowski p) (T.vertex i) = 0}

def edge (i j : Fin 4) : Set UpperHalfSpace := T.face i ∩ T.face j

def edgeCone (i j : Fin 4) : Set (Fin 4 → ℝ) :=
  {w | 0 < w 0 ∧ 0 ≤ minkowskiPairing w w ∧ minkowskiPairing w (T.normal i) = 0 ∧
    minkowskiPairing w (T.normal j) = 0 ∧
    ∀ k, 0 ≤ minkowskiPairing w (T.normal k) ∧ 0 ≤ minkowskiPairing w (T.vertex k)}

def dihedralAngle (i j : Fin 4) : ℝ :=
  Real.arccos (minkowskiPairing (T.normal i) (T.normal j) /
    √(minkowskiPairing (T.normal i) (T.normal i) * minkowskiPairing (T.normal j) (T.normal j)))

def angles : Fin 6 → ℝ :=
  ![T.dihedralAngle 0 1, T.dihedralAngle 0 2, T.dihedralAngle 1 2, T.dihedralAngle 2 3,
    T.dihedralAngle 1 3, T.dihedralAngle 0 3]

def dBlockRel (a b : T.toSet × Bool) : Prop :=
  a.1 = b.1 ∧ ∃ i, minkowskiPairing (toMinkowski a.1) (T.normal i) = 0

def DBlock : Type := Quot T.dBlockRel

instance : TopologicalSpace T.DBlock := inferInstanceAs (TopologicalSpace (Quot _))

end TruncatedTetrahedron

def regularIdealTetrahedron : Set UpperHalfSpace := idealTetrahedronOfAngles (π / 3) (π / 3) (π / 3)

def regularIdealOctahedronVertex : Fin 6 → OnePoint ℂ :=
  ![∞, (0 : ℂ), (1 : ℂ), (-1 : ℂ), (I : ℂ), (-I : ℂ)]

def regularIdealOctahedron : Set UpperHalfSpace :=
  {p | ∃ c : Fin 6 → ℝ, (∀ i, 0 ≤ c i) ∧
    hermitianMatrix p = ∑ i, c i • idealPointMatrix (regularIdealOctahedronVertex i)}

def volRegularIdealTetrahedron : ℝ := (hyperbolicMeasure regularIdealTetrahedron).toReal

def volRegularIdealOctahedron : ℝ := (hyperbolicMeasure regularIdealOctahedron).toReal

end UpperHalfSpace

namespace Complex

def edgeParameter (α : Fin 6 → ℝ) (i : Fin 6) : ℂ := exp (I * α i)

def murakamiYanoPotential (α : Fin 6 → ℝ) (z : ℂ) : ℂ :=
  let A := edgeParameter α
  1 / 2 * (dilog z + dilog (z * A 0 * A 1 * A 3 * A 4) + dilog (z * A 0 * A 2 * A 3 * A 5) +
    dilog (z * A 1 * A 2 * A 4 * A 5) - dilog (-z * A 0 * A 1 * A 2) -
    dilog (-z * A 0 * A 4 * A 5) - dilog (-z * A 1 * A 3 * A 5) - dilog (-z * A 2 * A 3 * A 4))

def IsMurakamiYanoCritical (α : Fin 6 → ℝ) (z : ℂ) : Prop :=
  z ≠ 0 ∧ ∃ k : ℤ, HasDerivAt (murakamiYanoPotential α) (π * I * k / z) z

def murakamiYanoCriticalPlus (α : Fin 6 → ℝ) : ℂ :=
  let A := edgeParameter α
  let S : ℝ := Real.sin (α 0) * Real.sin (α 3) + Real.sin (α 1) * Real.sin (α 4) +
    Real.sin (α 2) * Real.sin (α 5)
  let D : ℂ := A 0 * A 3 + A 1 * A 4 + A 2 * A 5 + A 0 * A 1 * A 5 + A 0 * A 2 * A 4 +
    A 1 * A 2 * A 3 + A 3 * A 4 * A 5 + A 0 * A 1 * A 2 * A 3 * A 4 * A 5
  (-2 * S + I * Real.sqrt (normSq D - 4 * S ^ 2)) / D

def murakamiYanoCriticalMinus (α : Fin 6 → ℝ) : ℂ :=
  let A := edgeParameter α
  let S : ℝ := Real.sin (α 0) * Real.sin (α 3) + Real.sin (α 1) * Real.sin (α 4) +
    Real.sin (α 2) * Real.sin (α 5)
  let D : ℂ := A 0 * A 3 + A 1 * A 4 + A 2 * A 5 + A 0 * A 1 * A 5 + A 0 * A 2 * A 4 +
    A 1 * A 2 * A 3 + A 3 * A 4 * A 5 + A 0 * A 1 * A 2 * A 3 * A 4 * A 5
  (-2 * S - I * Real.sqrt (normSq D - 4 * S ^ 2)) / D

def murakamiYanoVAt (α : Fin 6 → ℝ) (zp zm : ℂ) : ℂ :=
  I / 2 * (murakamiYanoPotential α zm - murakamiYanoPotential α zp +
    log zp * zp * deriv (murakamiYanoPotential α) zp -
    log zm * zm * deriv (murakamiYanoPotential α) zm)

def murakamiYanoV (α : Fin 6 → ℝ) : ℂ :=
  murakamiYanoVAt α (murakamiYanoCriticalPlus α) (murakamiYanoCriticalMinus α)

def deltaHat (a b c : ℂ) : ℂ :=
  -(1 / 4) * (dilog (-a * b / c) + dilog (-b * c / a) + dilog (-a * c / b) +
    dilog (-1 / (a * b * c)) + log a ^ 2 + log b ^ 2 + log c ^ 2)

def murakamiYanoDeltaHat (α : Fin 6 → ℝ) : ℂ :=
  let A := edgeParameter α
  deltaHat (A 0) (A 1) (A 2) + deltaHat (A 0) (A 4) (A 5) + deltaHat (A 3) (A 1) (A 5) +
    deltaHat (A 3) (A 4) (A 2) +
    1 / 2 * (log (A 0) * log (A 3) + log (A 1) * log (A 4) + log (A 2) * log (A 5))

end Complex
