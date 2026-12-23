/-
Holomorphic discs with one positive puncture on the conormal cone of a knot.
-/
import Canon.KnotContact.CylindricalStructure
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Punctured holomorphic discs

The domain is the closed upper half plane without finitely many real points.  The positive
puncture is at infinity and the negative ones are the removed points, in increasing order, which
is the order of the boundary.  Near a puncture `x` the coordinate is `z = x + exp w`, with `w` in
the strip `0 ≤ im w ≤ π`.  The discs whose boundary arcs represent given classes in `H₁(Λ_K)` are
`KnotContact.PuncturedDisc`.

## Main definitions

* `KnotContact.IsExpDecaying σ g`: exponential decay with all derivatives at an end of the strip.
* `KnotContact.ConeDisc K J`: the holomorphic discs.
* `KnotContact.ConeDisc.IsSame`: equality of discs up to automorphisms of the domain and
  translation in the symplectisation.
* `KnotContact.ConeDisc.IsRigid`: the dimension formula gives zero.
-/

open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

/-- The closed upper half plane. -/
def upperHalf : Set ℂ :=
  {z | 0 ≤ z.im}

/-- The closed upper half plane without the real points `x i`. -/
def puncturedHalf {k : ℕ} (x : Fin k → ℝ) : Set ℂ :=
  {z | 0 ≤ z.im ∧ ∀ i, z ≠ (x i : ℂ)}

/-- The strip `0 ≤ im w ≤ π`. -/
def endStrip : Set ℂ :=
  {w | 0 ≤ w.im ∧ w.im ≤ Real.pi}

/-- The function `g` of the strip decays exponentially with all derivatives at the end where
`re w` tends to `σ ∞`, `σ` being `1` or `-1`. -/
def IsExpDecaying {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (σ : ℝ) (g : ℂ → F) :
    Prop :=
  ∀ n : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∃ C R : ℝ, ∀ w ∈ endStrip, R ≤ σ * w.re →
    ‖iteratedFDerivWithin ℝ n g endStrip w‖ ≤ C * Real.exp (-δ * (σ * w.re))

variable {K : SpaceKnot}

/-- The cylinder over a chord in strip coordinates: the point moves along the chord with `im w`
and the covector grows exponentially with `re w`. -/
def chordCylinder (c : ReebChord K) (w : ℂ) : Phase :=
  (c.start.1 + (w.im / Real.pi * c.length) • c.start.2,
    Real.exp (c.length / Real.pi * w.re) • c.start.2)

/-- Near the end `σ` of the strip at the puncture `x` the map `u` converges exponentially to a
translate of the cylinder over `c`. -/
def IsAsymptoticTo (u : ℂ → Phase) (x σ : ℝ) (c : ReebChord K) : Prop :=
  ∃ a : ℝ, 0 < a ∧ IsExpDecaying σ fun w =>
    ((u (x + Complex.exp w)).1 - (chordCylinder c w).1,
      (Real.exp (c.length / Real.pi * w.re))⁻¹ • (u (x + Complex.exp w)).2 - a • c.start.2)

/-- A holomorphic disc in the symplectisation of `ST*ℝ³`, for a cylindrical almost complex
structure compatible with the contact form, with boundary on the symplectisation of the unit
conormal lift of a knot, one positive puncture and any number of negative ones, each asymptotic to
a Reeb chord.

See more: ens-complete-knot-invariant p.8
See more: ens-complete-knot-invariant p.7
Convention: for the lift of a knot in `ST*ℝ³`; upper half plane, positive puncture at `∞`, negative ones at increasing reals in boundary order; `∂u/∂x + J ∂u/∂y = 0` off the zero section of `T*ℝ³`; just before `∞` the boundary is over the start of the positive chord, as for `dα = dp ∧ dq`. -/
structure ConeDisc (K : SpaceKnot) (J : Phase → Phase →L[ℝ] Phase) where
  /-- The number of negative punctures. -/
  arity : ℕ
  /-- The negative punctures. -/
  puncture : Fin arity → ℝ
  /-- They are listed along the boundary. -/
  puncture_strictMono : StrictMono puncture
  /-- The map. -/
  toFun : ℂ → Phase
  /-- The chord at the positive puncture. -/
  positive : ReebChord K
  /-- The chords at the negative punctures. -/
  negative : Fin arity → ReebChord K
  /-- The map is smooth up to the boundary. -/
  contDiffOn : ContDiffOn ℝ ∞ toFun (puncturedHalf puncture)
  /-- It avoids the zero section. -/
  fibre_ne_zero : ∀ z ∈ puncturedHalf puncture, (toFun z).2 ≠ 0
  /-- It is holomorphic. -/
  holomorphic : ∀ z ∈ puncturedHalf puncture,
    fderivWithin ℝ toFun upperHalf z 1 +
      J (toFun z) (fderivWithin ℝ toFun upperHalf z Complex.I) = 0
  /-- The boundary is on the cone over the lift. -/
  boundary : ∀ s : ℝ, (∀ i, s ≠ puncture i) → toFun s ∈ conormalCone K
  /-- At infinity it tends to the positive chord. -/
  asymptotic_positive : IsAsymptoticTo toFun 0 1 positive
  /-- At the removed points it tends to the negative chords. -/
  asymptotic_negative : ∀ i, IsAsymptoticTo toFun (puncture i) (-1) (negative i)
  /-- The structure is cylindrical. -/
  cylindrical : IsCylindrical J

namespace ConeDisc

variable {J : Phase → Phase →L[ℝ] Phase}

/-- The discs `D` and `D'` are the same up to an automorphism of the domain that fixes the
positive puncture and a translation in the symplectisation.

See more: eens-knot-contact-homology p.15
Convention: the automorphisms are `z ↦ a z + b` with `a > 0`, and a translation multiplies the covector by a positive number. -/
def IsSame (D D' : ConeDisc K J) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ b : ℝ, ∃ c : ℝ, 0 < c ∧ ∃ h : D.arity = D'.arity,
    D.positive = D'.positive ∧
    (∀ i, D'.negative (Fin.cast h i) = D.negative i ∧
      D.puncture i = a * D'.puncture (Fin.cast h i) + b) ∧
    ∀ z ∈ puncturedHalf D'.puncture,
      D'.toFun z = ((D.toFun (a * z + b)).1, c • (D.toFun (a * z + b)).2)

/-- A disc is rigid when the dimension formula gives zero modulo symmetries: the degree of the
positive chord is one more than the sum of the degrees of the negative chords.

See more: eens-knot-contact-homology p.15
Convention: the condition is on the degrees alone; for regular data it says that the disc is isolated. -/
def IsRigid (D : ConeDisc K J) : Prop :=
  D.positive.degree = ∑ i, (D.negative i).degree + 1

end ConeDisc

end KnotContact
