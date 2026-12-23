/-
Cauchy-Riemann operators of punctured discs on conormal cones, and capping operators.
-/
import Canon.KnotContact.PuncturedDisc
import Canon.InstantonFloer.Framing
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Orientation

/-!
# Cauchy-Riemann operators of punctured discs

In the complex frame of an almost complex structure the linearised equation along a map is
`ξ ↦ ∂ξ/∂x + i ∂ξ/∂y + B ξ` on functions with values in `ℂ³`, and the boundary condition is a
path of Lagrangian subspaces, given by the frame `(∂/∂s, ∂/∂θ, ∂/∂r)` of the cone over the lift.
That frame carries the Lie group spin structure of the torus.

## Main definitions

* `KnotContact.coneFrame`: the frame of the cone over the unit conormal lift.
* `KnotContact.linearPotential`, `KnotContact.dbarOperator`: the linearised equation.
* `KnotContact.discSections`, `KnotContact.discTargets`, `KnotContact.discForms`: the spaces on
  which it acts.
* `KnotContact.IsLagrangianFrame L`: frames of Lagrangian subspaces.
* `KnotContact.CappingOperator J c`: an oriented operator on the half plane with one end, at the
  chord.
* `KnotContact.CappingOperator.IsPositive C Q`: equations that carry its orientation.
-/

open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

/-- `ℂ³`. -/
abbrev Vec : Type := Fin 3 → ℂ

open Classical in
/-- The frame of the cone over the unit conormal lift at a point `(q, p)` of it with `q = γ s`: the
lift `(γ', -(p·γ'') γ' / ‖γ'‖²)` of the velocity, the rotation `(0, T × p)` of the covector
about the knot and the radial vector `(0, p)`. On the unit conormal lift the second vector is the
velocity of the meridian and the first, up to a multiple of the second, that of the longitude
(`KnotContact.hasDerivAt_torusPoint_coneFrame`), so the two are homotopic to the coordinate frame of
the torus (`KnotContact.exists_homotopy_coneFrame`).

See more: eens-knot-contact-homology p.91
Convention: its first two vectors, homotopic to the coordinate frame of the torus, give the Lie group spin structure; the radial vector is added for the cone; off the cone the value is zero. -/
def coneFrame (K : SpaceKnot) (x : Phase) : (Fin 3 → ℝ) →L[ℝ] Phase :=
  let s := parameter K x.1
  let v := deriv (K 0) s
  let e : Fin 3 → Phase :=
    ![(v, (-⟪x.2, deriv (deriv (K 0)) s⟫ / ⟪v, v⟫) • v),
      (0, cross (‖v‖⁻¹ • v) x.2),
      (0, x.2)]
  if x ∈ conormalCone K then ∑ i, (ContinuousLinearMap.proj i).smulRight (e i) else 0

/-- The boundary condition of a map at a point of the cone, in the complex frame of `J`. -/
def coneCondition (K : SpaceKnot) (J : Phase → Phase →L[ℝ] Phase) (x : Phase) :
    (Fin 3 → ℝ) →L[ℝ] Vec :=
  (complexFrame J x).inverse.comp (coneFrame K x)

/-- The term of order zero of the equation `∂u/∂x + J ∂u/∂y = 0` linearised at the map `u` of the
set `S`, in the complex frame `Ψ` of `J`:
`ζ ↦ Ψ⁻¹ ((∂Ψ/∂x) ζ + J (∂Ψ/∂y) ζ + (D_{Ψ ζ} J) ∂u/∂y)`. -/
def linearPotential (J : Phase → Phase →L[ℝ] Phase) (u : ℂ → Phase) (S : Set ℂ) (z : ℂ) :
    Vec →L[ℝ] Vec :=
  (complexFrame J (u z)).inverse.comp
    (fderivWithin ℝ (fun w => complexFrame J (u w)) S z 1 +
      (J (u z)).comp (fderivWithin ℝ (fun w => complexFrame J (u w)) S z Complex.I) +
      ((fderiv ℝ J (u z)).comp (complexFrame J (u z))).flip (fderivWithin ℝ u S z Complex.I))

open Classical in
/-- The operator `ξ ↦ ∂ξ/∂x + i ∂ξ/∂y + B ξ` on the upper half plane without the points `x i`. -/
def dbarOperator {k : ℕ} (x : Fin k → ℝ) (B : ℂ → Vec →L[ℝ] Vec) (ξ : ℂ → Vec) (z : ℂ) : Vec :=
  if z ∈ puncturedHalf x then
    fderivWithin ℝ ξ upperHalf z 1 + Complex.I • fderivWithin ℝ ξ upperHalf z Complex.I +
      B z (ξ z)
  else 0

/-- The admitted unknowns for the boundary condition `F`: smooth, zero off the domain, in
`F s ℝ³` at each boundary point `s`, decaying exponentially at each removed point, and decaying to
a real multiple of `r` at infinity. -/
def discSections {k : ℕ} (x : Fin k → ℝ) (F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec) (r : Vec) :
    Set (ℂ → Vec) :=
  {ξ | (∀ z ∉ puncturedHalf x, ξ z = 0) ∧ ContDiffOn ℝ ∞ ξ (puncturedHalf x) ∧
    (∀ s : ℝ, (∀ i, s ≠ x i) → ξ s ∈ Set.range (F s)) ∧
    (∀ i, IsExpDecaying (-1) fun w => ξ (x i + Complex.exp w)) ∧
    ∃ a : ℝ, IsExpDecaying 1 fun w => ξ (Complex.exp w) - a • r}

/-- The admitted right-hand sides: smooth, zero off the domain and, as forms of type `(0, 1)` in
strip coordinates, exponentially decaying at every end. -/
def discTargets {k : ℕ} (x : Fin k → ℝ) : Set (ℂ → Vec) :=
  {f | (∀ z ∉ puncturedHalf x, f z = 0) ∧ ContDiffOn ℝ ∞ f (puncturedHalf x) ∧
    (∀ i, IsExpDecaying (-1) fun w =>
      (starRingEnd ℂ) (Complex.exp w) • f (x i + Complex.exp w)) ∧
    IsExpDecaying 1 fun w => (starRingEnd ℂ) (Complex.exp w) • f (Complex.exp w)}

/-- The finite real combinations of evaluations at points of the domain. -/
def discForms {k : ℕ} (x : Fin k → ℝ) : Set ((ℂ → Vec) → ℝ) :=
  Submodule.span ℝ {q | ∃ z ∈ puncturedHalf x, ∃ ℓ : Vec →L[ℝ] ℝ, q = fun ξ : ℂ → Vec => ℓ (ξ z)}

variable {K : SpaceKnot}

/-- The vector of translation in the symplectisation at a chord, in the complex frame of `J`. -/
def radialVector (J : Phase → Phase →L[ℝ] Phase) (c : ReebChord K) : Vec :=
  (complexFrame J c.start).inverse (0, c.start.2)

/-- Far out the boundary condition `F` and the term of order zero `B` on the half plane are
exactly those of the cylinder over the chord. -/
def IsStatic (J : Phase → Phase →L[ℝ] Phase) (c : ReebChord K)
    (F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec) (B : ℂ → Vec →L[ℝ] Vec) : Prop :=
  ∃ R : ℝ, (∀ s ≥ R, F s = coneCondition K J c.start) ∧
    (∀ s ≤ -R, F s = coneCondition K J c.finish) ∧
    ∀ z ∈ upperHalf, R ≤ ‖z‖ → ∀ v, B z v = ((starRingEnd ℂ) z)⁻¹ •
      linearPotential J (chordCylinder c) endStrip (z.arg * Complex.I) v

/-- The real-linear map `L` is an isomorphism onto a Lagrangian subspace of `ℂ³`, for a linear
symplectic form compatible with `i`. -/
def IsLagrangianFrame (L : (Fin 3 → ℝ) →L[ℝ] Vec) : Prop :=
  ∃ Ω : Vec →L[ℝ] Vec →L[ℝ] ℝ,
    (∀ v w, Ω w v = -Ω v w ∧ Ω (Complex.I • v) (Complex.I • w) = Ω v w) ∧
    (∀ v ≠ 0, 0 < Ω v (Complex.I • v)) ∧ Function.Injective L ∧ ∀ v w, Ω (L v) (L w) = 0

/-- A Lagrangian subspace is totally real. -/
theorem IsLagrangianFrame.linearIndependent {L : (Fin 3 → ℝ) →L[ℝ] Vec}
    (h : IsLagrangianFrame L) : LinearIndependent ℂ fun i => L (Pi.single i 1) := by
  obtain ⟨Ω, -, hpos, hi, h0⟩ := h
  have hsum (a : Fin 3 → ℝ) : L a = ∑ i, (a i : ℂ) • L (Pi.single i 1) := by
    conv_lhs => rw [pi_eq_sum_univ' a, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul L (a i) _
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  set a : Fin 3 → ℝ := fun i => (g i).re
  set b : Fin 3 → ℝ := fun i => (g i).im
  have e : L a = -(Complex.I • L b) := by
    refine eq_neg_of_add_eq_zero_left ?_
    rw [hsum, hsum, Finset.smul_sum, ← Finset.sum_add_distrib, ← hg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, ← add_smul, mul_comm Complex.I, Complex.re_add_im]
  have e1 : Complex.I • L a = L b := by
    rw [e, smul_neg, smul_smul, Complex.I_mul_I, neg_smul, one_smul, neg_neg]
  have e2 : L a = 0 := by
    by_contra hne
    have h1 := hpos _ hne
    rw [e1, h0] at h1
    exact lt_irrefl _ h1
  have ea : a = 0 := hi (e2.trans (map_zero _).symm)
  have eb : b = 0 := hi ((e1.symm.trans (by rw [e2, smul_zero])).trans (map_zero _).symm)
  exact fun i => Complex.ext (congrFun ea i) (congrFun eb i)

/-- The functions `Q` carry the orientation `o` of a space of maps: they have positive determinant
on its oriented bases. -/
def CarryOrientation {n : ℕ} {S : Submodule ℝ (ℂ → Vec)} (Q : Fin n → (ℂ → Vec) → ℝ)
    (o : Orientation ℝ S (Fin n)) : Prop :=
  ∀ b : Module.Basis (Fin n) ℝ S, b.orientation = o → 0 < (Matrix.of fun i j => Q i (b j)).det

/-- The solutions on the half plane of the homogeneous equation with the term of order zero `B`, for
the boundary condition `F` and the vector `r` at infinity. -/
def halfPlaneSolutions (F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec) (B : ℂ → Vec →L[ℝ] Vec) (r : Vec) :
    Submodule ℝ (ℂ → Vec) :=
  Submodule.span ℝ {ξ ∈ discSections (Fin.elim0 : Fin 0 → ℝ) F r |
    dbarOperator (Fin.elim0 : Fin 0 → ℝ) B ξ = 0}

/-- A capping operator at a chord, to be glued in at negative punctures: a Cauchy-Riemann operator
on the closed upper half plane, with its one end at infinity and a trivialised Lagrangian boundary
condition, that far out is exactly the linearised operator of the cylinder over the chord for the
cylindrical structure `J`; with an orientation of its determinant, that is, as it is onto, of the
space of its solutions.  For structures lifted from the base, the capping operators of Ekholm,
Etnyre and Sullivan, whose boundary condition is closed by two rotations, are such operators, after
a full turn if the degree is positive; paths of capping operators join them to all others, up to
orientations, and the signs of discs are the same
(`KnotContact.SourceCapping.exists_isPath_and_hasSign_iff`).  A disc whose positive puncture is at
the chord is compared with it, in `ConeDisc.HasSign`.

See more: eens-knot-contact-homology p.85
See more: ens-complete-knot-invariant p.16
See more: eens-knot-contact-homology p.83
Convention: any operator with this end will do (EENS p.86), here one that is onto, so that its determinant is that of its solutions; glued in at negative punctures; that for positive ones follows, as the two add to the canonical orientation; Lagrangian for a compatible form, angles free; unstabilised, as the auxiliary directions split off as isomorphisms; its index, degree + 2 with end translations, fixes its winding. -/
structure CappingOperator (J : Phase → Phase →L[ℝ] Phase) (c : ReebChord K) where
  /-- The boundary condition. -/
  frame : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec
  /-- The term of order zero. -/
  potential : ℂ → Vec →L[ℝ] Vec
  /-- The orientation of the determinant. -/
  orientation :
    Orientation ℝ (halfPlaneSolutions frame potential (radialVector J c)) (Fin (c.degree + 2))
  /-- The boundary condition is smooth. -/
  contDiff_frame : ContDiff ℝ ∞ frame
  /-- It is Lagrangian. -/
  lagrangian : ∀ s, IsLagrangianFrame (frame s)
  /-- The term of order zero is smooth. -/
  contDiffOn_potential : ContDiffOn ℝ ∞ potential upperHalf
  /-- The structure is an almost complex one, cylindrical and compatible. -/
  cylindrical : IsCylindrical J
  /-- Far out the boundary condition and the operator are those of the cylinder over the chord. -/
  static : IsStatic J c frame potential
  /-- The operator is onto. -/
  surjective : ∀ f ∈ discTargets (Fin.elim0 : Fin 0 → ℝ),
    ∃ ξ ∈ discSections (Fin.elim0 : Fin 0 → ℝ) frame (radialVector J c),
      dbarOperator (Fin.elim0 : Fin 0 → ℝ) potential ξ = f
  /-- Its index is the degree plus two. -/
  finrank_eq :
    Module.finrank ℝ (halfPlaneSolutions frame potential (radialVector J c)) = c.degree + 2

/-- The equations `Q` carry the orientation of the capping operator. -/
def CappingOperator.IsPositive {J : Phase → Phase →L[ℝ] Phase} {c : ReebChord K}
    (C : CappingOperator J c) (Q : Fin (c.degree + 2) → (ℂ → Vec) → ℝ) : Prop :=
  (∀ i, Q i ∈ discForms (Fin.elim0 : Fin 0 → ℝ)) ∧ CarryOrientation Q C.orientation

/-- The boundary condition of a capping operator is totally real. -/
theorem CappingOperator.totallyReal {J : Phase → Phase →L[ℝ] Phase} {c : ReebChord K}
    (C : CappingOperator J c) (s : ℝ) : LinearIndependent ℂ fun i => C.frame s (Pi.single i 1) :=
  (C.lagrangian s).linearIndependent

end KnotContact
