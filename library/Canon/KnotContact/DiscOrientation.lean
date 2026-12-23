/-
Regularity and signs of punctured discs on conormal cones.
-/
import Canon.KnotContact.LinkOrientation

/-!
# Signs of discs

The kernel of the linearised equation of a rigid regular disc, with the motions of the punctures
and the translations at the negative ends added as finite unknowns, is spanned by translation of
the domain, scaling of the domain and translation in the symplectisation, in this order.  This
orients the equation with the ends decaying.

Capping operators close the disc up: negative ones are inserted at its negative punctures, in their
order, and a positive one is glued in at infinity.  The boundary condition on the closed disc is
trivialised, so the closed operator has a canonical orientation, that of the constant real vectors.
The positive capping operator is oriented so that it adds with the negative one of the same chord
to the canonical orientation.  The sign of the disc compares the orientation that its symmetries and
the capping operators give with the canonical one.

## Main definitions

* `KnotContact.ConeDisc.IsRegular`: the linearised equation is surjective.
* `Supplements.IsPositiveCapping`: the positive capping operators of a chord.
* `Supplements.HasCanonicalSign`: the sign of an operator closed up by one of them.
* `KnotContact.ConeDisc.HasSign`: the sign of a rigid disc for a choice of capping operators.
-/

open scoped ContDiff

noncomputable section

namespace Supplements

open KnotContact SingularInstanton

/-- The operator with the boundary condition `F`, the term of order zero `B` and the equations
`P`. -/
def endOperator (F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec) (B : ℂ → Vec →L[ℝ] Vec) {n : ℕ}
    (P : Fin n → (ℂ → Vec) → ℝ) : EndOperator :=
  (F, B, ⟨n, P⟩)

variable {K : SpaceKnot} (J : Phase → Phase →L[ℝ] Phase) (c : ReebChord K)

/-- `C` is a positive capping operator of the chord `c`, the operator that is glued in at a positive
puncture: it is one for `c` as a chord of the link of the conormal torus and the fibre sphere over
a point off the knot, whichever point this is. -/
def IsPositiveCapping (C : EndOperator) : Prop :=
  ∀ p, (∀ s, K 0 s ≠ p) → IsCocapping J
    (⟨c.start, c.length, c.length_pos, .inl c.start_mem, .inl c.finish_mem⟩ : LinkChord K p) C

/-- The operator `A` with one end, at the chord `c`, is closed up: the positive capping operator
`C` of the chord is glued in at infinity.  The equations of `C` followed by those of `A`, with
translation at the neck and the unknowns of `A`, of images `φ`, as added unknowns, give `s` times
the canonical orientation: that of the constant real vectors, the solutions of the trivial equation
in a trivialisation of the boundary condition over the closed disc. -/
def HasCanonicalSign (C A : EndOperator) {m : ℕ} (φ : Fin m → ℂ → Vec) (s : ℤˣ) : Prop :=
  ∀ᶠ R in Filter.atTop, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, (∃ Φ, IsClosedGauge A C ε Φ) ∧
    ∀ Φ : ℂ → Vec →L[ℂ] Vec, IsClosedGauge A C ε Φ →
    let none : Fin 0 → ℝ := Fin.elim0
    let neck := invertForm (C.operator (neckVariation (radialVector J c) R))
    TransportSign
      (fun t => dbarOperator none fun z => (1 - t) • gaugePotential Φ (closedPotential A C ε) z)
      closedSections closedTargets (discForms none)
      ⟨1 + m, C.index + A.index,
        fun j z => (Φ z).inverse
          (Fin.append (fun _ => neck z) (fun j => ε⁻¹ • φ j (ε⁻¹ • z)) j),
        fun ξ => Fin.append (fun i => C.forms i fun z => Φ (invert z) (ξ (invert z)))
          fun i => A.forms i fun z => Φ (ε • z) (ξ (ε • z)), 0⟩
      ⟨0, 3, Fin.elim0, fun ξ i => standardForms i ξ, 0⟩ (s : ℤ)

end Supplements

namespace KnotContact

open Supplements SingularInstanton

namespace ConeDisc

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase} (D : ConeDisc K J)

/-- The boundary condition of the linearised equation at the disc. -/
def boundaryFrame (s : ℝ) : (Fin 3 → ℝ) →L[ℝ] Vec :=
  coneCondition K J (D.toFun s)

/-- The term of order zero of the linearised equation at the disc. -/
def potential : ℂ → Vec →L[ℝ] Vec :=
  linearPotential J D.toFun upperHalf

/-- A positive radius less than a quarter of the distance of any two negative punctures. -/
def cutoffRadius : ℝ :=
  sInf (insert 1 {r | ∃ i j, i ≠ j ∧ r = |D.puncture i - D.puncture j|}) / 5

/-- The velocity of translation of the domain, in the complex frame. -/
def translationField : ℂ → Vec :=
  frameField J D.toFun (puncturedHalf D.puncture) (fun z => fderivWithin ℝ D.toFun upperHalf z 1)

/-- The velocity of scaling of the domain about the origin, in the complex frame. -/
def scalingField : ℂ → Vec :=
  frameField J D.toFun (puncturedHalf D.puncture) (fun z => fderivWithin ℝ D.toFun upperHalf z z)

/-- The velocity of translation in the symplectisation, in the complex frame. -/
def radialField : ℂ → Vec :=
  frameField J D.toFun (puncturedHalf D.puncture) (fun z => (0, (D.toFun z).2))

/-- The variations added at the negative punctures, two at each: near the puncture, translation
in the symplectisation and then the motion of the puncture. -/
def endVariation (j : Fin (D.arity * 2)) (z : ℂ) : Vec :=
  Real.smoothTransition (2 - ‖z - D.puncture j.divNat‖ / D.cutoffRadius) •
    if (j.modNat : ℕ) = 0 then D.radialField z else D.translationField z

/-- The images of the added variations under the linearised operator. -/
def endImage (j : Fin (D.arity * 2)) : ℂ → Vec :=
  dbarOperator D.puncture D.potential (D.endVariation j)

/-- The admitted unknowns of the linearised equation, decaying at the negative ends. -/
def sections : Set (ℂ → Vec) :=
  discSections D.puncture D.boundaryFrame (radialVector J D.positive)

/-- The disc is regular: the linearised equation, with the motions of the punctures and the
translations at the ends, is surjective.

See more: eens-knot-contact-homology p.15
Convention: surjectivity is on smooth exponentially decaying right-hand sides, to which Sobolev completions reduce by elliptic regularity. -/
def IsRegular : Prop :=
  ∀ f ∈ discTargets D.puncture, ∃ ξ ∈ D.sections, ∃ v : Fin (D.arity * 2) → ℝ,
    dbarOperator D.puncture D.potential ξ + ∑ j, v j • D.endImage j = f

/-- Equations that orient the linearised equation of a rigid disc: three combinations of
evaluations that vanish on the added variations, frame the equation, and have positive
determinant on the translation, the scaling and the radial velocity, in this order. -/
def IsSymmetryFraming (Q : Fin 3 → (ℂ → Vec) → ℝ) : Prop :=
  (∀ i, ∀ j, Q i (D.endVariation j) = 0) ∧
  Border.IsFraming
    (⟨D.arity * 2, 3, D.endImage, fun ξ i => Q i ξ, 0⟩ : Border (ℂ → Vec) (ℂ → Vec))
    (dbarOperator D.puncture D.potential) D.sections (discTargets D.puncture)
    (discForms D.puncture) ∧
  IsPositiveOn Q ![D.translationField, D.scalingField, D.radialField]

variable (cap : ∀ c : ReebChord K, CappingOperator J c)

/-- The boundary condition of the disc with the capping operators of its negative chords inserted
at the scale `ε`.  Far out it is that of the capping operator of the positive chord, hence there
exactly that of the cylinder over this chord. -/
def cappedFrame (ε : ℝ) (s : ℝ) : (Fin 3 → ℝ) →L[ℝ] Vec :=
  D.boundaryFrame s +
    ∑ i, Real.smoothTransition (2 - |s - D.puncture i| / ε) •
      ((cap (D.negative i)).frame (insertedCoord (D.puncture i) ε s).re - D.boundaryFrame s) +
    Real.smoothTransition (2 * |s| * ε - 1) • ((cap D.positive).frame s - D.boundaryFrame s)

/-- The term of order zero of the disc with the capping operators inserted at the scale `ε`. -/
def cappedPotential (ε : ℝ) (z : ℂ) : Vec →L[ℝ] Vec :=
  D.potential z +
    ∑ i, Real.smoothTransition (2 - ‖z - D.puncture i‖ / ε) •
      (insertedPotential (D.puncture i) ε (cap (D.negative i)).potential z - D.potential z) +
    Real.smoothTransition (2 * ‖z‖ * ε - 1) • ((cap D.positive).potential z - D.potential z)

/-- The equations `Q` of the disc followed by the equations `P` of its negative capping operators,
in the order of the punctures, moved to the punctures at the scale `ε`. -/
def cappedForms (Q : Fin 3 → (ℂ → Vec) → ℝ)
    (P : ∀ c : ReebChord K, Fin (c.degree + 2) → (ℂ → Vec) → ℝ) (ε : ℝ) :
    List ((ℂ → Vec) → ℝ) :=
  List.ofFn Q ++ (List.ofFn fun i => List.ofFn fun l (ξ : ℂ → Vec) =>
    P (D.negative i) l fun ζ => ξ (insertedPoint (D.puncture i) ε ζ)).flatten

/-- A rigid regular disc has the sign `σ` for the capping operators `cap`.  A positive capping
operator `C` at its positive chord and the operators `cap` at its negative ones close it up.  With
the orientation `τ`, against that of its equations, `C` adds with the capping operator of `cap` at
the same chord to the canonical orientation.  Then `C`, the symmetries of the disc and the negative
capping operators, in this order, give `σ` times the canonical orientation of the closed disc,
whichever operator `C` and equations are used, for every small scale of gluing.  Equations for
`cap` exist, so a disc has at most one sign.

See more: ens-complete-knot-invariant p.16
See more: eens-knot-contact-homology p.83
Convention: for rigid discs; first `C`, the disc, its negative caps along the boundary; kernel order: translation, scaling, symplectisation translation; at an end, this last precedes puncture motion; other uniform orders only flip signs of generators and of the differential; Maslov index 0: no choice on `ℂ` -/
def HasSign (σ : ℤˣ) : Prop :=
  (∃ Q, D.IsSymmetryFraming Q) ∧ (∃ C, IsPositiveCapping J D.positive C) ∧
  ∀ Q : Fin 3 → (ℂ → Vec) → ℝ, D.IsSymmetryFraming Q →
  ∀ P : ∀ c : ReebChord K, Fin (c.degree + 2) → (ℂ → Vec) → ℝ, (∀ c, (cap c).IsPositive (P c)) →
  ∀ C, IsPositiveCapping J D.positive C → ∃ τ : ℤˣ,
    HasCanonicalSign J D.positive C
      (endOperator (cap D.positive).frame (cap D.positive).potential (P D.positive)) Fin.elim0 τ ∧
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, HasCanonicalSign J D.positive C
      (endOperator (D.cappedFrame cap ε) (D.cappedPotential cap ε) (D.cappedForms Q P ε).get)
      D.endImage (τ * σ)

end ConeDisc

end KnotContact
