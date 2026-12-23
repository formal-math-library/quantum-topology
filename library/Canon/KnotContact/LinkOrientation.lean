/-
Capping operators, regularity and signs for discs on the cone over a conormal torus and a fibre
sphere.
-/
import Canon.KnotContact.CylindricalStructure
import Canon.KnotContact.InsertedOperator
import Canon.KnotContact.LinkDisc

/-!
# Signs of discs on the link

A capping operator of a chord has one end, of the type of a positive puncture at infinity; it is
glued in at negative punctures, and the capped disc is compared with that of its chord at infinity.
A cocapping operator has one end of the type of a negative puncture and is glued in at a finite
positive puncture.  The two operators of one chord are coherent when the closed disc glued from
them has the standard orientation, that of the constant real vectors; translation in the
symplectisation at the neck is the additional unknown.

A disc, followed by the capping operators at its finite punctures in their order, is compared with
the capping operator of its chord at infinity.  For the product the cocapping operator at the second
positive puncture comes last.  The source compares the disc closed at all its punctures with the
trivial operator: `C⁺ ⊕ L ⊕ C⁻ ⊕ ⋯ ⊕ C⁻ ≈ F`.  The signs are the same if the operators at infinity
satisfy `C⁺ ⊕ C⁻ ≈ F`, by `KnotContact.LinkOrientationSanity.hasSign_iff_hasSumSign`.

## Main definitions

* `KnotContact.EndOperator`: an operator with one end, and its framing.
* `KnotContact.IsCapping`, `KnotContact.IsCocapping`, `KnotContact.AreCoherent`: the operators of
  a chord.
* `KnotContact.LinkDisc.IsRegular`, `KnotContact.LinkDisc.HasSign`: regularity and signs.
-/

open scoped ContDiff

noncomputable section

namespace KnotContact

open SingularInstanton

/-- A boundary condition and a term of order zero on the half plane, with finitely many
equations, given as a tuple. -/
def EndOperator : Type :=
  (ℝ → (Fin 3 → ℝ) →L[ℝ] Vec) × (ℂ → Vec →L[ℝ] Vec) × Σ n : ℕ, Fin n → (ℂ → Vec) → ℝ

namespace EndOperator

/-- The boundary condition. -/
def frame (C : EndOperator) : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec :=
  C.1

/-- The term of order zero. -/
def potential (C : EndOperator) : ℂ → Vec →L[ℝ] Vec :=
  C.2.1

/-- The number of equations. -/
def index (C : EndOperator) : ℕ :=
  C.2.2.1

/-- The equations. -/
def forms (C : EndOperator) : Fin C.index → (ℂ → Vec) → ℝ :=
  C.2.2.2

/-- The operator on the half plane. -/
def operator (C : EndOperator) : (ℂ → Vec) → ℂ → Vec :=
  dbarOperator (Fin.elim0 : Fin 0 → ℝ) C.potential

/-- The operator has, outside the radius `R`, the boundary conditions `right` for positive and
`left` for negative numbers and the linearised operator of the cylinder `U`. -/
def IsStaticBeyond (C : EndOperator) (J : Phase → Phase →L[ℝ] Phase) (U : ℂ → Phase)
    (right left : (Fin 3 → ℝ) →L[ℝ] Vec) (R : ℝ) : Prop :=
  0 < R ∧ (∀ s ≥ R, C.frame s = right) ∧ (∀ s ≤ -R, C.frame s = left) ∧
    ∀ z ∈ upperHalf, R ≤ ‖z‖ → ∀ v, C.potential z v = ((starRingEnd ℂ) z)⁻¹ •
      linearPotential J U endStrip (z.arg * Complex.I) v

/-- The boundary condition is smooth and totally real, the term of order zero is smooth, and the
equations frame the operator on the sections that tend at infinity to multiples of `r`. -/
def IsFramed (C : EndOperator) (r : Vec) : Prop :=
  ContDiff ℝ ∞ C.frame ∧
    (∀ s, LinearIndependent ℂ fun i => C.frame s (Pi.single i 1)) ∧
    ContDiffOn ℝ ∞ C.potential upperHalf ∧
    Border.IsFraming
      (⟨0, C.index, Fin.elim0, fun ξ i => C.forms i ξ, 0⟩ : Border (ℂ → Vec) (ℂ → Vec))
      C.operator (discSections (Fin.elim0 : Fin 0 → ℝ) C.frame r)
      (discTargets (Fin.elim0 : Fin 0 → ℝ)) (discForms (Fin.elim0 : Fin 0 → ℝ))

end EndOperator

variable {K : SpaceKnot} {p : Space} (J : Phase → Phase →L[ℝ] Phase)

/-- The vector of translation in the symplectisation at a chord, in the complex frame. -/
def LinkChord.radial (c : LinkChord K p) : Vec :=
  (complexFrame J c.start).inverse (0, c.start.2)

/-- The index of the capping operators of a chord, translations at the end admitted: the degree
plus two. -/
def LinkChord.capIndex (c : LinkChord K p) : ℕ :=
  c.degree + 2

/-- The index of the cocapping operators of a chord of degree at most two, translations at the end
admitted: two minus the degree. -/
def LinkChord.cocapIndex (c : LinkChord K p) : ℕ :=
  2 - c.degree

/-- `C` is a capping operator of the chord `c` for the cylindrical almost complex structure `J`:
its end is that of a positive puncture at the chord, and its index, translations at the end
admitted, is the degree plus two.

See more: ens-complete-knot-invariant p.16
See more: eens-knot-contact-homology p.85
Convention: it is the operator glued in at negative punctures at the chord; equations with no added unknown orient its determinant; the index fixes the winding of the boundary condition, hence the trivialisation behind the grading; the fibre over `p` is framed by minus the three unit covectors. -/
def IsCapping (c : LinkChord K p) (C : EndOperator) : Prop :=
  C.index = c.capIndex ∧
    (IsCylindrical J ∧ ∃ R, C.IsStaticBeyond J (c.cylinder false) (linkCondition K p J c.start)
      (linkCondition K p J c.finish) R) ∧
    C.IsFramed (c.radial J)

/-- `C` is a cocapping operator of the chord `c`, of degree at most two, for the cylindrical
almost complex structure `J`: its end is that of a
negative puncture at the chord, its index, translations at the end admitted, is two minus the
degree, and its equations read values away from the origin.

See more: ens-complete-knot-invariant p.16
See more: eens-knot-contact-homology p.86
Convention: the source's `C⁺` at the second positive puncture, without cokernel, free up to gluing to the canonical orientation: equations alone orient it, hence degree ≤ 2, as all link chords have; they avoid the origin, sent to ∞ by inversion at gluing; fibre over `p` framed by minus the unit covectors. -/
def IsCocapping (c : LinkChord K p) (C : EndOperator) : Prop :=
  c.degree ≤ 2 ∧ C.index = c.cocapIndex ∧
    (IsCylindrical J ∧ ∃ R, C.IsStaticBeyond J (c.cylinder true) (linkCondition K p J c.finish)
      (linkCondition K p J c.start) R) ∧
    C.IsFramed (c.radial J) ∧
    ∀ i, C.forms i ∈ discForms (fun _ : Fin 1 => (0 : ℝ))

/-- The inversion `z ↦ -1 / z` of the half plane. -/
def invert (z : ℂ) : ℂ :=
  -1 / z

/-- A form of type `(0, 1)` in the coordinate `invert z`, written in the coordinate `z`. -/
def invertForm {F : Type*} [AddCommGroup F] [Module ℂ F] (f : ℂ → F) (z : ℂ) : F :=
  ((starRingEnd ℂ) z ^ 2)⁻¹ • f (invert z)

/-- The sections of `ℂ³` over the closed disc, the half plane with infinity, that are smooth and
real on the boundary. -/
def closedSections : Set (ℂ → Vec) :=
  {ξ | (∀ z ∉ upperHalf, ξ z = 0) ∧ ContDiffOn ℝ ∞ ξ upperHalf ∧
    (∀ s : ℝ, ∀ i, (ξ s i).im = 0) ∧
    ∃ g, ContDiffOn ℝ ∞ g upperHalf ∧ (∀ i, (g 0 i).im = 0) ∧
      ∀ z ∈ upperHalf, z ≠ 0 → g z = ξ (invert z)}

/-- The forms of type `(0, 1)` over the closed disc, smooth at infinity too. -/
def closedTargets : Set (ℂ → Vec) :=
  {f | (∀ z ∉ upperHalf, f z = 0) ∧ ContDiffOn ℝ ∞ f upperHalf ∧
    ∃ g, ContDiffOn ℝ ∞ g upperHalf ∧
      ∀ z ∈ upperHalf, z ≠ 0 → g z = invertForm f z}

/-- The operator glued from `C`, moved into the disc of radius `ε^(1/2)` about the origin at the
scale `ε`, and `C'`, inverted to the outside. -/
def closedPotential (C C' : EndOperator) (ε : ℝ) (z : ℂ) : Vec →L[ℝ] Vec :=
  Real.smoothTransition (2 - ‖z‖ / Real.sqrt ε) • (ε⁻¹ • C.potential (ε⁻¹ • z)) +
    (1 - Real.smoothTransition (2 - ‖z‖ / Real.sqrt ε)) • invertForm C'.potential z

/-- The boundary condition of the glued operator. -/
def closedFrame (C C' : EndOperator) (ε : ℝ) (s : ℝ) : (Fin 3 → ℝ) →L[ℝ] Vec :=
  Real.smoothTransition (2 - |s| / Real.sqrt ε) • C.frame (s / ε) +
    (1 - Real.smoothTransition (2 - |s| / Real.sqrt ε)) • C'.frame (-1 / s)

/-- A trivialisation over the closed disc of the boundary condition of the glued operator. -/
def IsClosedGauge (C C' : EndOperator) (ε : ℝ) (Φ : ℂ → Vec →L[ℂ] Vec) : Prop :=
  ContDiffOn ℝ ∞ Φ upperHalf ∧ (∀ z ∈ upperHalf, Function.Bijective (Φ z)) ∧
    (∃ Ψ : ℂ → Vec →L[ℂ] Vec, ContDiffOn ℝ ∞ Ψ upperHalf ∧ Function.Bijective (Ψ 0) ∧
      ∀ z ∈ upperHalf, z ≠ 0 → Ψ z = Φ (invert z)) ∧
    ∀ (s : ℝ) (v : Fin 3 → ℝ), closedFrame C C' ε s v = Φ s fun i => (v i : ℂ)

/-- The cut-off translation in the symplectisation on the cocapping side. -/
def neckVariation (r : Vec) (R : ℝ) (z : ℂ) : Vec :=
  Real.smoothTransition (‖z‖ / R - 1) • r

/-- The equations of two operators glued to a closed disc in the frame `Φ`: those of `C`, moved to
the origin at the scale `ε`, followed by those of `C'`, moved to infinity. -/
def pairForms (C C' : EndOperator) (ε : ℝ) (Φ : ℂ → Vec →L[ℂ] Vec) (ξ : ℂ → Vec) :
    Fin (C.index + C'.index) → ℝ :=
  Fin.append (fun i => C.forms i fun z => Φ (ε • z) (ξ (ε • z)))
    (fun i => C'.forms i fun z => Φ (invert z) (ξ (invert z)))

/-- The standard orientation of the trivial operator on the closed disc, whose solutions are the
real constant vectors: the coordinates of the value at `i`. -/
def standardForms (i : Fin 3) (ξ : ℂ → Vec) : ℝ :=
  (ξ Complex.I i).re

/-- The capping operator `C` and the cocapping operator `C'` of a chord are coherent: glued to
the closed disc, the equations of `C` followed by those of `C'`, with translation in the
symplectisation at the neck as an unknown, carry the orientation of the constant real vectors.

See more: ens-complete-knot-invariant p.16
Convention: the source leaves the relation of the two capping operators to the gluing sequence; here their sum is the trivialised disc, capping operator first, neck unknown `+r` cut off on the cocapping side, for every small scale, every neck radius and every trivialisation of the glued boundary condition. -/
def AreCoherent (c : LinkChord K p) (C C' : EndOperator) : Prop :=
  (∃ R, C'.IsStaticBeyond J (c.cylinder true) (linkCondition K p J c.finish)
      (linkCondition K p J c.start) R) ∧
  ∀ R, C'.IsStaticBeyond J (c.cylinder true) (linkCondition K p J c.finish)
      (linkCondition K p J c.start) R →
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, (∃ Φ, IsClosedGauge C C' ε Φ) ∧
      ∀ Φ : ℂ → Vec →L[ℂ] Vec, IsClosedGauge C C' ε Φ →
      let none : Fin 0 → ℝ := Fin.elim0
      let B : ℂ → Vec →L[ℝ] Vec := gaugePotential Φ (closedPotential C C' ε)
      let w := neckVariation (c.radial J) R
      TransportSign (fun t => dbarOperator none fun z => (1 - t) • B z)
        closedSections closedTargets (discForms none)
        ⟨1, C.index + C'.index,
          fun _ z => (Φ z).inverse (invertForm (C'.operator w) z),
          pairForms C C' ε Φ,
          Matrix.of fun i _ => Fin.append (fun _ : Fin C.index => (0 : ℝ))
            (fun i => C'.forms i w) i⟩
        ⟨0, 3, Fin.elim0, fun ξ i => standardForms i ξ, 0⟩ 1

/-- The equations `Q` followed by those of the operators `C i`, in their order, each moved to the
point `x i` at the scale `ε`. -/
def insertedForms {m : ℕ} (x : Fin m → ℝ) (C : Fin m → EndOperator)
    (Q : Fin 3 → (ℂ → Vec) → ℝ) (ε : ℝ) : List ((ℂ → Vec) → ℝ) :=
  List.ofFn Q ++ (List.ofFn fun i => List.ofFn fun l (ξ : ℂ → Vec) =>
    (C i).forms l fun ζ => ξ (insertedPoint (x i) ε ζ)).flatten

namespace LinkDisc

variable {J} (D : LinkDisc K p J)

/-- The boundary condition of the linearised equation at the disc. -/
def boundaryFrame (s : ℝ) : (Fin 3 → ℝ) →L[ℝ] Vec :=
  linkCondition K p J (D.toFun s)

/-- The term of order zero of the linearised equation at the disc. -/
def potential : ℂ → Vec →L[ℝ] Vec :=
  linearPotential J D.toFun upperHalf

/-- A positive radius less than a quarter of the distance of any two finite punctures. -/
def cutoffRadius : ℝ :=
  sInf (insert 1 {r | ∃ i j, i ≠ j ∧ r = |D.puncture i - D.puncture j|}) / 5

/-- A velocity along the disc in the complex frame, zero off the domain. -/
def field (V : ℂ → Phase) : ℂ → Vec :=
  frameField J D.toFun (puncturedHalf D.puncture) V

/-- The velocity of translation of the domain. -/
def translationField : ℂ → Vec :=
  D.field fun z => fderivWithin ℝ D.toFun upperHalf z 1

/-- The velocity of scaling of the domain about the origin. -/
def scalingField : ℂ → Vec :=
  D.field fun z => fderivWithin ℝ D.toFun upperHalf z z

/-- The velocity of translation in the symplectisation. -/
def radialField : ℂ → Vec :=
  D.field fun z => (0, (D.toFun z).2)

/-- The variations added at the finite punctures, two at each: translation in the
symplectisation and then the motion of the puncture. -/
def endVariation (j : Fin (D.arity * 2)) (z : ℂ) : Vec :=
  Real.smoothTransition (2 - ‖z - D.puncture j.divNat‖ / D.cutoffRadius) •
    if (j.modNat : ℕ) = 0 then D.radialField z else D.translationField z

/-- The images of the added variations under the linearised operator. -/
def endImage (j : Fin (D.arity * 2)) : ℂ → Vec :=
  dbarOperator D.puncture D.potential (D.endVariation j)

/-- The admitted unknowns of the linearised equation, decaying at the finite ends. -/
def sections : Set (ℂ → Vec) :=
  discSections D.puncture D.boundaryFrame (D.top.radial J)

/-- The disc is regular: the linearised equation, with the motions of the punctures and the
translations at the ends, is surjective.

See more: ens-complete-knot-invariant p.17
Convention: surjectivity is on smooth exponentially decaying right-hand sides, to which Sobolev completions reduce by elliptic regularity. -/
def IsRegular : Prop :=
  ∀ f ∈ discTargets D.puncture, ∃ ξ ∈ D.sections, ∃ v : Fin (D.arity * 2) → ℝ,
    dbarOperator D.puncture D.potential ξ + ∑ j, v j • D.endImage j = f

/-- Equations that orient the linearised equation of a rigid disc: they vanish on the added
variations, frame the equation and have positive determinant on translation, scaling and
translation in the symplectisation, in this order. -/
def IsSymmetryFraming (Q : Fin 3 → (ℂ → Vec) → ℝ) : Prop :=
  (∀ i, ∀ j, Q i (D.endVariation j) = 0) ∧
  Border.IsFraming
    (⟨D.arity * 2, 3, D.endImage, fun ξ i => Q i ξ, 0⟩ : Border (ℂ → Vec) (ℂ → Vec))
    (dbarOperator D.puncture D.potential) D.sections (discTargets D.puncture)
    (discForms D.puncture) ∧
  IsPositiveOn Q ![D.translationField, D.scalingField, D.radialField]

variable (cap cocap : LinkChord K p → EndOperator)

/-- The operator glued in at a finite puncture. -/
def insertedAt (i : Fin D.arity) : EndOperator :=
  bif D.isPositive i then cocap (D.chord i) else cap (D.chord i)

/-- The boundary condition of the disc with the operators inserted at the scale `ε`, and made
that of the capping operator at infinity far out. -/
def cappedFrame (ε : ℝ) (s : ℝ) : (Fin 3 → ℝ) →L[ℝ] Vec :=
  D.boundaryFrame s +
    ∑ i, Real.smoothTransition (2 - |s - D.puncture i| / ε) •
      ((D.insertedAt cap cocap i).frame (insertedCoord (D.puncture i) ε s).re - D.boundaryFrame s) +
    Real.smoothTransition (2 * |s| * ε - 1) • ((cap D.top).frame s - D.boundaryFrame s)

/-- The term of order zero of the disc with the operators inserted at the scale `ε`. -/
def cappedPotential (ε : ℝ) (z : ℂ) : Vec →L[ℝ] Vec :=
  D.potential z +
    ∑ i, Real.smoothTransition (2 - ‖z - D.puncture i‖ / ε) •
      (insertedPotential (D.puncture i) ε (D.insertedAt cap cocap i).potential z -
        D.potential z) +
    Real.smoothTransition (2 * ‖z‖ * ε - 1) • ((cap D.top).potential z - D.potential z)

/-- The equations of the disc followed by those of the inserted operators, in the order of the
punctures, moved there at the scale `ε`. -/
def cappedForms (Q : Fin 3 → (ℂ → Vec) → ℝ) (ε : ℝ) : List ((ℂ → Vec) → ℝ) :=
  insertedForms D.puncture (D.insertedAt cap cocap) Q ε

/-- A change of frame that is the identity far out and carries the boundary condition of the
capping operator at infinity to that of the capped disc. -/
def IsGauge (ε : ℝ) (Φ : ℂ → Vec →L[ℂ] Vec) : Prop :=
  ContDiffOn ℝ ∞ Φ upperHalf ∧ (∀ z ∈ upperHalf, Function.Bijective (Φ z)) ∧
    IsIdFarOut Φ ∧
    ∀ (s : ℝ) v, D.cappedFrame cap cocap ε s v = Φ s ((cap D.top).frame s v)

/-- The operator of the capped disc in the frame `Φ`. -/
def gaugedPotential (ε : ℝ) (Φ : ℂ → Vec →L[ℂ] Vec) : ℂ → Vec →L[ℝ] Vec :=
  gaugePotential Φ (D.cappedPotential cap cocap ε)

/-- The operators at the chords of the disc are capping and, at positive finite punctures,
cocapping operators coherent with these. -/
def HasCappingOperators : Prop :=
  IsCapping J D.top (cap D.top) ∧
    ∀ i, IsCapping J (D.chord i) (cap (D.chord i)) ∧
      (D.isPositive i = true → IsCocapping J (D.chord i) (cocap (D.chord i)) ∧
        AreCoherent J (D.chord i) (cap (D.chord i)) (cocap (D.chord i)))

/-- A rigid regular disc has the sign `σ` for capping operators at its chords and coherent
cocapping operators at its positive finite punctures: oriented by its symmetries and followed by
the operators of its finite punctures in their order, it is carried to the capping operator at
infinity with the sign `σ`, whichever equations orient the symmetries and whichever change of
frame is used, for every small scale of gluing.  It is the sign of the source's sequence
`C⁺ ⊕ L ⊕ C⁻ ⊕ ⋯ ≈ F`, by `KnotContact.LinkOrientationSanity.hasSign_iff_hasSumSign`.

See more: ens-complete-knot-invariant p.16
See more: eens-knot-contact-homology p.83
Convention: disc, then finite punctures' operators along the boundary: source's order for both counted shapes (second positive last); comparison with the capping operator at ∞ stands for `C⁺`; symmetries: translation, scaling, symplectisation; at ends symplectisation first; fibre at `p` framed negatively. -/
def HasSign (σ : ℤˣ) : Prop :=
  D.HasCappingOperators cap cocap ∧ (∃ Q, D.IsSymmetryFraming Q) ∧
  ∀ Q : Fin 3 → (ℂ → Vec) → ℝ, D.IsSymmetryFraming Q →
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, (∃ Φ, D.IsGauge cap cocap ε Φ) ∧
      ∀ Φ : ℂ → Vec →L[ℂ] Vec, D.IsGauge cap cocap ε Φ →
      let none : Fin 0 → ℝ := Fin.elim0
      let L := D.cappedForms cap cocap Q ε
      TransportSign
        (fun t => dbarOperator none fun z =>
          (1 - t) • D.gaugedPotential cap cocap ε Φ z + t • (cap D.top).potential z)
        (discSections none (cap D.top).frame (D.top.radial J))
        (discTargets none) (discForms none)
        ⟨D.arity * 2, L.length, fun j z => (Φ z).inverse (D.endImage j z),
          fun ξ i => L.get i fun z => Φ z (ξ z), 0⟩
        ⟨0, (cap D.top).index, Fin.elim0, fun ξ i => (cap D.top).forms i ξ, 0⟩
        (σ : ℤ)

end LinkDisc

end KnotContact
