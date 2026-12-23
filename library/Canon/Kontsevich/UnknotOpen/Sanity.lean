/-
Tests for `Canon.Kontsevich.UnknotOpen`: the Kontsevich integral of the unknot as a series of
open Jacobi diagrams.
-/
import Canon.Kontsevich.UnknotOpen
import Canon.Kontsevich.Unknot
import Canon.Jacobi.ChordSpace.Sanity
import Canon.Lemmas.Kontsevich.Invariance.SmallFacts
import Canon.Lemmas.Kontsevich.Wheels.Formula
import Canon.Lemmas.Kontsevich.Wheels.Unknot

/-!
# Tests for the Kontsevich integral of the unknot among open diagrams

* Defining property: the symmetrization of `Z(O)` is the final framed integral of every Morse
  knot isotopic to the plane circle, with framing zero, and `Z(O)` is the only series of open
  diagrams with this property.
* The Wheels formula: `Z(O)` is the wheels element `Ω`.
* Values: the terms of degree zero, one and two of `Z(O)` and of its symmetrization, and the
  vanishing of the terms of odd degree; `Z(O)` is not the unit.
* Link: the symmetrization of `Z(O)` is the Kontsevich integral of the unknot `I(O)` of the
  library, lifted to framed chord diagrams by the deframing section.
* What fails: the symmetrization of `Z(O)` is not the final framed integral of an unknot with a
  framing other than zero, and it is not the framed integral of the hump before the division.
-/

namespace Kontsevich

namespace UnknotOpenSanity

open scoped Manifold

open Jacobi GradedCompletion

/-! ### The defining property -/

/-- The symmetrization of `Z(O)` is the final framed Kontsevich integral, read as a series of
closed diagrams, of every Morse knot isotopic to the plane circle, with framing zero. -/
theorem completedSymmetrization_unknotOpenIntegral
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : K.IsMorse) (hO : K.IsotopicB Knot.unknot) :
    completedSymmetrization ℂ unknotOpenIntegral
      = ofCompletedChordSpace ℂ (finalFramedIntegral K 0) := by
  rw [ofCompletedChordSpace_finalFramedIntegral_eq_wheels K hK hO,
    ← ofCompletedChordSpace_finalFramedIntegral_eq_wheels hump Invariance.isMorse_hump
      (Knot.Link.IsotopicB.symm Invariance.unknot_isotopic_hump)]
  exact LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective (completedSymmetrization ℂ)
    (completedSymmetrization_bijective ℂ)) _

/-- `Z(O)` is the only series of open diagrams whose symmetrization is the final framed
Kontsevich integral of a Morse unknot with framing zero. -/
theorem eq_unknotOpenIntegral_iff
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hK : K.IsMorse) (hO : K.IsotopicB Knot.unknot)
    (z : GradedCompletion (TangleSpace.degreePart ℂ fun _ : Unit => SiteKind.asterisk)) :
    z = unknotOpenIntegral
      ↔ completedSymmetrization ℂ z = ofCompletedChordSpace ℂ (finalFramedIntegral K 0) := by
  rw [← completedSymmetrization_unknotOpenIntegral K hK hO]
  exact ⟨fun h => h ▸ rfl, fun h => (completedSymmetrization_bijective ℂ).1 h⟩

/-! ### The Wheels formula -/

/-- The Wheels formula: the Kontsevich integral of the unknot, as a series of open diagrams, is
the wheels element `Ω`, the exponential for the disjoint union of the series of the wheels with
the modified Bernoulli numbers as coefficients. -/
theorem unknotOpenIntegral_eq_wheelsElement : unknotOpenIntegral = wheelsElement ℂ :=
  (completedSymmetrization_bijective ℂ).1 <| by
    rw [completedSymmetrization_unknotOpenIntegral hump Invariance.isMorse_hump
      (Knot.Link.IsotopicB.symm Invariance.unknot_isotopic_hump)]
    exact ofCompletedChordSpace_finalFramedIntegral_eq_wheels hump Invariance.isMorse_hump
      (Knot.Link.IsotopicB.symm Invariance.unknot_isotopic_hump)

/-! ### Values -/

/-- `Z(O)` begins with the empty diagram. -/
theorem component_zero_unknotOpenIntegral : component _ 0 unknotOpenIntegral = 1 := by
  rw [unknotOpenIntegral_eq_wheelsElement, WheelingSanity.component_zero_wheelsElement]

/-- `Z(O)` has no terms of odd degree; in particular the strut, the open diagram of degree one,
does not occur in it. -/
theorem component_unknotOpenIntegral_of_odd {d : ℕ} (hd : Odd d) :
    component _ d unknotOpenIntegral = 0 := by
  rw [unknotOpenIntegral_eq_wheelsElement, WheelingSanity.component_wheelsElement_of_odd ℂ hd]

/-- The term of degree two of `Z(O)` is `1/48` times the wheel with two spokes. -/
theorem component_two_unknotOpenIntegral :
    component _ 2 unknotOpenIntegral = (1 / 48 : ℂ) • wheel ℂ 2 := by
  rw [unknotOpenIntegral_eq_wheelsElement, WheelingSanity.component_two_wheelsElement]

/-- `Z(O)` is not the unit: its term of degree two does not vanish. So the unknot has a
nontrivial Kontsevich integral among open diagrams. -/
theorem unknotOpenIntegral_ne_one : unknotOpenIntegral ≠ 1 := by
  intro h
  have h2 := congrArg (component _ 2) h
  rw [unknotOpenIntegral_eq_wheelsElement, component_one, if_neg (by decide)] at h2
  exact WheelingSanity.component_two_wheelsElement_ne_zero ℂ h2

/-- The symmetrization of `Z(O)` has no term of degree one: the circle with one chord, which
records the framing, does not occur. -/
theorem component_one_completedSymmetrization_unknotOpenIntegral :
    component _ 1 (completedSymmetrization ℂ unknotOpenIntegral) = 0 := by
  rw [completedSymmetrization_unknotOpenIntegral hump Invariance.isMorse_hump
      (Knot.Link.IsotopicB.symm Invariance.unknot_isotopic_hump),
    ChordSpaceSanity.component_one_ofCompletedChordSpace_finalFramedIntegral]
  simp

/-- The term of degree two of the symmetrization of `Z(O)` is `1/24` times the difference of
the closed diagram with two chords side by side and the one with two crossing chords. -/
theorem component_two_completedSymmetrization_unknotOpenIntegral :
    component _ 2 (completedSymmetrization ℂ unknotOpenIntegral)
      = (1 / 24 : ℂ) •
        (TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.parallelChords
          - TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.crossedChords) := by
  rw [completedSymmetrization_unknotOpenIntegral hump Invariance.isMorse_hump
      (Knot.Link.IsotopicB.symm Invariance.unknot_isotopic_hump)]
  exact ChordSpaceSanity.component_two_ofCompletedChordSpace_finalFramedIntegral_hump.1

/-! ### Link with the Kontsevich integral of the unknot -/

/-- The symmetrization of `Z(O)` is the Kontsevich integral of the unknot `I(O) = Z(H)⁻¹` of
the library, a series of unframed chord diagrams, regarded as a series of chord diagrams by the
section that the deframing operator induces and read as a series of closed diagrams. -/
theorem completedSymmetrization_unknotOpenIntegral_eq_unknotIntegral :
    completedSymmetrization ℂ unknotOpenIntegral
      = ofCompletedChordSpace ℂ (framedIntegral.toFramed unknotIntegral) := by
  rw [completedSymmetrization_unknotOpenIntegral hump Invariance.isMorse_hump
      (Knot.Link.IsotopicB.symm Invariance.unknot_isotopic_hump),
    finalFramedIntegral_eq_inverse_of_isotopic_unknot hump Invariance.isMorse_hump
      (Knot.Link.IsotopicB.symm Invariance.unknot_isotopic_hump),
    unknotIntegral, framedIntegral.toFramed_ringInverse (isUnit_integral hump)]

/-! ### What fails -/

/-- The framing zero is essential: the symmetrization of `Z(O)` is not the final framed
integral of a knot with a framing number other than zero. The term of degree one of the latter
is a nonzero multiple of the circle with one chord. -/
theorem completedSymmetrization_unknotOpenIntegral_ne_of_framing
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (w : Fin 1 → ℤ) (hw : w 0 ≠ 0) :
    completedSymmetrization ℂ unknotOpenIntegral
      ≠ ofCompletedChordSpace ℂ (finalFramedIntegral K w) := by
  intro h
  have h1 := congrArg (component _ 1) h
  rw [component_one_completedSymmetrization_unknotOpenIntegral,
    ChordSpaceSanity.component_one_ofCompletedChordSpace_finalFramedIntegral] at h1
  rcases smul_eq_zero.mp h1.symm with h2 | h2
  · exact hw (by exact_mod_cast (div_eq_zero_iff.mp h2).resolve_right two_ne_zero)
  · exact TangleSpace.of_ne_zero_of_card_eq_zero ℂ _ SmallDiagram.strut rfl h2

/-- The division by the integral of the hump is essential: the symmetrization of `Z(O)` is not
the framed integral of the hump with framing zero, although the hump is an unknot. Their terms
of degree two are opposite and not zero. -/
theorem completedSymmetrization_unknotOpenIntegral_ne_framedIntegral_hump :
    completedSymmetrization ℂ unknotOpenIntegral
      ≠ ofCompletedChordSpace ℂ (framedIntegral hump 0) := by
  intro h
  have h2 := congrArg (component _ 2) h
  rw [component_two_completedSymmetrization_unknotOpenIntegral,
    ChordSpaceSanity.component_ofCompletedChordSpace, FramedSanity.framedIntegral_hump_apply_two,
    map_smul, map_sub, ChordSpaceSanity.ofChordSpace_parallel,
    ChordSpaceSanity.ofChordSpace_cross, ← sub_eq_zero, ← smul_sub] at h2
  have h3 := (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have h4 : (2 : ℂ) •
      (TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.parallelChords
        - TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.crossedChords)
      = 0 := by
    rw [two_smul, ← h3]
    abel
  exact TangleSpace.of_parallelChords_sub_of_crossedChords_ne_zero ℂ
    ((smul_eq_zero.mp h4).resolve_left two_ne_zero)

end UnknotOpenSanity

end Kontsevich
