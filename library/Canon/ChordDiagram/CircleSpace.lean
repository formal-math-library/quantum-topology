/-
The graded space of chord diagrams on a circle modulo the four-term relations.
-/
import Canon.ChordDiagram.Space

/-!
# The graded space of chord diagrams on a circle

The chord diagrams on one oriented circle, with any number of chords, span a free module. Its
quotient by the four-term relations is the space `𝒜ᶜ` of chord diagrams. A four-term relation
involves diagrams with the same number of chords, so `𝒜ᶜ` is graded by the number of chords: it
is the direct sum of the parts `𝒜ᶜ_m` spanned by the classes of the diagrams with `m` chords.

## Main definitions

* `ChordDiagram.CircleSpace F`: the space `𝒜ᶜ` over `F`.
* `ChordDiagram.CircleSpace.of F D`: the class of the chord diagram `D`.
* `ChordDiagram.CircleSpace.degree F m`: the part `𝒜ᶜ_m` of degree `m`.
-/

noncomputable section

namespace ChordDiagram

/-- The space `𝒜ᶜ` of chord diagrams modulo the four-term relations, with coefficients in `F`:
the free module on the set of all chord diagrams on one oriented circle, of all numbers of
chords, divided by the submodule spanned by all four-term combinations of such diagrams. It is
the space `ChordDiagram.Space F 1` of chord diagrams on one circle; its grading by the number of
chords is given by the parts `ChordDiagram.CircleSpace.degree F m`.

See more: bar-natan-vassiliev-invariants p.6
See more: bar-natan-vassiliev-invariants p.6
Convention: the coefficients are any commutative ring, a field in the source; chord diagrams on the circle are those of `ChordDiagram.OnCircles 1` and the four-term combinations those of `ChordDiagram.fourTerm`. -/
abbrev CircleSpace (F : Type*) [CommRing F] : Type _ :=
  Space F 1

/-- The class in the space `𝒜ᶜ` of a chord diagram on the circle. -/
def CircleSpace.of (F : Type*) [CommRing F] (D : OnCircles 1) : CircleSpace F :=
  Space.of F D

/-- The part `𝒜ᶜ_m` of degree `m` of the graded space `𝒜ᶜ` of chord diagrams: the image in `𝒜ᶜ`
of the span of the chord diagrams with `m` chords, that is, the submodule spanned by the classes
of these diagrams. The space `𝒜ᶜ` is the direct sum of these parts.

See more: bar-natan-vassiliev-invariants p.6 -/
def CircleSpace.degree (F : Type*) [CommRing F] (m : ℕ) : Submodule F (CircleSpace F) :=
  Submodule.span F (CircleSpace.of F '' {D | D.order = m})

end ChordDiagram

end
