import Canon.CharacterVariety.ReducedVariety
import Canon.CharacterVariety.PeripheralIdeal
import Canon.Lemmas.AlgebraicGeometry.SpecOver
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The restriction morphism of `SL₂(ℂ)`-character varieties

A homomorphism of groups `i : P →* G`, such as the homomorphism from the fundamental group of
the torus to a knot group given by the inclusion of the boundary of the knot complement, induces
a morphism from the character variety of `G` to that of `P`: on the points it sends the
character of a representation `ρ` to the character of `ρ ∘ i`.  The character varieties are
the reduced schemes under the character schemes, and the homomorphism of their coordinate rings
is the homomorphism of affine character rings induced by restriction, taken modulo the
nilpotent elements.

## Main definition

* `CharacterVariety.reducedCharacterVariety.map i`: the restriction morphism of character
  varieties along `i`; the restriction morphism of a knot, `Knot.restrictionMorphism`, is the
  case of the homomorphism of a peripheral pair.
-/

namespace CharacterVariety

open AlgebraicGeometry CategoryTheory

/-- The restriction morphism `r : X(G) → X(P)` of `SL₂(ℂ)`-character varieties induced by a
homomorphism `i : P →* G`: the morphism over `ℂ` between the reduced character varieties whose
homomorphism of coordinate rings is the homomorphism `peripheralIdeal.restrictionHom i` of
universal character rings, induced by composition of the representations with `i`, taken modulo
the nilradicals; it sends the character of a representation `ρ` to the character of `ρ ∘ i`. -/
noncomputable def reducedCharacterVariety.map {P G : Type} [Group P] [Group G] (i : P →* G) :
    reducedCharacterVariety G ⟶ reducedCharacterVariety P :=
  SpecOver.homOfAlgHom
    (Ideal.quotientMapₐ (nilradical (CharRing ℂ G)) (peripheralIdeal.restrictionHom i)
      fun _ hx => (mem_nilradical.1 hx).map (peripheralIdeal.restrictionHom i))

end CharacterVariety
