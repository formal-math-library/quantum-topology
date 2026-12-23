import Canon.CharacterVariety.CharRing
import Canon.Lemmas.CharacterVariety.CharRingFunctorial
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Ideal.Maps

/-!
# The kernel of the map of character rings induced by restriction

A homomorphism of groups `i : P →* G`, such as the inclusion of the peripheral subgroup of a
knot group, restricts the representations of `G` in `SL₂(ℂ)` to representations of `P`.  Dually
it maps the affine character ring of `P`, the universal character ring `CharRing ℂ P`, to that
of `G`.  The kernel of this map is an ideal of the affine character ring of `P`; for the
boundary torus of a knot exterior it is the ideal `I(K)` that determines the `A`-polynomial.

## Main definitions

* `CharacterVariety.peripheralIdeal.restrictionHom i`: the homomorphism of affine character
  rings induced by the restriction of representations.
* `CharacterVariety.peripheralIdeal i`: its kernel.
-/

namespace CharacterVariety

variable {P G : Type*} [Group P] [Group G]

/-- The homomorphism `r̂ : χ(P) → χ(G)` of affine character rings induced by restriction along
`i : P →* G`, where the affine character ring `χ` is the universal character ring
`CharRing ℂ`, the ring of the elements of the universal representation ring that conjugation
fixes: an element of `χ(P)` is evaluated at the restriction `γ ↦ U (i γ)` to `P` of the
universal representation `U` of `G`, and its value is again fixed by conjugation. -/
noncomputable def peripheralIdeal.restrictionHom (i : P →* G) :
    CharRing ℂ P →ₐ[ℂ] CharRing ℂ G :=
  ((RepRing.liftHom ((RepRing.univRep ℂ G).comp i)).comp (CharRing ℂ P).val).codRestrict
    (CharRing ℂ G) fun x => CharRing.map_mem ℂ _ x.2

/-- The ideal `I(K)` of the affine character ring `χ(P)`: the kernel of the homomorphism
`r̂ : χ(P) → χ(G)` induced by restriction along `i : P →* G`.

See more: frohman-gelca-lofaro-a-polynomial p.5; frohman-gelca-lofaro-a-polynomial p.5 ; frohman-gelca-lofaro-a-polynomial p.3
Convention: here `i` is any homomorphism of groups; the source's is the one from the group of the boundary torus of the exterior of a knot `K` to the knot group. The affine character ring is the ring of invariants of the universal representation ring, nilpotent elements included. -/
noncomputable def peripheralIdeal (i : P →* G) : Ideal (CharRing ℂ P) :=
  RingHom.ker (peripheralIdeal.restrictionHom i)

end CharacterVariety
