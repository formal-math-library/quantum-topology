import Canon.CharacterVariety.CharacterScheme
import Canon.CharacterVariety.PeripheralIdeal
import Canon.Lemmas.AlgebraicGeometry.SpecOver

/-!
# The restriction map of `SL₂(ℂ)`-character schemes

A homomorphism of groups `i : P →* G`, such as the homomorphism of fundamental groups given by
the inclusion of the boundary torus of a knot complement, restricts the representations of `G`
in `SL₂(ℂ)` to representations of `P` by composition.  The restriction commutes with
conjugation, and passes to the character schemes: it is the morphism over `ℂ` from the
character scheme of `G` to that of `P` whose homomorphism of coordinate rings is the
homomorphism of affine character rings induced by restriction.

## Main definition

* `CharacterVariety.characterScheme.map i`: the restriction map of character schemes
  along `i`; the restriction map of a knot, `Knot.restrictionMap`, is the case of the
  homomorphism of a peripheral pair.
-/

namespace CharacterVariety

open AlgebraicGeometry CategoryTheory

/-- The restriction map `r : X(G) → X(P)` of `SL₂(ℂ)`-character schemes induced by a
homomorphism `i : P →* G`: the morphism over `ℂ` from the character scheme of `G` to the
character scheme of `P` whose homomorphism of coordinate rings is
`peripheralIdeal.restrictionHom i`, the homomorphism of universal character rings that
composition of the representations with `i` induces on the elements fixed by conjugation. -/
noncomputable def characterScheme.map {P G : Type} [Group P] [Group G] (i : P →* G) :
    characterScheme G ⟶ characterScheme P :=
  SpecOver.homOfAlgHom (peripheralIdeal.restrictionHom i)

end CharacterVariety
