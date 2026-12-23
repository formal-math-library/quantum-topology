import Canon.CharacterVariety.CharRing
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# The `SL₂(ℂ)`-character variety as the reduced scheme under the character scheme

The `SL₂(ℂ)`-character scheme of a group `Γ` is the spectrum of the universal character ring
`CharRing ℂ Γ`, the ring of functions of the quotient of the representations by conjugation in
the sense of geometric invariant theory; it need not be reduced.  The character variety is the
reduced scheme underlying it: its coordinate ring is the universal character ring divided by its
nilradical, and its points over `ℂ` are the characters of the representations in `SL₂(ℂ)`.

## Main definition

* `CharacterVariety.reducedCharacterVariety Γ`: the character variety, a scheme over `Spec ℂ`.
-/

namespace CharacterVariety

open AlgebraicGeometry CategoryTheory

/-- The `SL₂(ℂ)`-character variety `X(M)` of a group `Γ`, as a scheme over `ℂ`: the reduced
algebraic set underlying the character scheme, that is, the spectrum of the quotient
`ℂ[𝒳]/√0` of the universal character ring `ℂ[𝒳] = CharRing ℂ Γ`, the coordinate ring of the
character scheme, by its nilradical `√0`, the ideal of its nilpotent elements, with the
structure morphism to `Spec ℂ` that the algebra structure of this ring gives.

See more: detcherry-kalfagianni-sikora-small-manifolds p.2
See more: bullock-characters p.3; detcherry-kalfagianni-sikora-small-manifolds p.2 ; bullock-characters p.3
Convention: the source takes for `Γ` the fundamental group of a connected manifold `M`; here `Γ` is any group, in the universe of `ℂ`; the algebraic set is given as a reduced affine scheme over `ℂ`, whose points over `ℂ` are the characters. -/
noncomputable def reducedCharacterVariety (Γ : Type) [Group Γ] : Over (Spec (CommRingCat.of ℂ)) :=
  Over.mk (Spec.map (CommRingCat.ofHom
    (algebraMap ℂ (CharRing ℂ Γ ⧸ nilradical (CharRing ℂ Γ)))))

end CharacterVariety
