import Canon.CharacterVariety.CharRing
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.Analysis.Complex.Basic
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# The `SL₂(ℂ)`-character scheme of a group

The homomorphisms from a group `Γ` to `SL₂` are the points of an affine scheme over `ℂ`, the
spectrum of the universal representation ring `RepRing ℂ Γ`, on which `SL₂` acts by conjugation.
The quotient of this scheme by conjugation, in the sense of geometric invariant theory, is the
spectrum of the ring of invariants, the universal character ring `CharRing ℂ Γ`.  It is a scheme
over `ℂ` which need not be reduced.

## Main definition

* `CharacterVariety.characterScheme Γ`: the `SL₂(ℂ)`-character scheme of `Γ`, a scheme over
  `Spec ℂ`.
-/

namespace CharacterVariety

open AlgebraicGeometry CategoryTheory

/-- The `SL₂(ℂ)`-character scheme `X(Γ)` of a group `Γ`, as a scheme over `ℂ`: the spectrum of
the universal character ring `CharRing ℂ Γ`, with the structure morphism to `Spec ℂ` that the
algebra structure of this ring gives.  The ring `CharRing ℂ Γ` is the ring of the elements fixed
by conjugation in the universal representation ring `RepRing ℂ Γ`, whose spectrum is the scheme
of the homomorphisms from `Γ` to `SL₂`; no nilpotent element is divided out, and this ring is the
ring of functions on the whole of `X(Γ)`.

See more: detcherry-kalfagianni-sikora-small-manifolds p.2; detcherry-kalfagianni-sikora-small-manifolds p.2
Convention: the source takes for `Γ` the fundamental group of a connected manifold; here `Γ` is any group, in the universe of `ℂ`. -/
noncomputable def characterScheme (Γ : Type) [Group Γ] : Over (Spec (CommRingCat.of ℂ)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ (CharRing ℂ Γ))))

end CharacterVariety
