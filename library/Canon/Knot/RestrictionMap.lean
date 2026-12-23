import Canon.CharacterVariety.SchemeRestriction
import Canon.Knot.RestrictionMorphism

/-!
# The restriction map from the character scheme of a knot complement to that of its boundary

Let `K` be a knot in the 3-sphere.  The boundary of its complement is a torus, and the
inclusion of the boundary induces a homomorphism from the group `ℤ × ℤ` of the torus to the
group of `K`: for a peripheral pair `(μ, ℓ)` of `K`, the classes of the meridian and of the
longitude of the boundary at a base point, it sends `(a, b)` to `μ ^ a * ℓ ^ b`.  Composition
of the representations of the group of `K` in `SL₂(ℂ)` with this homomorphism commutes with
conjugation, and so gives a morphism from the `SL₂(ℂ)`-character scheme of the complement to
that of the boundary torus.

## Main definition

* `Knot.restrictionMap h`: the restriction map `r : X(E_K) → X(∂E_K)` of character schemes.
-/

open scoped Manifold
open Metric

namespace Knot

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {x : K.complement}
  {μ ℓ : FundamentalGroup K.complement x}

/-- The restriction map `r : X(E_K) → X(∂E_K)` of a knot `K` in the 3-sphere: the morphism over
`ℂ` from the `SL₂(ℂ)`-character scheme of the complement of `K` to the character scheme of the
boundary torus that the inclusion of the boundary induces.  The inclusion gives the
homomorphism from the group `ℤ × ℤ` of the torus to the group of `K` that sends `(a, b)` to
`μ ^ a * ℓ ^ b`, for the meridian `μ` and the longitude `ℓ` of the boundary, and the map is the
restriction of the representations of the group of `K` along this homomorphism, passed to the
character schemes.

See more: detcherry-kalfagianni-sikora-small-manifolds p.3
See more: detcherry-kalfagianni-sikora-small-manifolds p.20; detcherry-kalfagianni-sikora-small-manifolds p.3 ; detcherry-kalfagianni-sikora-small-manifolds p.20
Convention: `E_K` is the complement of the knot itself, which has the group of the complement of an open tube, at a base point `x`; the group of the boundary torus is `ℤ × ℤ` on the meridian and the longitude of a peripheral pair `(μ, ℓ)` at `x`; all peripheral pairs at `x` give the same map. -/
noncomputable def restrictionMap (h : IsPeripheralPair K μ ℓ) :
    CharacterVariety.characterScheme (FundamentalGroup K.complement x) ⟶
      CharacterVariety.characterScheme (Multiplicative ℤ × Multiplicative ℤ) :=
  CharacterVariety.characterScheme.map (restrictionMorphism.peripheralHom h)

end Knot
