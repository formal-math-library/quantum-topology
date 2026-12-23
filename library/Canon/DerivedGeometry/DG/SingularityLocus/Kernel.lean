import Canon.DerivedGeometry.DG.SingularityLocus

/-!
# The kernel of the singular codifferential

A map `φ : R ⟶ R'` of semifree algebras is a map `f : Z' → Z` of affine dg schemes.  A point of
`Sing(Z)_{Z'}` is a point of `Z'` with a functional on `H¹(f*T(Z))`; the singular codifferential
`Sing(f) : Sing(Z)_{Z'} → Sing(Z')` restricts the functional to `H¹(T(Z'))`.

## Main definitions

* `DerivedGeometry.DG.AnnihilatesImage φ x`: the point `x` is in the kernel of `Sing(f)`.
-/

universe u

open CategoryTheory

namespace DerivedGeometry.DG

/-- A point `x` of `Sing(Z)_{Z'}` *annihilates the image* of `H¹(T(Z'))` in `H¹(f*T(Z))` if it lies
in the kernel `ker(Sing(f))` of the singular codifferential of the map `f : Z' → Z` that `φ` gives,
the preimage of the zero section of `Sing(Z')`.

See more: arinkin-gaitsgory-singular-support p.21
See more: arinkin-gaitsgory-singular-support p.62
Convention: defined for every map φ of semifree algebras; in the source both are quasi-smooth. k is any commutative ring, where the source has an algebraically closed field of characteristic zero. -/
def AnnihilatesImage {k : Type u} [CommRing k] {R R' : CommDGAlgCat.{u} k} [Fact (IsSemifree R)]
    [Fact (IsSemifree R')] (φ : R ⟶ R') (x : PrimeSpectrum (SingularityRingAlong φ)) : Prop :=
  PrimeSpectrum.comap (singularCodifferential φ).toRingHom x ∈ zeroSectionLocus R'

end DerivedGeometry.DG
