import Canon.DerivedGeometry.ArtinStack
import Canon.DerivedGeometry.LocallyAlmostFiniteType
import Canon.DerivedGeometry.PrestackFibreProduct
import Canon.DerivedGeometry.SchematicMap
import Canon.DerivedGeometry.SmoothStack
import Canon.InfinityCat.EquivalentOver

/-!
# Global complete intersection stacks

A stack is presented as a global complete intersection when it is the derived zero locus, in a
smooth stack `U`, of a section of a smooth schematic map `V ⟶ X` of stacks with `X` smooth.

## Main definitions

* `ComplementaryLemmas.DerivedScheme.IsCompleteIntersection π s g t`: the presentations.
-/

universe u

open CategoryTheory Simplicial DerivedGeometry DerivedGeometry.Prestack

namespace ComplementaryLemmas.DerivedScheme

variable {k : Type u} [CommRing k]

/-- The stack `Z` is *presented as a global complete intersection* by a smooth schematic map
`π : V ⟶ X` with a section `s`, a map `g : U ⟶ V` and a map `t` from `Z`, where `X` and `U` are
smooth stacks, if `t` identifies `Z` with the derived fibre product `X ×_V U`, the locus in `U`
where `g` takes values in the section.  All three stacks are quasi-compact Artin stacks with affine
diagonal, almost of finite type.

See more: arinkin-gaitsgory-singular-support p.86 ; arinkin-gaitsgory-singular-support p.85
Convention: quasi-compact is an atlas by one affine; the fibre product is that of functors to spaces, so the equations need not be regular; `s` is a section up to equivalence over algebras; `Z` is an Artin stack as it is equivalent to the fibre product. -/
structure IsCompleteIntersection {X U V Z : Prestack k} (π : V ⟶ X) (s : X ⟶ V) (g : U ⟶ V)
    (t : Z ⟶ fibreProduct s g) : Prop where
  isArtinStack : ∀ Y : Prestack k, Y = X ∨ Y = U ∨ Y = V → IsArtinStack Y ∧
    IsLocallyAlmostOfFiniteType Y ∧ ∃ u : PUnit.{u + 2} → Y.points _⦋0⦌, IsSmoothAtlas Y u
  isSmoothStack_base : IsSmoothStack X
  isSmoothStack_ambient : IsSmoothStack U
  isSmoothSchematic : IsSmoothSchematic π
  isSection : InfinityCat.AreNaturallyEquivalentOver X.proj (Hom.points (s ≫ π)) (𝟙 X.points)
  isEquivalence : InfinityCat.IsEquivalence (Hom.points t)

end ComplementaryLemmas.DerivedScheme
