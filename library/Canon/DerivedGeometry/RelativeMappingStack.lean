import Canon.DerivedGeometry.FibreProductMap
import Canon.DerivedGeometry.MappingStack

/-!
# Mapping stacks and loop stacks over a base

For a prestack `X` over `S`, for example over the spectrum of a derived ring, the mapping stack
out of a space `K` consists of the maps from `K` to `X` whose composites with the map to `S` are
constant, and the loop stack is the self-intersection of the diagonal over `S`.

## Main definitions

* `DerivedGeometry.Prestack.mappingStackOver K π`: the mapping stack over the base, with its
  structure map `mappingStackOver.proj`.
* `DerivedGeometry.Prestack.loopStackOver π`: the loop stack over the base, with its structure map
  `loopStackOver.proj`.
-/

universe u

open CategoryTheory Simplicial

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- The map of a prestack to its mapping stack that takes a point to the constant map at it. -/
def mappingStack.const (K : SSet.{u + 1}) (S : Prestack k) : S ⟶ mappingStack K S :=
  ObjectProperty.homMk (InfinityCat.fibrewisePower.const K S.obj)

variable {X S : Prestack k}

/-- The *mapping stack over `S`* out of a space `K` into `π : X ⟶ S`: the fibre product of the
mapping stack `X^K` with `S` over `S^K`, along composition with `π` and the constant maps.

See more: ben-zvi-francis-nadler-integral-transforms p.15 ; ben-zvi-francis-nadler-integral-transforms p.33
Convention: stacks over a derived base are prestacks over a commutative ring with a map to the base; the fibre product is formed by fibrewise paths, so a point is a map from K to X with a path from its composite with π to a constant map. -/
def mappingStackOver (K : SSet.{u + 1}) (π : X ⟶ S) : Prestack k :=
  fibreProduct (mappingStack.map K π) (mappingStack.const K S)

/-- The structure map of the mapping stack over `S`.

See more: ben-zvi-francis-nadler-integral-transforms p.15
Convention: it is the projection of the fibre product to the base. -/
def mappingStackOver.proj (K : SSet.{u + 1}) (π : X ⟶ S) : mappingStackOver K π ⟶ S :=
  fibreProduct.snd _ _

/-- The diagonal `X ⟶ X ×_S X`. -/
def diagonalOver (π : X ⟶ S) : X ⟶ fibreProduct π π :=
  fibreProduct.lift (𝟙 X) (𝟙 X) rfl

/-- The *loop stack over `S`*, `LX = X ×_{X ×_S X} X`: the self-intersection of the diagonal.

See more: ben-zvi-francis-nadler-integral-transforms p.15 ; ben-zvi-francis-nadler-integral-transforms p.6
Convention: stacks over a derived base are prestacks over a commutative ring with a map to the base; fibre products are formed by fibrewise paths. -/
def loopStackOver (π : X ⟶ S) : Prestack k :=
  fibreProduct (diagonalOver π) (diagonalOver π)

/-- The structure map of the loop stack over `S`: the base point of a loop, followed by `π`.

See more: ben-zvi-francis-nadler-integral-transforms p.6
Convention: the base point is read by the first projection of the self-intersection, to which the second is equivalent. -/
def loopStackOver.proj (π : X ⟶ S) : loopStackOver π ⟶ S :=
  fibreProduct.fst _ _ ≫ π

end DerivedGeometry.Prestack
