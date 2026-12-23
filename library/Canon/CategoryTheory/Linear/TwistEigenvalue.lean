import Canon.TensorCat.Ribbon
import Mathlib.Algebra.Field.Defs
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Logic.Equiv.Defs

/-!
# The twist eigenvalue of a simple object of a linear ribbon category

A ribbon category is a braided monoidal category with duals and a ribbon structure `θ`, an
automorphism of the identity functor with `TensorCat.IsRibbon θ`. When the category is linear
over a field `F`, an object `X` is simple, in the sense used here, when `c ↦ c • 𝟙 X` is a
bijection from `F` onto the endomorphisms of `X`. The twist acts on such an object by a scalar,
its twist eigenvalue.
-/

namespace CategoryTheory

universe w v u

variable (F : Type w) [Field F] {C : Type u} [Category.{v} C] [Preadditive C] [Linear F C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- The twist eigenvalue `ω_X` of a simple object `X` of an `F`-linear ribbon category `C`: the
scalar of `F` with `θ_X = ω_X • 𝟙 X`, where `θ` is the twist. The ribbon category is a braided
monoidal category with duals whose morphisms form `F`-vector spaces, together with a ribbon
structure `θ`, an automorphism of the identity functor with `TensorCat.IsRibbon θ`. Simple means
that the endomorphisms of `X` are the line spanned by `𝟙 X`, stated as `hX`: the map
`c ↦ c • 𝟙 X` from `F` is a bijection, so that `𝟙 X ≠ 0` and `ω_X` is the preimage of `θ_X`.
See more: muger-structure-modular-categories p.4 -/
noncomputable def simpleTwistEigenvalue (θ : {θ : 𝟭 C ≅ 𝟭 C // TensorCat.IsRibbon θ}) (X : C)
    (hX : Function.Bijective fun c : F => c • 𝟙 X) : F :=
  (Equiv.ofBijective _ hX).symm (θ.1.hom.app X)

end CategoryTheory
