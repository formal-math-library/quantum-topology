import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.CategoryTheory.Category.Basic

/-!
# The category `I`

Its objects are Euclidean spaces of any finite dimension; a morphism is a norm-preserving
bijective real-linear map. Morphism spaces get the operator-norm topology, so that the
endomorphisms of `ℝⁿ` are the orthogonal group as a space.

## Main definitions

* `LinearIsometryEquivCat`: the objects of `I`.
* `LinearIsometryEquivCat.category`: the morphisms and their composition.
* `LinearIsometryEquivCat.homTopologicalSpace`: the topology on the morphisms.
-/

open CategoryTheory

universe u

noncomputable section

/-- An object of the category `I`: a finite-dimensional real inner product space. The morphisms,
composition and identities are `LinearIsometryEquivCat.category`; the topology of the morphism
spaces is `LinearIsometryEquivCat.homTopologicalSpace`.

See more: standard textbooks
Convention: this structure is the type of objects of the category `I`; its linear isometric isomorphisms with composition are the instance `LinearIsometryEquivCat.category` and their topology is `LinearIsometryEquivCat.homTopologicalSpace`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.4.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §3, unnumbered (p. 8).
Catalogue: ht-def-category-i-of-finite-dimensional-real-inner-product-spaces-a. -/
structure LinearIsometryEquivCat : Type (u + 1) where
  /-- The underlying type of the inner product space. -/
  carrier : Type u
  [normedAddCommGroup : NormedAddCommGroup carrier]
  [innerProductSpace : InnerProductSpace ℝ carrier]
  [finiteDimensional : FiniteDimensional ℝ carrier]

namespace LinearIsometryEquivCat

instance (V : LinearIsometryEquivCat.{u}) : NormedAddCommGroup V.carrier := V.normedAddCommGroup

instance (V : LinearIsometryEquivCat.{u}) : InnerProductSpace ℝ V.carrier := V.innerProductSpace

instance (V : LinearIsometryEquivCat.{u}) : FiniteDimensional ℝ V.carrier := V.finiteDimensional

/-- Morphisms of `I` are linear isometric isomorphisms, composed as maps (`f ≫ g = g ∘ f`);
their topology is `LinearIsometryEquivCat.homTopologicalSpace`.

See more: standard textbooks
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.4.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §3, unnumbered (p. 8).
Catalogue: ht-def-category-i-of-finite-dimensional-real-inner-product-spaces-a. -/
instance category : Category LinearIsometryEquivCat.{u} where
  Hom V W := V.carrier ≃ₗᵢ[ℝ] W.carrier
  id V := LinearIsometryEquiv.refl ℝ V.carrier
  comp f g := f.trans g
  id_comp _ := LinearIsometryEquiv.ext fun _ => rfl
  comp_id _ := LinearIsometryEquiv.ext fun _ => rfl
  assoc _ _ _ := LinearIsometryEquiv.ext fun _ => rfl

/-- The topology of `I(V, W)`: induced from the operator-norm topology of `V →L[ℝ] W` along
`e ↦ e`, so that `I(ℝⁿ, ℝⁿ)` is the space `O(n)`. These are the morphism spaces of
`LinearIsometryEquivCat.category`.

See more: standard textbooks
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Example 4.4.
Catalogue: ht-def-category-i-of-finite-dimensional-real-inner-product-spaces-a. -/
instance homTopologicalSpace (V W : LinearIsometryEquivCat.{u}) : TopologicalSpace (V ⟶ W) :=
  TopologicalSpace.induced
    (fun e : V.carrier ≃ₗᵢ[ℝ] W.carrier => (e.toContinuousLinearEquiv : V.carrier →L[ℝ] W.carrier))
    inferInstance

end LinearIsometryEquivCat

end
