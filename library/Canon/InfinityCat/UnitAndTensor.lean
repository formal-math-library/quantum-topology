import Canon.InfinityCat.SymmetricMonoidalCategory

/-!
# The unit object and the tensor product of a symmetric monoidal infinity-category

A symmetric monoidal infinity-category is given by a coCartesian fibration over the nerve of
the category of pointed finite sets.  Its unit object and its tensor product are read off from
the functors between the fibres that are associated to two edges of the base: the map from
`{*}` to `{*, 1}` gives an object of the underlying infinity-category, the fibre over
`{*, 1}`, and the map from `{*, 1, 2}` to `{*, 1}` that sends `1` and `2` to `1` gives a
functor of two variables, once the fibre over `{*, 1, 2}` is identified with the product of
two copies of the underlying infinity-category.  Associated functors are determined up to
equivalence only, so both are given as conditions, on an object and on a map.

## Main definitions

* `InfinityCat.SymmetricMonoidalInfinityCategory.IsUnitObject`: an object of the underlying
  infinity-category is a unit object.
* `InfinityCat.SymmetricMonoidalInfinityCategory.IsTensorProduct`: a map from the product of
  two copies of the underlying infinity-category to it is a tensor product.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

namespace SymmetricMonoidalInfinityCategory

/-- An object `x` of the underlying infinity-category of a symmetric monoidal
infinity-category `C` is a *unit object* of `C` if it is the value, at an object of the fibre
over `{*}`, of a functor from that fibre to the underlying infinity-category that is
associated to the edge of the pointed map from `{*}` to `{*, 1}`.  The fibre over `{*}` is
equivalent to a point and associated functors are naturally equivalent, which determines the
unit object up to equivalence.

See more: lurie-ha p.183
See more: lurie-ha p.183
Convention: the unit object is determined up to a contractible space of choices, so it is given as a condition on an object: to be a value of a functor of coCartesian transport along the active map from {*} to {*, 1}; the objects are vertices of the strict fibre over {*, 1}. -/
def IsUnitObject (C : SymmetricMonoidalInfinityCategory.{u})
    (x : (underlying C.proj : SSet.{u}) _⦋0⦌) : Prop :=
  ∃ (F : (fibre C.proj (NFin.pt 0) : SSet.{u}) ⟶ (underlying C.proj : SSet.{u}))
    (z : (fibre C.proj (NFin.pt 0) : SSet.{u}) _⦋0⦌),
    IsAssociatedFunctor C.proj (NFin.fold 0) F ∧ F.app _ z = x

/-- A map `T` from the product of two copies of the underlying infinity-category of a
symmetric monoidal infinity-category `C` to the underlying infinity-category is a *tensor
product* of `C` if there are a functor `F` associated to the edge of the pointed map from
`{*, 1, 2}` to `{*, 1}` that sends `1` and `2` to `1`, and functors `G 0` and `G 1` associated
to the edges `ρ^1` and `ρ^2`, all three from the fibre over `{*, 1, 2}` to the underlying
infinity-category, such that `F` is naturally equivalent to the map with components `G 0` and
`G 1` followed by `T`.  The map with components `G 0` and `G 1` is the equivalence of the
Segal condition, from the fibre over `{*, 1, 2}` to the product, so that `T` is `F`
transported along this equivalence, up to natural equivalence.

See more: lurie-ha p.183
See more: lurie-ha p.183
Convention: the tensor product is determined up to a contractible space of choices, so it is given as a condition on a map from the product: composed with the Segal equivalence from the fibre over {*, 1, 2}, it is naturally equivalent to a functor of coCartesian transport along the active map to {*, 1}. -/
def IsTensorProduct (C : SymmetricMonoidalInfinityCategory.{u})
    (T : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶
      (underlying C.proj : SSet.{u})) : Prop :=
  ∃ (F : (fibre C.proj (NFin.pt 2) : SSet.{u}) ⟶ (underlying C.proj : SSet.{u}))
    (G : Fin 2 → ((fibre C.proj (NFin.pt 2) : SSet.{u}) ⟶ (underlying C.proj : SSet.{u}))),
    IsAssociatedFunctor C.proj (NFin.fold 2) F ∧
      (∀ i, IsAssociatedFunctor C.proj (NFin.rho 2 i) (G i)) ∧
        AreNaturallyEquivalent F (lift (G 0) (G 1) ≫ T)

end SymmetricMonoidalInfinityCategory

end InfinityCat
