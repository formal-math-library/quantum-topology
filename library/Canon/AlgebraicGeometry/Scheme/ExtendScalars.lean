import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Comma.Over.Pullback

/-!
# Valued points and extension of scalars of a scheme over a field

Let `F` be a field and let `K` be a commutative `F`-algebra. A scheme over `F` is an object of
Mathlib's category `Over (Spec F)`: a scheme `G` with a structure morphism `G ⟶ Spec F`.

## Main definitions

* `AlgebraicGeometry.Scheme.valuedPoints G K`: the set `G(K)` of `K`-valued points of `G`.
* `AlgebraicGeometry.Scheme.extendScalars F K`: extension of scalars from `F` to `K`, sending `G`
  to the `K`-scheme `G_K`.
-/

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme

/-- Extension of scalars from a field `F` to a commutative `F`-algebra `K`, as a functor from
schemes over `F` to schemes over `K`. It sends `G` to the scheme `G_K`, also written `G ⊗_F K`:
the fibre product `G ×_{Spec F} Spec K`, formed with the structure morphism of `G` and the
morphism `Spec K ⟶ Spec F` of the algebra map, and regarded as a scheme over `Spec K` through its
second projection. A morphism `G ⟶ H` of schemes over `F` is sent to the morphism that it induces
on the fibre products.

See more: deligne-travaux-de-shimura p.4 -/
noncomputable def extendScalars (F K : Type u) [Field F] [CommRing K] [Algebra F K] :
    Over (Spec (.of F)) ⥤ Over (Spec (.of K)) :=
  Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap F K)))

/-- The set `G(K)` of `K`-valued points of a scheme `G` over a field `F`, for a commutative
`F`-algebra `K`: the morphisms of schemes `Spec K ⟶ G` over `Spec F`, where `Spec K` is a scheme
over `F` through the morphism `Spec K ⟶ Spec F` of the algebra map.

See more: deligne-travaux-de-shimura p.4 -/
def valuedPoints {F : Type u} [Field F] (G : Over (Spec (.of F))) (K : Type u) [CommRing K]
    [Algebra F K] : Type u :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F K))) ⟶ G

end AlgebraicGeometry.Scheme
