import Canon.TensorCat.DeligneTensor

/-!
# Uniqueness of factorisations through a Deligne tensor product

A right exact linear functor out of a Deligne tensor product is determined up to isomorphism by
its composite with the universal functor of two variables.
-/

open CategoryTheory TensorCat

universe w v u

namespace Export

variable {k : Type w} [Field k]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  {L : Type u} [Category.{v} L] [Abelian L] [Linear k L]

/-- Right exact linear functors out of a Deligne tensor product with isomorphic composites with
the universal functor of two variables are isomorphic. -/
theorem nonempty_iso_of_deligne_comp_iso {p : M ⥤ N ⥤ P} (hp : IsDeligneTensorProduct k p)
    {G G' : P ⥤ L} (hG : IsRightExactLinear k G) (hG' : IsRightExactLinear k G')
    (e : p ⋙ (Functor.whiskeringRight N P L).obj G ≅ p ⋙ (Functor.whiskeringRight N P L).obj G') :
    Nonempty (G ≅ G') := by
  have := hp.isEquivalence L
  let Φ := postcompBilinear k L p hp.isRightExactBilinear
  exact ⟨(rightExactLinear k P L).ι.mapIso
    (Φ.preimageIso (X := ⟨G, hG⟩) (Y := ⟨G', hG'⟩) (ObjectProperty.isoMk _ e))⟩

end Export
