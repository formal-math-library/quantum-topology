import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.PerfectStacks
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransform.Mates

/-!
# Base change for the square over the base of a fibre product

For maps of perfect Artin stacks `f : X ⟶ V` and `g : U ⟶ V` over a field of characteristic zero,
the square over `V` formed by the fibre product and the path replacement of `g` has invertible
exchange maps along `f` on the entries (Ben-Zvi, Francis and Nadler, proof of Theorem 4.14).

## Main results

* `DerivedGeometry.Prestack.fibreProduct.isIso_exchangeMap_toPathReplacement_of_perfect`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators

namespace DerivedGeometry.Prestack.fibreProduct

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k))
  {X U V : Prestack k} (f : X ⟶ V) (g : U ⟶ V)

include hq in
/-- **Base change of `f` along the projection of the path replacement.** -/
theorem isIso_exchangeMap_toPathReplacement_of_perfect (hX : IsPerfectArtinStack X)
    (hV : IsPerfectArtinStack V)
    {f'} (adjf : entryColours (D := qcohMonoidal hq X) (monoidalPullback_proj f) ⊣ f')
    {p'} (adjp : colourPullback hq (toPathReplacement f g) ⊣ p')
    (h : entryColours (D := qcohMonoidal hq (pathReplacement g))
          (monoidalPullback_proj (pathReplacement.proj g)) ⋙
        colourPullback hq (toPathReplacement f g) =
      entryColours (D := qcohMonoidal hq X) (monoidalPullback_proj f) ⋙
        colourPullback hq (fst f g)) (A) :
    IsIso (Adjunction.exchangeMap adjf adjp (eqToHom h) A) := by
  have hpres := exists_isPresentable_moduleCategory (k := k)
  have hadj := exists_adjunction_baseChange (k := k)
  obtain ⟨G, ⟨adj⟩⟩ := exists_adjunction_underlyingPullback hq hpres
    isStableCategory_moduleCategory hadj f hX.2.1.1 hV.2.1.1 hX hV
  obtain ⟨G', ⟨adj'⟩⟩ := exists_adjunction_fibreProduct hq f hX hV (pathReplacement.proj g)
    (underlyingQCat (qcohMonoidal hq (fibreProduct (pathReplacement.proj g) f))).property
    (underlyingQCat (qcohMonoidal hq (pathReplacement g))).property
  exact isIso_exchangeMap_entryColours_toPathReplacement hq f g adj adj'
    (isExchangeEquivalence_of_isPerfectArtinStack hq f hX hV _ adj adj') adjf adjp h A

end DerivedGeometry.Prestack.fibreProduct
