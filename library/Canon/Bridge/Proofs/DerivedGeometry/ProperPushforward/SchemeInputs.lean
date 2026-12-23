import Canon.Bridge.Proofs.DerivedGeometry.BaseChange.PerfectStacks
import Canon.Bridge.Proofs.DerivedGeometry.ProperPushforward.SchemeArtin
import Canon.DerivedGeometry.SchemeAlmostFiniteType

/-!
# Adjunctions and base change of sheaves on schemes almost of finite type

The inputs on quasi-coherent sheaves of proper pushforward that follow from base change for
perfect Artin stacks, schemes almost of finite type being such: pullback has a right adjoint, which
preserves small colimits, and base change holds along every map (Gaitsgory–Rozenblyum, *A study in
derived algebraic geometry* I.3, Proposition 2.2.2).

## Main results

* `DerivedGeometry.Prestack.exists_adjunction_underlyingPullback_of_schemes`: pushforward.
* `DerivedGeometry.Prestack.preservesSmallColimits_of_schemes`: it preserves small colimits.
* `DerivedGeometry.Prestack.isExchangeEquivalence_of_schemes`: base change.
-/

universe u

open CategoryTheory Simplicial

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {X Y Y' : Prestack k} (f : X ⟶ Y)
  (hX : IsSchemeAlmostFiniteType X) (hY : IsSchemeAlmostFiniteType Y)

include hX hY in
/-- **Pushforward of sheaves** along a map of schemes almost of finite type: pullback has a right
adjoint. -/
theorem exists_adjunction_underlyingPullback_of_schemes
    (hX₀ : SSet.Quasicategory (QCoh X : SSet.{u + 1}))
    (hY₀ : SSet.Quasicategory (QCoh Y : SSet.{u + 1})) :
    ∃ fqc, Nonempty (InfinityCat.Adjunction (C := (⟨_, hY₀⟩ : SSet.QCat.{u + 1}))
      (D := ⟨_, hX₀⟩) (ObjectProperty.homMk (underlyingPullback f)) fqc) := by
  have := quasicategory_dgAlgebra k
  exact exists_adjunction_underlyingPullback (isCoCartesianFamily_moduleFamilyProj k)
    exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
    exists_adjunction_baseChange f hX₀ hY₀ hX.isPerfectArtinStack hY.isPerfectArtinStack

variable {f} {hX₀ : SSet.Quasicategory (QCoh X : SSet.{u + 1})}
  {hY₀ : SSet.Quasicategory (QCoh Y : SSet.{u + 1})}
  {fqc : (⟨_, hX₀⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hY₀⟩}
  (adjf : InfinityCat.Adjunction (ObjectProperty.homMk (underlyingPullback f)) fqc)

include hX hY adjf

/-- Pushforward along a map of schemes almost of finite type preserves small colimits. -/
theorem preservesSmallColimits_of_schemes : SSet.PreservesSmallColimits.{u} fqc.hom := by
  have := quasicategory_dgAlgebra k
  exact preservesSmallColimits_of_adjunction (isCoCartesianFamily_moduleFamilyProj k)
    exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
    exists_adjunction_baseChange f _ _ adjf hX.isPerfectArtinStack hY.isPerfectArtinStack

/-- **Base change of sheaves** along any map, for a map of schemes almost of finite type. -/
theorem isExchangeEquivalence_of_schemes (g : Y' ⟶ Y)
    {hY' : SSet.Quasicategory (QCoh Y' : SSet.{u + 1})}
    {hP : SSet.Quasicategory (QCoh (fibreProduct g f) : SSet.{u + 1})}
    {pqc : (⟨_, hP⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hY'⟩}
    (adjp : InfinityCat.Adjunction
      (ObjectProperty.homMk (underlyingPullback (fibreProduct.fst g f))) pqc) :
    InfinityCat.IsExchangeEquivalence adjf adjp (ObjectProperty.homMk (underlyingPullback g))
      (ObjectProperty.homMk (underlyingPullback (fibreProduct.snd g f)))
      (fibreProduct.pullbackTransformation g f) := by
  have := quasicategory_dgAlgebra k
  exact isExchangeEquivalence_of_isPerfectArtinStack (isCoCartesianFamily_moduleFamilyProj k) f
    hX.isPerfectArtinStack hY.isPerfectArtinStack g adjf adjp

end DerivedGeometry.Prestack
