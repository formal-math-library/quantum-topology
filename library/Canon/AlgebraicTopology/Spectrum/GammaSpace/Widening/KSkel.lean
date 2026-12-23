import Canon.AlgebraicTopology.Spectrum.GammaSpace.KSpace
import Canon.AlgebraicTopology.Spectrum.GammaSpace.Widening.Agreement

universe u

open CategoryTheory

noncomputable section

open FinBasedSet

/-- Reduced functors on the skeleton `Skel` whose every value is a k-space (Mathlib's
`CompactlyGeneratedSpace`), a skeletal version of Γ-k-spaces.
Ours, not printed: `Skel` has the objects `plus n = Option (Fin n)` based at `none` for the
printed `n₊ = {0, 1, …, n}` based at `0`; a functor into all spaces with k-space values stands
for a functor into the full subcategory of k-spaces.
Also ours: the maps (all natural transformations). `GammaKSpace` is the same notion on all
finite based sets (`GammaKSpace.restrictSkel`).
See more: Schwede, Global homotopy theory, Construction B.20. -/
abbrev SkelGammaKSpace : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun X : SkelGammaSpace.{u} =>
    ∀ n : Skel, CompactlyGeneratedSpace (X.obj.obj n)

namespace GammaKSpace

/-- Homeomorphic spaces are together k-spaces or not. -/
theorem compactlyGeneratedSpace_congr {A B : TopCat.{u}} (e : A ≅ B) :
    CompactlyGeneratedSpace A ↔ CompactlyGeneratedSpace B :=
  ⟨fun _ => compactlyGeneratedSpace_of_coinduced (TopCat.homeoOfIso e).continuous
      (TopCat.homeoOfIso e).isQuotientMap.eq_coinduced,
    fun _ => compactlyGeneratedSpace_of_coinduced (TopCat.homeoOfIso e.symm).continuous
      (TopCat.homeoOfIso e.symm).isQuotientMap.eq_coinduced⟩

/-- A Γ-space has k-space values at every finite based set exactly when it has them at every
`plus n`: every finite based set is based-isomorphic to some `plus n`
(`FinBasedSet.isoPlusRank`). -/
theorem forall_compactlyGeneratedSpace_iff (X : GammaSpace.{u}) :
    (∀ n : Skel, CompactlyGeneratedSpace (X.obj.obj (plus n))) ↔
      ∀ A : FinBasedSet, CompactlyGeneratedSpace (X.obj.obj A) :=
  ⟨fun h A => (compactlyGeneratedSpace_congr (X.obj.mapIso A.isoPlusRank)).2 (h A.rank),
    fun h n => h (plus n)⟩

/-- Restriction to `Skel` is an equivalence from Γ-k-spaces to reduced functors on `Skel` with
k-space values; its functor restricts along the inclusion of the objects `plus n`
(`GammaSpace.restrictSkel` on the underlying Γ-spaces).
See more: ours, not printed: Construction B.20 (printed p. 755) states functors on Γ only, with no
such equivalence. -/
def restrictSkel : GammaKSpace.{u} ≌ SkelGammaKSpace.{u} :=
  haveI : ObjectProperty.IsClosedUnderIsomorphisms
      (fun X : SkelGammaSpace.{u} => ∀ n : Skel, CompactlyGeneratedSpace (X.obj.obj n)) :=
    ⟨fun e h n =>
      (compactlyGeneratedSpace_congr ((ObjectProperty.ι _ ⋙ (evaluation _ _).obj n).mapIso e)).1
        (h n)⟩
  GammaSpace.restrictSkel.congrFullSubcategory (by
    funext X
    exact propext (forall_compactlyGeneratedSpace_iff X))

/-- The functor of `restrictSkel` restricts the underlying Γ-space along the inclusion of `Skel`. -/
theorem restrictSkel_functor_obj (X : GammaKSpace.{u}) :
    (restrictSkel.functor.obj X).obj.obj = inducedFunctor plus ⋙ X.obj.obj := rfl

end GammaKSpace
