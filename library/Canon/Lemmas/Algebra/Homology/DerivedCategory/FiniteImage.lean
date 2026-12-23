import Canon.Lemmas.Algebra.Homology.DerivedCategory.InjectiveTarget
import Canon.Lemmas.Algebra.Homology.DerivedCategory.SumTarget

/-!
# Finiteness from duality

Let `R` be a functor on bounded below complexes that is given by a functor `G` on the objects in one
degree, and `η : K ⟶ R M` a morphism such that the map from the morphisms `M ⟶ N` to the morphisms
`K ⟶ R N` is injective for all `N`. This holds for a left adjoint `M` of `K`. Then the cohomology of
`M` is noetherian if `K` is bounded with noetherian cohomology and `G` preserves direct sums.

## Main results

* `DerivedCategory.Plus.isZero_homology_of_injective`: `M` is bounded.
* `DerivedCategory.Plus.isNoetherianObject_homology_of_injective`: the cohomology of `M` is
  noetherian.
-/

universe w

open CategoryTheory Limits

namespace DerivedCategory.Plus

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B] [IsGrothendieckAbelian.{w} B] {R : Plus B ⥤ Plus A} {K : Plus A}
  {M : Plus B} {η : K ⟶ R.obj M} (hη : ∀ N, Function.Injective fun f : M ⟶ N ↦ η ≫ R.map f)
  {G : B ⥤ A} {n m : ℤ} (e : singleFunctor B n ⋙ R ≅ G ⋙ singleFunctor A m)

include hη e

/-- The cohomology of `M` vanishes in the degrees that `R` moves above the cohomology of `K`. -/
theorem isZero_homology_of_injective {b : ℤ} [K.IsLE b] (h : b < m) :
    IsZero ((homologyFunctor B n).obj M) := by
  have := IsGrothendieckAbelian.enoughInjectives.{w} (C := B)
  let I := Injective.under ((homologyFunctor B n).obj M)
  obtain ⟨f, hf⟩ := (bijective_map_single (n := n) (I := I) M).2 (Injective.ι _)
  have (g : K ⟶ (singleFunctor A m).obj (G.obj I)) : g = 0 := TStructure.t.zero g b m
  have h0 : f = 0 := hη _ ((cancel_mono (e.hom.app _)).1 ((this _).trans (this _).symm))
  refine (IsZero.iff_id_eq_zero _).2 ((cancel_mono (Injective.ι _)).1 ?_)
  rw [← hf, h0]
  simp

/-- **Finiteness from duality**: the cohomology of `M` is noetherian, if the morphisms from `K` to
direct sums are morphisms to finite partial sums. -/
theorem isNoetherianObject_homology_of_injective [IsGrothendieckAbelian.{w} A] [G.Additive]
    [PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) G]
    (h : (isNoetherianObject (C := B)).IsSeparating) (hK : mapsToFiniteSums.{w} A K) :
    isNoetherianObject ((homologyFunctor B n).obj M) := by
  refine (isNoetherianObject_of_forall_sigma.{w} h fun I hI g ↦ ?_).prop
  have := injective_sigma.{w} h I hI
  obtain ⟨f, rfl⟩ := (bijective_map_single (n := n) (I := ∐ I) M).2 g
  let c := (singleFunctor A m).mapIso (PreservesCoproduct.iso G I)
  obtain ⟨s, hs⟩ := hK (fun i ↦ G.obj (I i)) m (η ≫ R.map f ≫ e.hom.app _ ≫ c.hom)
  let p := ∑ i ∈ s, Sigma.π I i ≫ Sigma.ι I i
  have he : R.map ((singleFunctor B n).map p) ≫ e.hom.app _ ≫ c.hom =
      e.hom.app _ ≫ c.hom ≫ (singleFunctor A m).map _ :=
    (e.hom.naturality_assoc _ _).trans (congrArg (e.hom.app _ ≫ ·) (by
      rw [Functor.comp_map, Functor.mapIso_hom, ← Functor.map_comp, Sigma.map_sum_comp,
        Functor.map_comp]))
  have hf : f ≫ (singleFunctor B n).map p = f := hη _ ((cancel_mono (e.hom.app _ ≫ c.hom)).1 (by
    simpa only [Functor.map_comp, Category.assoc, he] using hs))
  exact ⟨s, (Category.assoc _ _ _).trans
    ((congrArg _ ((singleCompHomologyIso B n).hom.naturality p).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (singleCompHomologyIso B n).hom.app _)
        (((homologyFunctor B n).map_comp _ _).symm.trans (congrArg _ hf)))))⟩

end DerivedCategory.Plus
