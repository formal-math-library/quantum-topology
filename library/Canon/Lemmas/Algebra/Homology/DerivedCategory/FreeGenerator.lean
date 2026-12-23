import Canon.Lemmas.CategoryTheory.Triangulated.CompactLocalizing
import Canon.Lemmas.LanglandsStatement.Whittaker.DerivedPresentation

/-!
# The free module generates the derived category of modules

Over any ring, commutative or not, the shifts of the free module of rank one are compact and an
object that receives no nonzero map from them is zero, as maps from `R` in degree `0` are the
classes of homology in degree `0`.

## Main results

* `DerivedCategory.isZero_homology_of_free_shift`: detection of homology.
* `DerivedCategory.isZero_of_free_shift`: detection of zero objects.
* `DerivedCategory.finitelySupported_free_shift`: compactness of the shifts.
-/

universe w' u

open CategoryTheory Limits Triangulated ZeroObject

noncomputable section

namespace DerivedCategory

variable {R : Type u} [Ring R] [HasDerivedCategory.{w'} (ModuleCat.{u} R)]

/-- The homology in a degree is zero if there are no maps from the free module of rank one in this
degree. -/
theorem isZero_homology_of_free_shift {X : DerivedCategory (ModuleCat.{u} R)} (n : ℤ)
    (h : ∀ f : ((singleFunctor _ 0).obj (ModuleCat.of R R))⟦-n⟧ ⟶ X, f = 0) :
    IsZero ((homologyFunctor (ModuleCat.{u} R) n).obj X) := by
  let H := homologyFunctor (ModuleCat.{u} R) 0
  refine IsZero.of_iso ?_ ((H.shiftIso n 0 n (add_zero n)).app X).symm
  refine ModuleCat.isZero_iff_subsingleton.2 (subsingleton_of_forall_eq 0 fun c => ?_)
  obtain ⟨g, hg, -⟩ := existsUnique_map_homologyFunctor (P := ModuleCat.of R R) (Y := X⟦n⟧)
    (ModuleCat.ofHom (LinearMap.toSpanSingleton R _ c))
  have hg0 : g = 0 := (shiftFunctor _ (-n)).map_injective
    ((cancel_mono ((shiftShiftNeg X n).hom)).1
      ((h (g⟦-n⟧' ≫ (shiftShiftNeg X n).hom)).trans (by rw [Functor.map_zero, zero_comp])))
  rw [hg0, Functor.map_zero, comp_zero] at hg
  have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hg) (1 : R)
  exact (h1.trans (one_smul R c)).symm

/-- An object that receives no nonzero map from a shift of the free module of rank one is zero. -/
theorem isZero_of_free_shift {X : DerivedCategory (ModuleCat.{u} R)}
    (h : ∀ (n : ℤ) (f : ((singleFunctor _ 0).obj (ModuleCat.of R R))⟦n⟧ ⟶ X), f = 0) :
    IsZero X := by
  have hi : IsIso (0 : X ⟶ 0) := (isIso_iff (ModuleCat.{u} R) _).2 fun n =>
    ⟨0, (isZero_homology_of_free_shift n (h (-n))).eq_of_src _ _,
      (Functor.map_isZero _ (isZero_zero _)).eq_of_src _ _⟩
  exact (isZero_zero _).of_iso (asIso (0 : X ⟶ 0))

/-- The shifts of the free module of rank one are compact. -/
theorem finitelySupported_free_shift (n : ℤ) :
    CompactLocalizing.finitelySupported.{u} (DerivedCategory (ModuleCat.{u} R))
      (((singleFunctor _ 0).obj (ModuleCat.of R R))⟦n⟧) := fun J Y f => by
  obtain ⟨s, hs⟩ := (CompactThick.factorsFiniteSums.{u}
    (DerivedCategory (ModuleCat.{u} R))).le_shift n _ factorsFiniteSums_free Y f
  refine ⟨s, hs.symm.trans ?_⟩
  exact (Preadditive.comp_sum _ f _).trans
    (Finset.sum_congr rfl fun _ _ => (Category.assoc _ _ _).symm)

end DerivedCategory

end
