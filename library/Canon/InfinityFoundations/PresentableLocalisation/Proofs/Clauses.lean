import Canon.Bridge.Proofs.InfinityCat.Presheaves.Presentable
import Canon.InfinityFoundations.AccessibleCategory
import Canon.InfinityFoundations.LocalObject
import Canon.Lemmas.InfinityCat.LocalObjects.Presentable
import Canon.Lemmas.InfinityCat.LocalObjects.UniversalProperty
import Canon.Lemmas.InfinityCat.Presentable.Reflective
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# Localisations of presentable infinity-categories: the clauses

A full subcategory of presheaves on a small infinity-category with accessible reflective
inclusion is presentable, and so is every infinity-category equivalent to one.  The objects local
for a small set of morphisms of a presentable infinity-category form such a subcategory of it,
with the universal property of the localisation.

## Main results

* `InfinityFoundations.isPresentable_of_reflective_presheaves`: presentability of reflective
  subcategories of presheaves.
* `InfinityFoundations.localisation_of_isPresentable`: the localisation at a small set.
-/

universe w u v

open CategoryTheory MonoidalClosed Simplicial Opposite

namespace InfinityFoundations

/-- An infinity-category equivalent to an accessible reflective subcategory of presheaves on a
small infinity-category is presentable. -/
theorem isPresentable_of_reflective_presheaves (C : SSet.{max u (w + 1)}) [C.Quasicategory]
    {D : SSet.{w + 1}} [D.Quasicategory] (hD : ∀ n, Small.{w} (D.obj n))
    {P : Set ((SSet.presheaves D) _⦋0⦌)}
    (hι : InfinityCat.IsAccessibleFunctor.{w}
      (InfinityCat.fullSubcomplex (SSet.presheaves D) P).ι)
    (hL : ∃ L, InfinityCat.IsLeftAdjoint L
      (InfinityCat.fullSubcomplex (SSet.presheaves D) P).ι)
    (he : InfinityCat.IsEquivalentTo C
      (InfinityCat.fullSubcomplex (SSet.presheaves D) P : SSet.{w + 1})) :
    InfinityCat.IsPresentable.{w} C := by
  have : ∀ n, Small.{w} (D.obj n) := hD
  have hP : SSet.IsPresentable.{w} (SSet.presheaves.{w} D) :=
    InfinityCat.isPresentable_presheaves
  have : (SSet.presheaves.{w} D).Quasicategory := hP.1
  obtain ⟨κ, S, hκ, hS, hScpt, hdet⟩ := InfinityCat.IsPresentable.exists_detecting hP
  have hP' : InfinityCat.IsPresentable.{w} (SSet.presheaves.{w} D) :=
    InfinityCat.isPresentable_of_generators hP.2.1 hP.2.2.1 hκ S hScpt hdet
  have : SSet.Quasicategory (InfinityCat.fullSubcomplex (SSet.presheaves D) P : SSet.{w + 1}) :=
    InfinityCat.quasicategory_fullSubcomplex P
  exact (InfinityCat.IsEquivalentTo.isPresentable_iff he).2
    (hP'.fullSubcomplex_of_isLeftAdjoint hL hι)

/-- The objects local for a small set of morphisms of a presentable infinity-category form a
presentable reflective subcategory with the universal property of the localisation. -/
theorem localisation_of_isPresentable (C : SSet.{max u (w + 1)}) [C.Quasicategory]
    (hC : InfinityCat.IsPresentable.{w} C) (S : Set (C _⦋1⦌)) [Small.{w} S] :
    (∃ _ : SSet.Quasicategory (InfinityCat.localSubcategory S : SSet.{max u (w + 1)}),
      InfinityCat.IsPresentable.{w} (InfinityCat.localSubcategory S : SSet.{max u (w + 1)})) ∧
    (∃ L, InfinityCat.IsLeftAdjoint L (InfinityCat.localSubcategory S).ι) ∧
    ∀ L, InfinityCat.IsLeftAdjoint L (InfinityCat.localSubcategory S).ι →
      ∀ E : SSet.{max (max u (w + 1)) v}, E.Quasicategory →
        InfinityCat.HasSmallColimits.{w} E →
        ∃ h : SSet.Subcomplex.range
            ((InfinityCat.cocontinuousFunctors.{w}
                (SSet.uliftFunctor.{v}.obj (InfinityCat.localSubcategory S)) E).ι ≫
              (pre (SSet.uliftFunctor.{v}.map L)).app E) ≤
            InfinityCat.cocontinuousInvertingFunctors.{w} (ULift.down ⁻¹' S) E,
          InfinityCat.IsEquivalence (SSet.Subcomplex.lift _ h) := by
  exact ⟨hC.exists_isPresentable_localSubcategory S, hC.exists_isLeftAdjoint_localSubcategory S,
    fun L hL E _ _ =>
      InfinityCat.exists_isEquivalence_uliftRestriction_localSubcategory.{w, v, max u (w + 1)}
        hC hL E⟩

end InfinityFoundations
