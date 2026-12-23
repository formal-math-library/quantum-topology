import Canon.InfinityCat.AccessibleFunctor
import Canon.InfinityCat.PresentableCategory
import Canon.InfinityCat.UnitTransformation
import Canon.InfinityFoundations.AccessibleCategory
import Canon.InfinityFoundations.CardinalAccessible
import Canon.InfinityFoundations.CardinalColimits
import Canon.InfinityFoundations.LocalObject
import Canon.InfinityFoundations.SmallColimits

/-!
# Presentable infinity-categories and their localisations

Small means `w`-small.  The presentable infinity-category ranges over every universe that holds
the small simplicial sets as small ones, and targets of functors over every larger universe.
-/

universe w u v

open CategoryTheory MonoidalClosed Simplicial

namespace InfinityFoundations

/-- The following are equivalent to presentability of an ∞-category `C`: accessible with all
small colimits; accessible with `κ`-small colimits of `κ`-compact objects for every regular `κ`;
`κ`-accessible with these colimits for one regular `κ`; equivalent to `Ind_κ(D)` for a small `D`
with `κ`-small colimits; equivalent to a full subcategory of presheaves on a small ∞-category
whose inclusion is accessible and has a left adjoint; locally small, with small colimits, every
object being a small colimit of objects of a small set of `κ`-compact ones.  A presentable `C`
has all small limits.  For a small set `S` of its morphisms the `S`-local objects form a
presentable full subcategory whose inclusion has a left adjoint, and composition with any such
left adjoint identifies the functors preserving small colimits out of it with those out of `C`
that also invert `S`, for every ∞-category with all small colimits as target.

Catalogue: qt-thm-w-gl-presentable-categories-and-localisation
First proved or stated (we believe): Simpson (1999), A Giraud-type characterization of the simplicial categories associated to closed model categories as ∞-pretopoi; Lurie (2009), Higher Topos Theory.
See more: lurie-htt p.476 ; lurie-htt p.500 ; lurie-htt p.502 -/
theorem presentableCategories_and_localisation (C : SSet.{max u (w + 1)}) [C.Quasicategory] :
    (InfinityCat.IsPresentable.{w} C ↔
      InfinityCat.IsAccessible.{w} C ∧ InfinityCat.HasSmallColimits.{w} C) ∧
    (InfinityCat.IsPresentable.{w} C ↔ InfinityCat.IsAccessible.{w} C ∧
      ∀ κ : Cardinal.{w}, κ.IsRegular → InfinityCat.HasCardinalColimits.{w} κ
        (InfinityCat.fullSubcomplex C {x | SSet.IsCardinalCompact.{w} κ x} :
          SSet.{max u (w + 1)})) ∧
    (InfinityCat.IsPresentable.{w} C ↔
      ∃ (κ : Cardinal.{w}) (hκ : κ.IsRegular), InfinityCat.IsCardinalAccessible.{w} κ hκ C ∧
        InfinityCat.HasCardinalColimits.{w} κ
          (InfinityCat.fullSubcomplex C {x | SSet.IsCardinalCompact.{w} κ x} :
            SSet.{max u (w + 1)})) ∧
    (InfinityCat.IsPresentable.{w} C ↔
      ∃ (κ : Cardinal.{w}) (hκ : κ.IsRegular) (D : SSet.{w + 1}) (_ : D.Quasicategory)
        (_ : ∀ n, Small.{w} (D.obj n)), InfinityCat.HasCardinalColimits.{w} κ D ∧
          InfinityCat.IsEquivalentTo C (SSet.indCategory D κ hκ : SSet.{w + 1})) ∧
    (InfinityCat.IsPresentable.{w} C ↔
      ∃ (D : SSet.{w + 1}) (_ : D.Quasicategory) (_ : ∀ n, Small.{w} (D.obj n))
        (P : Set ((SSet.presheaves D) _⦋0⦌)),
        InfinityCat.IsAccessibleFunctor.{w}
            (InfinityCat.fullSubcomplex (SSet.presheaves D) P).ι ∧
          (∃ L, InfinityCat.IsLeftAdjoint L (InfinityCat.fullSubcomplex (SSet.presheaves D) P).ι) ∧
          InfinityCat.IsEquivalentTo C
            (InfinityCat.fullSubcomplex (SSet.presheaves D) P : SSet.{w + 1})) ∧
    (InfinityCat.IsPresentable.{w} C ↔ SSet.IsPresentable.{w} C) ∧
    (InfinityCat.IsPresentable.{w} C → InfinityCat.HasSmallLimits.{w} C) ∧
    (InfinityCat.IsPresentable.{w} C → ∀ S : Set (C _⦋1⦌), Small.{w} S →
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
            InfinityCat.IsEquivalence (SSet.Subcomplex.lift _ h)) :=
  sorry

end InfinityFoundations
