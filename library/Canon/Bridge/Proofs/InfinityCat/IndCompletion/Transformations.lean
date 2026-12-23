import Canon.Bridge.Proofs.InfinityCat.Dualisable.RightExactRestriction
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.SmallModel
import Canon.Lemmas.InfinityCat.CatTransfer.Formulas
import Canon.Lemmas.InfinityCat.FullyFaithfulWhisker
import Canon.Lemmas.InfinityCat.RestrictionWhisker

/-!
# Transformations between functors out of an Ind-completion

Whiskering with an Ind-completion of an essentially small infinity-category is bijective on
transformations between functors preserving filtered colimits (Lurie, *Higher topos theory*,
5.3.5.10).  So such functors are naturally equivalent when they are so on the generators, and
whiskering with a functor `Ψ` that is fully faithful on the values at the generators is bijective on
transformations between them.

## Main results

* `InfinityCat.IsIndCompletion.bijective_whiskerLeft`: whiskering with an Ind-completion.
* `InfinityCat.IsIndCompletion.areNaturallyEquivalent_of_comp`: uniqueness of extensions.
* `InfinityCat.IsIndCompletion.bijective_whiskerRight`: whiskering with `Ψ`.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open MonoidalClosed (pre)

namespace InfinityCat

attribute [local instance] TwoCells.homCategoryQCat

variable {A T E E' : SSet.QCat.{w + 1}} {j : A ⟶ T} (hj : IsIndCompletion.{w} j.hom)
  (hA : HasSmallFillers.{w} A.obj) (S : Set (A.obj _⦋0⦌)) [Small.{w} S]
  (hS : ∀ c, ∃ s ∈ S, A.obj.VertexIso s c)

include hj hA S hS

/-- Restriction along an Ind-completion of an essentially small infinity-category is an equivalence
from the functors preserving filtered colimits to all functors. -/
theorem IsIndCompletion.isEquivalence_restriction_of_essentiallySmall
    (hE : HasFilteredColimits.{w} E.obj) :
    IsEquivalence ((filteredColimitFunctors.{w} T.obj E.obj).ι ≫ (pre j.hom).app E.obj) := by
  have : Quasicategory A.obj := A.property
  have : Quasicategory T.obj := T.property
  have : Quasicategory E.obj := E.property
  obtain ⟨M, _, φ, hφ⟩ := exists_small_model hA S hS
  obtain ⟨hM, -, ψ, h₁, h₂⟩ := id hφ
  have : Quasicategory M := hM
  have hψ : IsEquivalence ψ := ⟨A.property, hM, φ, h₂.symm, h₁.symm⟩
  have h := ((hj.equivalence_comp hφ).isEquivalence_restriction hE).comp
    (CatTransfer.isEquivalence_pre hψ E.obj)
  -- restriction along `j` differs from this by the unit of the small model
  refine h.of_areNaturallyEquivalent ?_
  rw [Category.assoc, ← NatTrans.comp_app, ← MonoidalClosed.pre_map]
  have e := (h₂.comp_right j.hom).pre (E := E.obj)
  rw [Category.assoc] at e
  exact e.comp_left _

/-- **Whiskering with an Ind-completion of an essentially small infinity-category is bijective** on
transformations between functors preserving filtered colimits. -/
theorem IsIndCompletion.bijective_whiskerLeft (hE : HasFilteredColimits.{w} E.obj) {f g : T ⟶ E}
    (hf : PreservesFilteredColimits.{w} f.hom) (hg : PreservesFilteredColimits.{w} g.hom) :
    Function.Bijective fun m : f ⟶ g => Bicategory.whiskerLeft j m := by
  let lift₀ : (ihom A.obj).obj E.obj ⟶
      (fullSubcomplex ((ihom A.obj).obj E.obj) Set.univ : SSet.{w + 1}) :=
    Subcomplex.lift (𝟙 _) (range_le_fullSubcomplex _ fun _ => Set.mem_univ _)
  have : IsIso lift₀ := ⟨(fullSubcomplex _ _).ι, Subcomplex.lift_ι _ _,
    (cancel_mono (fullSubcomplex _ _).ι).1 (by simp [lift₀])⟩
  have he := hj.isEquivalence_restriction_of_essentiallySmall hA S hS hE
  have : Quasicategory A.obj := A.property
  have : Quasicategory T.obj := T.property
  have : Quasicategory E.obj := E.property
  refine TwoCells.bijective_whiskerLeft_of_isEquivalence j
    (P := {F | PreservesFilteredColimits.{w} (SSet.homOfVertex F)}) (Q := Set.univ)
    (((filteredColimitFunctors.{w} T.obj E.obj).ι ≫ (pre j.hom).app E.obj) ≫ lift₀) ?_
    (he.comp (isEquivalence_of_isIso_map lift₀)) ?_ ?_
  · rw [Category.assoc, Subcomplex.lift_ι, Category.comp_id]
    rfl
  · change PreservesFilteredColimits.{w} _
    rwa [show TwoCells.vertex f = SSet.diagramVertex f.hom from rfl,
      SSet.homOfVertex_diagramVertex_eq]
  · change PreservesFilteredColimits.{w} _
    rwa [show TwoCells.vertex g = SSet.diagramVertex g.hom from rfl,
      SSet.homOfVertex_diagramVertex_eq]

/-- **Functors that preserve filtered colimits are naturally equivalent** when they are so on the
generators of an Ind-completion. -/
theorem IsIndCompletion.areNaturallyEquivalent_of_comp (hE : HasFilteredColimits.{w} E.obj)
    {f g : T.obj ⟶ E.obj} (hf : PreservesFilteredColimits.{w} f)
    (hg : PreservesFilteredColimits.{w} g)
    (h : AreNaturallyEquivalent (j.hom ≫ f) (j.hom ≫ g)) : AreNaturallyEquivalent f g := by
  have : Quasicategory E.obj := E.property
  let v (f : T.obj ⟶ E.obj) (hf : PreservesFilteredColimits.{w} f) :
      (filteredColimitFunctors.{w} T.obj E.obj : SSet.{w + 1}) _⦋0⦌ :=
    ⟨SSet.diagramVertex f, (vertex_mem_fullSubcomplex_iff _).2
      (by change PreservesFilteredColimits.{w} _; rwa [SSet.homOfVertex_diagramVertex_eq])⟩
  have he := isEquivalence_hoFunctor_map
    (hj.isEquivalence_restriction_of_essentiallySmall hA S hS hE)
  have h' : ((ihom A.obj).obj E.obj).VertexIso (SSet.diagramVertex (j.hom ≫ f))
      (SSet.diagramVertex (j.hom ≫ g)) := areNaturallyEquivalent_iff_nonempty_iso.1 h
  rw [← SSet.pre_app_diagramVertex, ← SSet.pre_app_diagramVertex] at h'
  obtain ⟨i⟩ := h'
  exact areNaturallyEquivalent_iff_nonempty_iso.2
    ⟨(hoFunctor.map (filteredColimitFunctors.{w} T.obj E.obj).ι).toFunctor.mapIso
      ((hoFunctor.map ((filteredColimitFunctors.{w} T.obj E.obj).ι ≫
        (pre j.hom).app E.obj)).toFunctor.preimageIso (X := hoObj (v f hf)) (Y := hoObj (v g hg))
          i)⟩

open Bicategory in
/-- **Whiskering with a functor is bijective** on transformations between functors preserving
filtered colimits, when it is fully faithful on their values at the generators. -/
theorem IsIndCompletion.bijective_whiskerRight [Quasicategory E.obj] [Quasicategory E'.obj]
    {Ψ : E ⟶ E'} {Z : Set (E.obj _⦋0⦌)}
    (hff : SSet.Quasicategory.IsFullyFaithful ((fullSubcomplex E.obj Z).ι ≫ Ψ.hom))
    (hE : HasFilteredColimits.{w} E.obj) (hE' : HasFilteredColimits.{w} E'.obj)
    (hΨ : PreservesFilteredColimits.{w} Ψ.hom) {f g : T ⟶ E}
    (hf : PreservesFilteredColimits.{w} f.hom) (hg : PreservesFilteredColimits.{w} g.hom)
    (hfZ : ∀ a, f.hom.app _ (j.hom.app _ a) ∈ Z) (hgZ : ∀ a, g.hom.app _ (j.hom.app _ a) ∈ Z) :
    Function.Bijective fun m : f ⟶ g => m ▷ Ψ := by
  have h₁ := (TwoCells.bijective_whiskerRight_of_isFullyFaithful hff (a := j ≫ f) (b := j ≫ g)
    hfZ hgZ).comp (hj.bijective_whiskerLeft hA S hS hE hf hg)
  have h₂ := hj.bijective_whiskerLeft hA S hS hE' (f := f ≫ Ψ) (g := g ≫ Ψ) (hf.comp hΨ)
    (hg.comp hΨ)
  refine (Function.Bijective.of_comp_iff' h₂ _).1 ?_
  have e : (fun n : f ≫ Ψ ⟶ g ≫ Ψ => j ◁ n) ∘ (fun m : f ⟶ g => m ▷ Ψ) =
      (α_ j f Ψ).homCongr (α_ j g Ψ) ∘ (fun n : j ≫ f ⟶ j ≫ g => n ▷ Ψ) ∘ fun m => j ◁ m :=
    funext fun m => whisker_assoc_symm j m Ψ
  exact e ▸ ((α_ j f Ψ).homCongr (α_ j g Ψ)).bijective.comp h₁

end InfinityCat
