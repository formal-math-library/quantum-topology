import Canon.Bridge.Proofs.InfinityCat.IndCompletion.EssentiallySmall
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.FilteredExtensionExists
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.IsIndCompletion
import Canon.Lemmas.InfinityCat.Presentable.SmallFullPart

/-!
# Small models of essentially small infinity-categories

An infinity-category with small mapping spaces and a small set of objects up to isomorphism is
equivalent to a small one.  So its Ind-category is an Ind-completion of it, and any Ind-completion
of it is equivalent to the Ind-category of a small model, compatibly with the generators.

See more: Lurie, *Higher topos theory*, Propositions 5.3.5.11 and 5.4.1.2.

## Main results

* `InfinityCat.exists_small_model`: the small model.
* `InfinityCat.exists_isIndCompletion_indCategory`: the Ind-category is an Ind-completion.
* `InfinityCat.IsIndCompletion.exists_equivalence_indCategory`: comparison with the Ind-category
  of the small model.
-/

universe w

open CategoryTheory SSet Simplicial Opposite
open scoped Cardinal

namespace InfinityCat

variable {C D : SSet.{w + 1}}

/-- A locally small infinity-category with a small set of objects up to isomorphism is equivalent
to a small one. -/
theorem exists_small_model [Quasicategory C] (hC : HasSmallFillers.{w} C) (S : Set (C _⦋0⦌))
    [Small.{w} S] (hS : ∀ c, ∃ s ∈ S, C.VertexIso s c) :
    ∃ (A : SSet.{w + 1}) (_ : ∀ n, Small.{w} (A.obj n)) (φ : A ⟶ C), IsEquivalence φ := by
  obtain ⟨A, hA, hsmall, i, hi, -, hess⟩ :=
    HasSmallFillers.exists_small_fullyFaithful.{w, w + 1} hC S
  have : Quasicategory A := hA
  have : Quasicategory (SSet.uliftFunctor.{w + 1, w + 1}.obj A) :=
    (SSet.Ulift.quasicategory_iff A).2 hA
  have : ∀ n, Small.{w} ((SSet.uliftFunctor.{w + 1, w + 1}.obj A).obj n) := fun n =>
    (SSet.Ulift.small_obj_iff A n).2 (hsmall n)
  refine ⟨_, this, i, isEquivalence_of_isFullyFaithful_of_essSurj hi fun c => ?_⟩
  obtain ⟨s, hs, hsc⟩ := hS c
  obtain ⟨d, hd⟩ := hess s hs
  obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso (a := i.app _ d) (b := c)
    (hd.some.symm ≪≫ hsc.some)
  exact ⟨d, e, he⟩

/-- The Ind-category of a locally small infinity-category with a small set of objects up to
isomorphism is an Ind-completion of it. -/
theorem exists_isIndCompletion_indCategory_of_hasSmallFillers [Quasicategory C]
    (hC : HasSmallFillers.{w} C) (S : Set (C _⦋0⦌)) [Small.{w} S]
    (hS : ∀ c, ∃ s ∈ S, C.VertexIso s c) :
    ∃ j : C ⟶ (indCategory C ℵ₀ Cardinal.isRegular_aleph0 : SSet.{w + 1}),
      IsIndCompletion.{w} j := by
  obtain ⟨A, _, φ, hφ⟩ := exists_small_model hC S hS
  exact exists_isIndCompletion_indCategory_of_isEquivalence hφ

/-- An Ind-completion of an infinity-category equivalent to a small one is equivalent to the
Ind-category of the small one, compatibly with the generators. -/
theorem IsIndCompletion.exists_equivalence_indCategory {j : C ⟶ D} (hj : IsIndCompletion.{w} j)
    {A : SSet.{w + 1}} [∀ n, Small.{w} (A.obj n)] {φ : A ⟶ C} (hφ : IsEquivalence φ) :
    ∃ (jA : A ⟶ (indCategory A ℵ₀ Cardinal.isRegular_aleph0 : SSet.{w + 1}))
      (F : (indCategory A ℵ₀ Cardinal.isRegular_aleph0 : SSet.{w + 1}) ⟶ D),
      IsIndCompletion.{w} jA ∧ IsEquivalence F ∧ IsFilteredExtension.{w} jA (φ ≫ j) F := by
  have : Quasicategory A := hφ.1
  obtain ⟨y, hy⟩ := InfinityFoundations.exists_isYonedaEmbedding A
  obtain ⟨jA, -, hA⟩ := exists_isIndCompletion_indCategory hy
  obtain ⟨_, hIq, hI, hff, hcpt, hgen⟩ := id hA
  obtain ⟨_, hDq, hD, hff', hcpt', hgen'⟩ := hj.equivalence_comp hφ
  have : Quasicategory (indCategory A ℵ₀ Cardinal.isRegular_aleph0 : SSet.{w + 1}) := hIq
  have : Quasicategory D := hDq
  have hid : IsEquivalence (𝟙 A) :=
    ⟨hφ.1, hφ.1, 𝟙 A, areNaturallyEquivalent_refl _, areNaturallyEquivalent_refl _⟩
  obtain ⟨F, hF⟩ := hA.exists_isFilteredExtension hid (fun K hK hf p => hD K hK p hf)
    (φ ≫ j)
  refine ⟨jA, F, hA, (isEquivalence_iff_of_isFilteredExtension
    (fun K hK hf p => hI K hK p hf) (isFullyFaithful_iff.2 hff) hcpt ?_ hF).2
    ⟨(isFullyFaithful_iff.2 hff'), hcpt', ?_⟩, hF⟩
  · exact fun P hP hcl => hgen P (fun a => hP _ ⟨a, rfl⟩) hcl
  · exact fun P hP hcl => hgen' P (fun a => hP _ ⟨a, rfl⟩) hcl

end InfinityCat
