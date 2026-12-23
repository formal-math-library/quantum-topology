import Canon.Bridge.Proofs.InfinityCat.DoubleDual.IndClosure
import Canon.Bridge.Proofs.InfinityCat.Equivalence.FullyFaithful
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.Invariance
import Canon.Lemmas.InfinityCat.CatTransfer.Formulas
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.LocalizationRestriction

/-!
# Functoriality of the Ind-completion inside the double dual

A functor `f : C ⟶ C'` acts on double duals by restriction along restriction along `f`, strictly
compatibly with the evaluations, so it carries the closure of evaluations into that of evaluations
and preserves filtered colimits there.  Along an equivalence with a small quasicategory this
shows that the closure is an Ind-completion for every essentially small quasicategory.

See more: Lurie, *Higher topos theory*, Proposition 5.3.5.10 and Proposition 5.3.5.11.

## Main results

* `InfinityCat.comp_toDoubleDual`: naturality of the evaluation.
* `InfinityCat.doubleDualMap_mem_filteredClosure`: closures are carried into closures.
* `InfinityCat.preservesFilteredColimits_doubleDualMap_restrict`: between the closures filtered
  colimits are preserved.
* `InfinityCat.isIndCompletion_lift_doubleDual_of_equivalence`: essentially small sources.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open scoped Cardinal
open MonoidalClosed (pre)

universe w u

noncomputable section

namespace InfinityCat

/-- The evaluation is natural: a map of sources acts by restriction along restriction. -/
theorem comp_toDoubleDual {C C' E : SSet.{u}} (f : C ⟶ C') :
    f ≫ toDoubleDual C' E = toDoubleDual C E ≫ (pre ((pre f).app E)).app E := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre_app, toDoubleDual,
    toDoubleDual, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry,
    BraidedCategory.braiding_naturality_right_assoc,
    BraidedCategory.braiding_naturality_left_assoc, MonoidalClosed.id_tensor_pre_app_comp_ev]

section Spaces

variable {C C' E : SSet.{u}} {pt : E _⦋0⦌}

/-- The action of a map of sources carries the closure of evaluations into that of evaluations. -/
theorem doubleDualMap_mem_filteredClosure (hE : IsSpacesLike.{w} E pt) (f : C ⟶ C')
    {x : ((ihom ((ihom C).obj E)).obj E) _⦋0⦌}
    (hx : x ∈ filteredClosure.{w} (Set.range ((toDoubleDual C _).app (op ⦋0⦌)))) :
    ((pre ((pre f).app E)).app E).app _ x ∈
      filteredClosure.{w} (Set.range ((toDoubleDual C' E).app (op ⦋0⦌))) := by
  have := hE.quasicategory
  refine app_mem_filteredClosure (preservesFilteredColimits_pre _
    fun K hK ↦ hE.hasColimits K hK) ?_ hx
  rintro _ ⟨c, rfl⟩
  exact subset_filteredClosure ⟨f.app _ c,
    congrArg (fun g : C ⟶ _ ↦ g.app _ c) (comp_toDoubleDual (E := E) f)⟩

/-- Between the closures of evaluations the action of a map of sources preserves small filtered
colimits. -/
theorem preservesFilteredColimits_doubleDualMap_restrict (hE : IsSpacesLike.{w} E pt) (f : C ⟶ C')
    (F : (fullSubcomplex _ (filteredClosure.{w}
        (Set.range ((toDoubleDual C E).app (op ⦋0⦌)))) : SSet.{u}) ⟶
      (fullSubcomplex _ (filteredClosure.{w}
        (Set.range ((toDoubleDual C' E).app (op ⦋0⦌)))) : SSet.{u}))
    (hF : F ≫ (fullSubcomplex _ _).ι =
      (fullSubcomplex _ _).ι ≫ (pre ((pre f).app E)).app E) :
    PreservesFilteredColimits.{w} F := by
  have := hE.quasicategory
  exact preservesFilteredColimits_restrict_filteredClosure
    (fun _ hK p _ ↦ hasSmallColimits_of_hasColimitsOfShape (fun K hK' ↦
      hasColimitsOfShape_functors (hE.hasColimits K hK')) _ hK p)
    (preservesFilteredColimits_pre _ fun K hK ↦ hE.hasColimits K hK) F hF

variable [Quasicategory C'] {φ : C ⟶ C'}

omit [Quasicategory C'] in
/-- For a quasicategory equivalent to a small one the evaluation is, up to natural equivalence, the
evaluation of the small one conjugated by equivalences. -/
theorem exists_areNaturallyEquivalent_toDoubleDual (hE : IsSpacesLike.{w} E pt)
    (hφ : IsEquivalence φ) :
    ∃ (G : C' ⟶ C) (D : (ihom ((ihom C).obj E)).obj E ⟶ (ihom ((ihom C').obj E)).obj E),
      IsEquivalence G ∧ IsEquivalence D ∧
        AreNaturallyEquivalent (G ≫ toDoubleDual C E ≫ D) (toDoubleDual C' E) := by
  have := hE.quasicategory
  obtain ⟨hC, hC', G, h₁, h₂⟩ := id hφ
  refine ⟨G, (pre ((pre φ).app E)).app E, ⟨hC', hC, φ, h₂.symm, h₁.symm⟩,
    CatTransfer.isEquivalence_pre (CatTransfer.isEquivalence_pre hφ _) _, ?_⟩
  have h := h₂.comp_right (toDoubleDual C' E)
  rwa [Category.assoc, comp_toDoubleDual, Category.id_comp] at h

variable [∀ n, Small.{w} (C.obj n)]

/-- The evaluation of a quasicategory equivalent to a small one is fully faithful. -/
theorem isFullyFaithful_toDoubleDual_of_equivalence (hE : IsSpacesLike.{w} E pt)
    (hφ : IsEquivalence φ) : IsFullyFaithful (toDoubleDual C' E) := by
  have := hE.quasicategory
  have := hφ.1
  obtain ⟨G, D, hG, hD, heq⟩ := exists_areNaturallyEquivalent_toDoubleDual hE hφ
  exact (isFullyFaithful_iff_isHomEquivalence.2 (SSet.IsHomEquivalence.comp
      (isFullyFaithful_iff_isHomEquivalence.1 hG.isFullyFaithful) (SSet.IsHomEquivalence.comp
        (isFullyFaithful_iff_isHomEquivalence.1 (isFullyFaithful_toDoubleDual hE))
        (isFullyFaithful_iff_isHomEquivalence.1 hD.isFullyFaithful)))).of_areNaturallyEquivalent heq

/-- The evaluations of a quasicategory equivalent to a small one are compact. -/
theorem isCardinalCompact_toDoubleDual_of_equivalence (hE : IsSpacesLike.{w} E pt)
    (hφ : IsEquivalence φ) (a : C' _⦋0⦌) :
    SSet.IsCardinalCompact.{w} ℵ₀ ((toDoubleDual C' E).app _ a) := by
  have := hE.quasicategory
  have := hφ.1
  obtain ⟨G, D, -, hD, heq⟩ := exists_areNaturallyEquivalent_toDoubleDual hE hφ
  exact isCardinalCompact_of_vertexIso (vertexIso_app_of_areNaturallyEquivalent heq.symm a)
    (hD.isCardinalCompact_app (isCardinalCompact_toDoubleDual C hE (G.app _ a)))

/-- For a quasicategory equivalent to a small one the closure of evaluations in the double dual
is an Ind-completion. -/
theorem isIndCompletion_lift_doubleDual_of_equivalence (hE : IsSpacesLike.{w} E pt)
    (hφ : IsEquivalence φ)
    (i : C' ⟶ (fullSubcomplex _ (filteredClosure.{w} (Set.range
      ((toDoubleDual C' E).app (op ⦋0⦌)))) : SSet.{u}))
    (hi : i ≫ (fullSubcomplex _ _).ι = toDoubleDual C' E) :
    IsIndCompletion.{w} i := by
  have := hE.quasicategory
  exact isIndCompletion_lift_filteredClosure
    (fun _ hK p _ ↦ hasSmallColimits_of_hasColimitsOfShape
      (fun K hK' ↦ hasColimitsOfShape_functors (hE.hasColimits K hK')) _ hK p)
    (isFullyFaithful_toDoubleDual_of_equivalence hE hφ)
    (isCardinalCompact_toDoubleDual_of_equivalence hE hφ) i hi

end Spaces

end InfinityCat
