/-
Compatibility with colimits from the tensor product with a fixed object.
-/
import Canon.Lemmas.FoundationalLemmas.SiftedComplete.Fold

/-!
# Compatibility with colimits from the tensor product with a fixed object

A symmetric monoidal infinity-category is compatible with colimits of a shape as soon as it has them
and the tensor product with every fixed object, on one side, preserves them: the tensor product is
symmetric, and the tensor products of several objects are iterated.

* `ComparisonTheorems.TCPresentation.isCompatibleWithColimitsOfShape_of_fold`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace ComparisonTheorems.TCPresentation

variable {C K : SSet.{u}} {p : C ⟶ NFin.{u}}

/-- A symmetric monoidal infinity-category that has colimits of a shape is compatible with them if,
for every object `y`, the fold of the pairs with second member `y` preserves them. -/
theorem isCompatibleWithColimitsOfShape_of_fold (hp : IsSymmetricMonoidal p)
    (hcol : HasColimitsOfShape K (fibre p (NFin.pt.{u} 1) : SSet.{u}))
    (H : ∀ y : (fibre p (NFin.pt.{u} 1) : SSet.{u}) _⦋0⦌,
      ∃ (W : (fibre p (NFin.pt.{u} 1) : SSet.{u}) ⟶ fibre p (NFin.pt.{u} 2))
        (F : (fibre p (NFin.pt.{u} 2) : SSet.{u}) ⟶ fibre p (NFin.pt.{u} 1))
        (G : Fin 2 → ((fibre p (NFin.pt.{u} 2) : SSet.{u}) ⟶ fibre p (NFin.pt.{u} 1))),
        IsAssociatedFunctor p (NFin.fold 2) F ∧ (∀ i, IsAssociatedFunctor p (NFin.rho 2 i) (G i)) ∧
        AreNaturallyEquivalent (W ≫ G 0) (𝟙 _) ∧ AreNaturallyEquivalent (W ≫ G 1) (SSet.const y) ∧
        PreservesColimitsOfShape K (W ≫ F)) :
    IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u}) p := by
  let V : SymmetricMonoidalInfinityCategory.{u} := ⟨C, p, hp⟩
  have := FoundationalLemmas.quasicategory_underlying V
  obtain ⟨T, hT⟩ := FoundationalLemmas.exists_isTensorProduct V
  refine (isCompatibleWithColimitsOfShape_id_iff K p).2 ⟨hcol, fun n i v G hG => ?_⟩
  obtain ⟨A, F, L, hA, hF, rfl, hi, hj⟩ := hG
  refine FoundationalLemmas.preservesColimitsOfShape_fold (C := V) hT (fun y h x hh => ?_)
    (fun y h x hh => ?_) hF hA i (P := 𝟙 _) (fun h x hh => by simpa using hh) hi
      fun j hj' => ⟨v ⟨j, hj'⟩, hj ⟨j, hj'⟩⟩
  · obtain ⟨W, F, G, hF, hG, h₀, h₁, hW⟩ := H y
    exact (IsColimitCocone.comp_iff_of_areNaturallyEquivalent
      (FoundationalLemmas.areNaturallyEquivalent_tensor_fold hT hF (hG 0) (hG 1) h₀ h₁) hh.1).2
        (hW h x hh)
  · obtain ⟨W, F, G, hF, hG, h₀, h₁, hW⟩ := H y
    obtain ⟨W', hW'⟩ := hp.exists_family_of_members hG ![SSet.const y, 𝟙 _]
    have e := hp.areNaturallyEquivalent_fold_comm hF (hG 0) (hG 1)
      (h₀.trans (hW' 1).symm) (h₁.trans (hW' 0).symm)
    exact (IsColimitCocone.comp_iff_of_areNaturallyEquivalent
      ((FoundationalLemmas.areNaturallyEquivalent_tensor_fold hT hF (hG 0) (hG 1) (hW' 0)
        (hW' 1)).trans e.symm) hh.1).2 (hW h x hh)

end ComparisonTheorems.TCPresentation
