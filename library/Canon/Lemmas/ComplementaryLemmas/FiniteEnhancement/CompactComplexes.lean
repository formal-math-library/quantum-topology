/-
The stable infinity-category of compact complexes of modules.
-/
import Canon.Lemmas.CategoryTheory.Triangulated.CompactEquivalences
import Canon.Lemmas.FurtherTheory.InfinityCat.IndOfCompactObjects
import Canon.Lemmas.FurtherNotions.StableExample.CompactObjects
import Canon.Lemmas.FurtherTheorems.PerfectStacks.SmallTensor.Objects
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.EquivalenceOnto

/-!
# Compact complexes of modules

The compact objects of the derived infinity-category of modules over a ring form a stable
infinity-category. Its homotopy category is the category of compact objects of the derived category.

## Main results

* `ComplementaryLemmas.FiniteEnhancement.isStableCategory_compactComplexes`: it is stable.
* `ComplementaryLemmas.FiniteEnhancement.isIndCompletion_compactComplexes`: its Ind-completion consists of
  all complexes.
* `ComplementaryLemmas.FiniteEnhancement.isCardinalCompact_iff_derived`: a complex is compact exactly when
  it is so in the derived category.
* `ComplementaryLemmas.FiniteEnhancement.exists_equivalence_compact`: the homotopy category.
-/

universe u

open CategoryTheory Limits Simplicial SSet InfinityCat InfinityCat.DerivedHo InfinityFoundations
  FurtherTheory.DerivedInfinityCategory
open CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactThick
open scoped Cardinal

noncomputable section

namespace ComplementaryLemmas.FiniteEnhancement

variable (R : Type u) [Ring R]

/-- The infinity-category of compact complexes of modules. -/
abbrev compactComplexes : (derivedInfinityCategory (ModuleCat.{u} R)).Subcomplex :=
  InfinityCat.fullSubcomplex (derivedInfinityCategory (ModuleCat.{u} R))
    {x | SSet.IsCardinalCompact.{u} ℵ₀ x}

/-- The compact complexes form a stable infinity-category. -/
theorem isStableCategory_compactComplexes :
    IsStableCategory (compactComplexes R : SSet.{u + 1}) :=
  (FurtherTheorems.PerfectStacks.isStableCategory_compactObjects
    (isStableCategory_derivedInfinityCategory (ModuleCat.{u} R))).1

/-- The derived infinity-category of modules is compactly generated. An object is compact exactly
when it is so in the homotopy category. -/
theorem isCompactlyGenerated_derived :
    InfinityCat.IsCompactlyGenerated.{u} (derivedInfinityCategory (ModuleCat.{u} R)) ∧
      ∀ x : (derivedInfinityCategory (ModuleCat.{u} R)) _⦋0⦌, SSet.IsCardinalCompact.{u} ℵ₀ x ↔
        letI := hoPreadditive (isStableCategory_derivedInfinityCategory (ModuleCat.{u} R))
        factorsFiniteSums.{u} (hoFunctor.obj (derivedInfinityCategory (ModuleCat.{u} R)))
          (hoObj x) := by
  let C := derivedInfinityCategory (ModuleCat.{u} R)
  have hC : IsStableCategory C := isStableCategory_derivedInfinityCategory (ModuleCat.{u} R)
  have := hC.quasicategory
  have := FurtherNotions.StableExample.locallySmall_hoFunctor_derived R
  let _ : Preadditive (hoFunctor.obj C) := hoPreadditive hC
  let _ : HasShift (hoFunctor.obj C) ℤ := suspensionHasShift hC
  have : HasZeroObject (hoFunctor.obj C) := hasZeroObject_hoFunctor hC.exists_zero
  have : ∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive :=
    additive_shiftFunctor_hoFunctor hC
  let _ : Pretriangulated (hoFunctor.obj C) := cofiberPretriangulated hC (suspensionShiftIso hC)
  obtain ⟨z, i, hi⟩ := exists_vertex_replacement.{u}
    ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R))
  refine FurtherTheory.isCompactlyGenerated_of_shifts hC
    (isCocomplete_derivedInfinityCategory.{u} (ModuleCat.{u} R))
    (FurtherNotions.StableExample.factorsFiniteSums_free i) fun X hX ↦ ?_
  refine isZero_of_isCompactGenerator (φ := suspensionShiftIso hC) hC (fun _ ↦ Iff.rfl)
    (FurtherNotions.StableExample.isCompactGenerator_free i) fun n g ↦ ?_
  have := hX n ((hoObj z : hoFunctor.obj C)⟦n⟧).as.as
    ((isShift_iff (suspensionShiftIso hC) hC n z _).2 ⟨Iso.refl _⟩)
  exact @Subsingleton.elim _ this g 0

/-- All complexes of modules are the Ind-completion of the compact ones. -/
theorem isIndCompletion_compactComplexes : IsIndCompletion.{u} (compactComplexes R).ι :=
  (isCompactlyGenerated_derived R).1.isIndCompletion fun _ ↦ Iff.rfl

variable [HasDerivedCategory.{u} (ModuleCat.{u} R)]

/-- An object of the derived infinity-category is compact exactly when it is so in the derived
category. -/
theorem isCardinalCompact_iff_derived (x : (derivedInfinityCategory (ModuleCat.{u} R)) _⦋0⦌) :
    SSet.IsCardinalCompact.{u} ℵ₀ x ↔
      factorsFiniteSums.{u} _ ((toDerived (ModuleCat.{u} R)).obj (hoObj x)) := by
  let C := derivedInfinityCategory (ModuleCat.{u} R)
  have hC : IsStableCategory C := isStableCategory_derivedInfinityCategory (ModuleCat.{u} R)
  have := hC.quasicategory
  let _ : Preadditive (hoFunctor.obj C) := hoPreadditive hC
  have : HasZeroObject (hoFunctor.obj C) := hasZeroObject_hoFunctor hC.exists_zero
  refine ((isCompactlyGenerated_derived R).2 x).trans ?_
  let F : hoFunctor.obj C ⥤ DerivedCategory (ModuleCat.{u} R) := toDerived _
  have : F.IsEquivalence := isEquivalence_toDerived.{_, u}
  have : HasBinaryBiproducts (hoFunctor.obj C) := hasBinaryBiproducts_hoFunctor hC
  have : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBinaryProducts F
  have : F.Additive := Functor.additive_of_preservesBinaryBiproducts F
  have : HasCoproducts.{u} (hoFunctor.obj C) := DiscreteDiagram.hasCoproducts.{u, u + 1}
    (isCocomplete_derivedInfinityCategory.{u} (ModuleCat.{u} R))
  exact (factorsFiniteSums_obj_iff F (hoObj x)).symm

/-- The functor from the homotopy category of compact complexes to the derived category. -/
abbrev hoCompactComplexes : hoFunctor.obj (compactComplexes R : SSet.{u + 1}) ⥤
    DerivedCategory (ModuleCat.{u} R) :=
  (hoFunctor.map (compactComplexes R).ι).toFunctor ⋙ toDerived (ModuleCat.{u} R)

variable {R} in
/-- The homotopy category of compact complexes is the category of compact objects of the derived
category. -/
theorem exists_equivalence_compact {P : ObjectProperty (DerivedCategory (ModuleCat.{u} R))}
    (hP : ∀ K, P K ↔ factorsFiniteSums.{u} _ K) :
    ∃ e : hoFunctor.obj (compactComplexes R : SSet.{u + 1}) ≌ P.FullSubcategory,
      Nonempty (e.functor ⋙ P.ι ≅ hoCompactComplexes R) := by
  obtain ⟨_, _⟩ := SatakeTheory.OneLabel.full_faithful_fullSubcomplex_ι
    (C := derivedInfinityCategory (ModuleCat.{u} R)) {x | SSet.IsCardinalCompact.{u} ℵ₀ x}
  have h (x : hoFunctor.obj (compactComplexes R : SSet.{u + 1})) :
      P ((hoCompactComplexes R).obj x) := by
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective x
    exact (hP _).2 ((isCardinalCompact_iff_derived R x.1).1
      ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 x.2))
  let F := P.lift (hoCompactComplexes R) h
  have : F.EssSurj := ⟨fun K ↦ by
    have := essSurj_toDerived.{u, u} (A := ModuleCat.{u} R)
    obtain ⟨X, ⟨e⟩⟩ := this.mem_essImage K.obj
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
    have hx := (isCardinalCompact_iff_derived R x).2
      ((factorsFiniteSums.{u} _).prop_of_iso e.symm ((hP _).1 K.property))
    exact ⟨hoObj ⟨x, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hx⟩,
      ⟨P.ι.preimageIso e⟩⟩⟩
  let D : hoFunctor.obj (derivedInfinityCategory (ModuleCat.{u} R)) ⥤
    DerivedCategory (ModuleCat.{u} R) := toDerived _
  have : D.Full := full_toDerived
  have : D.Faithful := faithful_toDerived
  have : (hoCompactComplexes R).Full := Functor.Full.comp _ D
  have : (hoCompactComplexes R).Faithful := Functor.Faithful.comp _ D
  have : F.Full := inferInstanceAs (P.lift (hoCompactComplexes R) h).Full
  have : F.Faithful := inferInstanceAs (P.lift (hoCompactComplexes R) h).Faithful
  have : F.IsEquivalence := {}
  exact ⟨F.asEquivalence, ⟨Iso.refl _⟩⟩

end ComplementaryLemmas.FiniteEnhancement

end
