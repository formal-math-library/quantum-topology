import Canon.Lemmas.Algebra.Homology.DerivedCategory.NoetherianHomology
import Canon.Lemmas.ComplementaryLemmas.StableBridge.CompactGeneration
import Canon.Lemmas.CategoryTheory.Triangulated.CompactEquivalences
import Canon.Lemmas.InfinityCat.Generation.DiscreteCoproducts
import Canon.Lemmas.InfinityCat.RightComplete.TruncationEdge
import Canon.Lemmas.FurtherNotions.StableExample.Accessible

/-!
# Compact complexes of modules are bounded

Over a noetherian ring a compact object of the derived infinity-category of modules has homology in
finitely many degrees.

## Main results

* `ComplementaryLemmas.isCompactlyGenerated_derived`
* `ComplementaryLemmas.exists_mem_coconnectiveUpTo_of_isCardinalCompact`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial
  InfinityCat InfinityCat.DerivedHo FurtherTheory.DerivedInfinityCategory
open CategoryTheory.Triangulated.CompactThick FurtherNotions.StableExample
open scoped Cardinal

noncomputable section

namespace ComplementaryLemmas

variable (R : Type u) [Ring R]

/-- The derived infinity-category of a ring is compactly generated. -/
theorem isCompactlyGenerated_derived :
    SSet.IsCompactlyGenerated.{u} (derivedInfinityCategory (ModuleCat.{u} R)) := by
  have hC := isStableCategory_derivedInfinityCategory (ModuleCat.{u} R)
  have := hC.quasicategory
  have hp := isPresentable_derived R
  obtain ⟨x, -, -, hx⟩ := exists_isCompactGenerator R
  have h := (FurtherNotions.Generation.isCompactGenerator_iff hC hp.1 hp.2.1 x).1 hx
  exact (isCompactlyGenerated_iff hp).2 ⟨{x}, (FurtherNotions.Generation.isCompactlyGeneratedBy_iff hC
    hp _).2 ⟨inferInstance, fun _ h' => h' ▸ h.1, h.2⟩⟩

variable {R}

attribute [local instance] HasDerivedCategory.standard in
/-- **Over a noetherian ring the compact complexes of modules are bounded above** in the homological
indexing, that is, bounded below in cohomological degrees. -/
theorem exists_mem_coconnectiveUpTo_of_isCardinalCompact [IsNoetherianRing R]
    {y : (derivedInfinityCategory (ModuleCat.{u} R)) _⦋0⦌} (hy : SSet.IsCardinalCompact.{u} ℵ₀ y) :
    ∃ n : ℤ, y ∈ coconnectiveUpTo (derivedInfinityCategory (ModuleCat.{u} R))
      (derivedLE (ModuleCat.{u} R) 0) n := by
  let C := derivedInfinityCategory (ModuleCat.{u} R)
  have hC : IsStableCategory C := isStableCategory_derivedInfinityCategory (ModuleCat.{u} R)
  have hco : SSet.IsCocomplete.{u} C := isCocomplete_derivedInfinityCategory.{u} (ModuleCat.{u} R)
  have := hC.quasicategory
  have := locallySmall_hoFunctor_derived R
  let _ : Preadditive (hoFunctor.obj C) := hoPreadditive hC
  let _ : HasShift (hoFunctor.obj C) ℤ := suspensionHasShift hC
  have : HasZeroObject (hoFunctor.obj C) := hasZeroObject_hoFunctor hC.exists_zero
  have : ∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive :=
    additive_shiftFunctor_hoFunctor hC
  let _ : Pretriangulated (hoFunctor.obj C) := cofiberPretriangulated hC (suspensionShiftIso hC)
  have : HasCoproducts.{u} (hoFunctor.obj C) := DiscreteDiagram.hasCoproducts.{u, u + 1} hco
  have : HasBinaryBiproducts (hoFunctor.obj C) := hasBinaryBiproducts_hoFunctor hC
  obtain ⟨x, i, hi⟩ := exists_vertex_replacement.{u}
    ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R))
  have key := ((FurtherTheory.isCompactlyGenerated_of_generator (φ := suspensionShiftIso hC)
    (fun _ => Iff.rfl) hC hco (factorsFiniteSums_free i) fun Z hZ =>
      isZero_of_isCompactGenerator (φ := suspensionShiftIso hC) hC (fun _ => Iff.rfl)
        (isCompactGenerator_free i) hZ).2 y).1 hy
  let F : hoFunctor.obj C ⥤ DerivedCategory (ModuleCat.{u} R) := toDerived _
  have : F.IsEquivalence := isEquivalence_toDerived.{_, u}
  have : F.PreservesZeroMorphisms := inferInstance
  have : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBinaryProducts F
  have : F.Additive := Functor.additive_of_preservesBinaryBiproducts F
  obtain ⟨-, N, hN⟩ := DerivedCategory.noetherianHomology_of_factorsFiniteSums
    ((Triangulated.factorsFiniteSums_obj_iff F (hoObj y)).2 key)
  refine ⟨-(-|N|), (RightCompleteness.mem_coconnectiveUpTo_iff (hasConeCofibres_derived _) hC y _).2
    ((CochainComplex.isGE_iff _ _).2 fun n hn => ?_)⟩
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  refine (hN n ?_).of_iso (toDerivedHomologyIso y n).symm
  rw [abs_of_neg (hn.trans_le (neg_nonpos.2 (abs_nonneg N)))]
  exact (le_abs_self N).trans_lt (lt_neg_of_lt_neg hn)

end ComplementaryLemmas
