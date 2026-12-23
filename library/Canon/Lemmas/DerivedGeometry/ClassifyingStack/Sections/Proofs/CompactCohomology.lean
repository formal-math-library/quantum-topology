import Canon.Bridge.Proofs.InfinityCat.DerivedColimit.Cocomplete
import Canon.Lemmas.Algebra.Homology.DerivedCategory.GrothendieckTStructure
import Canon.Lemmas.CategoryTheory.Triangulated.LocalizingSubcategoryCompact
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.ComplexBridge.FiniteCohomology
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.FiniteObjects
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Proofs.OrthogonalModel
import Canon.Lemmas.InfinityCat.DerivedCategory.DerivedEquivalence
import Canon.Lemmas.InfinityCat.Proofs.StableGeneration
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# Compact representations have finite total cohomology

In the derived infinity-category of comodules a compact object is compact in the derived category,
as small colimits exist, and so has finite-dimensional total cohomology.

## Main results

* `DerivedGeometry.IsDerivedRepresentationCategory.finiteCohomology_of_isCardinalCompact`.
-/

universe u

open CategoryTheory Limits SSet Simplicial InfinityCat Opposite
open CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactThick

noncomputable section

namespace DerivedGeometry.IsDerivedRepresentationCategory

attribute [local instance] HasDerivedCategory.standard

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]
  {L : SSet.{u + 1}} {p : L ⟶ NFin.{u + 1}} {l : nerve (ComoduleTuple k H) ⟶ L}

/-- A compact object of the derived category of representations has finite total cohomology. -/
theorem finiteCohomology_of_isCardinalCompact (h : IsDerivedRepresentationCategory k H p l)
    {y : (underlying p : SSet.{u + 1}) _⦋0⦌}
    (hy : SSet.IsCardinalCompact.{u} Cardinal.aleph0 y) :
    y ∈ finiteCohomologyRepresentations p l := by
  obtain ⟨M, hM⟩ := h.exists_isPresentedBy y
  obtain ⟨e, he, hH⟩ := h.exists_derivedModel
  refine ⟨M, hM, M.hasFiniteTotalCohomology_iff.2 ?_⟩
  let A := Comod.{u, u, u} k H
  let F := DerivedHo.toDerived A
  have : F.IsEquivalence := DerivedHo.isEquivalence_toDerived.{_, u}
  let E := F.asEquivalence
  let : Preadditive ((truncation 2).obj (derivedInfinityCategory A)).HomotopyCategory :=
    Preadditive.ofFullyFaithful E.fullyFaithfulFunctor
  have : HasZeroObject ((truncation 2).obj (derivedInfinityCategory A)).HomotopyCategory := by
    obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := DerivedCategory A)
    exact ⟨E.inverse.obj Z, (IsZero.iff_id_eq_zero _).2
      (F.map_injective ((hZ.of_iso (E.counitIso.app Z)).eq_of_src _ _))⟩
  have : E.functor.Additive := E.fullyFaithfulFunctor.additive_ofFullyFaithful
  have hX := StableGeneration.factorsFiniteSums_of_isCardinalCompact
    (isCocomplete_derivedInfinityCategory.{u} A)
    ((he.isCardinalCompact_iff Cardinal.aleph0.{u} y).2 hy)
  have : HasCoproducts.{u} ((truncation 2).obj (derivedInfinityCategory A)).HomotopyCategory :=
    fun J => Adjunction.hasColimitsOfShape_of_equivalence F
  let X := F.obj (Truncated.HomotopyCategory.mk (e.app (op ⦋0⦌) y))
  have hX' : factorsFiniteSums.{u} (DerivedCategory A) X :=
    factorsFiniteSums_of_fullyFaithful (F := E.inverse)
      ((factorsFiniteSums.{u} _).prop_of_iso (E.unitIso.app _) hX)
  obtain ⟨h₁, h₂⟩ := Comod.finite_cohomology_of_factorsFiniteSums hX'
  have hi : ∀ i, Nonempty ((DerivedCategory.homologyFunctor A i).obj X ≅
      M.toCochain.homology i) := fun i =>
    ⟨DerivedHo.toDerivedHomologyIso _ i ≪≫ (hH y M hM i).some⟩
  refine ⟨h₁.subset fun i hi' hz => hi' (hz.of_iso (hi i).some.symm), fun i => ?_⟩
  have := h₂ i
  exact Module.Finite.equiv ((Comod.forget k H).mapIso (hi i).some).toLinearEquiv

end DerivedGeometry.IsDerivedRepresentationCategory

end
