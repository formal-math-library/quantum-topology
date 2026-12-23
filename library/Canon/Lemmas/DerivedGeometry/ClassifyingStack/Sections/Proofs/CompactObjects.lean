import Canon.Bridge.Proofs.InfinityCat.DerivedColimit.CompactClass
import Canon.Lemmas.AffineGroup.Cohomological.Dimension
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Proofs.CompactCohomology
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Proofs.Orthogonal

/-!
# The compact and the coconnective representations

The objects of finite total cohomology of the derived category of representations of an affine
group of finite type in characteristic zero are compact in the derived category, so they are its
compact objects.  The coconnective representations are the right orthogonal of the connective
ones.

## Main results

* `DerivedGeometry.IsDerivedRepresentationCategory.isCardinalCompact_iff_finiteCohomology`;
* `DerivedGeometry.IsDerivedRepresentationCategory.rightOrthogonal_connective_eq_coconnective`.
-/

universe w v u

open CategoryTheory Limits SSet Simplicial InfinityCat Opposite EnrichedDGCategory
open CategoryTheory.Triangulated.CompactThick

noncomputable section

namespace DerivedGeometry.IsDerivedRepresentationCategory

attribute [local instance] HasDerivedCategory.standard

section Orthogonal

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]
  {L : SSet.{u + 1}} {p : L ⟶ NFin.{u + 1}} {l : nerve (ComoduleTuple k H) ⟶ L}

/-- The coconnective representations are the right orthogonal of the connective ones. -/
theorem rightOrthogonal_connective_eq_coconnective (h : IsDerivedRepresentationCategory k H p l) :
    InfinityCat.rightOrthogonal (underlying p : SSet.{u + 1}) (connectiveRepresentations p l) =
      coconnectiveRepresentations p l :=
  h.rightOrthogonal_connectiveRepresentations
    (isStableCategory_derivedInfinityCategory _) (DerivedHo.hasConeCofibres_derived _)

end Orthogonal

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {L : SSet.{u + 1}} {p : L ⟶ NFin.{u + 1}}
  {l : nerve (ComoduleTuple k H) ⟶ L}

/-- An object of finite total cohomology of the derived category of representations is
compact. -/
theorem isCardinalCompact_of_finiteCohomology (h : IsDerivedRepresentationCategory k H p l)
    {y : (underlying p : SSet.{u + 1}) _⦋0⦌} (hy : y ∈ finiteCohomologyRepresentations p l) :
    SSet.IsCardinalCompact.{u} Cardinal.aleph0 y := by
  obtain ⟨M, hM, hfin⟩ := hy
  obtain ⟨e, he, hH⟩ := h.exists_derivedModel
  obtain ⟨N, hN⟩ := AffineGroup.exists_hasInjectiveDimensionLT k H
  refine (he.isCardinalCompact_iff Cardinal.aleph0.{u} y).1
    (isCardinalCompact_derived_of_factorsFiniteSums.{u + 1, u} (A := Comod.{u, u, u} k H) ?_)
  obtain ⟨h₁, h₂⟩ := M.hasFiniteTotalCohomology_iff.1 hfin
  have hi : ∀ i, Nonempty ((DerivedCategory.homologyFunctor (Comod.{u, u, u} k H) i).obj
      ((DerivedHo.toDerived _).obj (hoObj (e.app (op ⦋0⦌) y))) ≅ M.toCochain.homology i) :=
    fun i => ⟨DerivedHo.toDerivedHomologyIso _ i ≪≫ (hH y M hM i).some⟩
  refine Comod.factorsFiniteSums_of_finite N hN _
    (h₁.subset fun i hi' hz => hi' (hz.of_iso (hi i).some)) fun i => ?_
  have := h₂ i
  exact Module.Finite.equiv ((Comod.forget k H).mapIso (hi i).some.symm).toLinearEquiv

/-- The compact objects of the derived category of representations are the objects of finite
total cohomology. -/
theorem isCardinalCompact_iff_finiteCohomology (h : IsDerivedRepresentationCategory k H p l)
    (y : (underlying p : SSet.{u + 1}) _⦋0⦌) :
    SSet.IsCardinalCompact.{u} Cardinal.aleph0 y ↔ y ∈ finiteCohomologyRepresentations p l :=
  ⟨h.finiteCohomology_of_isCardinalCompact, h.isCardinalCompact_of_finiteCohomology⟩

end DerivedGeometry.IsDerivedRepresentationCategory

end
