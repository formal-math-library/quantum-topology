import Canon.Lemmas.DerivedGeometry.CotangentSpace.Unique
import Canon.Lemmas.FurtherTheory.DerivedInfinityCategory.SquareTail
import Canon.Lemmas.InfinityCat.CartesianEquivalenceOver

/-!
# Invariance of the cotangent space under homotopy equivalence

A homotopy equivalence of complexes is an invertible edge of their differential graded nerve, so
the two complexes have the same maps to simplicial modules.  So the complexes of projective modules
that are homotopy equivalent to a cotangent space are exactly the cotangent spaces at this point.

## Main results

* `MainEquivalence.isInvertibleEdge_chainEdge`: the invertible edge.
* `MainEquivalence.exists_isEquivalenceOver_mapsFrom`: the maps.
* `MainEquivalence.isCotangentSpace_iff_nonempty_homotopyEquiv`: the cotangent spaces at a point.
-/

universe v u

open CategoryTheory Simplicial Opposite Limits SSet InfinityCat DerivedGeometry EnrichedDGCategory
  LanglandsSpectral InfinityCat.DGNerve DerivedRectification

noncomputable section

namespace MainEquivalence

/-- A homotopy equivalence is an invertible edge of the differential graded nerve. -/
theorem isInvertibleEdge_chainEdge {A : Type u} [Category.{v} A] [Abelian A]
    {a b : ChainComplex A ℤ} (e : HomotopyEquiv (reindexUp A a) (reindexUp A b)) :
    (dgNerve ℤ (ChainComplex A ℤ)).IsInvertibleEdge (chainEdge e.hom) := by
  obtain ⟨z, hz⟩ := CochainComplex.HomComplex.Cochain.equivHomotopy _ _ e.homotopyHomInvId
  obtain ⟨z', hz'⟩ := CochainComplex.HomComplex.Cochain.equivHomotopy _ _ e.homotopyInvHomId
  let t := triangle e.hom e.inv (𝟙 _) z (by rw [hz, add_sub_cancel_right])
  let t' := triangle e.inv e.hom (𝟙 _) z' (by rw [hz', add_sub_cancel_right])
  let D := dgNerve ℤ (ChainComplex A ℤ)
  refine ⟨{
    inv := SSet.Edge.mk (chainEdge e.inv)
      (simplex_zero_ext (funext fun i => match i with | 0 => rfl))
      (simplex_zero_ext (funext fun i => match i with | 0 => rfl))
    homInvId := SSet.Edge.CompStruct.mk t ?_ ?_ ?_
    invHomId := SSet.Edge.CompStruct.mk t' ?_ ?_ ?_ }⟩
  all_goals exact simplex_one_ext (funext fun i => match i with
    | 0 => rfl
    | 1 => rfl) HEq.rfl

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k} {L L' : ChainComplex (ModuleCat.{u} K) ℤ}

/-- **Homotopy equivalent complexes have the same maps.** -/
theorem exists_isEquivalenceOver_mapsFrom (e : HomotopyEquiv (reindexUp _ L) (reindexUp _ L')) :
    ∃ f : mapsFrom L ⟶ mapsFrom L', IsEquivalenceOver (mapsFrom.proj L) (mapsFrom.proj L') f := by
  let s : (underVertex (complexVertex L')) _⦋0⦌ := ⟨chainEdge e.symm.hom,
    simplex_zero_ext (funext fun i => match i with | 0 => rfl)⟩
  have hs : IsStronglyInitial s :=
    FurtherTheory.DerivedInfinityCategory.isStronglyInitial_of_invertible
      (isInvertibleEdge_chainEdge e.symm)
  have h := underVertex.leftFibrations_forget (complexVertex L)
  have h' := underVertex.leftFibrations_forget (complexVertex L')
  obtain ⟨f, hf, hfs⟩ := leftFibrations.exists_map_of_isStronglyInitial h'
    (underVertex.forget (complexVertex L)) (underVertex.isStronglyInitial_idVertex _) s
    (simplex_zero_ext (funext fun i => match i with | 0 => rfl))
  have hfe := (leftFibrations.isEquivalence_of_isStronglyInitial h h' f hf
    (underVertex.isStronglyInitial_idVertex _) (hfs ▸ hs)).isEquivalenceOver
      (leftFibrations.isCoCartesianFibration h) (leftFibrations.isCoCartesianFibration h') hf
  obtain ⟨g, -, hg⟩ := hfe.exists_baseChange (leftFibrations.isCoCartesianFibration h)
    (leftFibrations.isCoCartesianFibration h')
    (IsPullback.of_hasPullback _ (simplicialModulesToComplexes K))
    (IsPullback.of_hasPullback _ (simplicialModulesToComplexes K))
  exact ⟨g, hg⟩

variable {Y : Prestack k} {σ : Y.points _⦋0⦌}

open Prestack in
/-- **Cotangent spaces are determined up to homotopy, and closed under it.** -/
theorem isCotangentSpace_iff_nonempty_homotopyEquiv (h : IsCotangentSpace K Y σ L) :
    IsCotangentSpace K Y σ L' ↔ (∀ i, Projective (L'.X i)) ∧ (∃ n : ℤ, ∀ i < n, IsZero (L'.X i)) ∧
      Nonempty (HomotopyEquiv L L') := by
  refine ⟨fun h' => ⟨h'.2.1, h'.2.2.1, nonempty_homotopyEquiv_of_isCotangentSpace h h'⟩,
    fun ⟨hp, hb, ⟨H⟩⟩ => ?_⟩
  obtain ⟨hσ, -, -, e, he⟩ := h
  obtain ⟨f, hf⟩ := exists_isEquivalenceOver_mapsFrom (cochainHomotopyEquiv H)
  exact ⟨hσ, hp, hb, e ≫ f, he.comp hf
    (leftFibrations.isCoCartesianFibration (leftFibrations_deformationsOver hσ))⟩

end MainEquivalence

end
