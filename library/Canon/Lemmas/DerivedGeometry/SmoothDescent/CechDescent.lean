import Canon.DerivedGeometry.SmoothPoints
import Canon.Lemmas.DerivedGeometry.SmoothDescent.Bridge
import Canon.Lemmas.DerivedGeometry.SmoothDescent.CoveredDescent
import Canon.Lemmas.DerivedGeometry.SmoothDescent.FiniteSubcover
import Canon.Lemmas.DerivedGeometry.SmoothDescent.LocusPartsDescent
import Canon.Lemmas.DerivedGeometry.SmoothDescent.ProductCover
import Canon.Lemmas.InfinityCat.MarkedDescent.VertexUnion

/-!
# Descent to the dg points covered by an atlas

Over the slice of dg algebras under `R`, coCartesian sections of modules descend to the objects
receiving a map from a flat, finitely presented, jointly surjective family: finitely many members
cover, they factor through a faithfully flat map to their product, and the union over all finite
subfamilies follows.  When the covered dg points are, in every slice, those receiving a map from
such a family, sections descend to them and restriction to the Čech nerve is an equivalence.

## Main results

* `DerivedGeometry.descends_coveredObjects`
* `DerivedGeometry.Prestack.descends_coveredPoints_slice`
* `DerivedGeometry.Prestack.descends_coveredPoints`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MarkedPair (Descends baseAt)
open InfinityCat.MappingFamily (toBase)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

section Cover

variable
  (hflat : ∀ (R S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
    CommDGAlgCat.IsFaithfullyFlatMap φ →
    ∀ (X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ DGAlgebra k),
      IsAugmentedCechConerve (algebraEdge φ) X →
      X.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj WithInitial.star)) = algebraVertex R →
        InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
          (X ▷ NFin.{u + 1}) (nerveMap levelInclusion)))

include hflat

/-- **Sections descend to the objects receiving a map from a flat cover.** -/
theorem descends_coveredObjects {R : (semifreeAlgebras k).Obj} {ι : Type (u + 1)}
    {T : ι → (semifreeAlgebras k).Obj} (φ : ∀ i, R.1 ⟶ (T i).1)
    (hφ : ∀ i, CommDGAlgCat.IsFlatMap (φ i) ∧
      (CommDGAlgCat.homologyZeroMap (φ i)).FinitePresentation)
    (hcov : ∀ p : PrimeSpectrum R.1.homologyZero,
      ∃ i, p ∈ Set.range (PrimeSpectrum.comap (CommDGAlgCat.homologyZeroMap (φ i)))) :
    Descends (moduleFamilyProj k) (sliceBase R)
      (InfinityCat.fullSubcomplex _ (coveredObjects φ)).ι := by
  classical
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  obtain ⟨F₀, hF₀⟩ : ∃ F₀ : Finset ι, ∀ p : PrimeSpectrum R.1.homologyZero, ∃ i ∈ F₀,
      p ∈ Set.range (PrimeSpectrum.comap (CommDGAlgCat.homologyZeroMap (φ i))) := by
    let := fun i => (CommDGAlgCat.homologyZeroMap (φ i)).toAlgebra
    have : ∀ i, Module.Flat R.1.homologyZero (T i).1.homologyZero := fun i => (hφ i).1.1
    have : ∀ i, Algebra.FinitePresentation R.1.homologyZero (T i).1.homologyZero :=
      fun i => (hφ i).2
    exact Algebra.exists_finset_range_comap_cover hcov
  refine MarkedPair.descends_fullSubcomplex_iUnion (isCoCartesianFamily_moduleFamilyProj k).1 _ _ F₀
    fun F hF => ?_
  let e : Fin (Fintype.card F) → ι := fun j => ((Fintype.equivFin F).symm j).1
  have he : ∀ i ∈ F, ∃ j, e j = i := fun i hi =>
    ⟨Fintype.equivFin F ⟨i, hi⟩, congrArg Subtype.val ((Fintype.equivFin F).symm_apply_apply _)⟩
  have hU : (⋃ i ∈ F, imageVertices (altSlice.forget (SSet.const (altSlice.edgeVertex
      (algebraVertex R) (algebraEdge (φ i))) :
      Δ[0] ⟶ altSlice (SSet.const (algebraVertex R) : Δ[0] ⟶ DGAlgebra k)))) =
      coveredObjects fun j => φ (e j) := by
    ext a
    simp only [coveredObjects, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨i, hi, ha⟩
      obtain ⟨j, rfl⟩ := he i hi
      exact ⟨j, ha⟩
    · rintro ⟨j, ha⟩
      exact ⟨e j, ((Fintype.equivFin F).symm j).2, ha⟩
  rw [hU]
  obtain ⟨S, ψ, π, hπ, hψ, hbij⟩ := exists_product_cover (R := R) (fun j => T (e j)) (fun j => φ (e j))
    (fun j => (hφ (e j)).1) fun p => by
      obtain ⟨i, hi, hp⟩ := hF₀ p
      obtain ⟨j, rfl⟩ := he i (hF hi)
      exact ⟨j, hp⟩
  obtain ⟨r, hr, hinit⟩ := isStronglyInitial_idempotentLocus _ π hbij
  exact descends_coveredObjects_of_product hflat (fun _ r' hr' => descends_locusParts r' hr')
    _ ψ π hπ hψ r hr hinit

/-- **Sections descend to the dg points covered by a family, in a slice**, if there these are
the objects receiving a map from a flat cover. -/
theorem Prestack.descends_coveredPoints_slice (Y : Prestack k)
    (W : Set ((dgPoints Y : SSet.{u + 1}) _⦋0⦌)) (x : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    {R : (semifreeAlgebras k).Obj}
    (hR : SSet.const x ≫ dgPoints.algebra Y =
      (SSet.const (algebraVertex R) : Δ[0] ⟶ DGAlgebra k))
    (h : ∃ (ι : Type (u + 1)) (T : ι → (semifreeAlgebras k).Obj) (φ : ∀ i, R.1 ⟶ (T i).1),
        (∀ i, CommDGAlgCat.IsFlatMap (φ i) ∧
          (CommDGAlgCat.homologyZeroMap (φ i)).FinitePresentation) ∧
        (∀ p : PrimeSpectrum R.1.homologyZero,
          ∃ i, p ∈ Set.range (PrimeSpectrum.comap (CommDGAlgCat.homologyZeroMap (φ i)))) ∧
        ∀ a, (altSlice.forget (SSet.const x : Δ[0] ⟶ (dgPoints Y : SSet.{u + 1}))).app _ a ∈ W ↔
          ∃ i, Nonempty (Edge (altSlice.edgeVertex (algebraVertex R) (algebraEdge (φ i)))
            ((altSlice.postcomp (dgPoints.algebra Y) hR).app _ a))) :
    Descends (moduleFamilyProj k)
      (altSlice.forget (SSet.const x : Δ[0] ⟶ (dgPoints Y : SSet.{u + 1})) ≫
        baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1))
      (InfinityCat.fullSubcomplex _ {a | (altSlice.forget
        (SSet.const x : Δ[0] ⟶ (dgPoints Y : SSet.{u + 1}))).app _ a ∈ W}).ι := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  have hY : SSet.leftFibrations (dgPoints.algebra Y) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) (isPullback_dgPoints Y) Y.2
  obtain ⟨ι, T, φ, hφ, hcov, hW⟩ := h
  have hd := MarkedPair.descends_toBase_of_trivialFibration hq.1
    (altSlice.trivialFibrations_postcomp_vertex hY x hR) _ _
    (descends_coveredObjects hflat φ hφ hcov)
  rw [← Category.assoc (altSlice.postcomp _ _), altSlice.postcomp_forget, Category.assoc,
    show dgPoints.algebra Y ≫ lift (𝟙 (DGAlgebra k)) (SSet.const (NFin.pt.{u + 1} 1)) =
      baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) by
      rw [baseAt, lift_whiskerRight, Category.id_comp, comp_lift, comp_const,
        Category.comp_id]] at hd
  have hset : {a | (altSlice.forget
      (SSet.const x : Δ[0] ⟶ (dgPoints Y : SSet.{u + 1}))).app _ a ∈ W} =
      {a | (altSlice.postcomp (dgPoints.algebra Y) hR).app _ a ∈ coveredObjects φ} :=
    Set.ext fun a => (hW a).trans
      (by simp only [coveredObjects, Set.mem_iUnion, mem_imageVertices_forget_iff,
        Set.mem_ofPred_eq])
  rw [hset]
  obtain ⟨e, he, hec⟩ := MappingFamily.exists_iso_family_fullSubcomplex (coveredObjects φ)
    (altSlice.postcomp (dgPoints.algebra Y) hR)
  rw [← hec]
  exact hd.comp (MarkedPair.descends_of_isIso hq.1 e)

/-- **Sections descend to the dg points covered by a family**, if in every slice these are the
objects receiving a map from a flat cover. -/
theorem Prestack.descends_coveredPoints (Y : Prestack k)
    (W : Set ((dgPoints Y : SSet.{u + 1}) _⦋0⦌))
    (hcover : ∀ (x : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) {R : (semifreeAlgebras k).Obj}
      (hR : SSet.const x ≫ dgPoints.algebra Y =
        (SSet.const (algebraVertex R) : Δ[0] ⟶ DGAlgebra k)),
      ∃ (ι : Type (u + 1)) (T : ι → (semifreeAlgebras k).Obj) (φ : ∀ i, R.1 ⟶ (T i).1),
        (∀ i, CommDGAlgCat.IsFlatMap (φ i) ∧
          (CommDGAlgCat.homologyZeroMap (φ i)).FinitePresentation) ∧
        (∀ p : PrimeSpectrum R.1.homologyZero,
          ∃ i, p ∈ Set.range (PrimeSpectrum.comap (CommDGAlgCat.homologyZeroMap (φ i)))) ∧
        ∀ a, (altSlice.forget (SSet.const x : Δ[0] ⟶ (dgPoints Y : SSet.{u + 1}))).app _ a ∈ W ↔
          ∃ i, Nonempty (Edge (altSlice.edgeVertex (algebraVertex R) (algebraEdge (φ i)))
            ((altSlice.postcomp (dgPoints.algebra Y) hR).app _ a))) :
    Descends (moduleFamilyProj k)
      (baseAt (dgPoints.algebra Y ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1))
      (InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1}) W).ι := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have := Prestack.quasicategory_dgPoints Y
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  refine MarkedPair.descends_of_forall_slice hq _ fun x => ?_
  obtain ⟨R, hR⟩ : ∃ R, algebraVertex R = (dgPoints.algebra Y).app _ x :=
    ⟨algebraOf _, algebraVertex_algebraOf _⟩
  have hxR : SSet.const x ≫ dgPoints.algebra Y =
      (SSet.const (algebraVertex R) : Δ[0] ⟶ DGAlgebra k) := by rw [hR, SSet.const_comp]
  obtain ⟨e, he, hec⟩ := MappingFamily.exists_iso_family_fullSubcomplex W
    (altSlice.forget (SSet.const x : Δ[0] ⟶ (dgPoints Y : SSet.{u + 1})))
  rw [← (IsIso.inv_comp_eq e).2 hec.symm]
  exact (Prestack.descends_coveredPoints_slice hflat Y W x hxR (hcover x hxR)).comp
    (MarkedPair.descends_of_isIso hq.1 _)

end Cover

end DerivedGeometry

end
