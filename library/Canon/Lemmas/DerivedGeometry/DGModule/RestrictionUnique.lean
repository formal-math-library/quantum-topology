import Canon.Lemmas.DerivedGeometry.BaseChange.QuasiIsoEdges
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.CartesianComparison

/-!
# Restriction of scalars is unique

The quasi-isomorphisms are the Cartesian edges of the modules over semifree algebras.  So the
restrictions of scalars along a map of algebras are naturally equivalent.

## Main results

* `DerivedGeometry.isCartesianEdge_moduleOneProj_iff`
* `DerivedGeometry.IsRestrictionOfScalars.areNaturallyEquivalent`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- An edge of single modules is Cartesian over the algebras exactly when it is a
quasi-isomorphism. -/
theorem isCartesianEdge_moduleOneProj_iff
    (e : (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}) _⦋1⦌) :
    SSet.IsCartesianEdge (moduleOneProj k) e ↔ IsQuasiIsoEdge e.1 := by
  obtain ⟨X, Y, f, rfl⟩ := SemifreePair.exists_edgeOne_eq e
  exact (SemifreePair.isCartesianEdge_edgeOne_iff f).trans
    (SemifreePair.isQuasiIsoEdge_edge_iff f).symm

variable {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} {φ : R.1 ⟶ S.1}

/-- **Restriction of scalars is unique** up to natural equivalence. -/
theorem IsRestrictionOfScalars.areNaturallyEquivalent {G G' : moduleCategory S ⟶ moduleCategory R}
    (hG : IsRestrictionOfScalars φ G) (hG' : IsRestrictionOfScalars φ G') :
    AreNaturallyEquivalent G G' := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : InnerFibration (moduleOneProj k) :=
    ⟨MorphismProperty.of_isPullback (isPullback_moduleOneProj (k := k))
      (innerFibration_moduleFamilyProj k).mem⟩
  obtain ⟨h, hA, hN, h₀, h₁, hq⟩ := hG
  obtain ⟨h', hA', hN', h₀', h₁', hq'⟩ := hG'
  let E := InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)
  have hι : ∀ T : {R : CommDGAlgCat.{u} k // IsSemifree R},
      (moduleFibreIso (algebraVertex T)).hom ≫ moduleCategoryIncl T =
        (InfinityCat.fibre (moduleOneProj k) (algebraVertex T)).ι ≫ E.ι := fun T =>
    fibreFibreIso_hom_ι _ _ _ _
  have hι' : ∀ T : {R : CommDGAlgCat.{u} k // IsSemifree R},
      (moduleFibreIso (algebraVertex T)).inv ≫
        (InfinityCat.fibre (moduleOneProj k) (algebraVertex T)).ι ≫ E.ι = moduleCategoryIncl T :=
    fun T => (Iso.inv_comp_eq _).2 (hι T).symm
  let l : moduleCategory S ⊗ Δ[1] ⟶ E := Subcomplex.lift h (range_le_fibre _ _ _ hN)
  let l' : moduleCategory S ⊗ Δ[1] ⟶ E := Subcomplex.lift h' (range_le_fibre _ _ _ hN')
  have hl : l ≫ E.ι = h := Subcomplex.lift_ι _ _
  have hl' : l' ≫ E.ι = h' := Subcomplex.lift_ι _ _
  obtain ⟨η, η₀, η₁, hη⟩ := exists_cartesian_comparison (p := moduleOneProj k) (algebraEdge φ)
    ((moduleFibreIso _).hom ≫ G' ≫ (moduleFibreIso _).inv)
    ((moduleFibreIso (algebraVertex S)).hom ▷ Δ[1] ≫ l')
    (by rw [Category.assoc, reassoc_of% hl', hA', whiskerRight_snd_assoc])
    (by
      rw [← cancel_mono E.ι, ι₀_comp_assoc, Category.assoc, Category.assoc, hl', h₀']
      simp only [Category.assoc, hι'])
    (by rw [← cancel_mono E.ι, ι₁_comp_assoc, Category.assoc, Category.assoc, hl', h₁', hι])
    (fun d => by
      rw [lift_whiskerRight_assoc, const_comp, isCartesianEdge_moduleOneProj_iff]
      exact hq' _)
    l (by rw [reassoc_of% hl, hA]) (moduleFibreIso _).inv
    (by rw [← cancel_mono E.ι, Category.assoc, Category.assoc, hl, h₁, hι'])
    (G ≫ (moduleFibreIso _).inv)
    (by rw [← cancel_mono E.ι, Category.assoc, hl, h₀]; simp only [Category.assoc, hι'])
  refine ⟨η ≫ (moduleFibreIso _).hom, ?_, ?_, fun x => ?_⟩
  · rw [reassoc_of% η₀, Iso.inv_hom_id, Category.comp_id]
  · rw [reassoc_of% η₁, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  · refine isInvertibleEdge_of_edge_eq ?_
      (((hη x).2 ((isCartesianEdge_moduleOneProj_iff _).2 (hq x))).map (moduleFibreIso _).hom)
    exact ((SSet.yonedaEquiv_comp (lift (SSet.const x) (𝟙 Δ[1]) ≫ η)
      (moduleFibreIso (algebraVertex R)).hom).symm.trans
        (congrArg SSet.yonedaEquiv (Category.assoc _ _ _)))

end DerivedGeometry
