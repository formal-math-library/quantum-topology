import Canon.Bridge.Proofs.DerivedGeometry.ModuleCompact
import Canon.Bridge.Proofs.DerivedGeometry.ModulePresentable
import Canon.Bridge.Proofs.DerivedGeometry.ModuleSectionsStable
import Canon.Lemmas.DerivedGeometry.DG.Proofs.ModuleSectionsValues
import Canon.Lemmas.DerivedGeometry.DGModule.ShiftDetection
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.LocalisationUniversal
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Tower
import Canon.Lemmas.InfinityCat.ConservativeReflection

/-!
# The value at the universal point detects the structure of the crystals

Every classical point receives a map from the universal one, so coCartesian sections over the
points are detected by their value there: the value reflects invertible morphisms and preserves
small colimits, and detects maps that preserve them.

## Main results

* `DerivedGeometry.SmoothCrystals.PointModels.isStableCategory_sections`;
* `DerivedGeometry.SmoothCrystals.PointModels.hasColimitsOfShape_sections`;
* `DerivedGeometry.SmoothCrystals.PointModels.isInvertibleEdge_iff_evalUniversal`;
* `DerivedGeometry.SmoothCrystals.PointModels.preservesColimitsOfShape_of_comp_evalUniversal`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace DerivedGeometry.SmoothCrystals.PointModels

variable {k R : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R] {Q : PointModels k R}

attribute [local instance] functionsModule

omit [CharZero k] in
/-- Every point receives an edge from the universal one. -/
theorem nonempty_edge_universalVertex (x : (nerve (ClassicalPoint k R)) _⦋0⦌) :
    Nonempty (Edge (universalVertex (k := k) (R := R)) x) := by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
  exact ⟨nerve.edgeMk (ClassicalPoint.fromUniversal a)⟩

variable (Q) in
omit [CharZero k] in
/-- The value at the universal point is the value of sections of modules at that vertex. -/
theorem evalUniversal_eq_moduleSectionsValueAt :
    Q.evalUniversal =
      moduleSectionsValueAt Q.pointAlgebras universalVertex Q.pointAlgebras_universalVertex := by
  have : Mono (moduleCategoryIncl Q.universalAlg) := by
    unfold moduleCategoryIncl
    infer_instance
  rw [← cancel_mono (moduleCategoryIncl Q.universalAlg), Q.evalUniversal_incl]
  exact (moduleSectionsValueAt_ι _ _ _).symm

/-- An edge of crystals is invertible exactly when its value at the universal point is. -/
theorem isInvertibleEdge_iff_evalUniversal {x y : Q.sections _⦋0⦌} (e : Edge x y) :
    IsInvertibleEdge e ↔ IsInvertibleEdge (e.map Q.evalUniversal) := by
  refine ⟨fun he => he.map _, fun he => ?_⟩
  have hc : IsConservative Q.evalUniversal := Q.evalUniversal_eq_moduleSectionsValueAt ▸
    isConservative_moduleSectionsValueAt _ (nonempty_edge_universalVertex (k := k) (R := R)) _
  exact hc e he

/-- The modules over each algebra are presentable. -/
theorem isPresentable_moduleCategory_field (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    ∃ h : Quasicategory (moduleCategory R), @IsPresentable.{u} (moduleCategory R) h :=
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  isPresentable_moduleCategory_of_detecting R Cardinal.isRegular_aleph0 _
    (Set.forall_mem_range.2 (isCardinalCompact_shift_unit R))
    (detectsInvertible_unitShifts R)

variable (Q) in
/-- The crystals form a stable infinity-category. -/
theorem isStableCategory_sections : IsStableCategory Q.sections :=
  isStableCategory_moduleSectionsUnderlying Q.pointAlgebras isPresentable_moduleCategory_field

variable (Q) in
/-- The crystals have small colimits. -/
theorem hasColimitsOfShape_sections {L : SSet.{u + 1}} (hL : ∀ n, Small.{u} (L.obj n)) :
    HasColimitsOfShape L Q.sections := by
  have := quasicategory_dgAlgebra k
  have hM := isCoCartesianFibration_moduleFamilyProj k
  obtain ⟨Ψ, -⟩ := exists_moduleSectionsIso hM Q.pointAlgebras
  have hpres := isPresentable_moduleCategory_field (k := k)
  exact HasColimitsOfShape.of_iso Ψ (hasColimitsOfShape_coCartesianSections (L := L)
    (hM.of_isPullback isPullback_moduleOneProj) rfl
    (fun v => hasColimitsOfShape_moduleOne hpres v hL) fun f =>
      let ⟨G, hG, hGc, _⟩ := exists_isAssociatedFunctor_moduleOne_field hpres f
      ⟨G, hG, hGc L hL⟩)

/-- The value at the universal point preserves small colimits. -/
theorem preservesColimitsOfShape_evalUniversal {L : SSet.{u + 1}}
    (hL : ∀ n, Small.{u} (L.obj n)) : PreservesColimitsOfShape L Q.evalUniversal :=
  Q.evalUniversal_eq_moduleSectionsValueAt ▸ preservesColimitsOfShape_moduleSectionsValueAt _
    isPresentable_moduleCategory_field _ _ hL

/-- A map into the crystals preserves colimits of a small shape if its value at the universal
point does. -/
theorem preservesColimitsOfShape_of_comp_evalUniversal {C L : SSet.{u + 1}}
    (hL : ∀ n, Small.{u} (L.obj n)) {F : C ⟶ Q.sections}
    (hF : PreservesColimitsOfShape L (F ≫ Q.evalUniversal)) : PreservesColimitsOfShape L F := by
  intro c x hc
  have := Q.isStableCategory_sections.quasicategory
  have := quasicategory_moduleCategory Q.universalAlg
  obtain ⟨h, a, hd, hh⟩ := Q.hasColimitsOfShape_sections hL (ι₀ ≫ c ≫ F)
  refine IsColimitCocone.of_comp_of_reflects
    (fun e => (isInvertibleEdge_iff_evalUniversal e).2) hh
    (preservesColimitsOfShape_evalUniversal hL _ _ hh) hd.symm
    (ι₁_comp_comp_eq_const F hc.1) ?_
  rw [Category.assoc]
  exact hF _ _ hc

end DerivedGeometry.SmoothCrystals.PointModels

end
