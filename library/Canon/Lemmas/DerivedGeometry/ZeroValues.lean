import Canon.Lemmas.DerivedGeometry.BaseChange.Dictionary
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyLifts
import Canon.Lemmas.DerivedGeometry.DGModule.ModuleZeroVertex
import Canon.Lemmas.DerivedGeometry.ZeroSheaf
import Canon.Lemmas.InfinityCat.MarkedDescent.VanishingValues
import Canon.Lemmas.InfinityCat.StableSections.SectionsOverZero

/-!
# Zero sheaves by their values

Over a field of characteristic zero the modules without generators are zero objects of the
modules over each algebra, and base change keeps zero modules.  So a quasi-coherent sheaf is a zero
object exactly when its values at the dg points are, as for the zero sheaf.

## Main results

* `DerivedGeometry.isZeroVertex_zeroModuleAt`, `DerivedGeometry.isFibreZero_moduleOne_target`:
  zero modules exist and are kept by base change.
* `DerivedGeometry.Prestack.isZeroVertex_qcoh_iff`,
  `DerivedGeometry.Prestack.isZeroVertex_zeroSheaf`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k]

variable (k) in
/-- The module without generators over each algebra, among the modules. -/
def zeroModuleOne :
    DGAlgebra k ⟶ (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}) :=
  Subcomplex.lift (zeroSheafSection k) (range_le_fibre _ _ _ (zeroSheafSection_toNFin k))

theorem zeroModuleOne_proj : zeroModuleOne k ≫ moduleOneProj k = 𝟙 _ := by
  rw [zeroModuleOne, moduleOneProj, Subcomplex.lift_ι_assoc, zeroSheafSection_toAlgebra]

theorem zeroModuleOne_proj_app {d : SimplexCategoryᵒᵖ} (s : (DGAlgebra k).obj d) :
    (moduleOneProj k).app _ ((zeroModuleOne k).app _ s) = s :=
  congrArg (fun φ : DGAlgebra k ⟶ DGAlgebra k => φ.app d s) zeroModuleOne_proj

variable (k) in
/-- The module without generators over an algebra, in its fibre. -/
abbrev zeroModuleAt (s : (DGAlgebra k) _⦋0⦌) :
    (InfinityCat.fibre (moduleOneProj k) s : SSet.{u + 1}) _⦋0⦌ :=
  ⟨(zeroModuleOne k).app _ s, (vertex_mem_fibre_iff _ _ _).2 (zeroModuleOne_proj_app s)⟩

/-- A module without generators is zero among the modules over its algebra. -/
theorem isZeroVertex_zeroModuleAt (s : (DGAlgebra k) _⦋0⦌) :
    IsZeroVertex (InfinityCat.fibre (moduleOneProj k) s : SSet.{u + 1}) (zeroModuleAt k s) := by
  obtain ⟨R, rfl⟩ := exists_algebraVertex_eq s
  have : IsEmpty (zeroSemifree R).basis := inferInstanceAs (IsEmpty PEmpty.{u + 1})
  have h : (moduleFibreIso (algebraVertex R)).hom.app _ (zeroModuleAt k (algebraVertex R)) =
      moduleObject R (zeroSemifree R) :=
    Subtype.ext (Subtype.ext (CoherentNerve.eq_vertexOf_obj (C := (moduleTuples k).Obj) _))
  have h' := congrArg ((moduleFibreIso (algebraVertex R)).inv.app (op ⦋0⦌)) h
  rw [Iso.hom_inv_id_app_apply] at h'
  exact h' ▸ isZeroVertex_app_iso (moduleFibreIso (algebraVertex R)).symm
    (isZeroVertex_moduleObject_of_isEmpty (zeroSemifree R))

variable [CharZero k]

/-- CoCartesian edges keep the zero modules. -/
theorem isFibreZero_moduleOne_target
    (e : (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}) _⦋1⦌)
    (he : IsCoCartesianEdge (moduleOneProj k) e)
    (h₁ : IsFibreZero (moduleOneProj k)
      ((InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}).δ 1 e)) :
    IsFibreZero (moduleOneProj k)
      ((InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1) : SSet.{u + 1}).δ 0 e) := by
  have := quasicategory_dgAlgebra k
  have hq : IsCoCartesianFibration (moduleOneProj k) :=
    (isCoCartesianFibration_moduleFamilyProj k).of_isPullback isPullback_moduleOneProj
  have := hq.1
  refine isFibreZero_of_isCoCartesianEdge hq (fun {s t} f => ?_) e he h₁
  obtain ⟨F, hF⟩ := hq.exists_isAssociatedFunctor f
  refine ⟨F, hF, fun v hv => ?_⟩
  have : Quasicategory (InfinityCat.fibre (moduleOneProj k) s : SSet.{u + 1}) :=
    quasicategory_fibre _ s
  have : Quasicategory (InfinityCat.fibre (moduleOneProj k) t : SSet.{u + 1}) :=
    quasicategory_fibre _ t
  have hF₀ : IsZeroVertex _ (F.app _ (zeroModuleAt k s)) :=
    (hF.isFibreZero_iff hq (zeroModuleAt k s)
      (IsCoCartesianEdge.of_isPullback isPullback_moduleOneProj
        (isCoCartesianEdge_zeroSheafSection k f.edge)) (zeroModuleOne_proj_app f.edge)
      (by rw [← δ_naturality_apply, f.src_eq])).1
        ⟨t, zeroModuleAt k t, isZeroVertex_zeroModuleAt t, by
          rw [← δ_naturality_apply, f.tgt_eq]⟩
  exact isZeroVertex_of_iso ((SSet.hoFunctor.map F).toFunctor.mapIso
    ((isZero_hoObj (isZeroVertex_zeroModuleAt s)).iso (isZero_hoObj hv))) hF₀

namespace Prestack

omit [CharZero k] in
/-- The value of a section at a dg point is a zero module exactly when that of its sheaf is. -/
theorem isFibreZero_pointsSectionFamily_iff [Algebra ℚ k]
    (hM : IsCoCartesianFibration (moduleFamilyProj k)) (Y : Prestack k)
    (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (x : (MarkedPair.sectionsOver (moduleOneProj k) (dgPoints.algebra Y)) _⦋0⦌) :
    IsFibreZero (moduleOneProj k) ((pointsSectionFamily Y).app _ (y, x)) ↔
      IsZeroVertex (underlying (modProj ((dgPoints.algebra Y).app _ y)) : SSet.{u + 1})
        ((underlyingEvaluation Y y).app _ ((sectionsIso hM Y).hom.app _ x)) := by
  let m := (underlyingEvaluation Y y).app _ ((sectionsIso hM Y).hom.app _ x)
  have h₀ : (lift (SSet.const y) (𝟙 (MarkedPair.sectionsOver (moduleOneProj k)
      (dgPoints.algebra Y)))).app (op ⦋0⦌) x = (y, x) := Prod.ext (SSet.const_app_vertex y x) rfl
  have hp : (pointsSectionFamily Y).app _ (y, x) = ((moduleFibreIso _).inv.app _ m).1 :=
    (congrArg ((pointsSectionFamily Y).app (op ⦋0⦌)) h₀.symm).trans
      (congrArg (fun φ => φ.app (op ⦋0⦌) x) (sectionsIso_hom_comp_underlyingEvaluation hM Y y)).symm
  rw [hp, isFibreZero_iff_isZeroVertex]
  refine ⟨fun h => ?_, isZeroVertex_app_iso (moduleFibreIso _).symm⟩
  have h' := isZeroVertex_app_iso (moduleFibreIso _) h
  rwa [Iso.inv_hom_id_app_apply] at h'

/-- **A sheaf is a zero object exactly when its values are zero modules.** -/
theorem isZeroVertex_qcoh_iff (Y : Prestack k) (M : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    IsZeroVertex (QCoh Y : SSet.{u + 1}) M ↔ ∀ y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌,
      IsZeroVertex (underlying (modProj ((dgPoints.algebra Y).app _ y)) : SSet.{u + 1})
        ((underlyingEvaluation Y y).app _ M) := by
  have := quasicategory_dgAlgebra k
  have hM := isCoCartesianFibration_moduleFamilyProj k
  obtain ⟨x, rfl⟩ : ∃ x, (sectionsIso hM Y).hom.app _ x = M :=
    ⟨_, Iso.inv_hom_id_app_apply (sectionsIso hM Y) (op ⦋0⦌) M⟩
  refine Iff.trans ⟨fun h => ?_, isZeroVertex_app_iso (sectionsIso hM Y)⟩
    ((MarkedPair.isZeroVertex_sectionsOver_iff (hM.of_isPullback isPullback_moduleOneProj)
      (fun s => ⟨_, isZeroVertex_zeroModuleAt s⟩) isFibreZero_moduleOne_target _ x).trans
        (forall_congr' fun y => isFibreZero_pointsSectionFamily_iff hM Y y x))
  have h' := isZeroVertex_app_iso (sectionsIso hM Y).symm h
  rwa [Iso.symm_hom, Iso.hom_inv_id_app_apply] at h'

/-- The zero sheaf is a zero object. -/
theorem isZeroVertex_zeroSheaf (Y : Prestack k) :
    IsZeroVertex (QCoh Y : SSet.{u + 1}) (zeroSheaf Y) := by
  refine (isZeroVertex_qcoh_iff Y _).2 fun y => ?_
  have h : (underlyingEvaluation Y y).app _ (zeroSheaf Y) =
      (moduleFibreIso _).hom.app _ (zeroModuleAt k ((dgPoints.algebra Y).app _ y)) :=
    Subtype.ext (Subtype.ext (evaluation_zeroSheaf Y y))
  rw [h]
  exact isZeroVertex_app_iso (moduleFibreIso _) (isZeroVertex_zeroModuleAt _)

end Prestack

end DerivedGeometry

end
