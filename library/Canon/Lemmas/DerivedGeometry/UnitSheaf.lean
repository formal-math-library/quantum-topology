import Canon.Lemmas.DerivedGeometry.DG.UnitObject
import Canon.Lemmas.DerivedGeometry.DeRhamPoint
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.DerivedGeometry.StructureSheaf
import Canon.Lemmas.InfinityCat.CompositeTrivialFibration
import Canon.Lemmas.InfinityCat.UnitVertexMap

/-!
# The structure sheaf is the unit

The edge that exhibits an algebra as the unit of its modules lifts along evaluation at the ground
ring, a trivial fibration, to an edge of quasi-coherent sheaves on the point; so the structure
sheaf of the point is a unit, and so are its pullbacks, the structure sheaves of all prestacks.

## Main results

* `DerivedGeometry.isUnitVertex_unitObject`.
* `DerivedGeometry.Prestack.pullback_structureSheaf`.
* `DerivedGeometry.Prestack.isUnitVertex_structureSheaf`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- An algebra is a unit of its modules. -/
theorem isUnitVertex_unitObject (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    IsUnitVertex (modProj (algebraVertex R)) (unitObject R).1 := by
  refine ⟨unitEdge R, ?_, isCoCartesianEdge_unitEdge R, Subtype.ext ?_⟩
  · refine (CoherentNerve.toNerveApp_ofOrderFunctor _ 1 _).trans ?_
    refine ComposableArrows.ext₁ rfl rfl ?_
    exact (levelExtension_indexHom (unitOperator R) _).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  · refine (congrArg Subtype.val ((constantForms R).naturality_apply
      (SimplexCategory.δ (0 : Fin 2)).op (ComposableArrows.mk₁ (unitOperator R))).symm).trans ?_
    exact congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋0⦌))
      (ComposableArrows.ext₀ rfl)

omit [Algebra ℚ k] in
/-- The unit section at an algebra is the algebra as a module over itself. -/
theorem unitSection_algebraVertex (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    (unitSection k).app _ (algebraVertex R) = (unitObject R).1.1 := by
  refine (CoherentNerve.eq_vertexOf_obj (C := (moduleTuples k).Obj) _).trans ?_
  exact (CoherentNerve.eq_vertexOf_obj (C := (moduleTuples k).Obj) (unitObject R).1.1).symm

namespace Prestack

/-- Pullback takes the structure sheaf to the structure sheaf. -/
theorem pullback_structureSheaf {X Y : Prestack k} (f : X ⟶ Y) :
    (pullback f).app _ (structureSheaf Y).1 = (structureSheaf X).1 := by
  have hvert : ∀ Z : Prestack k, (homVertexEquiv _ _).symm
      ((QCohTensor Z).ι.app _ (structureSheaf Z).1).1 = dgPoints.algebra Z ≫ unitSection k :=
    fun Z => Equiv.symm_apply_apply _ _
  have hι : pullback f ≫ (QCohTensor X).ι = (QCohTensor Y).ι ≫
      (MonoidalClosed.pre (dgPointsMap f)).app (moduleFamily k) ▷ NFin.{u + 1} := rfl
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app hι (op ⦋0⦌)) (structureSheaf Y).1
  refine Subtype.ext (Prod.ext ?_ ?_)
  · apply (homVertexEquiv _ _).symm.injective
    refine (congrArg (fun z => (homVertexEquiv _ _).symm z.1) h).trans ?_
    refine (homVertexEquiv_symm_pre_app (dgPointsMap f) _).trans (Eq.trans ?_ (hvert X).symm)
    refine (congrArg (dgPointsMap f ≫ ·) (hvert Y)).trans ?_
    rw [← Category.assoc, dgPointsMap_algebra]
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (pullback_proj f) (op ⦋0⦌))
      (structureSheaf Y).1

variable (k)

/-- The structure sheaf of the point is a unit. -/
theorem isUnitVertex_structureSheaf_point :
    IsUnitVertex (qcohProj (point k)) (structureSheaf (point k)).1 := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  let y : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨((toAnimated k).app _ (algebraVertex (groundSemifree k)), algebraVertex (groundSemifree k)),
      rfl⟩
  have hf := rlp_evaluation_of_isStronglyInitial (isCoCartesianFibration_moduleFamilyProj k)
    (point k) ((isStronglyInitial_dgPoint_iff (point k) trivialFibrations_point y).1
      (isStronglyInitial_groundSemifree k))
  obtain ⟨e, he, hc, h0⟩ := isUnitVertex_unitObject (groundSemifree k)
  let ev := evaluation (point k) y
  have hO : ev.app _ (structureSheaf (point k)).1 = (unitObject (groundSemifree k)).1 :=
    Subtype.ext ((evaluation_structureSheaf (point k) y).trans
      (unitSection_algebraVertex (groundSemifree k)))
  obtain ⟨l, hl₀, hl⟩ := exists_lift_of_rlp_mono hf (stdSimplex.δ (0 : Fin 2))
    (SSet.yonedaEquiv.symm (structureSheaf (point k)).1) (SSet.yonedaEquiv.symm e) (by
      refine (SSet.yonedaEquiv_symm_comp _ _).trans (Eq.trans ?_
        (SSet.yonedaEquiv_symm_naturality_left _ _).symm)
      exact congrArg SSet.yonedaEquiv.symm (hO.trans h0.symm))
  have hE : ev.app _ (SSet.yonedaEquiv l) = e := by
    exact (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv hl).trans
      (Equiv.apply_symm_apply _ _))
  have hp := evaluation_proj (point k) y
  refine ⟨SSet.yonedaEquiv l, ?_, ?_, ?_⟩
  · rw [← hp, NatTrans.comp_app_apply, hE]
    exact he
  · rw [← hp]
    exact (isCoCartesianEdge_comp_iff_of_rlp hf _ _).2 (hE ▸ hc)
  · exact (stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv hl₀).trans
      (Equiv.apply_symm_apply _ _))

variable {k}

/-- The structure sheaf is a unit for the tensor product. -/
theorem isUnitVertex_structureSheaf (Y : Prestack k) :
    IsUnitVertex (qcohProj Y) (structureSheaf Y).1 := by
  have := quasicategory_dgAlgebra k
  rw [← pullback_structureSheaf (toPoint Y)]
  exact (isUnitVertex_structureSheaf_point k).map
    (isSymMonFunctor_pullback (isCoCartesianFamily_moduleFamilyProj k) (toPoint Y))

end Prestack

end DerivedGeometry
