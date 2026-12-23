import Canon.DerivedGeometry.PullbackHomotopy
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.FamiliesInvertible
import Canon.Lemmas.InfinityCat.Straightening.AssociatedUnique
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal

/-!
# Pullbacks along homotopic maps agree

The component of the transformation of a homotopy at a sheaf and a dg point is the sheaf at a
path of points, which lies over a constant path of dg algebras; coCartesian edges over degenerate
edges are invertible, so the transformation is invertible.

## Main results

* `DerivedGeometry.Prestack.isInvertibleTransformation_pullbackHomotopy`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open InfinityCat InfinityCat.Straightening

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X Y : Prestack k}
  [SSet.Quasicategory (DGAlgebra k)]

/-- **The transformation of a homotopy is invertible.** -/
theorem isInvertibleTransformation_pullbackHomotopy (hq : IsCoCartesianFamily (moduleFamilyProj k))
    (h : X.points ⊗ Δ[1] ⟶ Y.points) (hh : h ≫ Y.proj = fst _ _ ≫ X.proj) :
    InfinityCat.IsInvertibleTransformation (pullbackHomotopy h hh) := by
  intro M
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have := hq.1.1
  have hX := hq.isSymmetricMonoidal_sections (dgPoints.algebra X)
  refine isInvertibleEdge_fibre hX.isCoCartesianFibration _ ?_
  let e : (QCohTensor X : SSet.{u + 1}) _⦋1⦌ :=
    SSet.yonedaEquiv (lift (SSet.const ((QCoh Y).ι.app _ M)) (𝟙 Δ[1]) ≫ pullbackHomotopyTensor h hh)
  have he : (SSet.yonedaEquiv (lift (SSet.const M) (𝟙 Δ[1]) ≫ pullbackHomotopy h hh)).1 = e := by
    refine Eq.trans (b := (QCoh X).ι.app (op ⦋1⦌)
      (SSet.yonedaEquiv (lift (SSet.const M) (𝟙 Δ[1]) ≫ pullbackHomotopy h hh))) rfl ?_
    rw [← SSet.yonedaEquiv_comp, Category.assoc, pullbackHomotopy, Subcomplex.lift_ι]
    simp only [e, lift_whiskerRight_assoc, SSet.const_comp]
  rw [he]
  have hz : (qcohProj X).app _ e =
      NFin.{u + 1}.σ 0 ((qcohProj Y).app _ ((QCoh Y).ι.app _ M)) := by
    change (qcohProj X).app _ (SSet.yonedaEquiv _) = _
    rw [← SSet.yonedaEquiv_comp, Category.assoc, pullbackHomotopyTensor_proj, lift_fst_assoc,
      SSet.const_comp]
    exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => NFin.{u + 1}.map r.op _) (Subsingleton.elim _ _)
  refine isCoCartesianEdge_of_isInvertibleEdge hX.isCoCartesianFibration.1 (Edge.mk' e)
    (isInvertibleEdge_coCartesianFamilies_of_forall (Edge.mk' e) hz fun x => ?_)
  let π : Δ[1] ⟶ (dgPoints Y : SSet.{u + 1}) :=
    lift (SSet.const x) (𝟙 Δ[1]) ≫ dgPointsHomotopy h hh
  let σ : (dgPoints Y : SSet.{u + 1}) ⟶ moduleFamily k :=
    (homVertexEquiv _ _).symm (((QCohTensor Y).ι ≫ fst _ _).app _ ((QCoh Y).ι.app _ M))
  have hval : (lift (SSet.const x) (𝟙 _) ≫ MonoidalClosed.uncurry
      ((QCohTensor X).ι ≫ fst _ _)).app _ e = σ.app _ (SSet.yonedaEquiv π) := by
    change (lift (SSet.const x) (𝟙 _) ≫ _).app _ (SSet.yonedaEquiv _) = _
    rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
    refine congrArg SSet.yonedaEquiv ?_
    rw [Category.assoc, comp_lift_const_assoc, pullbackHomotopyTensor,
      ← MonoidalClosed.uncurry_natural_left]
    simp only [σ, π, Category.assoc, homVertexEquiv_symm_app_eq_lift_comp_uncurry]
    rw [← Category.assoc (Subcomplex.lift _ _) _ (fst _ _), Subcomplex.lift_ι, lift_fst,
      pullbackHomotopyFamily, MonoidalClosed.uncurry_curry]
    simp only [← Category.assoc]
    congr 1
  refine (congrArg (moduleFamily k).IsInvertibleEdge hval).mpr ?_
  have hc : InfinityCat.IsCoCartesianEdge (moduleFamilyProj k) (σ.app _ (SSet.yonedaEquiv π)) :=
    (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 ((QCoh Y).ι.app _ M).2.2 _
  refine hc.invStruct_of_degenerate
    (s := (dgPoints.algebra X ▷ InfinityCat.NFin.{u + 1}).app _
      ((x, (qcohProj Y).app _ ((QCoh Y).ι.app _ M)) :
        ((dgPoints X : SSet.{u + 1}) ⊗ InfinityCat.NFin.{u + 1}) _⦋0⦌)) ?_
  rw [← NatTrans.comp_app_apply, ← SSet.yonedaEquiv_comp]
  have hσ : σ ≫ moduleFamilyProj k =
      lift (𝟙 _) (SSet.const ((qcohProj Y).app _ ((QCoh Y).ι.app _ M))) ≫
        dgPoints.algebra Y ▷ InfinityCat.NFin.{u + 1} := by
    have key : ((QCohTensor Y).ι ≫ fst _ _) ≫ (ihom _).map (moduleFamilyProj k) =
        qcohProj Y ≫ MonoidalClosed.curry (dgPoints.algebra Y ▷ InfinityCat.NFin.{u + 1}) :=
      (Category.assoc _ _ _).trans (InfinityCat.coCartesianSectionsFamily_comp _ _)
    rw [← homVertexEquiv_symm_map_app, ← NatTrans.comp_app_apply, key, NatTrans.comp_app_apply,
      homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry]
  rw [hσ, comp_lift_assoc, Category.comp_id, comp_const, lift_whiskerRight]
  have hπ : π ≫ dgPoints.algebra Y = SSet.const ((dgPoints.algebra X).app _ x) := by
    simp only [π, Category.assoc, dgPointsHomotopy_algebra, lift_fst_assoc, SSet.const_comp]
  rw [hπ]
  refine Prod.ext ?_ ?_
  · exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => (DGAlgebra k).map r.op _) (Subsingleton.elim _ _)
  · exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => InfinityCat.NFin.{u + 1}.map r.op _)
      (Subsingleton.elim _ _)

end DerivedGeometry.Prestack
