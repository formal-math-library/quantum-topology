import Canon.Lemmas.DerivedGeometry.IndCoherent.QCohColimits
import Canon.Lemmas.DerivedGeometry.NegatedSheaves.Colimits
import Canon.Lemmas.InfinityCat.InvolutionColimit
import Canon.Lemmas.IntegralTransform.TotalisationConservative

/-!
# Signs in homotopy categories of sheaves

Over a field of characteristic zero twice the identity of a sheaf is invertible, and a map of
sheaves is invertible when its values are.

## Main results

* `DerivedGeometry.Prestack.isIso_of_forall_evaluation`;
* `DerivedGeometry.Prestack.additive_hoFunctor_map_underlyingEvaluation`;
* `DerivedGeometry.Prestack.isIso_id_add_id`.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory SSet InfinityCat InfinityFoundations

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] (Y : Prestack k)

/-- A map of sheaves is invertible when its values are. -/
theorem isIso_of_forall_evaluation {s t : hoFunctor.obj (QCoh Y : SSet.{u + 1})} (f : s ⟶ t)
    (h : ∀ y, IsIso ((hoFunctor.map (underlyingEvaluation Y y)).toFunctor.map f)) : IsIso f := by
  obtain ⟨(a : (QCoh Y : SSet.{u + 1}) _⦋0⦌), rfl⟩ := Truncated.HomotopyCategory.mk_surjective s
  obtain ⟨(b : (QCoh Y : SSet.{u + 1}) _⦋0⦌), rfl⟩ := Truncated.HomotopyCategory.mk_surjective t
  have := (StableSheaves.isStableCategory_qcoh Y).quasicategory
  obtain ⟨ε, rfl⟩ := TwoCells.exists_homMk_eq f
  have : InnerFibration (moduleFamilyProj k) := innerFibration_moduleFamilyProj k
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} :=
    inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) :=
    InfinityCat.quasicategory_tensorObj _ _
  have hc : InnerFibration (qcohProj Y) :=
    innerFibration_familiesProj (innerFibration_moduleFamilyProj k)
  suffices he : (QCohTensor Y : SSet.{u + 1}).IsInvertibleEdge (ε.edge).1 by
    obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_fibre ε
      (isCoCartesianEdge_of_isInvertibleEdge hc (SSet.Edge.mk' ε.edge.1) he)
    exact SSet.isIso_homMk_of_invStruct I
  refine isInvertibleEdge_coCartesianSections_of_forall (ε.map (QCoh Y).ι)
    (z := NFin.pt.{u + 1} 1) ?_ fun y => ?_
  · exact (congrArg (fun φ : (QCoh Y : SSet.{u + 1}) ⟶ NFin.{u + 1} => φ.app _ ε.edge)
      (InfinityCat.fibre_ι_comp (qcohProj Y) (NFin.pt.{u + 1} 1))).trans
        (SSet.const_app_one_eq_σ _ _)
  have hM := StableSheaves.isStableCategory_underlying ((dgPoints.algebra Y).app _ y)
  have := hM.quasicategory
  have : Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk (ε.map (underlyingEvaluation Y y)) (h y)
  exact ⟨(I.map ((underlying (modProj _)).ι ≫ (Mod _).ι)).ofEq
    (congrArg (fun φ : (QCohTensor Y : SSet.{u + 1}) ⟶ moduleFamily k => φ.app _ ε.edge.1)
      (show evaluation Y y ≫ (Mod _).ι = coCartesianSectionsEval (moduleFamilyProj k)
        (dgPoints.algebra Y ▷ NFin.{u + 1}) y from Subcomplex.lift_ι _ _))⟩

/-- Evaluation is additive on homotopy categories. -/
theorem additive_hoFunctor_map_underlyingEvaluation [Preadditive (hoFunctor.obj (QCoh Y : SSet.{u + 1}))]
    (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    [Preadditive (hoFunctor.obj
      (underlying (modProj ((dgPoints.algebra Y).app _ y)) : SSet.{u + 1}))] :
    (hoFunctor.map (underlyingEvaluation Y y)).toFunctor.Additive := by
  have hS := StableSheaves.isStableCategory_qcoh Y
  have hM := StableSheaves.isStableCategory_underlying ((dgPoints.algebra Y).app _ y)
  have := hS.quasicategory
  have := hM.quasicategory
  exact additive_hoFunctor_map.{u} hS hM (StableSheaves.exists_colimits_qcoh Y).1
    (preservesSmallColimits_underlyingEvaluation Y y)

/-- Twice the identity of a sheaf is invertible. -/
theorem isIso_id_add_id [Preadditive (hoFunctor.obj (QCoh Y : SSet.{u + 1}))]
    (X : hoFunctor.obj (QCoh Y : SSet.{u + 1})) : IsIso (𝟙 X + 𝟙 X) :=
  isIso_of_forall_evaluation Y _ fun y => by
    have hM := StableSheaves.isStableCategory_underlying ((dgPoints.algebra Y).app _ y)
    let _ := hoPreadditive hM
    have := additive_hoFunctor_map_underlyingEvaluation Y y
    rw [Functor.map_add, CategoryTheory.Functor.map_id]
    exact StableSheaves.isIso_id_add_id _ _

end DerivedGeometry.Prestack

end
