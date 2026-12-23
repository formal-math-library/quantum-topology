import Canon.Lemmas.Checks.Proofs.PrTensor.RigidBrTens.Code
import Canon.PrTensor.Presentation.Proofs.Model4.Assembly.TopCellData
import Canon.PrTensor.Presentation.Proofs.Model4.Cut.FusionPlanes
import Canon.PrTensor.Presentation.Proofs.Model4.Cut.SubCells

/-!
# The cells of `RigidBrTens` among the strings of grids

In the diagram of strings of Morita grids the cells of `BrTens` lie among the cp-rigid strings
exactly when they are cells of `RigidBrTens`. So cell data of `BrTens` restrict to `RigidBrTens`.

## Main results

* `BraidedDualizability.BrTensModel.isCutBy_topLabels_of_isRigidBrTens`: the cut matches
  `RigidBrTens`.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*.
-/

universe u

open CategoryTheory HigherCat PrTensor

namespace BraidedDualizability.BrTensModel

open TensModel Canon.Bridge.PrTensorCells Cut SubBrTens.IsRigidBrTens

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q]

/-- The grid of a Morita plane is cp-rigid exactly when the plane is. -/
theorem GridData.isCpRigid_ofPlane_iff {A : Plane k P Q} (hA : A.IsMorita) :
    (GridData.ofPlane A).IsCpRigid ↔ A.IsCpRigid :=
  ⟨fun h ↦ h (fullColour 1),
    fun h ↦ .of_single (GridData.isMorita_ofPlane hA) isSingleColour_fullColour fun _ ↦ h⟩

variable {A B : BrTensCat k} {C D : CentralAlg A B}

/-- The plane of a central algebra between objects of `RigidBrTens` is cp-rigid exactly when it is
a 1-morphism of `RigidBrTens`. -/
theorem isCpRigid_onePlane_iff (hA : IsObj A) (hB : IsObj B) :
    (onePlane C).IsCpRigid ↔ IsOne C := by
  refine ((centralCollage C).isCpRigid_toPlane_iff ((isCpRigid_code_iff (tens A.toTensCat)).2 hA)
    ((isCpRigid_code_iff (tens B.toTensCat)).2 hB)).trans (Iff.trans ?_
      (isCpRigid_code_iff (tens C.toTensCat)))
  exact ⟨fun h ↦ (cpRigidAt_point_iff _ 0).1 (h.2 0), fun h ↦
    ⟨fun _ _ _ ↦ h.hasEnoughCompactProjectives, fun p ↦ (cpRigidAt_point_iff _ p).2 h⟩⟩

/-- The plane of a centered bimodule category between 1-morphisms of `RigidBrTens` is cp-rigid
exactly when it is a 2-morphism of `RigidBrTens`. -/
theorem isCpRigid_bimodPlane_iff (hA : IsObj A) (hB : IsObj B) (hC : IsOne C) (hD : IsOne D)
    (M : CenteredBimod C D) : (bimodPlane M).IsCpRigid ↔ IsTwo M := by
  have hC' : CpRigidAt (Collage.point (TensorCat.code (tens C.toTensCat))) 0 :=
    (cpRigidAt_point_iff _ 0).2 ((isCpRigid_code_iff (tens C.toTensCat)).2 hC)
  have hD' : CpRigidAt (Collage.point (TensorCat.code (tens D.toTensCat))) 0 :=
    (cpRigidAt_point_iff _ 0).2 ((isCpRigid_code_iff (tens D.toTensCat)).2 hD)
  refine ((centeredCollage M).isCpRigid_toPlane_iff
    ((isCpRigid_code_iff (tens A.toTensCat)).2 hA)
    ((isCpRigid_code_iff (tens B.toTensCat)).2 hB)).trans (Iff.trans ?_
      (hasEnoughCompactProjectives_code_iff (bimod M.toBimodCatB)))
  refine ⟨fun h ↦ h.1 0 1 (Fin.zero_le _), fun h ↦ ⟨?_, ?_⟩⟩
  · intro p q g
    fin_cases p <;> fin_cases q <;> (try exact absurd g (by decide))
    exacts [hC'.hasEnoughCompactProjectives, h, hD'.hasEnoughCompactProjectives]
  · intro p
    fin_cases p
    exacts [hC', hD']

/-- A cell of `BrTens` between cells of `RigidBrTens` lies among the cp-rigid strings exactly when
it is a cell of `RigidBrTens`. -/
theorem isCutBy_topLabels_of_isRigidBrTens {S : SubBrTens k} (hS : S.IsRigidBrTens) :
    (topLabels k).IsCutBy S (GridCondition.cpRigidProperty (moritaGridCondition k)) := by
  obtain ⟨hobj, hone, htwo, hthree⟩ := hS
  have grid : ∀ {P Q : Type} [Preorder P] [Preorder Q] (U : Plane k P Q) (hU : U.IsMorita),
      GridCondition.IsCpRigidString
          (GridCondition.constString (R := Fin 1) (moritaGridCondition.ofPlane U hU)) ↔
        U.IsCpRigid := fun U hU ↦
    ⟨fun h ↦ (GridData.isCpRigid_ofPlane_iff hU).1 (h 0),
      fun h _ ↦ (GridData.isCpRigid_ofPlane_iff hU).2 h⟩
  refine ⟨fun X ↦ ?_, fun {X Y} C ↦ ?_, fun {X Y C D} M ↦ ?_, fun {X Y C D M N} F ↦ ?_⟩
  · exact ((grid _ _).trans (isCpRigid_objPlane_iff X.1 (Fin 1))).trans (hobj X.1).symm
  · exact ((grid _ _).trans (isCpRigid_onePlane_iff ((hobj _).1 X.2) ((hobj _).1 Y.2))).trans
      (hone C.1).symm
  · exact ((grid _ _).trans (isCpRigid_bimodPlane_iff ((hobj _).1 X.2) ((hobj _).1 Y.2)
      ((hone _).1 C.2) ((hone _).1 D.2) M.1)).trans (htwo M.1).symm
  · refine ⟨fun _ ↦ hthree F.1, fun _ β ↦ ?_⟩
    have h : ∀ M : S.Two C D, (GridData.ofPlane (bimodPlane M.1)).IsCpRigid := fun M ↦
      (GridData.isCpRigid_ofPlane_iff (isMorita_bimodPlane _)).2
        ((isCpRigid_bimodPlane_iff ((hobj _).1 X.2) ((hobj _).1 Y.2) ((hone _).1 C.2)
          ((hone _).1 D.2) M.1).2 ((htwo _).1 M.2))
    fin_cases β
    exacts [h M, h N]

end BraidedDualizability.BrTensModel
