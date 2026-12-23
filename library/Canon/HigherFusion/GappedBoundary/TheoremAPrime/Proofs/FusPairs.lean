/-
The objects paired with their duals to objects of `Fus`.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.BoundingCircle.MinusPairing
import Canon.HigherFusion.GappedBoundary.Proofs.RegularBoundary.ModelDuals
import Canon.HigherFusion.GappedBoundary.Proofs.ScalarAction.Transfer
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.SplitTranspose
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.TensorObjects
import Canon.HigherFusion.GappedBoundary.TheoremAPrime.Proofs.Reduction

/-!
# Products with duals in `Fus`

In the setting of Theorem A′ let `b` be over the value at the point and `p` be a fusion category.
The products of `b` and of `p` with their duals are objects of `Fus`, hence so are those of the
objects `p' ⊗ b` and `b' ⊗ p` with theirs.

* `HigherFusion.FusEmbedding.exists_obj_iso_tensor`: objects of `Fus` are closed under products.
* `HigherFusion.FusEmbedding.exists_obj_iso_dualTensor`: the products with duals.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  HigherBord CobordismProgram TensorCat
open HigherCat.Bridge (π₀_mk_app_eq)

noncomputable section

namespace HigherFusion.FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- An object of the part equivalent in the target to the image of an object of the model is
equivalent to it in the part. -/
theorem nonempty_iso_incl_of_isEquivalentObj {y : (E.part.obj (1 : ℕ)).Obj}
    {e : (E.model.obj (1 : ℕ)).Obj}
    (h : IsEquivalentObj (C.obj (1 : ℕ)) (objMap ((E.incl ≫ E.partι).app (1 : ℕ)) e)
      (objMap (E.partι.app (1 : ℕ)) y)) :
    Nonempty (hoCat.mk (objMap (E.incl.app (1 : ℕ)) e) ≅ hoCat.mk y) := by
  refine hoCat.nonempty_iso_of_isEquivalentObj
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal (E.part_complete.2 (1 : ℕ)) _ _).2 ?_)
  have : SSet.KanComplex ((C.obj (1 : ℕ)).obj (op (zeroIndex 3))) := (E.isPart.1.2 (1 : ℕ)).2.1 _
  exact CobordismLow.DimensionTwo.DualPart.injective_mapπ₀_of_componentInclusion
    (isComponentInclusion_of_isFullyDualizablePart E.isPart (1 : ℕ) (op (zeroIndex 3)))
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal (E.isPart.1.2 (1 : ℕ)) _ _).1 h)

/-- The images of objects of the model are closed under products. -/
theorem exists_obj_iso_tensor (e₁ e₂ : (E.model.obj (1 : ℕ)).Obj) :
    letI := tensorCategory E.part_complete
    ∃ e : (E.model.obj (1 : ℕ)).Obj,
      Nonempty (hoCat.mk (objMap (E.incl.app (1 : ℕ)) e) ≅
        hoCat.mk (objMap (E.incl.app (1 : ℕ)) e₁) ⊗ hoCat.mk (objMap (E.incl.app (1 : ℕ)) e₂)) := by
  let m := tensorCategory E.model_complete
  let m' := tensorCategory E.part_complete
  obtain ⟨h⟩ := nonempty_monoidal_map E.model_complete E.part_complete E.incl
  obtain ⟨e, he⟩ := hoCat.mk_bijective.2 (hoCat.mk e₁ ⊗ hoCat.mk e₂)
  exact ⟨e, ⟨eqToIso (congrArg (hoCat.map (E.incl.app (1 : ℕ))).obj he) ≪≫
    (@Functor.Monoidal.μIso _ _ m _ _ m' (hoCat.map (E.incl.app (1 : ℕ))) h _ _).symm⟩⟩

/-- The image of an object of the model and a dual of it have product in the image. -/
theorem exists_obj_iso_tensor_dual {p q : (E.part.obj (1 : ℕ)).Obj}
    {e : (E.model.obj (1 : ℕ)).Obj}
    (he : Nonempty (hoCat.mk (objMap (E.incl.app (1 : ℕ)) e) ≅ hoCat.mk p))
    (hpq : @ExactPairing _ _ (tensorCategory E.part_complete) (hoCat.mk p) (hoCat.mk q)) :
    letI := tensorCategory E.part_complete
    ∃ t : (E.model.obj (1 : ℕ)).Obj,
      Nonempty (hoCat.mk (objMap (E.incl.app (1 : ℕ)) t) ≅ hoCat.mk p ⊗ hoCat.mk q) := by
  let m := tensorCategory E.model_complete
  let m' := tensorCategory E.part_complete
  obtain ⟨i⟩ := he
  obtain ⟨e', ⟨d⟩⟩ := exists_exactPairing_left E.model_complete E.hasDuals_model e
  obtain ⟨h⟩ := nonempty_monoidal_map E.model_complete E.part_complete E.incl
  have d' : ExactPairing (hoCat.mk (objMap (E.incl.app (1 : ℕ)) e))
      (hoCat.mk (objMap (E.incl.app (1 : ℕ)) e')) :=
    Functor.Monoidal.mapExactPairing (hoCat.map (E.incl.app (1 : ℕ))) (hoCat.mk e) (hoCat.mk e')
  obtain ⟨t, ⟨j⟩⟩ := E.exists_obj_iso_tensor e e'
  exact ⟨t, ⟨j ≪≫ tensorIso i (rightDualIso d'
    (@exactPairingCongrLeft _ _ _ _ _ _ hpq i))⟩⟩

/-- The value at the point and a dual of it have product in the image of the model. -/
theorem exists_obj_iso_tensor_of_isObjLift {F : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj}
    {s : (C.obj (1 : ℕ)).Obj} {Ξ : FinTensorCat.{0, 0, 1} ℂ}
    (hs : IsTensorObj C ((symmMonoidalFun.evalObj C (PBordFrGamma.signedPoint 3 1)).app (op ⦋0⦌) F)
      ((symmMonoidalFun.evalObj C (PBordFrGamma.signedPoint 3 (-1))).app (op ⦋0⦌) F) s)
    (hv : E.IsObjValue Ξ s) {b b' : (E.part.obj (1 : ℕ)).Obj}
    (hb : E.IsObjLift b ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) F))
    (hbb : @ExactPairing _ _ (tensorCategory E.part_complete) (hoCat.mk b) (hoCat.mk b')) :
    letI := tensorCategory E.part_complete
    ∃ e : (E.model.obj (1 : ℕ)).Obj,
      Nonempty (hoCat.mk (objMap (E.incl.app (1 : ℕ)) e) ≅ hoCat.mk b ⊗ hoCat.mk b') := by
  have hC := E.isPart.1
  let mC := tensorCategory hC
  let m := tensorCategory E.part_complete
  obtain ⟨l, hl⟩ := hoCat.mk_bijective.2 (hoCat.mk b ⊗ hoCat.mk b')
  obtain ⟨e, -, he⟩ := hv
  obtain ⟨hι⟩ := nonempty_monoidal_map E.part_complete hC E.partι
  obtain ⟨js⟩ := nonempty_iso_tensor_of_isTensorObj hC hs
  obtain ⟨j₁⟩ := hoCat.nonempty_iso_of_isEquivalentObj hb
  obtain ⟨j₂⟩ := hoCat.nonempty_iso_of_isEquivalentObj
    (Arm.liesOver_signedPoint_of_exactPairing E.isPart E.part_complete F hb hbb)
  have h₁ : (PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) F =
      (symmMonoidalFun.evalObj C (PBordFrGamma.signedPoint 3 1)).app (op ⦋0⦌) F := by
    have hpt : PBordFrGamma.signedPoint 3 1 = PBordFrGamma.point 3 := by
      show StableStrTuple.reframe (ContinuousMap.const (ExtSimplex 0) (firstSignMatrix 3 1))
        (PBordFrGamma.point 3) = _
      rw [show firstSignMatrix 3 1 = 1 from Units.ext (by simp [firstSignMatrix])]
      exact StableStrTuple.reframe_one _
    rw [hpt]
    rfl
  have k : (hoCat.map (E.partι.app (1 : ℕ))).obj (hoCat.mk l) ≅ hoCat.mk s :=
    eqToIso (congrArg (hoCat.map (E.partι.app (1 : ℕ))).obj hl) ≪≫
      (@Functor.Monoidal.μIso _ _ m _ _ mC (hoCat.map (E.partι.app (1 : ℕ))) hι _ _).symm ≪≫
        tensorIso (j₁ ≪≫ eqToIso (congrArg hoCat.mk h₁)) j₂ ≪≫ js
  obtain ⟨i⟩ := E.nonempty_iso_incl_of_isEquivalentObj (y := l) (e := e)
    (isEquivalentObj_trans_of_isCompleteNFoldSegal (hC.2 _) he
      (isEquivalentObj_symm (isEquivalentObj_of_hoCat_iso (hC.2 (1 : ℕ)) k)))
  exact ⟨e, ⟨i ≪≫ eqToIso hl⟩⟩

/-- **Products with duals in `Fus`**: for `b` over the value at the point, `p` a fusion category,
and duals `b'`, `p'`, the objects equivalent to `p' ⊗ b` or to `b' ⊗ p` have products with their
duals among the objects of `Fus`. -/
theorem exists_obj_iso_dualTensor {F : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj}
    {s : (C.obj (1 : ℕ)).Obj} {Ξ Φ : FinTensorCat.{0, 0, 1} ℂ}
    (hs : IsTensorObj C ((symmMonoidalFun.evalObj C (PBordFrGamma.signedPoint 3 1)).app (op ⦋0⦌) F)
      ((symmMonoidalFun.evalObj C (PBordFrGamma.signedPoint 3 (-1))).app (op ⦋0⦌) F) s)
    (hv : E.IsObjValue Ξ s) {b b' p p' z z' : (E.part.obj (1 : ℕ)).Obj}
    (hb : E.IsObjLift b ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) F))
    (hp : E.IsObjValue Φ (objMap (E.partι.app (1 : ℕ)) p))
    (hbb : @ExactPairing _ _ (tensorCategory E.part_complete) (hoCat.mk b) (hoCat.mk b'))
    (hpp : @ExactPairing _ _ (tensorCategory E.part_complete) (hoCat.mk p) (hoCat.mk p'))
    (hz : @ExactPairing _ _ (tensorCategory E.part_complete) (hoCat.mk z) (hoCat.mk z'))
    (h : letI := tensorCategory E.part_complete
      Nonempty (hoCat.mk z ≅ hoCat.mk p' ⊗ hoCat.mk b) ∨
        Nonempty (hoCat.mk z ≅ hoCat.mk b' ⊗ hoCat.mk p)) :
    letI := tensorCategory E.part_complete
    ∃ e : (E.model.obj (1 : ℕ)).Obj,
      Nonempty (hoCat.mk (objMap (E.incl.app (1 : ℕ)) e) ≅ hoCat.mk z ⊗ hoCat.mk z') := by
  have hC := E.isPart.1
  let mC := tensorCategory hC
  let m := tensorCategory E.part_complete
  let sD : @SymmetricCategory (hoCat (E.part.obj (1 : ℕ))) _ m :=
    (FusionFieldTheory.segalDiagram_hoDiagram E.part_complete).symmetricCategory
  obtain ⟨y, -, hy⟩ := hp
  obtain ⟨e₁, ⟨i₁⟩⟩ := E.exists_obj_iso_tensor_dual (E.nonempty_iso_incl_of_isEquivalentObj hy) hpp
  obtain ⟨e₂, ⟨i₂⟩⟩ := E.exists_obj_iso_tensor_of_isObjLift hs hv hb hbb
  obtain ⟨e, ⟨j⟩⟩ := E.exists_obj_iso_tensor e₁ e₂
  obtain h | h := h
  · obtain ⟨i⟩ := h
    let _ := hpp
    let _ := hbb
    obtain ⟨k⟩ := nonempty_iso_dualTensor (p := hoCat.mk p) (b' := hoCat.mk b') hz i
    exact ⟨e, ⟨j ≪≫ tensorIso i₁ i₂ ≪≫ k.symm⟩⟩
  · obtain ⟨i⟩ := h
    let _ := hpp
    let _ := hbb
    obtain ⟨k⟩ := nonempty_iso_dualTensor (p := hoCat.mk b) (b' := hoCat.mk p') hz i
    exact ⟨e, ⟨j ≪≫ tensorIso i₁ i₂ ≪≫ β_ _ _ ≪≫ k.symm⟩⟩

end HigherFusion.FusEmbedding

end
