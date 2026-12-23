import Canon.HigherFusion.GappedBoundary.Proofs.BoundaryArrow.BoundaryOfArrow
import Canon.HigherFusion.GappedBoundary.Proofs.RegularBoundary.RegularArrowModel
import Canon.Lemmas.HigherCat.LoopActionUnit

/-!
# The regular boundary theory in a 3-category containing `Fus`

In a symmetric monoidal 3-category `C` with an embedding of `Fus` every fusion category has a
value, is the value at the point of a framed theory, and every such theory has a boundary theory
whose value at the half-interval is the regular module.

## Main results

* `HigherFusion.exists_regularBoundaryTheory_of_fusEmbedding`
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.Bridge HigherCat.NUpleSimplicialSpace HigherBord CobordismProgram
open CobordismLow.DualLink TensorCat FusionFieldTheory FusionFieldTheory.Dualizable

noncomputable section

namespace HigherFusion

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- **The regular boundary theory in a 3-category containing `Fus`.** A fusion category `Φ` has a
value, which is the value at the point of a framed theory, and every framed theory with a value of
`Φ` at the point has a boundary theory whose value at the half-interval is equivalent, among
1-morphisms, to the image of a regular module of `Φ`. -/
theorem exists_regularBoundaryTheory_of_fusEmbedding (E : FusEmbedding C)
    {Φ : FinTensorCat.{0, 0, 1} ℂ} (hΦ : IsFusionCat Φ) :
    (∃ (x : (C.obj (1 : ℕ)).Obj) (Z : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj),
      E.IsObjValue Φ x ∧
        IsEquivalentObj (C.obj (1 : ℕ)) ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) Z) x) ∧
    ∀ (x : (C.obj (1 : ℕ)).Obj) (Z : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj),
      E.IsObjValue Φ x →
      IsEquivalentObj (C.obj (1 : ℕ)) ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) Z) x →
        ∃ (M : FinBimodCat ℂ (FinTensorCat.vect ℂ) Φ)
          (f : ((C.obj (1 : ℕ)).curry _⦋1⦌).Obj),
          IsRegularModule M ∧ E.IsArrowValue M f ∧
            ∃ Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj,
              IsFramedBoundaryTheory Zb Z ∧
                IsEquivalentObj ((C.obj (1 : ℕ)).curry _⦋1⦌)
                  ((symmMonoidalFun.evalAt C (op (arrowIndex 2)) (halfInterval 2)).app (op ⦋0⦌)
                    Zb) f := by
  obtain ⟨hC, ⟨-, hd'⟩, -⟩ := E.isPart
  obtain ⟨hD, hd⟩ :=
    (isFullyDualizableCategory_iff_complete_and_hasDuals _ (by decide)).1 hd'
  obtain ⟨e, a, hs, ha, huniq⟩ := exists_regularArrow_model E hΦ
  have hf : SSet.π₀.mk ((sourceMap (E.part.obj (1 : ℕ))).app (op ⦋0⦌)
        (((E.incl.app (1 : ℕ)).app (op (arrowIndex 2))).app (op ⦋0⦌) a)) =
      SSet.π₀.mk (gammaBase E.part (objMap (E.incl.app (0 : ℕ)) e) (1 : ℕ)) := by
    refine Eq.trans ?_ ((congrArg (SSet.mapπ₀ ((E.incl.app (1 : ℕ)).app (op (zeroIndex 3)))) hs).trans
      (congrArg SSet.π₀.mk (congrArg (fun t => objMap t e)
        (E.incl.naturality (SegalGamma.unitHom (1 : ℕ))))))
    exact (congrArg SSet.π₀.mk (hom_app_map_apply (sourceHom 2).op a)).symm
  obtain ⟨hex, hall⟩ := exists_boundaryTheory_of_arrow hC E.partι hD hd
    (objMap (E.incl.app (0 : ℕ)) e)
    (((E.incl.app (1 : ℕ)).app (op (arrowIndex 2))).app (op ⦋0⦌) a) hf
  have ht : objMap (E.partι.app (1 : ℕ))
      (((E.part.obj (1 : ℕ)).map (HalfInterval.targetHom 2).op).app (op ⦋0⦌)
        (((E.incl.app (1 : ℕ)).app (op (arrowIndex 2))).app (op ⦋0⦌) a)) =
      objMap ((E.incl ≫ E.partι).app (1 : ℕ))
        (((E.model.obj (1 : ℕ)).map (HalfInterval.targetHom 2).op).app (op ⦋0⦌) a) :=
    congrArg (fun t => objMap (E.partι.app (1 : ℕ)) t)
      (hom_app_map_apply (HalfInterval.targetHom 2).op a).symm
  let y₀ := ((E.model.obj (1 : ℕ)).map (HalfInterval.targetHom 2).op).app (op ⦋0⦌) a
  have hy₀ : IsEquivalentObj (E.tc.obj (1 : ℕ))
      (objMap ((E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)) y₀) (E.pres.obj Φ) := by
    refine (isEquivalentObj_iff_of_isCompleteNFoldSegal E.pres.complete _ _).2 ?_
    refine (congrArg SSet.π₀.mk (hom_app_map_apply (HalfInterval.targetHom 2).op a)).trans ?_
    exact (congrArg (SSet.mapπ₀ ((E.tc.obj (1 : ℕ)).map (HalfInterval.targetHom 2).op)) ha).trans
      (π₀_mk_targetMap_labelPoint E.pres _)
  constructor
  · obtain ⟨Z, hZ⟩ := hex
    exact ⟨_, Z, ⟨y₀, hy₀, IsEquivalentObj.refl _ _⟩, ht ▸ hZ⟩
  · rintro x Z ⟨y, hy, hyx⟩ hZ
    have hxy : IsEquivalentObj (C.obj (1 : ℕ)) x (objMap ((E.incl ≫ E.partι).app (1 : ℕ)) y₀) :=
      isEquivalentObj_trans_of_isCompleteNFoldSegal (hC.2 _) (isEquivalentObj_symm hyx)
        ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hC.2 _) _ _).2
          (congrArg (SSet.mapπ₀ (((E.incl ≫ E.partι).app (1 : ℕ)).app (op (zeroIndex 3))))
            (huniq y hy)))
    obtain ⟨Zb, hb, hv⟩ := hall Z
      (ht.symm ▸ isEquivalentObj_trans_of_isCompleteNFoldSegal (hC.2 _) hZ hxy)
    exact ⟨regularFromVect Φ, _, isRegularModule_regularFromVect Φ,
      ⟨a, isEquivalentObj_arrows_of_π₀_mk_eq E.pres.monoidal ha, IsEquivalentObj.refl _ _⟩,
      Zb, hb, hv⟩

end HigherFusion
