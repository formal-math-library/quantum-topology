/-
Theorem A′ reduced to the reconstruction of the fusion category from the boundary value.
-/
import Canon.HigherFusion.GappedBoundary.TheoremAPrime.Statements
import Canon.HigherFusion.GappedBoundary.Proofs.DualizablePart.Existence
import Canon.HigherFusion.GappedBoundary.Proofs.BoundaryValue
import Canon.HigherFusion.GappedBoundary.Proofs.RegularBoundary.ObjValueTheories
import Canon.Lemmas.HigherCat.HomSpaceFst

/-!
# Reduction of Theorem A′

A boundary theory whose value at the point is the regular module of `Φ` forces the bulk value at
the point to be `Φ`, the target of that module. So the bulk theory is then equivalent to every
theory with value `Φ` at the point, and the boundary theory is a boundary theory of each of them.
What is left of Theorem A′ are the existence of circle values, fusion categories as algebra
objects, a boundary value in the part with fusion endomorphisms, and the identification of this
boundary value with the regular module of a fusion category equivalent to its endomorphisms.

## Main results

* `HigherFusion.FusEmbedding.isObjValue_of_isArrowValue`: the target of the image of a bimodule.
* `HigherFusion.turaevViro_of_reconstruction`: Theorem A′ from these four inputs.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  HigherBord CobordismProgram TensorCat
open TensorCat.TCPresentation (homSpaceArrow)
open FusionFieldTheory FusionFieldTheory.Dualizable

noncomputable section

namespace HigherFusion

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- The target of an arrow from `x` to `y` is `y`, up to a path. -/
theorem π₀_mk_targetHom_homSpaceArrow (X : NUpleSimplicialSpace.{0} 3) {x y : X.Obj}
    (f : (X.homSpace x y).Obj) :
    SSet.π₀.mk ((X.map (HalfInterval.targetHom 2).op).app (op ⦋0⦌)
      (objMap (homSpaceArrow X x y) f)) = SSet.π₀.mk y := by
  let t : zeroIndex 3 ⟶ (consFunctor 2).obj (⦋0⦌, zeroIndex 2) :=
    Fin.cases (𝟙 ⦋0⦌) fun _ => 𝟙 ⦋0⦌
  have h := congrArg (SSet.mapπ₀ (X.map t.op))
    (π₀_mk_target_homSpaceFst (X := X) (x := x) (y := y) (zeroIndex 2) f)
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
  have hmap : ∀ {A B D : Fin 3 → SimplexCategory} (φ : A ⟶ B) (ψ : B ⟶ D)
      (z : (X.obj (op D)) _⦋0⦌), (X.map φ.op).app (op ⦋0⦌) ((X.map ψ.op).app (op ⦋0⦌) z) =
        (X.map (φ ≫ ψ).op).app (op ⦋0⦌) z := fun φ ψ z =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp ψ.op φ.op) (op ⦋0⦌)) z).symm
  rw [hmap, hmap, hom_zeroIndex_ext (t ≫ toZero _) (𝟙 (zeroIndex 3))] at h
  refine Eq.trans ?_ (h.trans (congrArg SSet.π₀.mk
    (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_id _) (op ⦋0⦌)) y)))
  exact congrArg (fun φ : zeroIndex 3 ⟶ arrowIndex 2 =>
    SSet.π₀.mk ((X.map φ.op).app (op ⦋0⦌) (objMap (homSpaceArrow X x y) f)))
    (hom_three_ext (SimplexCategory.eq_const_of_zero _)
      (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _) (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _))

namespace FusEmbedding

variable (E : FusEmbedding C)

/-- If an arrow of `C` is the image of a bimodule category from `Φ` to `Ψ`, its target is the
image of `Ψ`. -/
theorem isObjValue_of_isArrowValue {Φ Ψ : FinTensorCat.{0, 0, 1} ℂ} (M : FinBimodCat ℂ Φ Ψ)
    {x y : (C.obj (1 : ℕ)).Obj} (f : ((C.obj (1 : ℕ)).homSpace x y).Obj)
    (h : E.IsArrowValue M (objMap (homSpaceArrow _ x y) f)) : E.IsObjValue Ψ y := by
  obtain ⟨hC, -⟩ := E.isPart
  obtain ⟨a, ha, haf⟩ := h
  refine ⟨((E.model.obj (1 : ℕ)).map (HalfInterval.targetHom 2).op).app (op ⦋0⦌) a, ?_, ?_⟩
  · refine (isEquivalentObj_iff_of_isCompleteNFoldSegal E.pres.complete _ _).2 ?_
    refine (congrArg SSet.π₀.mk (hom_app_map_apply (ι := E.toFus ≫ fusGamma.ι E.pres)
      (HalfInterval.targetHom 2).op a)).trans ?_
    exact (congrArg (SSet.mapπ₀ ((E.tc.obj (1 : ℕ)).map (HalfInterval.targetHom 2).op))
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal
        (isCompleteNFoldSegal_firstArrows E.pres.complete) _ _).1 ha)).trans
      (π₀_mk_targetHom_homSpaceArrow _ _)
  · refine (isEquivalentObj_iff_of_isCompleteNFoldSegal (hC.2 _) _ _).2 ?_
    refine (congrArg SSet.π₀.mk (hom_app_map_apply (ι := E.incl ≫ E.partι)
      (HalfInterval.targetHom 2).op a)).trans ?_
    exact (congrArg (SSet.mapπ₀ ((C.obj (1 : ℕ)).map (HalfInterval.targetHom 2).op))
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal
        (isCompleteNFoldSegal_firstArrows (hC.2 _)) _ _).1 haf)).trans
      (π₀_mk_targetHom_homSpaceArrow _ _)

end FusEmbedding

/-- The space of framed theories in a symmetric monoidal 3-category is complete Segal. -/
theorem isCompleteNFoldSegal_framedTheories (hC : IsSymmetricMonoidalComplete C) :
    IsCompleteNFoldSegal (symmMonoidalFun (PBordFrGamma 3 3) C) := by
  let X := symmMonoidalFun (PBordFrGamma 3 3) C
  have kX : ∀ K, SSet.KanComplex (X.obj K) := fun K =>
    Bridge.kanComplex_coherentNat _ fun d => (hC.2 d.1).2.1 d.2.unop
  have : SSet.KanComplex X.core := kX _
  exact (isCompleteNFoldSegal_iff_of_levelwise (NUpleSimplicialSpace.constCoreMap X)
    (fun _ => ‹_›) kX fun K => ((cobordism_hypothesis_framed_proved 3 C hC).1 (by decide)).1
      K.unop).1 (isCompleteNFoldSegal_const_of_kanComplex 3 X.core)

/-- Theorem A′ holds once circle values exist, fusion categories are algebra objects at the unit,
boundary values with fusion endomorphisms lie in the part, and, in a fusion tensor cocomplete
target, such a boundary value over a modular circle value is the regular module of a fusion
category of its endomorphisms, not taken to be the given one. -/
theorem turaevViro_of_reconstruction
    (hcirc : ∀ (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3), IsSymmetricMonoidalComplete C →
      IsNCategory (C.obj (1 : ℕ)) → ∀ (E : FusEmbedding C)
      (F : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj) (s : (C.obj (1 : ℕ)).Obj)
      (Ξ : FinTensorCat.{0, 0, 1} ℂ),
      IsTensorObj C ((symmMonoidalFun.evalObj C (PBordFrGamma.signedPoint 3 1)).app (op ⦋0⦌) F)
        ((symmMonoidalFun.evalObj C (PBordFrGamma.signedPoint 3 (-1))).app (op ⦋0⦌) F) s →
      IsFusionCat Ξ → E.IsObjValue Ξ s →
      ∃ (B : Type 1) (_ : Category.{0} B) (_ : Preadditive B) (_ : Linear ℂ B)
        (_ : MonoidalCategory B) (_ : BraidedCategory B), E.IsCircleValue F B)
    (halg : ∀ (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3), IsSymmetricMonoidalComplete C →
      IsNCategory (C.obj (1 : ℕ)) → ∀ (E : FusEmbedding C) (Φ : FinTensorCat.{0, 0, 1} ℂ),
      IsFusionCat Φ → E.IsAlgebraObjectAtUnit Φ)
    (hval : ∀ (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3), IsSymmetricMonoidalComplete C →
      IsNCategory (C.obj (1 : ℕ)) → ∀ (E : FusEmbedding C)
      (F : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj)
      (Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj),
      IsFramedBoundaryTheory Zb F → IsNonzeroBoundaryTheory Zb →
      ∃ (a b : (E.part.obj (1 : ℕ)).Obj) (f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj)
        (Φ : FinTensorCat.{0, 0, 1} ℂ),
        E.IsPartBoundaryValue Zb f ∧ IsUnitObj E.part a ∧
          E.IsObjLift b ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) F) ∧
            IsFusionCat Φ ∧ E.IsEndCategory Φ.carrier f)
    (hreg : ∀ (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3), IsSymmetricMonoidalComplete C →
      IsNCategory (C.obj (1 : ℕ)) → ∀ (E : FusEmbedding C)
      (F : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj) (s : (C.obj (1 : ℕ)).Obj)
      (Ξ : FinTensorCat.{0, 0, 1} ℂ), E.IsFusionTensorCocomplete →
      IsTensorObj C ((symmMonoidalFun.evalObj C (PBordFrGamma.signedPoint 3 1)).app (op ⦋0⦌) F)
        ((symmMonoidalFun.evalObj C (PBordFrGamma.signedPoint 3 (-1))).app (op ⦋0⦌) F) s →
      IsFusionCat Ξ → E.IsObjValue Ξ s →
      ∀ (B : Type 1) [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
        [BraidedCategory B], E.IsCircleValue F B →
        (∃ (_ : RightRigidCategory B) (θ : 𝟭 B ≅ 𝟭 B), IsModular ℂ θ) →
      ∀ (Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj),
        IsFramedBoundaryTheory Zb F → IsNonzeroBoundaryTheory Zb →
      ∀ (a b : (E.part.obj (1 : ℕ)).Obj) (f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj)
        (Φ : FinTensorCat.{0, 0, 1} ℂ), E.IsPartBoundaryValue Zb f → IsUnitObj E.part a →
          E.IsObjLift b ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) F) →
            IsFusionCat Φ → E.IsEndCategory Φ.carrier f →
        ∃ (Ψ : FinTensorCat.{0, 0, 1} ℂ) (M : FinBimodCat ℂ (FinTensorCat.vect ℂ) Ψ),
          IsFusionCat Ψ ∧ E.IsEndCategory Ψ.carrier f ∧ IsRegularModule M ∧
          E.IsArrowValue M (objMap (homSpaceArrow _ _ _)
            (objMap (homSpaceMap (E.partι.app (1 : ℕ)) a b) f))) :
    ∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3,
      IsSymmetricMonoidalComplete C → IsNCategory (C.obj (1 : ℕ)) →
      (∀ (E : FusEmbedding C) (Φ : FinTensorCat.{0, 0, 1} ℂ), IsFusionCat Φ →
        E.IsAlgebraObjectAtUnit Φ) ∧
      ∀ (E : FusEmbedding C) (F : (symmMonoidalFun (PBordFrGamma 3 3) C).Obj)
        (s : (C.obj (1 : ℕ)).Obj) (Ξ : FinTensorCat.{0, 0, 1} ℂ),
        E.IsFusionTensorCocomplete →
        IsTensorObj C ((symmMonoidalFun.evalObj C (PBordFrGamma.signedPoint 3 1)).app (op ⦋0⦌) F)
          ((symmMonoidalFun.evalObj C (PBordFrGamma.signedPoint 3 (-1))).app (op ⦋0⦌) F) s →
        IsFusionCat Ξ → E.IsObjValue Ξ s →
        (∃ (B : Type 1) (_ : Category.{0} B) (_ : Preadditive B) (_ : Linear ℂ B)
          (_ : MonoidalCategory B) (_ : BraidedCategory B), E.IsCircleValue F B) ∧
        ∀ (B : Type 1) [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
          [BraidedCategory B],
          E.IsCircleValue F B →
            (∃ (_ : RightRigidCategory B) (θ : 𝟭 B ≅ 𝟭 B), IsModular ℂ θ) →
          ∀ Zb : (symmMonoidalFun (freeBoundaryBord 2) C).Obj,
            IsFramedBoundaryTheory Zb F → IsNonzeroBoundaryTheory Zb →
            ∃ (a b : (E.part.obj (1 : ℕ)).Obj) (f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj)
              (Φ : FinTensorCat.{0, 0, 1} ℂ),
              E.IsPartBoundaryValue Zb f ∧ IsFusionCat Φ ∧ E.IsEndCategory Φ.carrier f ∧
                (∃ T, E.IsObjValue Φ ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) T)) ∧
                ∀ T, E.IsObjValue Φ ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) T) →
                  IsEquivalentObj (symmMonoidalFun (PBordFrGamma 3 3) C) F T ∧
                    ∃ Zb' : (symmMonoidalFun (freeBoundaryBord 2) C).Obj,
                      IsEquivalentObj (symmMonoidalFun (freeBoundaryBord 2) C) Zb Zb' ∧
                        IsFramedBoundaryTheory Zb' T ∧ E.IsRegularBoundaryValue Zb' Φ :=
  fun C hC hN =>
    ⟨halg C hC hN, fun E F s Ξ hco hs hΞ hv => ⟨hcirc C hC hN E F s Ξ hs hΞ hv,
      fun B _ _ _ _ _ hB hmod Zb hZ hnz => by
        obtain ⟨a, b, f, Φ, hf, ha, hb, hΦ, hEnd⟩ := hval C hC hN E F Zb hZ hnz
        obtain ⟨Ψ, M, hΨ, hEndΨ, hM, hMf⟩ :=
          hreg C hC hN E F s Ξ hco hs hΞ hv B hB hmod Zb hZ hnz a b f Φ hf ha hb hΦ hEnd
        obtain ⟨y, hy, hyb⟩ := E.isObjValue_of_isArrowValue M _ hMf
        have hF : E.IsObjValue Ψ ((PBordFrGamma.evalPoint 3 C).app (op ⦋0⦌) F) :=
          ⟨y, hy, isEquivalentObj_trans_of_isCompleteNFoldSegal (hC.2 _) hyb hb⟩
        refine ⟨a, b, f, Ψ, hf, hΨ, hEndΨ, ⟨F, hF⟩, fun T hT => ?_⟩
        have hFT := E.isEquivalentObj_of_isObjValue_evalPoint hF hT
        exact ⟨hFT, Zb, IsEquivalentObj.refl _ _,
          isEquivalentObj_trans_of_isCompleteNFoldSegal
            (isCompleteNFoldSegal_framedTheories hC) hZ hFT,
          _, _, _, M, hf, hM, hMf⟩⟩⟩

end HigherFusion
