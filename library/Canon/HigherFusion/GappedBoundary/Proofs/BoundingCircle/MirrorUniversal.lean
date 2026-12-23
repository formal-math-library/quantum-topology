import Canon.FusionFieldTheory.Framed.Proofs.Converse.ArrowClasses
import Canon.HigherCat.HoCat.Witnesses.IsoEquivalent
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.HigherFusion.GappedBoundary.Proofs.BoundingCircle.MirrorPairing
import Canon.HigherFusion.GappedBoundary.Proofs.BoundingCircle.TheoryModel
import Canon.HigherFusion.GappedBoundary.Proofs.Duality.Whiskering

/-!
# The value of a theory at the mirror arc as a universal arrow

A framed field theory in a symmetric monoidal complete target takes at the arm opening to the
left an arrow from the fold of an object over `⟨2⟩` to a unit which is universal among objects
and arrows, whose first part is dualizable and whose second part is the value at the point.

## Main results

* `HigherFusion.Arm.exists_universalArrow_theory`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace HigherBord
open CobordismLow (IsDualizable)
open CobordismLow.DimensionOne (IsUniversalArrow)
open HigherFusion.LevelTheory (baseTheory baseSpace baseObj baseArrow baseHom
  isSymmetricMonoidalComplete_baseTheory objMap_map_baseObj)
open HigherFusion.PairingSpan (foldObj unitObj secondPart)
open FusionFieldTheory.Dualizable (arrowClass arrowClass_map arrowClass_homMk)
open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace HigherFusion.Arm

/-- A conjugate by equalities conjugated back. -/
theorem eqToHom_conj_cancel {E : Type*} [Category E] {x x' y y' : E} (e : x = x') (e' : y = y')
    (f : x ⟶ y) :
    eqToHom e ≫ (eqToHom e.symm ≫ f ≫ eqToHom e') ≫ eqToHom e'.symm = f := by
  subst e e'
  simp

variable (Z : NUpleSimplicialSpace.{0} 3)

/-- Every object of the base is that of an object. -/
theorem exists_baseObj_eq (z : (baseSpace Z).Obj) : ∃ w : Z.Obj, baseObj Z w = z := by
  let g : zeroIndex 3 ⟶ (LevelClasses.levelIndex (zeroIndex 2)).obj (zeroIndex 1) :=
    fun i ↦ SimplexCategory.const _ _ 0
  have h : ∀ i, (LevelClasses.levelIndex (zeroIndex 2)).obj (zeroIndex 1) i = ⦋0⦌ := fun i ↦ by
    fin_cases i <;> rfl
  refine ⟨(Z.map g.op).app (op ⦋0⦌) z, ?_⟩
  refine (congrArg (fun t ↦ t.app (op ⦋0⦌) z) (Z.map_comp g.op
    (toZero ((LevelClasses.levelIndex (zeroIndex 2)).obj (zeroIndex 1))).op)).symm.trans ?_
  rw [← op_comp, show toZero _ ≫ g = 𝟙 _ from funext fun i ↦
    (show Limits.IsTerminal ((LevelClasses.levelIndex (zeroIndex 2)).obj (zeroIndex 1) i) from
      h i ▸ SimplexCategory.isTerminalZero).hom_ext _ _, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- Objects whose objects of the base lie in one component lie in one component. -/
theorem π₀_mk_eq_of_baseObj {z w : Z.Obj}
    (h : SSet.π₀.mk (baseObj Z z) = SSet.π₀.mk (baseObj Z w)) :
    SSet.π₀.mk z = SSet.π₀.mk w := by
  let g : zeroIndex 3 ⟶ (LevelClasses.levelIndex (zeroIndex 2)).obj (zeroIndex 1) :=
    fun i ↦ SimplexCategory.const _ _ 0
  have r : ∀ z, (Z.map g.op).app (op ⦋0⦌) (baseObj Z z) = z := fun z ↦ by
    refine (congrArg (fun t ↦ t.app (op ⦋0⦌) z) (Z.map_comp
      (toZero ((LevelClasses.levelIndex (zeroIndex 2)).obj (zeroIndex 1))).op g.op)).symm.trans ?_
    rw [← op_comp, hom_zeroIndex_ext (g ≫ toZero _) (𝟙 _), op_id, CategoryTheory.Functor.map_id]
    rfl
  exact (congrArg SSet.π₀.mk (r z)).symm.trans
    ((π₀_mk_app_eq (Z.map g.op) h).trans (congrArg SSet.π₀.mk (r w)))

/-- Every arrow of the base is that of an arrow. -/
theorem exists_baseArrow_eq {z w : Z.Obj}
    (b : ((baseSpace Z).homSpace (baseObj Z z) (baseObj Z w)).Obj) :
    ∃ a : (Z.homSpace z w).Obj, baseArrow Z a = b := by
  let φ := LevelTheory.baseArrowMap Z z w
  suffices h : ∃ ψ, ψ ≫ φ = 𝟙 _ by
    obtain ⟨ψ, hψ⟩ := h
    exact ⟨ψ.app (op ⦋0⦌) b, congrArg (fun t ↦ t.app (op ⦋0⦌) b) hψ⟩
  refine ⟨hoPullback.map (𝟙 _) (𝟙 _) (𝟙 _) ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans ((congrArg₂ CartesianMonoidalCategory.lift
      (LevelTheory.objPoint_baseObj Z z) (LevelTheory.objPoint_baseObj Z w)).trans
        (Category.id_comp _).symm)), ?_⟩
  unfold φ LevelTheory.baseArrowMap LevelClasses.toHomSpace
  refine (hoPullback.map_comp ..).trans (Eq.trans ?_ (hoPullback.map_id _ _))
  exact hoPullback.map_congr _ _ (Category.id_comp _) (Category.id_comp _) (Category.id_comp _)

/-- The component of edges of an arrow of the base. -/
theorem arrowClass_baseArrow (hZ : IsCompleteNFoldSegal (baseSpace Z)) {z w : Z.Obj}
    (a : (Z.homSpace z w).Obj) :
    arrowClass hZ (hoCat.homMk (baseArrow Z a)) =
      SSet.π₀.mk ((Z.map baseArrowIndex.op).app (op ⦋0⦌) (objMap (homSpaceArrow Z z w) a)) := by
  refine (arrowClass_homMk hZ _).trans (congrArg SSet.π₀.mk ?_)
  have key : ∀ (c : (LevelClasses.levelIndex (zeroIndex 2)).obj
      ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) ⟶ arrowLevel) (x : (Z.obj (op arrowLevel)) _⦋0⦌),
      c = (fun i ↦ match i with
        | ⟨0, _⟩ => 𝟙 _
        | ⟨1, _⟩ => 𝟙 _
        | ⟨2, _⟩ => 𝟙 _) → (Z.map c.op).app (op ⦋0⦌) x = x := fun c x hc ↦ by
    have e : c = 𝟙 _ := hc.trans (funext fun i ↦ by fin_cases i <;> rfl)
    subst e
    exact congrArg (fun t ↦ t.app (op ⦋0⦌) x) (Z.map_id _)
  exact (congrArg (fun t ↦ t.app (op ⦋0⦌) a) (hoPullback.map_fst _ _ _
    ((Category.comp_id _).trans (Category.id_comp _).symm) (LevelTheory.baseArrow_condition Z
        z w))).trans
    (key baseArrowIndex _ rfl).symm

/-- Arrows whose images in the base lie in one component lie in one component. -/
theorem π₀_mk_eq_of_baseArrowIndex {x y : (Z.obj (op arrowLevel)) _⦋0⦌}
    (h : SSet.π₀.mk ((Z.map baseArrowIndex.op).app (op ⦋0⦌) x) =
      SSet.π₀.mk ((Z.map baseArrowIndex.op).app (op ⦋0⦌) y)) :
    SSet.π₀.mk x = SSet.π₀.mk y := by
  let g : arrowLevel ⟶ (LevelClasses.levelIndex (zeroIndex 2)).obj
      ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)) := fun i ↦
    match i with
    | ⟨0, _⟩ => 𝟙 _
    | ⟨1, _⟩ => 𝟙 _
    | ⟨2, _⟩ => 𝟙 _
  have r : ∀ z, (Z.map g.op).app (op ⦋0⦌) ((Z.map baseArrowIndex.op).app (op ⦋0⦌) z) = z :=
    fun z ↦ by
    refine (congrArg (fun t ↦ t.app (op ⦋0⦌) z) (Z.map_comp baseArrowIndex.op g.op)).symm.trans ?_
    rw [← op_comp, show g ≫ baseArrowIndex = 𝟙 _ from funext fun i ↦ by fin_cases i <;> rfl, op_id,
      CategoryTheory.Functor.map_id]
    rfl
  exact (congrArg SSet.π₀.mk (r x)).symm.trans
    ((π₀_mk_app_eq (Z.map g.op) h).trans (congrArg SSet.π₀.mk (r y)))

/-- **A theory takes at the mirror arc a universal arrow whose second part is its value at the
point.** -/
theorem exists_universalArrow_theory {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hD : IsSymmetricMonoidalComplete D) (Z : (symmMonoidalFun (PBordFrGamma 3 3) D).Obj) :
    ∃ (T : (D.obj (2 : ℕ)).Obj) (O : (D.obj (0 : ℕ)).Obj)
      (a : ((D.obj (1 : ℕ)).homSpace (foldObj T) (unitObj O)).Obj),
      IsUniversalArrow (baseTheory D) (baseHom T O a) ∧
        IsDualizable (isSymmetricMonoidalComplete_baseTheory D hD).1
          ((hoCat.map ((baseTheory D).map (SegalGamma.segalMorphism 2 0))).obj
            (hoCat.mk (baseObj (D.obj (2 : ℕ)) T))).as ∧
        IsEquivalentObj (D.obj (1 : ℕ)) (secondPart T)
          ((PBordFrGamma.evalPoint 3 D).app (op ⦋0⦌) Z) ∧
        SSet.π₀.mk (objMap (homSpaceArrow (D.obj (1 : ℕ)) (foldObj T) (unitObj O)) a) =
          SSet.π₀.mk ((symmMonoidalFun.evalAt D (op _) mirrorArcCell).app (op ⦋0⦌) Z) := by
  obtain ⟨P, u, Φ, hPs, hP, h0, hu, huf⟩ := exists_theory_model hD Z
  have hA := isSymmetricMonoidalComplete_baseTheory D hD
  have hA' := isSymmetricMonoidalComplete_baseTheory (ofGammaSpace P)
    (isSymmetricMonoidalComplete_ofGammaSpace hPs)
  let Zb : baseTheory D ⟶ baseTheory (ofGammaSpace P) := Functor.whiskerRight u _
  have hZ : ∀ k : ℕ, (hoCat.map (Zb.app k)).IsEquivalence := fun k ↦
    PairingSpan.isEquivalence_hoCatMap (hA.2 k).1 (hA'.2 k) _ fun K ↦ hu k _
  obtain ⟨T', O', f', hf', hd', ⟨y, ⟨ey⟩, hy⟩, hc'⟩ :=
    exists_universalArrow_mirrorArc hPs hP h0 Φ
  obtain ⟨T₁, O₁, f₁, hf, hd, ⟨es⟩, hc⟩ := exists_universalArrow_lift Zb hA hA' hZ hf' hd'
  obtain ⟨t⟩ := T₁
  obtain ⟨o⟩ := O₁
  obtain ⟨T, rfl⟩ := exists_baseObj_eq (D.obj (2 : ℕ)) t
  obtain ⟨O, rfl⟩ := exists_baseObj_eq (D.obj (0 : ℕ)) o
  obtain ⟨b, hb⟩ := FusionFieldTheory.exists_homMk_eq (hA.2 (1 : ℕ))
    (eqToHom (congrArg hoCat.mk (objMap_map_baseObj D _ T)).symm ≫ f₁ ≫
      eqToHom (congrArg hoCat.mk (objMap_map_baseObj D _ O)))
  obtain ⟨a, rfl⟩ := exists_baseArrow_eq (D.obj (1 : ℕ)) b
  have hfa : f₁ = baseHom T O a := by
    refine ((congrArg (fun t ↦ eqToHom _ ≫ t ≫ eqToHom _) hb).trans
      (eqToHom_conj_cancel _ _ f₁)).symm
  subst hfa
  refine ⟨T, O, a, hf, hd, ?_, ?_⟩
  · refine (isEquivalentObj_iff_of_isCompleteNFoldSegal (hD.2 (1 : ℕ)) _ _).2
      ((hu (1 : ℕ) (op (zeroIndex 3))).bijective_mapπ₀.1 ?_)
    refine (SSet.mapπ₀_mk _ _).trans (Eq.trans ?_ (SSet.mapπ₀_mk _ _).symm)
    refine Eq.trans ?_ ((huf 1 (op (zeroIndex 3)) (PBordFrGamma.point 3)).trans
      (congrArg (fun t ↦ SSet.π₀.mk (((u.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌)
        (t.app (op ⦋0⦌) Z))) (symmMonoidalFun.evalObj_eq D (PBordFrGamma.point 3)).symm))
    refine π₀_mk_eq_of_baseObj ((ofGammaSpace P).obj (1 : ℕ)) (Eq.trans ?_
      (((isEquivalentObj_iff_of_isCompleteNFoldSegal (hA'.2 (1 : ℕ)) _ _).1
        (isEquivalentObj_of_hoCat_iso (hA'.2 (1 : ℕ)) (es ≪≫ ey))).trans hy))
    exact congrArg SSet.π₀.mk (((congrArg (objMap (Zb.app (1 : ℕ)))
      (objMap_map_baseObj D (SegalGamma.segalMorphism 2 1) T)).trans
        (congrArg (fun t ↦ t.app (op ⦋0⦌) (secondPart T))
          ((u.app (1 : ℕ)).naturality baseObjIndex.op))).symm)
  · refine (hu (1 : ℕ) (op arrowLevel)).bijective_mapπ₀.1 ?_
    refine (SSet.mapπ₀_mk _ _).trans (Eq.trans ?_ (SSet.mapπ₀_mk _ _).symm)
    refine Eq.trans ?_ (huf 1 (op arrowLevel) mirrorArcCell)
    refine π₀_mk_eq_of_baseArrowIndex ((ofGammaSpace P).obj (1 : ℕ))
      (Eq.trans ?_ (hc.trans hc'))
    refine Eq.symm ((arrowClass_map (hA.2 (1 : ℕ)) (hA'.2 (1 : ℕ)) (Zb.app (1 : ℕ)) _).trans ?_)
    refine (congrArg (SSet.mapπ₀ _)
      ((arrowClass_conj (hA.2 (1 : ℕ)) _ _ _
          (eqToIso (congrArg hoCat.mk (objMap_map_baseObj D _ T))).isIso_hom
          (eqToIso (congrArg hoCat.mk (objMap_map_baseObj D _ O).symm)).isIso_hom).trans
          (arrowClass_baseArrow (D.obj (1 : ℕ)) (hA.2 (1 : ℕ)) a))).trans ?_
    refine (SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk ?_)
    exact congrArg (fun t ↦ t.app (op ⦋0⦌) (objMap (homSpaceArrow (D.obj (1 : ℕ)) _ _) a))
      ((u.app (1 : ℕ)).naturality baseArrowIndex.op)

end HigherFusion.Arm

end
