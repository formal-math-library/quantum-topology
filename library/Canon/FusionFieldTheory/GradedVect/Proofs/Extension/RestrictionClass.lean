/-
Restrictions of families of 1-morphisms which are constants, by the classes of loops.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.ConstantRestriction
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.PartLabels
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SelectedUnique
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SelectionMoved
import Canon.FusionFieldTheory.Proofs.Powers.FamilyRealisers

/-!
# Restrictions of families and classes of loops

Let a 1-morphism of a power of the fibrant model between constants have the edge of a family of
1-morphisms. Along a loop of parameters it restricts to a 1-morphism isomorphic to a constant
exactly when the loop of the family is, as a 2-morphism, isomorphic to the identity.

## Main results

* `FusionFieldTheory.Extension.zeroArrow_eq_id_iff`: loops which are identities.
* `FusionFieldTheory.Extension.pathSpaceArrow_restrictFamily`: the arrow of a restricted family.
* `FusionFieldTheory.Extension.exists_iso_restrict_of_pathArrow_eq`,
  `FusionFieldTheory.Extension.pathArrow_eq_of_exists_iso_restrict`: along trivial loops.
* `FusionFieldTheory.Extension.exists_iso_restrict_of_class_eq`: **constant restrictions.**
-/

open CategoryTheory Simplicial Opposite MonoidalClosed HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.DimensionOne (constPower evalPower)
open CobordismLow.Local (model)
open FusionFieldTheory.Dualizable (arr pt zeroArrow zeroFunctor arrIdIso nonempty_arr_iso
  arrow_zeroFunctor_map_homMk)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

/-- An endomorphism has the arrow of an identity exactly when its 1-morphism is isomorphic to the
identity. -/
theorem zeroArrow_eq_id_iff {X : NUpleSimplicialSpace.{0} (0 + 2)} (hX : IsCompleteNFoldSegal X)
    {p : X.Obj} (a : (X.homSpace p p).Obj) :
    Nonempty (arr (n := 0) hX a ≅ 𝟙 (pt hX p)) ↔ zeroArrow a = HoArrow.id (X.objZero p) := by
  have hid : zeroArrow (X.idHom p) = HoArrow.id (X.objZero p) := by
    rw [← arrow_zeroFunctor_map_homMk hX, hoCat.homMk_idHom, CategoryTheory.Functor.map_id,
      HoPoint.arrow_id]
    rfl
  rw [← hid]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← arrow_zeroFunctor_map_homMk hX, ← arrow_zeroFunctor_map_homMk hX,
      homMk_eq_of_arr_iso hX (h.map fun i ↦ i ≪≫ (arrIdIso hX p).symm)]
  · rw [← arrow_zeroFunctor_map_homMk hX, ← arrow_zeroFunctor_map_homMk hX] at h
    exact (nonempty_arr_iso hX ((zeroFunctor hX).map_injective (HoPoint.arrow_injective h))).map
      fun i ↦ i ≪≫ arrIdIso hX p

/-- The arrow of the path of a restricted family is that of the path of its values. -/
theorem pathSpaceArrow_restrictFamily {n : ℕ} {Y : NUpleSimplicialSpace.{0} (n + 2 + 1)}
    {x y : Y.Obj} {S : SSet.{0}} [SSet.KanComplex ((Y.homSpace x y).zeroSlice _⦋0⦌)]
    (w : S ⟶ (Y.homSpace x y).core) (f : circle ⟶ S) :
    pathSpaceArrow (L := (Y.homSpace x y).zeroSlice _⦋0⦌)
        ((pathUple (Y.homSpace x y)).objZero (objMap (restrictArrows x y)
          (objMap (restrictFamily f) (objMap (powerHomSpace S Y x y) (Canon.ihomVertex w))))) =
      pathArrow (circleProj ≫ (f ≫ w) ≫ (Y.homSpace x y).map
        (toZero ((consFunctor (n + 1)).obj (⦋0⦌, zeroIndex (n + 1)))).op) := by
  refine Eq.trans (congrArg (pathSpaceArrow (L := (Y.homSpace x y).zeroSlice _⦋0⦌)) ?_)
    (arrow_circleLoop_objZero (f ≫ w))
  exact (congrArg (fun t ↦ (pathUple (Y.homSpace x y)).objZero
    (objMap (circleRestrict (Y.homSpace x y)) t))
      (objMap_inv_powerHomSpace_restrictFamily w f)).trans
      (objZero_objMap (circleRestrict (Y.homSpace x y)) _)

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (hD : IsSymmetricMonoidalComplete D) (hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1))
  {xa xb : (D.obj oneLabel).Obj} {S : SSet.{0}}
  {hMS : IsSymmetricMonoidalComplete
    (Functor.curry.obj (model (D ⋙ truncation 2 1) ⋙ ihom S))}
  {hM : IsSymmetricMonoidalComplete
    (Functor.curry.obj (model (D ⋙ truncation 2 1) ⋙ ihom circle))}

section Restriction

variable {hM₀ : IsSymmetricMonoidalComplete (Functor.curry.obj (model (D ⋙ truncation 2 1)))}
  (f : circle ⟶ S)

include hC in
/-- A constant at a label restricts to the image of the constant family of the label. -/
theorem exists_restrictPoint
    {hK : IsSymmetricMonoidalComplete ((powerTarget circle).obj D ⋙ truncation 2 1)}
    (x : (D.obj oneLabel).Obj) :
    ∃ c : LabelBicat hK oneLabel,
      c.mark = labelMark (D := (powerTarget circle).obj D) (constObj circle x) ∧
      (targetMap hK hM (truncationPowerUnit circle D) oneLabel).obj c =
        (targetMap hMS hM (Functor.curry.map (Functor.whiskerLeft (model (D ⋙ truncation 2 1))
          (pre f))) oneLabel).obj ((targetMap hM₀ hMS (Functor.curry.map
            (constPower (model (D ⋙ truncation 2 1)) S)) oneLabel).obj (partPoint hC hM₀ x)) := by
  have hcomp : Functor.curry.map (constPower (model (D ⋙ truncation 2 1)) S) ≫
      Functor.curry.map (Functor.whiskerLeft (model (D ⋙ truncation 2 1)) (pre f)) =
      constantModel circle (D ⋙ truncation 2 1) := by
    rw [← Functor.map_comp, constPower_whiskerLeft_pre]
  obtain ⟨c, hc, hc'⟩ := exists_constantPoint (S := circle) (hC := hC) (hS := hK) (hM := hM₀)
    (hMS := hM) (x := x) (a₁ := ⟨labelMark x⟩) (a₀ := partPoint hC hM₀ x) rfl rfl
  exact ⟨c, hc, hc'.trans (targetMap_obj_trans _ hcomp _).symm⟩

/-- The constant at an arrow restricts to the edge of the constant family of the arrow. -/
theorem edge_restrict_const {g : (⟨labelMark xa⟩ : LabelBicat hC oneLabel) ⟶ ⟨labelMark xb⟩}
    {v : ((D.obj oneLabel).homSpace xa xb).Obj} (hg : g.edge = labelEdge D v) :
    ((targetMap hMS hM (Functor.curry.map (Functor.whiskerLeft (model (D ⋙ truncation 2 1))
        (pre f))) oneLabel).map ((targetMap hM₀ hMS (Functor.curry.map
          (constPower (model (D ⋙ truncation 2 1)) S)) oneLabel).map
            ((targetMap hC hM₀ (toModel (D ⋙ truncation 2 1)) oneLabel).map g))).edge =
      mapPoint (targetCellsMap (truncationPowerUnit circle D))
        (labelEdge ((powerTarget circle).obj D)
          (objMap (homSpaceMap (constPower (D.obj oneLabel) circle) xa xb) v)) := by
  have hconst : ∀ (K : SSet.{0}) (v : ((D.obj oneLabel).homSpace xa xb).Obj),
      objMap (powerHomSpace K (D.obj oneLabel) xa xb) (Canon.ihomVertex (SSet.const v)) =
        objMap (homSpaceMap (constPower (D.obj oneLabel) K) xa xb) v := fun K v ↦
    (congrArg (objMap (powerHomSpace K (D.obj oneLabel) xa xb))
      (Powers.ihomVertex_const (K := K) (T := ((D.obj oneLabel).homSpace xa xb).core) v)).trans
      (objMap_powerHomSpace_constObj K (D.obj oneLabel) xa xb v)
  have e : ((targetMap hM₀ hMS (Functor.curry.map
      (constPower (model (D ⋙ truncation 2 1)) S)) oneLabel).map
        ((targetMap hC hM₀ (toModel (D ⋙ truncation 2 1)) oneLabel).map g)).edge = _ :=
    edge_map_constantModel (S := S) (congrArg (mapPoint _) hg)
  refine (congrArg (mapPoint _) (e.trans (congrArg (fun t ↦ mapPoint _ (labelEdge _ t))
    (hconst S v).symm))).trans ((mapPoint_pre_labelEdge_family f (SSet.const v)).trans
      (congrArg (fun t ↦ mapPoint _ (labelEdge _ t)) ?_))
  exact (congrArg (fun t : circle ⟶ ((D.obj oneLabel).homSpace xa xb).core ↦
    objMap (powerHomSpace circle (D.obj oneLabel) xa xb) (Canon.ihomVertex t))
      (SSet.comp_const f _)).trans (hconst circle v)

/-- The classes of arrows between two objects of a power are fully faithfully the 1-morphisms
between their images in the power of the model, each with the edge of its image. -/
theorem exists_edgeFunctor (hD : IsSymmetricMonoidalComplete D) {K : SSet.{0}}
    {hP : IsSymmetricMonoidalComplete ((powerTarget K).obj D ⋙ truncation 2 1)}
    {hMP : IsSymmetricMonoidalComplete
      (Functor.curry.obj (model (D ⋙ truncation 2 1) ⋙ ihom K))}
    {a b : LabelBicat hP oneLabel} {a' b' : LabelBicat hMP oneLabel}
    {x y : (((powerTarget K).obj D).obj oneLabel).Obj}
    (ha : a.mark = labelMark (D := (powerTarget K).obj D) x)
    (hb : b.mark = labelMark (D := (powerTarget K).obj D) y)
    (ha' : (targetMap hP hMP (truncationPowerUnit K D) oneLabel).obj a = a')
    (hb' : (targetMap hP hMP (truncationPowerUnit K D) oneLabel).obj b = b') :
    ∃ Ψ : hoCat ((((powerTarget K).obj D).obj oneLabel).homSpace x y) ⥤ (a' ⟶ b'),
      Ψ.Full ∧ Ψ.Faithful ∧ ∀ u {H : a' ⟶ b'}, H.edge = mapPoint
        (targetCellsMap (truncationPowerUnit K D)) (labelEdge ((powerTarget K).obj D) u) →
          Ψ.obj (hoCat.mk u) = H := by
  obtain ⟨L, _, _, hL, -⟩ :=
    exists_labelFunctor_faithful (isSymmetricMonoidalComplete_powerTarget K hD) (hC := hP) ha hb
  obtain ⟨_, _⟩ := full_faithful_targetHom (F := truncationPowerUnit K D)
    (isWeakEquivalence_powerTargetUnit K
      ((fixLast_zero D) ▸ isSymmetricMonoidalComplete_fixLast hD ⦋0⦌)) ha' hb'
  exact ⟨L ⋙ targetHom (truncationPowerUnit K D) ha' hb', inferInstance, inferInstance,
    fun u H hH ↦ MarkedArr.ext'
      (((edge_targetHom _ ha' hb' _).trans (congrArg (mapPoint _) (hL u))).trans hH.symm)⟩

include hD hC in
/-- **Constant restrictions along trivial loops.** The edge of a family restricts to a 1-morphism
isomorphic to a constant along a loop of parameters where the arrow of the family is the
identity. -/
theorem exists_iso_restrict_of_pathArrow_eq
    [SSet.KanComplex (((D.obj oneLabel).homSpace xa xb).zeroSlice _⦋0⦌)]
    {w : S ⟶ ((D.obj oneLabel).homSpace xa xb).core}
    {X : (targetMap hM₀ hMS (Functor.curry.map (constPower (model (D ⋙ truncation 2 1)) S))
        oneLabel).obj (partPoint hC hM₀ xa) ⟶
      (targetMap hM₀ hMS (Functor.curry.map (constPower (model (D ⋙ truncation 2 1)) S))
        oneLabel).obj (partPoint hC hM₀ xb)}
    (hX : X.edge = mapPoint (targetCellsMap (truncationPowerUnit S D))
      (labelEdge ((powerTarget S).obj D)
        (objMap (powerHomSpace S (D.obj oneLabel) xa xb) (Canon.ihomVertex w))))
    (h : (pathArrow (circleProj ≫ (f ≫ w) ≫ ((D.obj oneLabel).homSpace xa xb).map
        (toZero ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))).op)).map
          (constMap ((D.obj oneLabel).homSpace xa xb).zeroSlice) =
      HoArrow.id (((D.obj oneLabel).homSpace xa xb).objZero
        (w.app (op ⦋0⦌) (f.app (op ⦋0⦌) circleBase)))) :
    ∃ m, Nonempty ((targetMap hMS hM (Functor.curry.map
          (Functor.whiskerLeft (model (D ⋙ truncation 2 1)) (pre f))) oneLabel).map X ≅
        (targetMap hMS hM (Functor.curry.map
          (Functor.whiskerLeft (model (D ⋙ truncation 2 1)) (pre f))) oneLabel).map
          ((targetMap hM₀ hMS
            (Functor.curry.map (constPower (model (D ⋙ truncation 2 1)) S)) oneLabel).map m)) := by
  let hK : IsSymmetricMonoidalComplete ((powerTarget circle).obj D ⋙ truncation 2 1) :=
    (fixLast_zero _) ▸
      isSymmetricMonoidalComplete_fixLast (isSymmetricMonoidalComplete_powerTarget circle hD) ⦋0⦌
  obtain ⟨ca, hca, hca'⟩ := exists_restrictPoint hC (hMS := hMS) (hM := hM) (hM₀ := hM₀)
    (hK := hK) f xa
  obtain ⟨cb, hcb, hcb'⟩ := exists_restrictPoint hC (hMS := hMS) (hM := hM) (hM₀ := hM₀)
    (hK := hK) f xb
  obtain ⟨L, -, hL, -⟩ := exists_labelFunctor hD (hC := hC) (a := ⟨labelMark xa⟩)
    (b := ⟨labelMark xb⟩) (x := xa) (y := xb) rfl rfl
  exact ⟨_, nonempty_iso_constant_family hD (hK := hK) hca hcb hca' hcb' (f ≫ w)
    ((congrArg (mapPoint _) hX).trans (mapPoint_pre_labelEdge_family f w))
    (edge_restrict_const hC f (hL (w.app (op ⦋0⦌) (f.app (op ⦋0⦌) circleBase)))) h⟩

include hD hC in
/-- **Trivial loops along constant restrictions.** Where the edge of a family restricts to a
1-morphism isomorphic to a constant the arrow of the family is the identity. -/
theorem pathArrow_eq_of_exists_iso_restrict
    [SSet.KanComplex (((D.obj oneLabel).homSpace xa xb).zeroSlice _⦋0⦌)]
    {w : S ⟶ ((D.obj oneLabel).homSpace xa xb).core}
    {X : (targetMap hM₀ hMS (Functor.curry.map (constPower (model (D ⋙ truncation 2 1)) S))
        oneLabel).obj (partPoint hC hM₀ xa) ⟶
      (targetMap hM₀ hMS (Functor.curry.map (constPower (model (D ⋙ truncation 2 1)) S))
        oneLabel).obj (partPoint hC hM₀ xb)}
    (hX : X.edge = mapPoint (targetCellsMap (truncationPowerUnit S D))
      (labelEdge ((powerTarget S).obj D)
        (objMap (powerHomSpace S (D.obj oneLabel) xa xb) (Canon.ihomVertex w))))
    (h : ∃ m, Nonempty ((targetMap hMS hM (Functor.curry.map
          (Functor.whiskerLeft (model (D ⋙ truncation 2 1)) (pre f))) oneLabel).map X ≅
        (targetMap hMS hM (Functor.curry.map
          (Functor.whiskerLeft (model (D ⋙ truncation 2 1)) (pre f))) oneLabel).map
          ((targetMap hM₀ hMS
            (Functor.curry.map (constPower (model (D ⋙ truncation 2 1)) S)) oneLabel).map m))) :
    (pathArrow (circleProj ≫ (f ≫ w) ≫ ((D.obj oneLabel).homSpace xa xb).map
        (toZero ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))).op)).map
          (constMap ((D.obj oneLabel).homSpace xa xb).zeroSlice) =
      HoArrow.id (((D.obj oneLabel).homSpace xa xb).objZero
        (w.app (op ⦋0⦌) (f.app (op ⦋0⦌) circleBase))) := by
  let Φ := targetMap hM₀ hMS
    (Functor.curry.map (constPower (model (D ⋙ truncation 2 1)) S)) oneLabel
  let T := targetMap hMS hM (Functor.curry.map
    (Functor.whiskerLeft (model (D ⋙ truncation 2 1)) (pre f))) oneLabel
  let E := (targetMap hC hM₀ (toModel (D ⋙ truncation 2 1)) oneLabel).mapFunctor
    ⟨labelMark xa⟩ ⟨labelMark xb⟩
  have hDK := isSymmetricMonoidalComplete_powerTarget circle hD
  let hK : IsSymmetricMonoidalComplete ((powerTarget circle).obj D ⋙ truncation 2 1) :=
    (fixLast_zero _) ▸ isSymmetricMonoidalComplete_fixLast hDK ⦋0⦌
  obtain ⟨ca, hca, hca'⟩ := exists_restrictPoint hC (hMS := hMS) (hM := hM) (hM₀ := hM₀)
    (hK := hK) f xa
  obtain ⟨cb, hcb, hcb'⟩ := exists_restrictPoint hC (hMS := hMS) (hM := hM) (hM₀ := hM₀)
    (hK := hK) f xb
  -- the edges of the restrictions
  have hF : (T.map X).edge = mapPoint (targetCellsMap (truncationPowerUnit circle D))
      (labelEdge ((powerTarget circle).obj D)
        (objMap (powerHomSpace circle (D.obj oneLabel) xa xb) (Canon.ihomVertex (f ≫ w)))) :=
    (congrArg (mapPoint _) hX).trans (mapPoint_pre_labelEdge_family f w)
  obtain ⟨m, ⟨i⟩⟩ := h
  have : E.IsEquivalence := isEquivalence_mapFunctor_toModel _ _
  obtain ⟨v, hv⟩ := exists_labelEdge_eq D hD (x := xa) (y := xb) rfl rfl (E.objPreimage m)
  let i' : T.map X ≅ T.map (Φ.map (E.obj (E.objPreimage m))) :=
    i ≪≫ T.map₂Iso (Φ.map₂Iso (E.objObjPreimageIso m).symm)
  obtain ⟨Ψ, _, _, hobj⟩ := exists_edgeFunctor hD hca hcb hca' hcb'
  let j := Ψ.preimageIso (eqToIso (hobj _ hF) ≪≫ i' ≪≫
    eqToIso (hobj _ (edge_restrict_const hC f hv)).symm)
  let φ := powerHomSpace circle (D.obj oneLabel) xa xb
  have hinv : ∀ z, objMap (inv φ) (objMap φ z) = z := fun z ↦
    (NatTrans.comp_app_apply _ _ _ _).symm.trans
      (congrArg (fun t ↦ objMap t z) (IsIso.hom_inv_id φ))
  exact Powers.pathArrow_map_eq_id_of_iso_constObj
    (isCompleteNFoldSegal_homSpace (hD.2 oneLabel) xa xb)
    ((isCompleteNFoldSegal_homSpace (hDK.2 oneLabel) (constObj circle xa)
      (constObj circle xb)).of_iso (asIso φ).symm) (f ≫ w) (v := v)
    (eqToIso (congrArg hoCat.mk (hinv _)).symm ≪≫ (hoCat.map (inv φ)).mapIso j ≪≫
      eqToIso (congrArg hoCat.mk ((congrArg (objMap (inv φ))
        (objMap_powerHomSpace_constObj circle (D.obj oneLabel) xa xb v).symm).trans (hinv _))))

end Restriction

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
include hD in
/-- **Constant restrictions.** The edge of a family restricts along a loop of parameters to a
1-morphism isomorphic to a constant exactly when the loop of the family is isomorphic to the
identity. -/
theorem exists_iso_restrict_of_class_eq
    [SSet.KanComplex ((homSpace (n := 0 + 2) (D.obj oneLabel) xa xb).zeroSlice _⦋0⦌)]
    {w : S ⟶ ((D.obj oneLabel).homSpace xa xb).core}
    {X : (targetMap (CobordismLow.Local.isSymmetricMonoidalComplete_curry_model hC) hMS
        (Functor.curry.map (constPower (model (D ⋙ truncation 2 1)) S)) oneLabel).obj
          (partPoint hC (CobordismLow.Local.isSymmetricMonoidalComplete_curry_model hC) xa) ⟶
      (targetMap (CobordismLow.Local.isSymmetricMonoidalComplete_curry_model hC) hMS
        (Functor.curry.map (constPower (model (D ⋙ truncation 2 1)) S)) oneLabel).obj
          (partPoint hC (CobordismLow.Local.isSymmetricMonoidalComplete_curry_model hC) xb)}
    (hX : X.edge = mapPoint (targetCellsMap (truncationPowerUnit S D))
      (labelEdge ((powerTarget S).obj D)
        (objMap (powerHomSpace (n := 0 + 2) S (D.obj oneLabel) xa xb) (Canon.ihomVertex w) :
          ((((powerTarget S).obj D).obj oneLabel).homSpace (constObj S xa)
            (constObj S xb)).Obj)))
    {s : S _⦋0⦌} (f : circle ⟶ S)
    (hf : ∀ i, intervalVertex i ≫ circleProj ≫ f = SSet.const s)
    {am : (homSpace (n := 0 + 1) (homSpace (n := 0 + 2) (D.obj oneLabel) xa xb)
        (objMap (familyArrowValue s)
          (objMap (powerHomSpace (n := 0 + 2) S (D.obj oneLabel) xa xb) (Canon.ihomVertex w)))
        (objMap (familyArrowValue s)
          (objMap (powerHomSpace (n := 0 + 2) S (D.obj oneLabel) xa xb)
            (Canon.ihomVertex w)))).Obj}
    (ha : zeroArrow am =
        (pathSpaceArrow (L := (homSpace (n := 0 + 2) (D.obj oneLabel) xa xb).zeroSlice _⦋0⦌)
          ((pathUple (homSpace (n := 0 + 2) (D.obj oneLabel) xa xb)).objZero
            (objMap (restrictArrows (n := 0) xa xb) (objMap (restrictFamily f)
              (objMap (powerHomSpace (n := 0 + 2) S (D.obj oneLabel) xa xb)
                (Canon.ihomVertex w)))))).map
          (constMap (homSpace (n := 0 + 2) (D.obj oneLabel) xa xb).zeroSlice)) :
    Nonempty (arr (n := 0) (isCompleteNFoldSegal_homSpace (n := 0 + 2) (hD.2 oneLabel) xa xb) am ≅
        𝟙 (pt (n := 0) (isCompleteNFoldSegal_homSpace (n := 0 + 2) (hD.2 oneLabel) xa xb)
          (objMap (familyArrowValue s)
            (objMap (powerHomSpace (n := 0 + 2) S (D.obj oneLabel) xa xb)
              (Canon.ihomVertex w))))) ↔
      ∃ m, Nonempty ((targetMap hMS hM (Functor.curry.map
          (Functor.whiskerLeft (model (D ⋙ truncation 2 1)) (pre f))) oneLabel).map X ≅
        (targetMap hMS hM (Functor.curry.map
          (Functor.whiskerLeft (model (D ⋙ truncation 2 1)) (pre f))) oneLabel).map
          ((targetMap (CobordismLow.Local.isSymmetricMonoidalComplete_curry_model hC) hMS
            (Functor.curry.map (constPower (model (D ⋙ truncation 2 1)) S)) oneLabel).map m)) := by
  -- the loop
  have hs : f.app (op ⦋0⦌) circleBase = s := by
    have h0 := congrArg SSet.yonedaEquiv (hf 0)
    rw [SSet.yonedaEquiv_const] at h0
    refine Eq.trans ?_ h0
    rw [← Category.assoc, show intervalVertex 0 ≫ circleProj = SSet.const circleBase from
      (SSet.const_comp _ _).trans (congrArg SSet.const (circleProj_app_vertex 0)),
      SSet.const_comp, SSet.yonedaEquiv_const]
  have hz : zeroArrow am = HoArrow.id (((D.obj oneLabel).homSpace xa xb).objZero
        (objMap (familyArrowValue s)
          (objMap (powerHomSpace (n := 0 + 2) S (D.obj oneLabel) xa xb) (Canon.ihomVertex w)))) ↔
      (pathArrow (circleProj ≫ (f ≫ w) ≫ ((D.obj oneLabel).homSpace xa xb).map
          (toZero ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))).op)).map
          (constMap ((D.obj oneLabel).homSpace xa xb).zeroSlice) =
        HoArrow.id (((D.obj oneLabel).homSpace xa xb).objZero
          (w.app (op ⦋0⦌) (f.app (op ⦋0⦌) circleBase))) := by
    rw [hs, ha.trans (congrArg (HoArrow.map _) (pathSpaceArrow_restrictFamily w f)),
      objMap_familyArrowValue_ihomVertex w s]
  refine ((zeroArrow_eq_id_iff (isCompleteNFoldSegal_homSpace (n := 0 + 2) (hD.2 oneLabel) xa xb)
    am).trans hz).trans ?_
  exact ⟨exists_iso_restrict_of_pathArrow_eq hD hC f hX,
    pathArrow_eq_of_exists_iso_restrict hD hC f hX⟩

end FusionFieldTheory.Extension
