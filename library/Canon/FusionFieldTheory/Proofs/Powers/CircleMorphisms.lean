/-
Morphisms of families over the circle in the homotopy category.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.HomBridge
import Canon.FusionFieldTheory.Proofs.Powers.CircleLoop
import Canon.FusionFieldTheory.Proofs.Powers.HomSpace
import Canon.FusionFieldTheory.Proofs.Powers.Monodromy

/-!
# Morphisms of families over the circle in the homotopy category

A family over the circle in a complete Segal space has a monodromy, an endomorphism of its value
at the base point. The morphisms at the base point which come from morphisms of families are
those which commute with the monodromies.

* `FusionFieldTheory.exists_monodromy`, `arrow_circleLoop_objZero`: the monodromy, and for loops.
* `FusionFieldTheory.exists_map_eq_iff`: the morphisms which come from families.
* `FusionFieldTheory.powerTwoHomSpace_evalPower`: at 2-morphisms between constant families.
-/

open CategoryTheory MonoidalClosed Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open FusionFieldTheory.Dualizable (zeroFunctor zeroArrow levelsMap)
open CobordismLow.DimensionOne (evalPower constPower)

noncomputable section

namespace FusionFieldTheory

variable {m : ℕ} {W W' : NUpleSimplicialSpace.{0} (m + 1)}

/-- The class of an image is the image of the class. -/
theorem arrow_zeroFunctor_map (hW : IsCompleteNFoldSegal W) (hW' : IsCompleteNFoldSegal W')
    (φ : W ⟶ W') {a b : W.Obj} (f : hoCat.mk a ⟶ hoCat.mk b) :
    HoPoint.arrow ((zeroFunctor hW').map ((hoCat.map φ).map f)) =
      (HoPoint.arrow ((zeroFunctor hW).map f)).map (levelsMap φ) := by
  obtain ⟨c, rfl⟩ := hoCat.exists_homMk_eq (isCompleteSegalSpace_zeroSlice hW).1 f
  exact (congrArg (fun t ↦ HoPoint.arrow ((zeroFunctor hW').map t))
    (hoCat.map_map_homMk φ c)).trans
    ((Dualizable.arrow_zeroFunctor_map_homMk hW' _).trans ((Dualizable.zeroArrow_objMap φ c).trans
      (congrArg (HoArrow.map (levelsMap φ)) (Dualizable.arrow_zeroFunctor_map_homMk hW c).symm)))

variable [SSet.KanComplex (W.zeroSlice _⦋0⦌)]
  (hW : IsCompleteNFoldSegal W) (hWc : IsCompleteNFoldSegal (powerSpace circle W))

omit [SSet.KanComplex (W.zeroSlice _⦋0⦌)] in
/-- The value at the base point of the first level of a family. -/
theorem evalPower_objZero (a : (powerSpace circle W).Obj) :
    ((evalPower W.zeroSlice circleBase).app (op ⦋0⦌)).app (op ⦋0⦌)
        ((powerSpace circle W).objZero a) =
      W.objZero (objMap (evalPower W circleBase) a) :=
  (objZero_objMap (evalPower W circleBase) a).symm

include hW in
/-- **The monodromy.** The loop of a family is an endomorphism of its value at the base point. -/
theorem exists_monodromy (a : (powerSpace circle W).Obj) :
    ∃ μ : hoCat.mk (objMap (evalPower W circleBase) a) ⟶
        hoCat.mk (objMap (evalPower W circleBase) a),
      HoPoint.arrow ((zeroFunctor hW).map μ) = (pathSpaceArrow (circleLoop (W := W.zeroSlice)
        ((powerSpace circle W).objZero a))).map (constMap W.zeroSlice) := by
  have hend : ∀ i, ((constMap W.zeroSlice).app (op ⦋0⦌)).app (op ⦋0⦌)
      ((pathSpace.ev (W.zeroSlice _⦋0⦌) i).app (op ⦋0⦌) (circleLoop (W := W.zeroSlice)
        ((powerSpace circle W).objZero a))) = W.objZero (objMap (evalPower W circleBase) a) := by
    intro i
    refine (constMap_app_zero_apply _ _).trans (Eq.trans ?_ (evalPower_objZero a))
    exact congrArg (fun t ↦ (t.app (op ⦋0⦌)).app (op ⦋0⦌) ((powerSpace circle W).objZero a))
      (circleRestrict_evalPower W.zeroSlice i)
  obtain ⟨u, hu⟩ := HoPoint.exists_arrow_eq (hZ := (isCompleteSegalSpace_zeroSlice hW).1)
    ((pathSpaceArrow (circleLoop (W := W.zeroSlice)
      ((powerSpace circle W).objZero a))).map (constMap W.zeroSlice))
    (p := (zeroFunctor hW).obj (hoCat.mk (objMap (evalPower W circleBase) a)))
    (q := (zeroFunctor hW).obj (hoCat.mk (objMap (evalPower W circleBase) a)))
    ((HoArrow.src_map _ _).trans ((congrArg _ (src_pathSpaceArrow _)).trans (hend 0)))
    ((HoArrow.tgt_map _ _).trans ((congrArg _ (tgt_pathSpaceArrow _)).trans (hend 1)))
  exact ⟨(zeroFunctor hW).preimage u, ((zeroFunctor hW).map_preimage u).symm ▸ hu⟩

/-- The monodromy of a family given by a loop is the class of the loop. -/
theorem arrow_circleLoop_objZero (l : circle ⟶ W.core) :
    pathSpaceArrow (circleLoop (W := W.zeroSlice)
        ((powerSpace circle W).objZero (Canon.ihomVertex l))) =
      pathArrow (circleProj ≫ l ≫ W.map (toZero ((consFunctor m).obj (⦋0⦌, zeroIndex m))).op) := by
  refine Eq.trans (congrArg (fun z ↦ pathSpaceArrow (circleLoop (W := W.zeroSlice) z)) ?_)
    (pathSpaceArrow_circleRestrict (W := W.zeroSlice)
      (l ≫ W.map (toZero ((consFunctor m).obj (⦋0⦌, zeroIndex m))).op))
  exact CobordismLow.DimensionOne.ihom_map_ihomVertex l _

variable {hW} {a b : (powerSpace circle W).Obj}
  {μ : hoCat.mk (objMap (evalPower W circleBase) a) ⟶ hoCat.mk (objMap (evalPower W circleBase) a)}
  {ν : hoCat.mk (objMap (evalPower W circleBase) b) ⟶ hoCat.mk (objMap (evalPower W circleBase) b)}
  (hμ : HoPoint.arrow ((zeroFunctor hW).map μ) = (pathSpaceArrow (circleLoop (W := W.zeroSlice)
    ((powerSpace circle W).objZero a))).map (constMap W.zeroSlice))
  (hν : HoPoint.arrow ((zeroFunctor hW).map ν) = (pathSpaceArrow (circleLoop (W := W.zeroSlice)
    ((powerSpace circle W).objZero b))).map (constMap W.zeroSlice))

include hWc hμ hν in
/-- **Morphisms of families.** A morphism at the base point comes from a morphism of families
exactly when it commutes with the monodromies. -/
theorem exists_map_eq_iff
    (θ : hoCat.mk (objMap (evalPower W circleBase) a) ⟶
      hoCat.mk (objMap (evalPower W circleBase) b)) :
    (∃ f : hoCat.mk a ⟶ hoCat.mk b, (hoCat.map (evalPower W circleBase)).map f = θ) ↔
      μ ≫ θ = θ ≫ ν := by
  have hZ := (isCompleteSegalSpace_zeroSlice hW).1
  have hK : IsSegalSpace (W.zeroSlice ⋙ ihom circle) := (isCompleteSegalSpace_zeroSlice hWc).1
  let F := HoPoint.map (hZ := hK) (hZ' := hZ) (evalPower W.zeroSlice circleBase)
  let x : HoPoint hK := ⟨(powerSpace circle W).objZero a⟩
  let y : HoPoint hK := ⟨(powerSpace circle W).objZero b⟩
  let Z := zeroFunctor hW
  have hx : F.obj x = Z.obj (hoCat.mk (objMap (evalPower W circleBase) a)) :=
    congrArg HoPoint.mk (evalPower_objZero a)
  have hy : F.obj y = Z.obj (hoCat.mk (objMap (evalPower W circleBase) b)) :=
    congrArg HoPoint.mk (evalPower_objZero b)
  obtain ⟨μ', hμ'⟩ := HoPoint.exists_arrow_eq (HoPoint.arrow (Z.map μ)) (p := F.obj x)
    (q := F.obj x) (congrArg HoPoint.point hx).symm (congrArg HoPoint.point hx).symm
  obtain ⟨ν', hν'⟩ := HoPoint.exists_arrow_eq (HoPoint.arrow (Z.map ν)) (p := F.obj y)
    (q := F.obj y) (congrArg HoPoint.point hy).symm (congrArg HoPoint.point hy).symm
  obtain ⟨θ', hθ'⟩ := HoPoint.exists_arrow_eq (HoPoint.arrow (Z.map θ)) (p := F.obj x)
    (q := F.obj y) (congrArg HoPoint.point hx).symm (congrArg HoPoint.point hy).symm
  have key : μ' ≫ θ' = θ' ≫ ν' ↔ μ ≫ θ = θ ≫ ν := by
    rw [comp_eq_comp_congr hx hx hy hy hμ' hθ' hθ' hν', ← Z.map_comp, ← Z.map_comp]
    exact Z.map_injective.eq_iff
  rw [← key]
  constructor
  · rintro ⟨f, rfl⟩
    have e : θ' = F.map ((zeroFunctor hWc).map f) := HoPoint.arrow_injective (hθ'.trans
      ((arrow_zeroFunctor_map hWc hW _ f).trans (HoPoint.arrow_map _ _).symm))
    rw [e]
    exact monodromy_comm μ' ν' (hμ'.trans hμ) (hν'.trans hν) _
  · intro h
    obtain ⟨g, hg⟩ := exists_map_eq_of_monodromy_comm μ' ν' (hμ'.trans hμ) (hν'.trans hν) θ' h
    obtain ⟨f, rfl⟩ := (zeroFunctor hWc).map_surjective
      (X := hoCat.mk a) (Y := hoCat.mk b) g
    refine ⟨f, Z.map_injective (HoPoint.arrow_injective ?_)⟩
    exact (arrow_zeroFunctor_map hWc hW _ f).trans ((HoPoint.arrow_map _ _).symm.trans
      ((congrArg HoPoint.arrow hg).trans hθ'))

/-- A constant family has its object as every value. -/
theorem objMap_evalPower_constObj {n : ℕ} {K : SSet.{0}} (k : K _⦋0⦌)
    {Z : NUpleSimplicialSpace.{0} n} (z : Z.Obj) : objMap (evalPower Z k) (constObj K z) = z :=
  (NatTrans.comp_app_apply _ _ _ _).symm.trans
    (congrArg (fun φ : Z.obj (op (zeroIndex n)) ⟶ Z.obj (op (zeroIndex n)) ↦ φ.app (op ⦋0⦌) z)
      (Canon.constantFamilyMaps_evalVertex k _))

/-- The constant family on an arrow has that arrow as every value. -/
theorem objMap_evalPower_homSpaceMap_constPower {n : ℕ} {K : SSet.{0}} (k : K _⦋0⦌)
    (Y : NUpleSimplicialSpace.{0} (n + 1)) (x y : Y.Obj) (u : (Y.homSpace x y).Obj) :
    objMap (homSpaceMapOfEq (evalPower Y k) (objMap_evalPower_constObj k x)
        (objMap_evalPower_constObj k y)) (objMap (homSpaceMap (constPower Y K) x y) u) = u := by
  rw [← objMap_powerHomSpace_constObj]
  refine (NatTrans.comp_app_apply _ _ _ _).symm.trans ?_
  exact (congrArg (fun φ ↦ objMap φ (constObj K u))
    (powerHomSpace_evalPower K Y k x y _ _)).trans (objMap_evalPower_constObj k u)

/-- The value at a vertex of a family of 2-morphisms between constant families. -/
theorem powerTwoHomSpace_evalPower {n : ℕ} {K : SSet.{0}} (k : K _⦋0⦌)
    (Y : NUpleSimplicialSpace.{0} (n + 1 + 1)) (x y : Y.Obj) (u v : (Y.homSpace x y).Obj) :
    powerTwoHomSpace K Y x y u v ≫
        homSpaceMapOfEq (homSpaceMapOfEq (evalPower Y k) (objMap_evalPower_constObj k x)
          (objMap_evalPower_constObj k y)) (objMap_evalPower_homSpaceMap_constPower k Y x y u)
          (objMap_evalPower_homSpaceMap_constPower k Y x y v) =
      evalPower ((Y.homSpace x y).homSpace u v) k := by
  have h : ∀ w, objMap (powerHomSpace K Y x y ≫ homSpaceMapOfEq (evalPower Y k)
      (objMap_evalPower_constObj k x) (objMap_evalPower_constObj k y)) (constObj K w) = w := fun w ↦
    (congrArg (fun φ ↦ objMap φ (constObj K w)) (powerHomSpace_evalPower K Y k x y _ _)).trans
      (objMap_evalPower_constObj k w)
  rw [powerTwoHomSpace, Category.assoc, ← homSpaceMapOfEq_comp _ _
    (objMap_powerHomSpace_constObj K Y x y u) (objMap_powerHomSpace_constObj K Y x y v) _ _
    (h u) (h v), homSpaceMapOfEq_congr (powerHomSpace_evalPower K Y k x y _ _) _ _
    (objMap_evalPower_constObj k u) (objMap_evalPower_constObj k v)]
  exact powerHomSpace_evalPower K _ k u v _ _

end FusionFieldTheory
