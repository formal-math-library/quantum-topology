/-
The end of the lift of the loop of a family.
-/
import Canon.FusionFieldTheory.Proofs.Boundary.FamilyDescent
import Canon.FusionFieldTheory.Proofs.Powers.CircleMorphisms
import Canon.FusionFieldTheory.Proofs.Powers.IntervalHoms

/-!
# The end of the lift of the loop of a family

A family over the circle in a complete fold Segal space is a path of objects with equal ends. An
arrow of paths from the constant path at its value at the base point which starts at the identity
ends at the arrow of its loop.

## Main results

* `FusionFieldTheory.exists_arr_path_lift`: the lift of a loop of objects.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.DimensionOne (evalPower constPower)
open FusionFieldTheory.Dualizable (pt arr arrFunctor zeroArrow zeroFunctor levelsMap)
open FusionFieldTheory.Boundary
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

/-- The arrow of a constant path is an identity. -/
theorem pathSpaceArrow_const {L : SSet.{0}} [SSet.KanComplex L] (z : L _⦋0⦌) :
    pathSpaceArrow ((pathSpace.const L).app (op ⦋0⦌) z) = HoArrow.id z := by
  have hev : ∀ i, (pathSpace.ev L i).app (op ⦋0⦌) ((pathSpace.const L).app (op ⦋0⦌) z) = z :=
    fun i ↦ congrArg (fun k ↦ k.app (op ⦋0⦌) z) (pathSpace.const_ev L i)
  let Q := (pathSpace.const L).app (op ⦋0⦌) z
  have hu : (existsUnique_arrow_from_const Q).exists.choose = HoArrow.id Q :=
    (existsUnique_arrow_from_const Q).unique
      (existsUnique_arrow_from_const Q).exists.choose_spec
      ⟨(congrArg ((pathSpace.const L).app (op ⦋0⦌)) (hev 0)).symm, rfl,
        HoArrow.map_id_arrow _ _⟩
  rw [pathSpaceArrow, hu, HoArrow.map_id_arrow]
  exact congrArg HoArrow.id (hev 1)

section Segal

variable {W : SimplicialObject SSet.{0}} {hW : IsSegalSpace W}
  {hI : IsSegalSpace (W ⋙ ihom (Δ[1] : SSet.{0}))} [SSet.KanComplex (W _⦋0⦌)]

/-- An arrow of paths from a constant path which starts at an identity ends at the arrow of the
path at which it ends. -/
theorem arrow_intervalEnd_one_eq {P Q : HoPoint hI} (w : P ⟶ Q) {z : (W _⦋0⦌) _⦋0⦌}
    (hP : P.point = (pathSpace.const (W _⦋0⦌)).app (op ⦋0⦌) z)
    (h₀ : HoPoint.arrow ((intervalEnd hW hI 0).map w) = HoArrow.id z) :
    HoPoint.arrow ((intervalEnd hW hI 1).map w) =
      (pathSpaceArrow (L := W _⦋0⦌) Q.point).map (constMap W) := by
  let E := intervalEnd hW hI
  have hend : ∀ (R : HoPoint hI) (i : Fin 2),
      (E i).obj R = ⟨(pathSpace.ev (W _⦋0⦌) i).app (op ⦋0⦌) R.point⟩ := fun R i ↦ rfl
  have hPz : ∀ i, (E i).obj P = ⟨z⟩ := fun i ↦ congrArg HoPoint.mk
    ((congrArg ((pathSpace.ev (W _⦋0⦌) i).app (op ⦋0⦌)) hP).trans
      (congrArg (fun k ↦ k.app (op ⦋0⦌) z) (pathSpace.const_ev (W _⦋0⦌) i)))
  have hQz : (E 0).obj Q = ⟨z⟩ :=
    congrArg HoPoint.mk (congrArg HoArrow.tgt h₀)
  have hmap : ∀ R : HoPoint hI, ∃ a : (E 0).obj R ⟶ (E 1).obj R,
      HoPoint.arrow a = (pathSpaceArrow (L := W _⦋0⦌) R.point).map (constMap W) := fun R ↦
    HoPoint.exists_arrow_eq _
      ((HoArrow.src_map _ _).trans ((constMap_app_zero_apply _ _).trans
        (src_pathSpaceArrow R.point)))
      ((HoArrow.tgt_map _ _).trans ((constMap_app_zero_apply _ _).trans
        (tgt_pathSpaceArrow R.point)))
  obtain ⟨a, ha⟩ := hmap P
  obtain ⟨b, hb⟩ := hmap Q
  have ha' : a = eqToHom ((hPz 0).trans (hPz 1).symm) := HoPoint.arrow_injective (by
    rw [ha, hP, pathSpaceArrow_const, HoArrow.map_id_arrow, constMap_app_zero_apply,
      HoPoint.arrow_eqToHom]
    exact congrArg HoArrow.id (congrArg HoPoint.point (hPz 0)).symm)
  have h₀' : (E 0).map w = eqToHom ((hPz 0).trans hQz.symm) := HoPoint.arrow_injective (by
    rw [h₀, HoPoint.arrow_eqToHom]
    exact congrArg HoArrow.id (congrArg HoPoint.point (hPz 0)).symm)
  have key : ∀ {p q r : HoPoint hW} (e : p = q) (d : q ⟶ r),
      HoPoint.arrow (eqToHom e ≫ d) = HoPoint.arrow d := fun e d ↦ by
    subst e
    simp
  have h := intervalEnd_comm w a ha b hb
  rw [ha', h₀'] at h
  exact (key _ _).symm.trans ((congrArg HoPoint.arrow h).trans ((key _ _).trans hb))

end Segal

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 2)} (hX : IsCompleteNFoldSegal X)

/-- Constant families over the circle are constant paths. -/
theorem constPower_circleRestrict :
    constPower X circle ≫ circleRestrict X = pathUple.const X :=
  NatTrans.ext (funext fun _ ↦
    (MonoidalClosed.curry_pre_app _ _).trans
      (congrArg MonoidalClosed.curry (CartesianMonoidalCategory.whiskerRight_snd _ _)))

/-- Families over the circle have at both ends their value at the base point. -/
theorem circleRestrict_pathUple_ev (i : Fin 2) :
    circleRestrict X ≫ pathUple.ev X i = evalPower X circleBase :=
  (circleRestrict_evalPower X i).symm ▸ rfl

/-- Constant families have their values. -/
theorem constPower_evalPower : constPower X circle ≫ evalPower X circleBase = 𝟙 X :=
  NatTrans.ext (funext fun _ ↦ Canon.constantFamilyMaps_evalVertex _ _)

section Loop

variable [SSet.KanComplex (X.zeroSlice _⦋0⦌)]

/-- **The lift of a loop of objects.** Into a path with equal ends there is an arrow of paths
from the constant path which starts at the identity, and it ends at the arrow of the path. -/
theorem exists_arr_path_lift {p q : (pathUple X).Obj} {x₀ : X.Obj}
    (hq : ∀ i, objMap (pathUple.ev X i) q = x₀) (hp : ∀ i, objMap (pathUple.ev X i) p = x₀)
    (hconst : p = objMap (pathUple.const X) x₀) {a : (X.homSpace x₀ x₀).Obj}
    (ha : zeroArrow a = (pathSpaceArrow (L := X.zeroSlice _⦋0⦌) ((pathUple X).objZero q)).map
      (constMap X.zeroSlice)) :
    ∃ η : pt (Core.isCompleteNFoldSegal_pathUple hX) p ⟶
        pt (Core.isCompleteNFoldSegal_pathUple hX) q,
      Nonempty ((cellsHom (Core.isCompleteNFoldSegal_pathUple hX) hX (pathUple.ev X 0) (hp 0)
          (hq 0)).obj η ≅ 𝟙 (pt hX x₀)) ∧
        Nonempty ((cellsHom (Core.isCompleteNFoldSegal_pathUple hX) hX (pathUple.ev X 1) (hp 1)
          (hq 1)).obj η ≅ arr hX a) := by
  let hXI := Core.isCompleteNFoldSegal_pathUple hX
  have := isEquivalence_hoCat_map_homSpaceMapOfEq_ev hX 0 (hp 0) (hq 0)
  obtain ⟨c', ⟨j⟩⟩ := Functor.EssSurj.mem_essImage
    (F := hoCat.map (homSpaceMapOfEq (pathUple.ev X 0) (hp 0) (hq 0))) (hoCat.mk (X.idHom x₀))
  obtain ⟨c, rfl⟩ := hoCat.mk_bijective.2 c'
  let d := fun i ↦ objMap (homSpaceMapOfEq (pathUple.ev X i) (hp i) (hq i)) c
  have h₀ : hoCat.homMk (d 0) = hoCat.homMk (X.idHom x₀) :=
    hoCat.homMk_eq_of_isEquivalentObj
      (isEquivalentObj_of_hoCat_iso (isCompleteNFoldSegal_homSpace hX _ _) j)
  have hd : ∀ i, zeroArrow (d i) =
      (zeroArrow c).map (levelsMap (pathUple.ev X i)) := fun i ↦ by
    have key : ∀ {x y : X.Obj} (hx : objMap (pathUple.ev X i) p = x)
        (hy : objMap (pathUple.ev X i) q = y),
        zeroArrow (objMap (homSpaceMapOfEq (pathUple.ev X i) hx hy) c) =
          (zeroArrow c).map (levelsMap (pathUple.ev X i)) := by
      rintro x y rfl rfl
      exact Dualizable.zeroArrow_objMap _ c
    exact key (hp i) (hq i)
  have hid : zeroArrow (X.idHom x₀) = HoArrow.id (X.objZero x₀) :=
    congrArg (fun t ↦ (⟨_, _, SSet.π₀.mk t⟩ : HoArrow X.zeroSlice)) (X.idHom_eq_idPoint x₀)
  have hI : IsSegalSpace (X.zeroSlice ⋙ ihom (Δ[1] : SSet.{0})) :=
    (isCompleteSegalSpace_zeroSlice hXI).1
  let w : (⟨(pathUple X).objZero p⟩ : HoPoint hI) ⟶ ⟨(pathUple X).objZero q⟩ :=
    (zeroFunctor hXI).map (hoCat.homMk c)
  have hw : ∀ i, HoPoint.arrow ((intervalEnd (isCompleteSegalSpace_zeroSlice hX).1 hI i).map w) =
      zeroArrow (d i) := fun i ↦ by
    refine (HoPoint.arrow_map _ w).trans (Eq.trans ?_ (hd i).symm)
    exact congrArg (HoArrow.map _) (Dualizable.arrow_zeroFunctor_map_homMk hXI c)
  have e₁ : zeroArrow (d 1) = zeroArrow a := by
    refine (hw 1).symm.trans ((arrow_intervalEnd_one_eq w (z := X.objZero x₀) ?_ ?_).trans
      (Eq.trans ?_ ha.symm))
    · exact (congrArg (pathUple X).objZero hconst).trans (objZero_objMap (pathUple.const X) x₀)
    · refine (hw 0).trans (((Dualizable.arrow_zeroFunctor_map_homMk hX _).symm.trans ?_).trans
        ((Dualizable.arrow_zeroFunctor_map_homMk hX _).trans hid))
      exact congrArg (fun f ↦ HoPoint.arrow ((zeroFunctor hX).map f)) h₀
    · rfl
  have h₁ : hoCat.homMk (d 1) = hoCat.homMk a := (zeroFunctor hX).map_injective
    (HoPoint.arrow_injective ((Dualizable.arrow_zeroFunctor_map_homMk hX _).trans
      (e₁.trans (Dualizable.arrow_zeroFunctor_map_homMk hX _).symm)))
  exact ⟨arr hXI c,
    ⟨eqToIso (cellsHom_obj_arr _ _ _ _ _ c) ≪≫ (Dualizable.nonempty_arr_iso hX h₀).some ≪≫
      Dualizable.arrIdIso hX x₀⟩,
    ⟨eqToIso (cellsHom_obj_arr _ _ _ _ _ c) ≪≫ (Dualizable.nonempty_arr_iso hX h₁).some⟩⟩

end Loop

end FusionFieldTheory
