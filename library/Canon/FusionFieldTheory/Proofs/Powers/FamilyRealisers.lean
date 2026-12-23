/-
The loops of a family of 1-morphisms as 2-morphisms multiplying like the loops.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.TensorObjLabels
import Canon.FusionFieldTheory.Proofs.Powers.FamilyCells
import Canon.FusionFieldTheory.Proofs.Powers.FamilyValue
import Canon.HigherCat.HoCat.Witnesses.IsoEquivalent

/-!
# Loops of a family as 2-morphisms

When the loops of a family of 1-morphisms along a group of loops of parameters have distinct
classes, they are 2-morphisms which compose like the loops and are isomorphic only along equal
ones. Homotopic families have the same coincidences among the classes of their loops.

## Main results

* `FusionFieldTheory.Extension.eq_of_pathArrow_eq`: loops of homotopic families.
* `FusionFieldTheory.Extension.homMk_eq_of_arr_iso`: isomorphic arrows.
* `FusionFieldTheory.Extension.exists_familyRealisers`: **the 2-morphisms.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart (oneLabel)
open FusionFieldTheory.Dualizable (arr arrFunctor arrIdIso pt zeroArrow zeroFunctor
  arrow_zeroFunctor_map_homMk exists_comp_arr_iso nonempty_arr_iso)

noncomputable section

namespace FusionFieldTheory.Extension

/-- Loops of homotopic families with one class come from loops with one class. -/
theorem eq_of_pathArrow_eq {W : SimplicialObject SSet.{0}} (hW : IsSegalSpace W) {S : SSet.{0}}
    {u v : S ⟶ W _⦋0⦌} (huv : Canon.IsHomotopic u v) {s : S _⦋0⦌} {l l' : Δ[1] ⟶ S}
    (hl : ∀ i, intervalVertex i ≫ l = SSet.const s)
    (hl' : ∀ i, intervalVertex i ≫ l' = SSet.const s)
    (h : (pathArrow (l ≫ u)).map (constMap W) = (pathArrow (l' ≫ u)).map (constMap W)) :
    (pathArrow (l ≫ v)).map (constMap W) = (pathArrow (l' ≫ v)).map (constMap W) := by
  obtain ⟨ν, hν, hconj⟩ := exists_conj_of_isHomotopic hW huv s
  have hend : ∀ {k : Δ[1] ⟶ S}, (∀ i, intervalVertex i ≫ k = SSet.const s) →
      ∀ (R : S ⟶ W _⦋0⦌) (i : Fin 2), pathEnd (k ≫ R) i = R.app (op ⦋0⦌) s := fun hk R i ↦
    (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ R) (hk i)).trans (SSet.const_comp _ _)))).trans (SSet.yonedaEquiv_const _)
  have key : ∀ {k : Δ[1] ⟶ S}, (∀ i, intervalVertex i ≫ k = SSet.const s) →
      ∀ R : S ⟶ W _⦋0⦌, ∃ a : (⟨R.app (op ⦋0⦌) s⟩ : HoPoint hW) ⟶ ⟨R.app (op ⦋0⦌) s⟩,
        HoPoint.arrow a = (pathArrow (k ≫ R)).map (constMap W) := fun hk R ↦
    HoPoint.exists_arrow_eq _ ((constMap_app_zero_apply _ _).trans (hend hk R 0))
      ((constMap_app_zero_apply _ _).trans (hend hk R 1))
  obtain ⟨a, ha⟩ := key hl u
  obtain ⟨b, hb⟩ := key hl v
  obtain ⟨b', hb'⟩ := key hl' v
  have e : b = b' := (cancel_epi ν).1
    ((hconj l hl a b ha hb).symm.trans (hconj l' hl' a b' (ha.trans h) hb'))
  exact hb.symm.trans ((congrArg HoPoint.arrow e).trans hb')

/-- Isomorphic 1-morphisms of two arrows come from arrows with one class. -/
theorem homMk_eq_of_arr_iso {X : NUpleSimplicialSpace.{0} 2} (hX : IsCompleteNFoldSegal X)
    {u v : X.Obj} {a b : (X.homSpace u v).Obj} (h : Nonempty (arr hX a ≅ arr hX b)) :
    hoCat.homMk a = hoCat.homMk b :=
  hoCat.homMk_eq_of_isEquivalentObj (isEquivalentObj_of_hoCat_iso
    (isCompleteNFoldSegal_homSpace hX u v) (h.map (arrFunctor hX u v).preimageIso).some)

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 2 + 1)} {x y : X.Obj}

/-- **The 2-morphisms.** When the loops of a family of 1-morphisms along a group of loops of
parameters have distinct classes, they are 2-morphisms composing like the loops and isomorphic
only along equal loops. -/
theorem exists_familyRealisers [SSet.KanComplex ((X.homSpace x y).zeroSlice _⦋0⦌)]
    (hX : IsCompleteNFoldSegal X) {S : SSet.{0}}
    (w : S ⟶ (X.homSpace x y).core) {s : S _⦋0⦌} {G : Type*} [Group G] (f : G → (circle ⟶ S))
    (hl : ∀ g i, intervalVertex i ≫ circleProj ≫ f g = SSet.const s)
    (hmul : ∀ g h, HoArrow.IsComposite (pathArrow (circleProj ≫ f g))
      (pathArrow (circleProj ≫ f h)) (pathArrow (circleProj ≫ f (g * h))))
    (hsep : ∀ g h, (pathArrow ((circleProj ≫ f g) ≫ w ≫
        (X.homSpace x y).map (toZero ((consFunctor (n + 1)).obj (⦋0⦌, zeroIndex (n + 1)))).op)).map
          (constMap (X.homSpace x y).zeroSlice) =
      (pathArrow ((circleProj ≫ f h) ≫ w ≫
        (X.homSpace x y).map (toZero ((consFunctor (n + 1)).obj (⦋0⦌, zeroIndex (n + 1)))).op)).map
          (constMap (X.homSpace x y).zeroSlice) → g = h) :
    ∃ a : G → ((X.homSpace x y).homSpace
        (objMap (familyArrowValue s) (objMap (powerHomSpace S X x y) (Canon.ihomVertex w)))
        (objMap (familyArrowValue s) (objMap (powerHomSpace S X x y) (Canon.ihomVertex w)))).Obj,
      (∀ g, zeroArrow (a g) = (pathSpaceArrow (L := (X.homSpace x y).zeroSlice _⦋0⦌)
        ((pathUple (X.homSpace x y)).objZero (objMap (restrictArrows x y)
          (objMap (restrictFamily (f g)) (objMap (powerHomSpace S X x y)
            (Canon.ihomVertex w)))))).map (constMap (X.homSpace x y).zeroSlice)) ∧
      (∀ g h, Nonempty (arr (isCompleteNFoldSegal_homSpace hX x y) (a g) ≫
        arr (isCompleteNFoldSegal_homSpace hX x y) (a h) ≅
          arr (isCompleteNFoldSegal_homSpace hX x y) (a (g * h)))) ∧
      Nonempty (arr (isCompleteNFoldSegal_homSpace hX x y) (a 1) ≅
        𝟙 (pt (isCompleteNFoldSegal_homSpace hX x y)
          (objMap (familyArrowValue s) (objMap (powerHomSpace S X x y) (Canon.ihomVertex w))))) ∧
      ∀ g h, hoCat.homMk (a g) = hoCat.homMk (a h) → g = h := by
  have hH := isCompleteNFoldSegal_homSpace hX x y
  obtain ⟨a, ha, hpath, hcomp⟩ := exists_familyLoops hH w f hl hmul
  refine ⟨a, ha, fun g h ↦ ?_, ?_, fun g h e ↦ hsep g h ?_⟩
  · obtain ⟨c, hc, ⟨i⟩⟩ := exists_comp_arr_iso hH (a g) (a h)
    obtain ⟨j⟩ := nonempty_arr_iso hH (hc.trans (hcomp g h))
    exact ⟨i ≪≫ j⟩
  · have hs := congrArg HoArrow.src (hpath 1)
    have ht := congrArg HoArrow.tgt (hpath 1)
    obtain ⟨v, hv, hvp⟩ := HoPoint.exists_isPath (hZ := (isCompleteSegalSpace_zeroSlice hH).1)
      (pathArrow (circleProj ≫ f 1 ≫ w ≫ (X.homSpace x y).map
        (toZero ((consFunctor (n + 1)).obj (⦋0⦌, zeroIndex (n + 1)))).op))
      (p := (zeroFunctor hH).obj (hoCat.mk _)) (q := (zeroFunctor hH).obj (hoCat.mk _))
      ((constMap_app_zero_apply (X.homSpace x y).zeroSlice _).symm.trans hs.symm)
      ((constMap_app_zero_apply (X.homSpace x y).zeroSlice _).symm.trans ht.symm)
    obtain ⟨v', -, hv₁, hv₂⟩ := hvp.exists_inverse
    have : IsIso ((zeroFunctor hH).map (hoCat.homMk (a 1))) := by
      rw [show (zeroFunctor hH).map (hoCat.homMk (a 1)) = v from HoPoint.arrow_injective
        ((arrow_zeroFunctor_map_homMk hH (a 1)).trans ((hpath 1).trans hv.symm))]
      exact ⟨v', hv₁, hv₂⟩
    have : IsIso (hoCat.homMk (a 1)) := isIso_of_reflects_iso _ (zeroFunctor hH)
    have h1 : hoCat.homMk (a 1) = 𝟙 _ := (cancel_epi (hoCat.homMk (a 1))).1
      ((hcomp 1 1).trans (by rw [mul_one, Category.comp_id]))
    obtain ⟨j⟩ := nonempty_arr_iso hH (h1.trans (hoCat.homMk_idHom _).symm)
    exact ⟨j ≪≫ arrIdIso hH _⟩
  · rw [Category.assoc, Category.assoc]
    exact (hpath g).symm.trans ((((arrow_zeroFunctor_map_homMk hH (a g)).symm.trans
      (congrArg (fun t ↦ HoPoint.arrow ((zeroFunctor hH).map t)) e)).trans
        (arrow_zeroFunctor_map_homMk hH (a h))).trans (hpath h))

end FusionFieldTheory.Extension
