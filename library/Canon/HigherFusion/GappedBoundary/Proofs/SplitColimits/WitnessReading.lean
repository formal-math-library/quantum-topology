/-
Endomorphisms of witnesses and the letters of two adjunctions with one monad.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.CrossingTriple
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.LegReading

/-!
# Endomorphisms of witnesses in the homotopy bicategory

An endomorphism of a witness that is an identity on the first side is read as a whiskering.
Adjunctions with one monad have one letter.

## Main results

* `HigherFusion.SplitColimits.readHom_map_class`, `readHom_map_class₃`
* `HigherFusion.SplitColimits.letterArrow_eq`
-/

noncomputable section

open CategoryTheory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading
open scoped Bicategory

namespace HigherFusion.SplitColimits

open AdjunctionCells (one two segCell)

section Class

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)} (hX : IsCompleteNFoldSegal X)
  {x y w : X.Obj}

/-- An endomorphism of a witness over an identity is read as a whiskering. -/
theorem readHom_map_class {t : (X.compSpace x y w).Obj} {A : (X.homSpace x y).Obj}
    {B : (X.homSpace y w).Obj} {D : (X.homSpace x w).Obj}
    (ha : objMap (X.compFirst x y w) t = A) (hb : objMap (X.compSecond x y w) t = B)
    (hd : objMap (X.compComposite x y w) t = D) (v : hoCat.mk t ⟶ hoCat.mk t)
    (hv : (hoCat.map (X.compFirst x y w)).map v = 𝟙 _) (b : hoCat.mk B ⟶ hoCat.mk B)
    (hb' : (hoCat.map (X.compSecond x y w)).map v =
      eqToHom ((hoCat.map_obj_mk _ _).trans (congrArg hoCat.mk hb)) ≫ b ≫
        eqToHom ((hoCat.map_obj_mk _ _).trans (congrArg hoCat.mk hb)).symm) :
    (readHom hX (𝟙 X) x w).map
        (eqToHom ((hoCat.map_obj_mk _ _).trans (congrArg hoCat.mk hd)).symm ≫
          (hoCat.map (X.compComposite x y w)).map v ≫
            eqToHom ((hoCat.map_obj_mk _ _).trans (congrArg hoCat.mk hd))) =
      (readIso hX (𝟙 X) t ha hb hd).hom ≫
        (readHom hX (𝟙 X) x y).obj (hoCat.mk A) ◁ (readHom hX (𝟙 X) y w).map b ≫
          (readIso hX (𝟙 X) t ha hb hd).inv := by
  subst ha hb hd
  obtain ⟨u, rfl⟩ := hoCat.exists_homMk_eq
    ((hX.1.compSpace x y w).isSegalSpace_zeroSlice) v
  rw [hoCat.map_map_homMk] at hv hb' ⊢
  have h := readHom_map_named hX (𝟙 X) (t := t) (t' := t) rfl rfl rfl rfl rfl rfl u
  rw [homSpaceMapOfEq_rfl, homSpaceMapOfEq_rfl, homSpaceMapOfEq_rfl] at h
  replace hb' := hb'.trans ((Category.id_comp _).trans (Category.comp_id b))
  refine Eq.trans (congrArg _ ((Category.id_comp _).trans (Category.comp_id _))) ?_
  rw [hv, hb'] at h
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact h.trans (congrArg (_ ≫ ·) ((congrArg (· ≫ _)
    ((congrArg (fun q => q ▷ _) ((readHom hX (𝟙 X) x y).map_id _)).trans
      (Bicategory.id_whiskerRight _ _))).trans (Category.id_comp _)))

end Class

variable {X : NUpleSimplicialSpace.{0} 3}

/-- An endomorphism of a witness over an identity is read as a whiskering, for 3-fold spaces. -/
theorem readHom_map_class₃ (hX : IsCompleteNFoldSegal X) {x y w : X.Obj}
    {t : (X.compSpace x y w).Obj} {A : (X.homSpace x y).Obj}
    {B : (X.homSpace y w).Obj} {D : (X.homSpace x w).Obj}
    (ha : objMap (X.compFirst x y w) t = A) (hb : objMap (X.compSecond x y w) t = B)
    (hd : objMap (X.compComposite x y w) t = D) (v : hoCat.mk t ⟶ hoCat.mk t)
    (hv : (hoCat.map (X.compFirst x y w)).map v = 𝟙 _) (b : hoCat.mk B ⟶ hoCat.mk B)
    (hb' : (hoCat.map (X.compSecond x y w)).map v =
      eqToHom ((hoCat.map_obj_mk _ _).trans (congrArg hoCat.mk hb)) ≫ b ≫
        eqToHom ((hoCat.map_obj_mk _ _).trans (congrArg hoCat.mk hb)).symm) :
    (readHom hX (𝟙 X) x w).map
        (eqToHom ((hoCat.map_obj_mk _ _).trans (congrArg hoCat.mk hd)).symm ≫
          (hoCat.map (X.compComposite x y w)).map v ≫
            eqToHom ((hoCat.map_obj_mk _ _).trans (congrArg hoCat.mk hd))) =
      (readIso₃ hX t ha hb hd).hom ≫
        (readHom hX (𝟙 X) x y).obj (hoCat.mk A) ◁ (readHom hX (𝟙 X) y w).map b ≫
          (readIso₃ hX t ha hb hd).inv := by
  with_reducible exact readHom_map_class hX ha hb hd v hv b hb'

variable {aL aP : adjunctionShape ⟶ X}

/-- Adjunctions with one monad have one letter. -/
theorem letterArrow_eq (hμ : monadToAdjunction ≫ aL = monadToAdjunction ≫ aP) {u : X.Obj}
    (huL : objMap aL one = u) (huP : objMap aP one = u) :
    letterArrow aP huP = letterArrow aL huL := by
  let w : (moduleCells {1}).obj (op ((consFunctor 2).obj (⦋1⦌, zeroIndex 2))) :=
    ⟨MonadModulesCell.restrict (a := ⦋2⦌) (b := ⦋0⦌) (a' := ⦋1⦌) (b' := ⦋0⦌)
      (SimplexCategory.δ (0 : Fin 3)) (𝟙 _) MonadModulesCell.crossingWord.forgetRight, by decide⟩
  have e : segCell 0 2 (by decide) =
      (monadToAdjunction.app (op ((consFunctor 2).obj (⦋1⦌, zeroIndex 2)))).app (op ⦋0⦌) w :=
    FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide)
  refine arrowAt_congr ?_ _ _
  refine (congrArg (imageCell aP) e).trans (Eq.trans ?_ (congrArg (imageCell aL) e).symm)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hμ
    (op ((consFunctor 2).obj (⦋1⦌, zeroIndex 2)))) (op ⦋0⦌)) w).symm

end HigherFusion.SplitColimits
