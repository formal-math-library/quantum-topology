/-
The shifts of effects behind a cap at the head: no effect and a further cap.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CapPantsPass
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CapMaps
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CapPass
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.SlideInverse
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CupPantsPass
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CupPass
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.PairNaturality

/-!
# New colours past a cap

A new colour followed by a cap behind it is the cap followed by the new colour, after the two
newest colours are exchanged: the slide of the cap respects every colour and the cups.  With no
effect behind, the new colour stays the newest.

## Main results

* `Push.Forest.cupHeadNat_capSlide`, `Push.Forest.respects_capSlide_older`,
  `Push.Forest.respects_tensorId_newest`, `Push.Forest.mapped_add_transpose`.
* `Push.Forest.respects_capHeadNat`.
-/

universe o w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a X Y : M}
  (i : unit ⟶ a) (e : a ⟶ unit)

/-- The square of a cup past a cap is the slide of the cap and the exchange of the cup. -/
theorem cupHeadNat_capSlide (X : M) :
    cupHeadNat i (capHead e X) ≪≫
        whiskerLeftIso _ ((ρ_ _).symm ≪≫ (capSlide e X).symm) ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (cupSwap i X) (capHead e (tensorObj a X)) =
      (capHeadNat e (cupHead i X)).symm :=
  exchangeCupCap_eq i e X

/-- The slide of the cap respects what an older colour carries. -/
theorem respects_capSlide_older (p : tensorObj a X ⟶ X) :
    Respects
      ((ρ_ _).symm ≪≫ (capSlide e X).symm :
        tensorHom (𝟙 a) (capHead e X) ≅ swapHead a a X ≫ capHead e (tensorObj a X))
      (capCarries e p).shift ((swapCarries p).comp (capCarries e (Forest.shift p))) :=
  (respects_rightUnitor _).symm.trans
    (respects_of_isCompatible (isCompatible_swapCarries_cap e p))

/-- The square of the cap past a carrying cell respects what is carried. -/
theorem respects_capHeadNat {p : tensorObj a X ⟶ X} {r : tensorObj a Y ⟶ Y} {F : X ⟶ Y}
    (c : Carries p r F) :
    Respects (capHeadNat e F) (c.shift.comp (capCarries e r)) ((capCarries e p).comp c) :=
  respects_of_isCompatible (isCompatible_capCarries e c)

/-- The identity of a slot and the slots respects what the newest colour carries. -/
theorem respects_tensorId_newest (m : tensorObj a a ⟶ a) (X : M) :
    Respects (tensorId a X) (pantsHeadNat m (𝟙 X)) (Carries.id (pantsHead m X)) := by
  rw [pantsHeadNat_id]
  refine (BicatSquare.isNatural_refl (BicatSquare.idSides (pantsHead m X))).changeSides ?_ ?_
  · simp [← PrelaxFunctor.map₂_comp]
    erw [PrelaxFunctor.map₂_id, Category.comp_id]
  · simp

variable {m : tensorObj a a ⟶ a} {q : ℕ}

/-- A new colour exchanged with the newest is the new colour behind it. -/
theorem mapped_add_transpose : ∀ {L : List PUnit.{o + 1}} (cs : NestColouring (q + 1) L),
    mapped (ColourMap.add m i q).behind (addBehind i (Iso.refl (addAll i (q + 1)))) cs =
      ⟨((cs.map Fin.succ).map (transposeFun q) : NestColouring (q + 2) L),
        whiskerLeftIso _ (cupSwap i (slots a q)).symm ≪≫ (α_ _ _ _).symm ≪≫
          whiskerRightIso (mapCell (ColourMap.add m i (q + 1)) (Iso.refl _) cs) _ ≪≫
            mapCell (ColourMap.transpose m q) (addTranspose i q) (cs.map Fin.succ)⟩
  | [], _ => by
    refine Sigma.ext rfl (heq_of_eq (Iso.ext ?_))
    simp only [mapCell, addBehind, addTranspose, ColourMap.add]
    generalize cupSwap i (slots a q) = κ, cupHeadNat i (cupHead i (slots a q)) = n
    change (α_ (addAll i q) _ (tensorHom (𝟙 a) (cupHead i (slots a q))) ≪≫
      whiskerLeftIso (addAll i q) n.symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (Iso.refl (addAll i (q + 1))) _).hom =
      (whiskerLeftIso (addAll i (q + 1)) κ.symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (Iso.refl _) _ ≪≫ α_ _ _ _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso (addAll i q) (whiskerLeftIso _ κ ≪≫ n.symm) ≪≫ (α_ _ _ _).symm).hom
    dsimp [whiskerLeftIso, whiskerRightIso]
    symm
    calc
      _ = 𝟙 _ ⊗≫ addAll i q ◁ cupHead i (slots a q) ◁ (κ.inv ≫ κ.hom) ⊗≫
            addAll i q ◁ n.inv ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory
  | x :: L, (c, cs) => by
    let G := (ColourMap.add m i q).behind
    let step : (Σ ds : NestColouring (q + 2) L,
          openForest m i (q + 1) cs ≫ G.hom ≅ openForest m i (q + 2) ds) →
        Σ ds : NestColouring (q + 2) (x :: L),
          openForest m i (q + 1) (L := x :: L) (c, cs) ≫ G.hom ≅ openForest m i (q + 2) ds :=
      fun z => ⟨(G.toFun c, z.1), mapStep (G.carries c) z.2⟩
    refine (congrArg step (mapped_add_transpose cs)).trans ?_
    induction c using Fin.cases with
    | zero =>
      refine Sigma.ext rfl (heq_of_eq ?_)
      exact (mapStep_congr (respects_cupSwap_newest i m (X := slots a q)).symm _).trans
        (congrArg (whiskerLeftIso _ (cupSwap i (slots a q)).symm ≪≫ ·)
          (mapStep_comp (cupCarries i (pantsHead m (slots a q))) (pantsSwapBack m (slots a q)) _ _))
    | succ c =>
      refine Sigma.ext rfl (heq_of_eq ?_)
      exact (mapStep_congr (respects_cupSwap_older i (act m q c)).symm _).trans
        (congrArg (whiskerLeftIso _ (cupSwap i (slots a q)).symm ≪≫ ·)
          (mapStep_comp (cupCarries i (Forest.shift (act m q c))) (swapCarries (act m q c)) _ _))

end BordismPresentation.Push.Forest
