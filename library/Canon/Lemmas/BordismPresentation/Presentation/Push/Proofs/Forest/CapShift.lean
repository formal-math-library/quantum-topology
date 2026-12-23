/-
The cap at the head with a layer behind it.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CapMaps
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.LiftSquares
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Composites
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.PairExchange

/-!
# A cap and a layer behind it in either order

A new colour followed by an effect is the effect followed by the new colour, after a map of the
colours.  When the comparison respects the newest colour and the cups, the cap at the head and a
layer behind it scan in either order to cells which differ by the cell of this map.

## Main results

* `Push.Forest.liftCellMap_shift`, `Push.Forest.capShift_eq`.
-/

universe o w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

section Cells

variable {B : Type u} [Bicategory.{w, v} B]

/-- A carried cell read through a shift commutes with the squares of new colours. -/
theorem isCompatible_shiftedCell {W W' X X₁ Y Y₁ Z : B} {g : W ⟶ W'} {O : W ⟶ X} {O' : W' ⟶ Y}
    {U : X ⟶ X₁} {U' : Y ⟶ Y₁} {O₁ : W ⟶ X₁} {O₁' : W' ⟶ Y₁} {O₂ : W ⟶ Z} {H : X ⟶ Y}
    {H₁ : X₁ ⟶ Y₁} {G : X ⟶ Z} {T : X₁ ⟶ Z} {E : Z ⟶ Y₁} (S : BicatSquare O O' g H)
    (n : BicatSquare U U' H H₁) (A : O ≫ U ≅ O₁) (A' : O' ≫ U' ≅ O₁') (θ : H₁ ≅ T ≫ E)
    (κ : U ≫ T ≅ G) (σ : H ≫ U' ≅ G ≫ E) (C : O₁ ≫ T ≅ O₂) (C' : O ≫ G ≅ O₂)
    (hσ : n ≪≫ whiskerLeftIso U θ ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso κ E = σ)
    (hC : C' = whiskerLeftIso O κ.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso A T ≪≫ C) :
    BicatSquare.IsCompatible (BicatSquare.paste S n)
      ((whiskerLeftIso g A'.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso S _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso O σ ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso C' E) ≪≫
        whiskerRightIso C.symm E ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso O₁ θ.symm)
      A A' := by
  subst hσ hC
  simp only [BicatSquare.IsCompatible]
  dsimp [whiskerLeftIso, whiskerRightIso]
  symm
  calc
    _ = 𝟙 _ ⊗≫ S.hom ▷ U' ⊗≫ O ◁ n.hom ⊗≫ A.hom ▷ H₁ ⊗≫ 𝟙 _ := by bicategory
    _ = _ := ?_
  symm
  calc
    _ = 𝟙 _ ⊗≫ g ◁ (A'.hom ≫ A'.inv) ⊗≫ S.hom ▷ U' ⊗≫ O ◁ n.hom ⊗≫ O ◁ U ◁ θ.hom ⊗≫
          O ◁ (κ.hom ≫ κ.inv) ▷ E ⊗≫ A.hom ▷ (T ≫ E) ⊗≫ (C.hom ≫ C.inv) ▷ E ⊗≫
          O₁ ◁ θ.inv ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ S.hom ▷ U' ⊗≫ O ◁ n.hom ⊗≫ ((O ≫ U) ◁ θ.hom ≫ A.hom ▷ (T ≫ E)) ⊗≫
          O₁ ◁ θ.inv ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id, Iso.hom_inv_id, Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ S.hom ▷ U' ⊗≫ O ◁ n.hom ⊗≫ A.hom ▷ H₁ ⊗≫
          O₁ ◁ (θ.hom ≫ θ.inv) ⊗≫ 𝟙 _ := by rw [whisker_exchange]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- Two scans which differ by the cell of a map, from their squares. -/
theorem shiftedScan_eq {P₀ P₁ Q₀ Q₁ X₀ X₁ Y₀ Y Z : B} {c : P₀ ⟶ P₁} {c' : Q₀ ⟶ Q₁}
    {F : P₁ ⟶ Q₁} {G : P₀ ⟶ Q₀} {O₁ : P₁ ⟶ X₁} {O₁' : Q₁ ⟶ Y} {O₀ : P₀ ⟶ X₀} {O₀' : Q₀ ⟶ Y₀}
    {O₂ : P₀ ⟶ Z} {K : X₀ ⟶ X₁} {K' : Y₀ ⟶ Y} {H : X₁ ⟶ Y} {H₁ : X₀ ⟶ Y₀} {T : X₀ ⟶ Z}
    {E : Z ⟶ Y₀} (X : BicatSquare c c' G F) (S : BicatSquare O₁ O₁' F H)
    (S₀ : BicatSquare O₀ O₀' G H₁) (n : BicatSquare K K' H₁ H) (M : c ≫ O₁ ≅ O₀ ≫ K)
    (M' : c' ≫ O₁' ≅ O₀' ≫ K') (θ : H₁ ≅ T ≫ E) (C : O₀ ≫ T ≅ O₂)
    (k : BicatSquare.IsCompatible (BicatSquare.paste X S) (BicatSquare.paste S₀ n) M M') :
    G ◁ M'.hom ≫ (α_ G O₀' K').inv ≫
        (S₀ ≪≫ whiskerLeftIso O₀ θ ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso C E).hom ▷ K' ≫
          (α_ O₂ E K').hom =
      (α_ G c' O₁').inv ≫ X.hom ▷ O₁' ≫ (α_ c F O₁').hom ≫ c ◁ S.hom ≫ (α_ c O₁ H).inv ≫
        M.hom ▷ H ≫ (α_ O₀ K H).hom ≫
          (whiskerLeftIso O₀ (n.symm ≪≫ whiskerRightIso θ K' ≪≫ α_ _ _ _) ≪≫
            (α_ _ _ _).symm ≪≫ whiskerRightIso C (E ≫ K')).hom := by
  simp only [BicatSquare.IsCompatible] at k
  dsimp [whiskerLeftIso, whiskerRightIso] at k ⊢
  symm
  calc
    _ = 𝟙 _ ⊗≫ (((α_ G c' O₁').inv ≫ X.hom ▷ O₁' ≫ (α_ c F O₁').hom ≫ c ◁ S.hom ≫
          (α_ c O₁ H).inv) ≫ M.hom ▷ H) ⊗≫ O₀ ◁ n.inv ⊗≫ O₀ ◁ θ.hom ▷ K' ⊗≫
            C.hom ▷ (E ≫ K') ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ G ◁ M'.hom ⊗≫ S₀.hom ▷ K' ⊗≫ O₀ ◁ (n.hom ≫ n.inv) ⊗≫
          O₀ ◁ θ.hom ▷ K' ⊗≫ C.hom ▷ (E ≫ K') ⊗≫ 𝟙 _ := by
      rw [← k]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

end Cells

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  {m : tensorObj a a ⟶ a} {i : unit ⟶ a}

section Lift

variable {L L' : List PUnit.{o + 1}} {g : nest (letterObj a) L ⟶ nest (letterObj a) L'}
  {q p p' : ℕ} {x : Fin q} {x₁ : Fin p} {x₂ : Fin p'} {H₁ : slots a p ⟶ slots a q}
  {T : slots a p ⟶ slots a p'} {E : slots a p' ⟶ slots a q}

/-- A lifted cell is a cell with a letter in front and the step back. -/
theorem liftCellMap_eq_mapStep_refl (e : Carries (act m p x₁) (act m q x) H₁)
    {cs : NestColouring q L'} {ds : NestColouring p L}
    (s : g ≫ openForest m i q cs ≅ openForest m i p ds ≫ H₁) :
    liftCellMap x e s = (α_ _ _ _).symm ≪≫
      whiskerRightIso (compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl _) s) _ ≪≫
        (mapStep e (Iso.refl (openForest m i p ds ≫ H₁))).symm := by
  ext
  simp [liftCellMap, mapStep, tensorIso_refl]

/-- A step with a comparison is the step and the comparison with a letter in front. -/
theorem mapStep_eq {X Y W : M} {P : tensorObj a X ⟶ X} {P' : tensorObj a Y ⟶ Y} {O : W ⟶ X}
    {O' : W ⟶ Y} {F : X ⟶ Y} (e : Carries P P' F) (z : O ≫ F ≅ O') :
    mapStep e z = mapStep e (Iso.refl (O ≫ F)) ≪≫
      whiskerRightIso (tensorIso (Iso.refl (𝟙 a)) z) P' := by
  ext
  simp [mapStep, tensorIso_refl]

/-- A lifted cell after a shift which respects the colour is the lifted cell shifted. -/
theorem liftCellMap_shift {e₁ : Carries (act m p x₁) (act m q x) H₁}
    {eT : Carries (act m p x₁) (act m p' x₂) T} {e₂ : Carries (act m p' x₂) (act m q x) E}
    {θ : H₁ ≅ T ≫ E} (hθ : Respects θ e₁ (eT.comp e₂)) {cs : NestColouring q L'}
    {ds : NestColouring p L} {ds' : NestColouring p' L}
    (s : g ≫ openForest m i q cs ≅ openForest m i p ds ≫ H₁)
    (C : openForest m i p ds ≫ T ≅ openForest m i p' ds') :
    liftCellMap x e₂
        (s ≪≫ whiskerLeftIso _ θ ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso C E) =
      liftCellMap x e₁ s ≪≫ whiskerLeftIso _ θ ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (mapStep eT C) E := by
  have k := mapStep_congr hθ ((α_ _ _ _).symm ≪≫ whiskerRightIso C E ≪≫ Iso.refl _)
  rw [mapStep_comp, Iso.trans_refl, mapStep_eq e₁] at k
  have ht : tensorIso (Iso.refl (𝟙 a))
      (s ≪≫ whiskerLeftIso (openForest m i p ds) θ ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso C E) =
      tensorIso (Iso.refl (𝟙 a)) s ≪≫ tensorIso (Iso.refl (𝟙 a))
        (whiskerLeftIso (openForest m i p ds) θ ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso C E) := by
    rw [tensorIso_trans_tensorIso, Iso.refl_trans]
  rw [liftCellMap_eq_mapStep_refl, liftCellMap_eq_mapStep_refl, ht]
  generalize mapStep e₁ (Iso.refl (openForest m i p ds ≫ H₁)) = M₁ at k ⊢
  generalize mapStep e₂ (Iso.refl (openForest m i p' ds' ≫ E)) = M₂ at k ⊢
  generalize tensorIso (Iso.refl (𝟙 a))
    (whiskerLeftIso (openForest m i p ds) θ ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso C E) = w at k ⊢
  have k' : whiskerRightIso w _ = M₁.symm ≪≫ whiskerLeftIso _ θ ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (mapStep eT C) E ≪≫ M₂ := by
    rw [← k, Iso.symm_self_id_assoc]
  ext
  have k'' := congrArg Iso.hom k'
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, comp_whiskerRight,
    Category.assoc] at k'' ⊢
  rw [reassoc_of% k'']
  simp

end Lift

variable (e : a ⟶ unit) (r : tensorHom (𝟙 a) i ≫ m ≅ (rightUnitor a).inv)
  {L L' : List PUnit.{o + 1}} {f : nest (letterObj a) L ⟶ nest (letterObj a) L'} {q p p' : ℕ}

/-- A cap and a layer behind it in either order differ by the cell of the shift. -/
theorem capShift_eq {H : slots a p ⟶ slots a q} {G : slots a p ⟶ slots a p'}
    {T : slots a (p + 1) ⟶ slots a p'} {E : slots a p' ⟶ slots a (q + 1)} {x₀ : Fin p'}
    {eT : Carries (act m (p + 1) 0) (act m p' x₀) T}
    {P : Carries (act m p' x₀) (act m (q + 1) 0) E}
    {σ : H ≫ cupHead i (slots a q) ≅ G ≫ E} {θ : tensorHom (𝟙 a) H ≅ T ≫ E}
    {κ : cupHead i (slots a p) ≫ T ≅ G}
    (hσ : cupHeadNat i H ≪≫ whiskerLeftIso _ θ ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso κ E = σ)
    (hθ : Respects θ (pantsHeadNat m H) (eT.comp P))
    {cs : NestColouring q L'} {col : NestColouring p L}
    {cs₁ : NestColouring (q + 1) L'} {col₁ : NestColouring (p + 1) L}
    {col₂ : NestColouring p' L}
    (S : f ≫ openForest m i q cs ≅ openForest m i p col ≫ H)
    (A : openForest m i p col ≫ cupHead i (slots a p) ≅ openForest m i (p + 1) col₁)
    (A' : openForest m i q cs ≫ cupHead i (slots a q) ≅ openForest m i (q + 1) cs₁)
    (C : openForest m i (p + 1) col₁ ≫ T ≅ openForest m i p' col₂) :
    tensorHom (𝟙 a) f ◁ (capCellOf e r A').hom ≫ (α_ _ _ _).inv ≫
        (liftCellMap (0 : Fin (q + 1)) P
          (whiskerLeftIso f A'.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso S _ ≪≫ α_ _ _ _ ≪≫
            whiskerLeftIso _ σ ≪≫ (α_ _ _ _).symm ≪≫
              whiskerRightIso (whiskerLeftIso _ κ.symm ≪≫ (α_ _ _ _).symm ≪≫
                whiskerRightIso A T ≪≫ C) E)).hom ▷ capHead e (slots a q) ≫ (α_ _ _ _).hom =
      (α_ _ _ _).inv ≫ (capHeadNat e f).hom ▷ _ ≫ (α_ _ _ _).hom ≫
        capHead e (nest (letterObj a) L) ◁ S.hom ≫ (α_ _ _ _).inv ≫
        (capCellOf e r A).hom ▷ H ≫ (α_ _ _ _).hom ≫
          (whiskerLeftIso _ ((capHeadNat e H).symm ≪≫
              whiskerRightIso θ (capHead e (slots a q)) ≪≫ α_ _ _ _) ≪≫
            (α_ _ _ _).symm ≪≫ whiskerRightIso (mapStep eT C) _).hom := by
  let S' := whiskerLeftIso f A'.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso S _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ σ ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (whiskerLeftIso _ κ.symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso A T ≪≫ C) E
  let s₁ : BicatSquare (openForest m i (p + 1) col₁) (openForest m i (q + 1) cs₁) f
      (tensorHom (𝟙 a) H) :=
    S' ≪≫ whiskerRightIso C.symm E ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ θ.symm
  have hA : BicatSquare.IsCompatible (BicatSquare.paste (S : BicatSquare _ _ f H)
      (cupHeadNat i H)) s₁ A A' :=
    isCompatible_shiftedCell (S : BicatSquare _ _ f H) (cupHeadNat i H) A A' θ κ σ C _ hσ rfl
  have k := isCompatible_capCellOf e r hA
  have hS : S' = s₁ ≪≫ whiskerLeftIso _ θ ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso C E := by
    ext
    simp [s₁]
  change _ ≫ _ ≫ (liftCellMap (0 : Fin (q + 1)) P S').hom ▷ _ ≫ _ = _
  rw [hS, liftCellMap_shift hθ s₁ C]
  have hl : liftCellMap (0 : Fin (q + 1)) (x' := (0 : Fin (p + 1))) (pantsHeadNat m H) s₁ =
      (stepSquare s₁ (pantsHeadNat m H) :
        BicatSquare (openForest m i (p + 1) (L := PUnit.unit :: L) (0, col₁))
          (openForest m i (q + 1) (L := PUnit.unit :: L') (0, cs₁)) (tensorHom (𝟙 a) f)
          (tensorHom (𝟙 a) H)) := by
    simp only [liftCellMap, stepSquare, Push.tensor_id_square]
  rw [hl]
  exact shiftedScan_eq (capHeadNat e f) S _ (capHeadNat e H) (capCellOf e r A)
    (capCellOf e r A') θ (mapStep eT C) k

end BordismPresentation.Push.Forest
