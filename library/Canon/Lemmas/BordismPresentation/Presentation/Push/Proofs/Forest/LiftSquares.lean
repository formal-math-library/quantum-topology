/-
Cells past a further letter commute with squares.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.MapSquare

/-!
# Heads and letters along maps of colours

A cell in front of open forests is carried along a map of colours when it commutes with the
squares of the map and of what it does to the slots.  Such a cell stays carried past a further
letter, and the merge, the exchange, the cup and the pair at the head are carried.

## Main results

* `Push.Forest.eq_of_mapSquare`: the carried cell, computed.
* `Push.Forest.isCompatible_liftCellMap`, `Push.Forest.isCompatible_mapSquare_lift`.
-/

universe o w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}

/-- A square with a letter in front of it, with its first side changed. -/
theorem stepSquare_changeSides {Y Y' X X' : M} {O : Y ⟶ X} {O' : Y' ⟶ X'} {g g₁ : Y ⟶ Y'}
    {F : X ⟶ X'} {p : tensorObj a X ⟶ X} {p' : tensorObj a X' ⟶ X'} (j : g ≅ g₁)
    (s : BicatSquare O O' g F) (e : Carries p p' F) :
    stepSquare (BicatSquare.changeSides j (Iso.refl F) s) e =
      BicatSquare.changeSides (tensorIso (Iso.refl (𝟙 a)) j) (Iso.refl F) (stepSquare s e) := by
  simp only [stepSquare]
  conv_lhs => rw [← BicatSquare.changeSides_refl (BicatSquare.id (𝟙 a)),
    BicatSquare.tensor_changeSides]
  conv_lhs => arg 2; rw [← BicatSquare.changeSides_refl e]
  rw [tensorIso_refl, BicatSquare.paste_changeSides]

/-- Squares compatible along cells stay so past a further letter and a carrying cell. -/
theorem isCompatible_liftCellMap {L L' : List PUnit.{o + 1}}
    {m : tensorObj a a ⟶ a} {i : unit ⟶ a} {q q' p p' : ℕ}
    {g : nest (letterObj a) L ⟶ nest (letterObj a) L'} {cs : NestColouring q L'}
    {cs' : NestColouring q' L'} {col : NestColouring p L} {col' : NestColouring p' L}
    {E : slots a p ⟶ slots a q} {E' : slots a p' ⟶ slots a q'} {F : slots a q ⟶ slots a q'}
    {G : slots a p ⟶ slots a p'}
    {P : BicatSquare (openForest m i q cs) (openForest m i q' cs') (𝟙 _) F}
    {P' : BicatSquare (openForest m i p col) (openForest m i p' col') (𝟙 _) G}
    {sq : BicatSquare E E' G F}
    {S : g ≫ openForest m i q cs ≅ openForest m i p col ≫ E}
    {S' : g ≫ openForest m i q' cs' ≅ openForest m i p' col' ≫ E'}
    (hS : BicatSquare.IsCompatible (BicatSquare.paste (BicatSquare.idSides g) P)
      (BicatSquare.paste P' sq) S S')
    {x : Fin q} {x' : Fin q'} {y : Fin p} {y' : Fin p'}
    {e : Carries (act m q x) (act m q' x') F} {e' : Carries (act m p y) (act m p' y') G}
    {r : Carries (act m p y) (act m q x) E} {r' : Carries (act m p' y') (act m q' x') E'}
    (hr : BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) sq) e)
      (BicatSquare.paste e' sq) r r') :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (BicatSquare.idSides g))
        (stepSquare P e))
      (BicatSquare.paste (stepSquare P' e') sq)
      (liftCellMap x r S) (liftCellMap x' r' S') := by
  dsimp only [liftCellMap, stepSquare]
  repeat' first
    | with_reducible first
      | apply IsCompatible.pasteLeft
      | apply IsCompatible.pasteRight
      | exact hr
      | exact (isCompatible_refl _).tensor hS
      | exact isCompatible_compTensorLeft _ _ _
      | exact (isCompatible_compTensorLeft _ _ _).symm
      | apply IsCompatible.trans
    | exact isCompatible_paste_assoc _ _ _
    | exact (isCompatible_paste_assoc _ _ _).symm

variable {m : tensorObj a a ⟶ a} {i : unit ⟶ a} {q q' p p' : ℕ} {F : ColourMap m q q'}
  {h : addAll i q ≫ F.hom ≅ addAll i q'} {G : ColourMap m p p'}
  {hG : addAll i p ≫ G.hom ≅ addAll i p'} {L L' : List PUnit.{o + 1}}

/-- A letter in front of the square of a map. -/
theorem stepSquare_mapSquare (F : ColourMap m q q') (h : addAll i q ≫ F.hom ≅ addAll i q')
    (x : Fin q) (cs : NestColouring q L) :
    stepSquare (mapSquare F h cs) (F.carries x) =
      BicatSquare.changeSides (tensorId a _).symm (Iso.refl _)
        (mapSquare F h (L := PUnit.unit :: L) (x, cs)) := by
  rw [mapSquare_cons, BicatSquare.changeSides_changeSides, Iso.self_symm_id, Iso.refl_trans,
    BicatSquare.changeSides_refl]

/-- Two letters in front of the square of a map. -/
theorem stepSquare_mapSquare₂ (F : ColourMap m q q') (h : addAll i q ≫ F.hom ≅ addAll i q')
    (x y : Fin q) (cs : NestColouring q L) :
    stepSquare (stepSquare (mapSquare F h cs) (F.carries x)) (F.carries y) =
      BicatSquare.changeSides
        (tensorIso (Iso.refl _) (tensorId a _) ≪≫ tensorId a _).symm (Iso.refl _)
        (mapSquare F h (L := PUnit.unit :: PUnit.unit :: L) (y, x, cs)) := by
  rw [stepSquare_mapSquare, stepSquare_changeSides,
    stepSquare_mapSquare F h (L := PUnit.unit :: L) y (x, cs),
    BicatSquare.changeSides_changeSides]
  congr 1
  ext
  simp

/-- A carried cell is computed from the cells of the maps. -/
theorem eq_of_mapSquare {g : nest (letterObj a) L ⟶ nest (letterObj a) L'}
    {cs : NestColouring q L'} {col : NestColouring p L} {E : slots a p ⟶ slots a q}
    {E' : slots a p' ⟶ slots a q'} {σ : E ≫ F.hom ≅ G.hom ≫ E'}
    {S : g ≫ openForest m i q cs ≅ openForest m i p col ≫ E}
    {S' : g ≫ openForest m i q' (cs.map F.toFun) ≅ openForest m i p' (col.map G.toFun) ≫ E'}
    (hS : BicatSquare.IsCompatible (BicatSquare.paste (BicatSquare.idSides g) (mapSquare F h cs))
      (BicatSquare.paste (mapSquare G hG col) σ.symm) S S') :
    S' = whiskerLeftIso g (mapCell F h cs).symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso S _ ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso _ σ ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (mapCell G hG col) _ := by
  ext
  simp only [BicatSquare.IsCompatible] at hS
  dsimp only [mapSquare, BicatSquare.paste, BicatSquare.idSides] at hS
  dsimp [whiskerLeftIso, whiskerRightIso] at hS ⊢
  generalize mapCell F h cs = P, mapCell G hG col = P' at hS ⊢
  let O := openForest m i p col
  have key : S'.hom ≫ (P'.inv ▷ E' ≫ (α_ O G.hom E').hom ≫ O ◁ σ.inv ≫ (α_ O E F.hom).inv) =
      g ◁ P.inv ≫ (α_ _ _ _).inv ≫ S.hom ▷ F.hom := by
    calc
      _ = (λ_ _).inv ≫ (𝟙 (nest (letterObj a) L) ◁ S'.hom ≫ (α_ _ _ _).inv ≫
            ((λ_ _).hom ≫ P'.inv) ▷ E' ≫ (α_ O G.hom E').hom ≫ O ◁ σ.inv ≫
              (α_ O E F.hom).inv) := by bicategory
      _ = _ := by rw [hS]; bicategory
  refine (Iso.cancel_iso_hom_right _ _ (whiskerRightIso P'.symm E' ≪≫ α_ O G.hom E' ≪≫
    whiskerLeftIso O σ.symm ≪≫ (α_ O E F.hom).symm)).1 ?_
  refine key.trans ?_
  simp [O]

/-- A carried cell stays carried past a further letter. -/
theorem isCompatible_mapSquare_lift {g : nest (letterObj a) L ⟶ nest (letterObj a) L'}
    {cs : NestColouring q L'} {col : NestColouring p L} {E : slots a p ⟶ slots a q}
    {E' : slots a p' ⟶ slots a q'} {sq : BicatSquare E E' G.hom F.hom}
    {S : g ≫ openForest m i q cs ≅ openForest m i p col ≫ E}
    {S' : g ≫ openForest m i q' (cs.map F.toFun) ≅ openForest m i p' (col.map G.toFun) ≫ E'}
    (hS : BicatSquare.IsCompatible (BicatSquare.paste (BicatSquare.idSides g) (mapSquare F h cs))
      (BicatSquare.paste (mapSquare G hG col) sq) S S')
    {x : Fin q} {y : Fin p} {r : Carries (act m p y) (act m q x) E}
    {r' : Carries (act m p' (G.toFun y)) (act m q' (F.toFun x)) E'}
    (hr : BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) sq) (F.carries x))
      (BicatSquare.paste (G.carries y) sq) r r') :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.idSides (tensorHom (𝟙 a) g))
        (mapSquare F h (L := PUnit.unit :: L') (x, cs)))
      (BicatSquare.paste (mapSquare G hG (L := PUnit.unit :: L) (y, col)) sq)
      (liftCellMap x r S) (liftCellMap (F.toFun x) r' S') := by
  have k := isCompatible_liftCellMap hS hr
  rw [tensor_id_idSides, stepSquare_mapSquare, stepSquare_mapSquare,
    BicatSquare.paste_changeSides] at k
  conv at k => arg 2; arg 2; rw [← BicatSquare.changeSides_refl sq]
  rw [BicatSquare.paste_changeSides] at k
  have k' := k.changeSides (tensorId a _) (Iso.refl _)
  simpa only [BicatSquare.changeSides_changeSides, Iso.symm_self_id, Iso.refl_trans,
    BicatSquare.changeSides_refl] using k'

end BordismPresentation.Push.Forest
