/-
A cap at the head and a pair behind it, in either order.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.ActMap
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CapMaps
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PairCap
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PairFlip
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.RightUnitSlot
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.PairInterchange

/-!
# A cap and a pair behind it

A cap at the head adds a colour, merges its letter with it and drops it.  A pair behind the cap
passes the new colour, the merge and the dropped colour by the squares of the pairs; the first two
cancel by the right unit, so altogether it is the interchange of the pair with the cap, and the
two orders scan to cells which differ by the square of the pair at the dropped colour.

## Main results

* `Push.Forest.isCompatible_capHeadNat_pair`, `Push.Forest.isCompatible_capCellOf_pair`.
-/

universe o w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  (k : unit ⟶ tensorObj a a)

/-- Two bracketings of a merge cancelled in the middle of a cell. -/
theorem mergedCell_eq {B : Type u} [Bicategory.{w, v} B] {P V V₁ X : B} {cu : V ⟶ V₁}
    {Q : V₁ ⟶ V} {C : V ⟶ X} {O : P ⟶ V} {T : P ⟶ V₁} {K : P ⟶ X}
    (Z : K ≅ O ≫ C) (RU : cu ≫ Q ≅ 𝟙 V) (Y : O ≫ cu ≅ T) :
    Z ≪≫ whiskerLeftIso O (whiskerRightIso RU C ≪≫ λ_ C).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso Y Q) C =
      Z ≪≫ whiskerRightIso ((ρ_ O).symm ≪≫ whiskerLeftIso O RU.symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso Y Q) C := by
  ext
  dsimp [whiskerLeftIso, whiskerRightIso]
  bicategory

section Squares

variable {X Y Z : M} {p p' : tensorObj a X ⟶ X} {r r' : tensorObj a Y ⟶ Y}
  {s s' : tensorObj a Z ⟶ Z} {F F' : X ⟶ Y} {G : Y ⟶ Z}

/-- The square of a pair along a composite is composed of the two squares. -/
theorem pairRunSquare_comp (e : Carries p r F) (e' : Carries p' r' F) (g : Carries r s G)
    (g' : Carries r' s' G) :
    pairRunSquare k (e.comp g) (e'.comp g') =
      BicatSquare.comp (pairRunSquare k e e') (pairRunSquare k g g') := by
  simp only [pairRunSquare, tensor_carriesComp]
  rw [coevHeadNat_comp]
  simp only [Carries.comp, compTensorLeftTwice, compTensorLeft, Iso.trans_assoc,
    tensorIso_trans_tensorIso, Iso.trans_refl, Iso.refl_trans]
  rw [BicatSquare.paste_changeSides, BicatSquare.paste_changeSides,
    BicatSquare.changeSides_refl, BicatSquare.comp_paste, BicatSquare.comp_paste]

/-- Cells which respect both actions commute with the square of their pair. -/
theorem pairRunSquare_congr {φ : F ≅ F'} {e : Carries p r F} {e' : Carries p' r' F}
    {f : Carries p r F'} {f' : Carries p' r' F'} (h : Respects φ e f) (h' : Respects φ e' f') :
    BicatSquare.IsNatural (pairRunSquare k e e') (pairRunSquare k f f') φ.hom φ.hom :=
  (coevHeadNat_natural _ φ.hom).paste
    (((BicatSquare.isNatural_id (𝟙 (𝟙 a))).tensor h').paste h)

end Squares

variable {m : tensorObj a a ⟶ a} {i : unit ⟶ a} (ε : a ⟶ unit)
  (r : tensorHom (𝟙 a) i ≫ m ≅ (rightUnitor a).inv)
  (α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m)
  (β : m ≅ braiding a a ≫ m) {q : ℕ}

/-- The comparison of the cap with a new colour merged and dropped. -/
abbrev capMergeIso (q : ℕ) :
    (tensorHom (𝟙 a) (cupHead i (slots a q)) ≫ pantsHead m (slots a q)) ≫
        capHead ε (slots a q) ≅ capHead ε (slots a q) :=
  whiskerRightIso (pantsRightUnit r (slots a q)) _ ≪≫ λ_ _

/-- **A pair behind a cap** passes the new colour, the merge and the dropped colour as it passes
the cap. -/
theorem isCompatible_capHeadNat_pair (c d : Fin q) :
    BicatSquare.IsCompatible
      (capHeadNat ε (pairAct m k c d))
      (BicatSquare.paste
        (BicatSquare.paste
          (BicatSquare.tensor (BicatSquare.id (𝟙 a))
            (Iso.symm (pairSquare k (c := c) (d := d) (c' := c.succ) (d' := d.succ)
                (cupCarries i (act m q c)) (cupCarries i (act m q d))) :
              BicatSquare (cupHead i (slots a q)) (cupHead i (slots a q)) (pairAct m k c d)
                (pairAct m k c.succ d.succ)))
          (pairCarries m α β k c.succ d.succ (0 : Fin (q + 1))))
        (Iso.symm (pairSquare k (c := c.succ) (d := d.succ) (c' := c) (d' := d)
            (capCarries ε (act m q c)) (capCarries ε (act m q d))) :
          BicatSquare (capHead ε (slots a q)) (capHead ε (slots a q))
            (pairAct m k c.succ d.succ) (pairAct m k c d)))
      (capMergeIso ε r q).symm (capMergeIso ε r q).symm := by
  have hpass : ∀ e : Fin q, pass m α β (q + 1) 0 e.succ = (pantsCarries m (act m q e)).flip :=
    fun e => (pass_zero_succ (α := α) (β := β) e).trans (pantsCarries_flip m _).symm
  have hP : pairCarries m α β k c.succ d.succ (0 : Fin (q + 1)) =
      (pairShiftCarries k (pantsHead m (slots a q))).comp
        ((pantsCarries m (act m q d)).flip.shift.comp (pantsCarries m (act m q c)).flip) := by
    rw [pairCarries_eq, hpass, hpass]
    rfl
  have hA := isCompatible_pairBehindShift k (cupCarries i (act m q c)) (cupCarries i (act m q d))
  have hB := isCompatible_pairRunSquare_flip k (pantsCarries m (act m q c))
    (pantsCarries m (act m q d))
  rw [← hP] at hB
  have hC := isCompatible_pairRunSquare_cap k ε (act m q c) (act m q d)
  have h₁ := (hA.comp hB).comp
    (BicatSquare.isCompatible_refl (pairRunSquare k (capCarries ε (act m q c))
      (capCarries ε (act m q d))))
  have hp := pairRunSquare_congr k (respects_pantsRightUnit r (act m q c))
    (respects_pantsRightUnit r (act m q d))
  rw [pairRunSquare_comp] at hp
  have hid : pairRunSquare k (Carries.id (shift (act m q c))) (Carries.id (shift (act m q d))) =
      BicatSquare.idSides (pairAct m k c.succ d.succ) := pairSquare_id k c.succ d.succ
  rw [hid] at hp
  have h₂ := (hp.comp (BicatSquare.isNatural_refl (pairRunSquare k (capCarries ε (act m q c))
      (capCarries ε (act m q d))))).trans (BicatSquare.isNatural_idSides_comp _)
  have h₄ := BicatSquare.IsNatural.isCompatible_symm (p := capMergeIso ε r q)
    (q := capMergeIso ε r q) (by
      simpa only [capMergeIso, Iso.trans_hom, whiskerRightIso_hom, Bicategory.whiskerLeft_id,
        Category.comp_id] using
        BicatSquare.IsNatural.congr h₁.symm hC.symm h₂)
  rw [BicatSquare.comp_symm, BicatSquare.comp_symm, BicatSquare.tensor_symm] at h₄
  have hi : Iso.symm (BicatSquare.id (𝟙 a)) = BicatSquare.id (𝟙 a) := by
    ext
    simp [unitors_equal]
  rw [hi] at h₄
  exact h₄.symm

variable {L L' : List PUnit.{o + 1}}

/-- The cap at the head commutes with squares along a pair. -/
theorem isCompatible_capCellOf_pair {c d : Fin q}
    {f : nest (letterObj a) L ⟶ nest (letterObj a) L'}
    {cs : NestColouring q L} {cs' : NestColouring q L'} {ds : NestColouring (q + 1) L}
    {ds' : NestColouring (q + 1) L'}
    {s : BicatSquare (openForest m i q cs) (openForest m i q cs') f (pairAct m k c d)}
    {s₁ : BicatSquare (openForest m i (q + 1) ds) (openForest m i (q + 1) ds') f
      (pairAct m k c.succ d.succ)}
    {A : openForest m i q cs ≫ cupHead i (slots a q) ≅ openForest m i (q + 1) ds}
    {A' : openForest m i q cs' ≫ cupHead i (slots a q) ≅ openForest m i (q + 1) ds'}
    (hA : BicatSquare.IsCompatible
      (BicatSquare.paste s
        (Iso.symm (pairSquare k (c := c) (d := d) (c' := c.succ) (d' := d.succ)
            (cupCarries i (act m q c)) (cupCarries i (act m q d))) :
          BicatSquare (cupHead i (slots a q)) (cupHead i (slots a q)) (pairAct m k c d)
            (pairAct m k c.succ d.succ))) s₁ A A') :
    BicatSquare.IsCompatible
      (BicatSquare.paste (capHeadNat ε f) s)
      (BicatSquare.paste
        (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) s₁)
          (pairCarries m α β k c.succ d.succ (0 : Fin (q + 1))))
        (Iso.symm (pairSquare k (c := c.succ) (d := d.succ) (c' := c) (d' := d)
            (capCarries ε (act m q c)) (capCarries ε (act m q d))) :
          BicatSquare (capHead ε (slots a q)) (capHead ε (slots a q))
            (pairAct m k c.succ d.succ) (pairAct m k c d)))
      (capCellOf ε r A) (capCellOf ε r A') := by
  have h := (isCompatible_capHeadNat_squares ε s).symm.trans
    (((isCompatible_capHeadNat_pair k ε r α β c d).pasteLeft _).trans
      ((isCompatible_paste_assoc _ _ _).symm.trans
        ((((isCompatible_paste_assoc _ _ _).symm.trans
          (((isCompatible_compTensorLeft (𝟙 a) s _).trans
            ((isCompatible_refl (BicatSquare.id (𝟙 a))).tensor hA)).pasteRight _))).pasteRight _)))
  refine Eq.mp ?_ h
  congr 1 <;> exact mergedCell_eq _ _ _

end BordismPresentation.Push.Forest
