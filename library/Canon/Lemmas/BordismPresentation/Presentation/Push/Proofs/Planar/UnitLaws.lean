/-
The laws of cups at letters, for the merges, passages and absorptions of colours.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.Units
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.AbsorbPass
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.ActNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CapCells
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Triangles

/-!
# Cups at letters

A cup carries what is behind its letter to itself, and the loop of the letter to the identity when
the loop is trivial on the unit.  By the units of the pants it disappears when merged into a
letter from either side, and as absorptions respect the passages of colours, a cup behind a letter
of another colour is a cup before it, exchanged.

## Main results

* `Push.Move.pull_unit_behind`, `Push.Move.pull_unit_letterLoop`.
* `Push.Move.agrees_merge_unit`, `Push.Move.agrees_merge_lift_unit`,
  `Push.Move.agrees_exchange_unit`.
* `Push.hasUnitLaws`: the laws of cups.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push

open MappingClass Planar

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a X Y : M}
  {p : tensorObj a X ⟶ X} {i : SymmetricMonoidalBicategoryData.unit ⟶ a}

/-- A cup carries what is behind its letter to itself. -/
theorem Move.pull_unit_behind (υ : Forest.cupHead i X ≫ p ≅ 𝟙 X) (f : Y ⟶ X) (x : Aut f) :
    (Move.unit υ f).pull (behindLetter p f x) = x := by
  have h := Forest.cupHeadNat_natural i x.hom
  simp only [BicatSquare.IsNatural] at h
  refine Iso.ext ?_
  rw [Move.pull_hom, Iso.inv_comp_eq, behindLetter_hom]
  simp only [Move.unit]
  generalize Forest.cupHeadNat i f = S at h ⊢
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
  have h' : Forest.cupHead i Y ◁ tensorHom₂ (𝟙 (𝟙 a)) x.hom ≫ S.inv =
      S.inv ≫ x.hom ▷ Forest.cupHead i X := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← h]
    simp
  rw [associator_inv_naturality_middle_assoc]
  congr 1
  rw [← comp_whiskerRight_assoc, h', comp_whiskerRight_assoc]
  congr 1
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]

/-- A loop which is trivial on the unit is trivial on the cup. -/
theorem cupHead_whiskerLeft_headLoop {x : 𝟙 a ⟶ 𝟙 a} (hx : i ◁ x = 𝟙 _) (Y : M) :
    Forest.cupHead i Y ◁ headLoop x Y = 𝟙 _ := by
  have h := HomFunctor.tensorComp_natural (𝟙 i) (𝟙 (𝟙 Y)) x (𝟙 (𝟙 Y))
  simp only [HomFunctor.tensorHom₂_id, id_whiskerRight, Category.id_comp, Category.comp_id,
    Bicategory.whiskerLeft_id, hx] at h
  have e : tensorHom i (𝟙 Y) ◁ tensorHom₂ x (𝟙 (𝟙 Y)) = 𝟙 _ := by
    rw [← cancel_mono (tensorComp i (𝟙 Y) (𝟙 a) (𝟙 Y)).hom, h, Category.id_comp]
  simp [headLoop, e]

/-- A cup kills a loop which is trivial on the unit. -/
theorem Move.pull_unit_letterLoop (υ : Forest.cupHead i X ≫ p ≅ 𝟙 X) (f : Y ⟶ X)
    {x : Aut (𝟙 a)} (hx : i ◁ x.hom = 𝟙 _) :
    (Move.unit υ f).pull (letterLoop p f x) = 1 := by
  refine Iso.ext ?_
  have h : Forest.cupHead i Y ◁ inLoop (headLoop x.hom Y) (cons p f) = 𝟙 _ :=
    calc
      _ = 𝟙 _ ⊗≫ (Forest.cupHead i Y ◁ headLoop x.hom Y) ▷ cons p f ⊗≫ 𝟙 _ := by
        rw [inLoop]; bicategory
      _ = _ := by rw [cupHead_whiskerLeft_headLoop hx]; bicategory
  rw [Move.pull_hom, letterLoop_hom]
  erw [h, Category.id_comp, Iso.inv_hom_id]
  rfl

variable {q : ℕ} {m : tensorObj a a ⟶ a}
  {α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m}
  {l : tensorHom i (𝟙 a) ≫ m ≅ (leftUnitor a).hom}
  {r : tensorHom (𝟙 a) i ≫ m ≅ (rightUnitor a).inv}
  {c : Fin q} (f : Y ⟶ Forest.slots a q)

/-- A cup merged into a letter from the left disappears. -/
theorem Move.agrees_merge_unit
    (hB : BicatSquare.IsCompatible
      (BicatSquare.paste (Forest.cupHeadNat i (Forest.act m q c)) (Forest.merge m α q c))
      (BicatSquare.id (Forest.act m q c)) (Forest.pantsLeftUnit l (Forest.slots a q))
      (Forest.absorb m l q c)) :
    Agrees ((Move.merge f (Forest.merge m α q c)).comp
        (Move.unit (Forest.absorb m l q c) (cons (Forest.act m q c) f)))
      (Move.refl (cons (Forest.act m q c) f)) := by
  refine ⟨Forest.pantsLeftUnit l Y, Iso.ext ?_⟩
  have h := (Forest.pantsLeftUnit_natural f l).comp hB
  rw [← BicatSquare.comp_paste, BicatSquare.id_comp] at h
  have k : BicatSquare.IsCompatible
      (BicatSquare.paste (Forest.cupHeadNat i (cons (Forest.act m q c) f))
        (Forest.Carries.comp (Forest.pantsHeadNat m f) (Forest.merge m α q c)))
      (BicatSquare.id (cons (Forest.act m q c) f))
      (Forest.pantsLeftUnit l Y) (Forest.absorb m l q c) := by
    rw [Forest.cupHeadNat_comp, Forest.Carries.comp, BicatSquare.paste_changeSides,
      BicatSquare.changeSides_refl]
    exact h
  have e : (Move.merge f (Forest.merge m α q c)).iso =
      (Forest.Carries.comp (Forest.pantsHeadNat m f) (Forest.merge m α q c)).symm := by
    ext
    simp [Move.merge, Forest.Carries.comp, BicatSquare.comp]
  have k' := Forest.leftUnit_along k
  simp only [Move.comp, Move.unit, Move.refl, e, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom] at k' ⊢
  exact (congrArg ((α_ _ _ _).hom ≫ ·) k').trans (Iso.hom_inv_id_assoc _ _)

/-- A cup merged into a letter from the right disappears. -/
theorem Move.agrees_merge_lift_unit
    (hR : tensorHom (𝟙 a) (Forest.cupHead i (Forest.slots a q)) ◁ (Forest.merge m α q c).hom ≫
        (α_ _ _ _).inv ≫ (Forest.pantsRightUnit r (Forest.slots a q)).hom ▷ Forest.act m q c =
      (α_ _ _ _).inv ≫ (Forest.absorbBehind l q c).hom ▷ Forest.act m q c) :
    Agrees ((Move.merge f (Forest.merge m α q c)).comp
        ((Move.unit (Forest.absorb m l q c) f).lift (p := Forest.act m q c)))
      (Move.refl (cons (Forest.act m q c) f)) := by
  refine ⟨Forest.pantsRightUnit r Y, Iso.ext ?_⟩
  have hΦ := Forest.tensorLeft_unitCell (a := a) (Forest.cupHeadNat i f) (Forest.absorb m l q c)
  have hn := Forest.pantsRightUnit_natural r f
  simp only [BicatSquare.IsCompatible] at hn
  have h := Forest.triangle_pullback hΦ hR hn
  simp only [Move.comp, Move.merge, Move.lift, Move.unit, Move.refl] at h ⊢
  rw [← cancel_epi (α_ (tensorHom (𝟙 a) (Forest.cupHead i Y)) (Forest.pantsHead m Y)
    (cons (Forest.act m q c) f)).inv]
  refine Eq.trans ?_ (Eq.trans h ?_)
  · simp
  · simp

/-- A cup behind a letter is a cup before it, exchanged. -/
theorem Move.agrees_exchange_unit {d : Fin q}
    {e : Forest.Carries (Forest.shift (Forest.act m q d)) (Forest.act m q d) (Forest.act m q c)}
    (he : Forest.Respects (Forest.absorb m l q c)
      ((Forest.cupCarries i (Forest.act m q d)).comp e) (Forest.Carries.id (Forest.act m q d))) :
    Agrees ((Move.exchange f e).comp
        ((Move.unit (Forest.absorb m l q c) f).lift (p := Forest.act m q d)))
      (Move.unit (Forest.absorb m l q c) (cons (Forest.act m q d) f)) := by
  refine ⟨(Forest.cupSlide i Y).symm ≪≫ λ_ _, Iso.ext ?_⟩
  let tN : BicatSquare (tensorHom (𝟙 a) (Forest.cupHead i Y))
      (tensorHom (𝟙 a) (Forest.cupHead i (Forest.slots a q))) (tensorHom (𝟙 a) f)
      (tensorHom (𝟙 a) (tensorHom (𝟙 a) f)) :=
    BicatSquare.tensor (BicatSquare.id (𝟙 a)) (Forest.cupHeadNat i f)
  have h := Forest.absorbPass_eq (compTensorLeft a _ _) (compTensorLeft a _ _)
    (compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl _)
      (Move.unit (Forest.absorb m l q c) f).iso)
    (Forest.cupSlide i Y) (Forest.cupSlide i (Forest.slots a q))
    (Forest.cupHeadNat i (tensorHom (𝟙 a) f)) (Forest.cupHeadNat i (Forest.act m q d)) tN
    (swapHeadNat (𝟙 a) (𝟙 a) f) e (Forest.absorb m l q c)
    (compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl _) (Forest.absorb m l q c) ≪≫ tensorId a _) _
    (Forest.cupHeadNat_comp i) ?_
    (Forest.slide_inv _ _ _ _ _ (Forest.cupSlide_natural i f)) ?_
  · simp only [Move.comp, Move.exchange, Move.lift, Move.unit] at h ⊢
    rw [← cancel_epi (α_ (tensorHom (𝟙 a) (Forest.cupHead i Y)) (swapHead a a Y)
      (cons (Forest.act m q c) (cons (Forest.act m q d) f))).inv]
    refine Eq.trans ?_ (Eq.trans h ?_)
    · simp
    · simp
  · have k := Forest.mapPseudofunctor_unitCell
      (SymmetricMonoidalHomomorphism.leftTensoring a) (Forest.cupHeadNat i f)
      (Forest.absorb m l q c)
    simp only [tN, Forest.tensor_id_eq_leftTensoring,
      SymmetricMonoidalHomomorphism.compTensorLeft_eq, leftTensoring_mapId, Move.unit] at k ⊢
    exact k
  · have k := Forest.absorbed_of_respects he
    dsimp at k ⊢
    refine Eq.trans ?_ (k.trans ?_) <;> bicategory

/-- **The laws of cups at letters**, for pants which satisfy the pentagon and the triangle at the
head, a braiding compatible with the unit and a loop trivial on the unit. -/
theorem hasUnitLaws {β : m ≅ braiding a a ≫ m} {θ : Aut (𝟙 a)} (hu : i ◁ θ.hom = 𝟙 _)
    (hP : ∀ q, Forest.HeadPentagon α (Forest.slots a q))
    (hT : ∀ q, Forest.HeadTriangle α l r (Forest.slots a q))
    (ht : ∀ q, (Forest.ColourMap.transpose (m := m) q).IsNatural α l)
    (hj : ∀ q, (Forest.ColourMap.join α β q).IsNatural α l) (hb : Forest.BraidUnit α l β) (q : ℕ) :
    HasUnitLaws m i (Forest.merge m α q) (Forest.pass m α β q) (Forest.absorb m l q) θ where
  unit_behind c _ f x := Move.pull_unit_behind _ f x
  unit_letterLoop c _ f := Move.pull_unit_letterLoop _ f hu
  unit_merge c _ f x := by
    rw [← Move.pull_comp,
      (Move.agrees_merge_unit f (Forest.isCompatible_absorb_act hP hT ht q c)).pull_eq,
      Move.pull_refl]
  lift_unit_merge c _ f x := by
    rw [← Move.pull_comp,
      (Move.agrees_merge_lift_unit f (Forest.rightTriangle_act α l r (hT q)
        (Forest.isCompatible_merge_act hP ht q c)
        (Forest.isCompatible_absorb_act hP hT ht q c))).pull_eq,
      Move.pull_refl]
  unit_exchange {c d} _ _ f x := by
    rw [← Move.pull_comp,
      (Move.agrees_exchange_unit f (Forest.respects_absorb_pass hb ht hj c d)).pull_eq]

end BordismPresentation.Push
