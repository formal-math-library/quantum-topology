/-
A loop put in or taken out respects a colour carried past it.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.PairSlot
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.Join.HeadCarries
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.Reorder.LoopNatural

/-!
# A colour carried past a loop

The slide of a cup is natural in every cell of cups.  So a loop put in or taken out, which is an
absorption, such a cell and the pair as a padded cup, respects a colour carried past the pair
once the absorption and the merge of its colour respect the passages.

## Main results

* `Push.Forest.isNatural_cupCarries`: cells of cups respect what cups carry.
* `Push.loopCell_respects`, `Push.unloopCell_respects`: so do the loops.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open Canon (BicatSquare)
open Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push

namespace Forest

variable {M : Type u} [Bicategory.{w, v} M] [Canon.SymmetricMonoidalBicategory M] {a : M}

/-- The slide of a cup is natural in cells of cups. -/
theorem isNatural_cupSlide {i j : unit ⟶ a} (θ : i ⟶ j) (c : M) :
    BicatSquare.IsNatural (u := 𝟙 (tensorObj a c)) (v := swapHead a a c)
      (cupSlide i c).symm (cupSlide j c).symm
      (tensorHom₂ (𝟙 (𝟙 a)) ((leftUnitor c).inv ◁ tensorHom₂ θ (𝟙 (𝟙 c))))
      ((leftUnitor (tensorObj a c)).inv ◁ tensorHom₂ θ (𝟙 _)) := by
  let U : BicatSquare (tensorHom (𝟙 a) (leftUnitor c).inv) (leftUnitor (tensorObj a c)).inv
      (𝟙 (tensorObj a c)) (swapHead a unit c) := λ_ _ ≪≫ (leftUnitorInvSwapHead a c).symm
  have h := (BicatSquare.isNatural_refl U.symm).comp (swapElbowSquare_natural' (x := a) (z := c) θ)
  have e : ∀ k : unit ⟶ a, (cupSlide k c).symm =
      BicatSquare.changeSides (compTensorLeft a _ _) (Iso.refl _)
        (BicatSquare.comp U.symm (swapElbowSquare k a c).symm) := fun k => by
    rw [← BicatSquare.paste_symm]
    ext
    simp [cupSlide, U]
  rw [e, e]
  refine h.changeSides ?_ ?_
  · simp only [id_whiskerRight, Category.id_comp]
    exact (Canon.HomFunctor.compTensorLeft_natural_right a _ _).symm
  · simp

/-- **Cells of cups respect what the cups carry.** -/
theorem isNatural_cupCarries {i j : unit ⟶ a} (θ : i ⟶ j) {X : M} (p : tensorObj a X ⟶ X) :
    BicatSquare.IsNatural (cupCarries i p) (cupCarries j p)
      (tensorHom₂ (𝟙 (𝟙 a)) ((leftUnitor X).inv ◁ tensorHom₂ θ (𝟙 (𝟙 X))))
      ((leftUnitor X).inv ◁ tensorHom₂ θ (𝟙 (𝟙 X))) :=
  ((isNatural_cupSlide θ X).paste (cupHeadNat_cell θ p)).congr
    (BicatSquare.isCompatible_changeEnds (λ_ p) (Iso.refl (shift p)) _)
    (BicatSquare.isCompatible_changeEnds (λ_ p) (Iso.refl (shift p)) _)

variable {m : tensorObj a a ⟶ a}
  (α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m)
  (β : m ≅ braiding a a ≫ m) {q : ℕ} {x c : Fin q}

/-- The pair as a padded cup respects a colour carried past it. -/
theorem respects_loopPadded (k : unit ⟶ tensorObj a a)
    (hM : Respects (merge m α q c) ((pass m α β q x c).shift.comp (pass m α β q x c))
      ((pantsCarries m (act m q x)).comp (pass m α β q x c))) :
    Respects (loopPadded m α k c) (pairCarries m α β k c c x)
      ((cupCarries (k ≫ m) (act m q x)).comp (pass m α β q x c)) := by
  rw [pairCarries_eq α β k c c x, pairCarriesOf, loopPadded, ← Iso.trans_assoc]
  exact ((hM.whiskerLeft (pairShiftCarries k (act m q x))).trans
    (respects_assoc (pairShiftCarries k (act m q x)) (pantsCarries m (act m q x))
      (pass m α β q x c)).symm).trans
    ((respects_coevPants k m (act m q x)).whiskerRight (pass m α β q x c))

end Forest

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N} {q : ℕ} {x c : Fin q}
  (hA : Forest.Respects (Forest.absorb D.mul D.leftUnit q c)
    ((Forest.cupCarries D.unit (Forest.act D.mul q x)).comp
      (Forest.pass D.mul D.assoc D.braid q x c))
    (Forest.Carries.id (Forest.act D.mul q x)))
  (hM : Forest.Respects (Forest.merge D.mul D.assoc q c)
    ((Forest.pass D.mul D.assoc D.braid q x c).shift.comp
      (Forest.pass D.mul D.assoc D.braid q x c))
    ((Forest.pantsCarries D.mul (Forest.act D.mul q x)).comp
      (Forest.pass D.mul D.assoc D.braid q x c)))
include hA hM

/-- **A loop put in respects a colour carried past it.** -/
theorem loopCell_respects :
    BicatSquare.IsNatural (Forest.Carries.id (Forest.act D.mul q x))
      (Forest.pairCarries D.mul D.assoc D.braid (D.unit ≫ D.comul) c c x)
      (tensorHom₂ (𝟙 (𝟙 D.obj)) (loopCell D c)) (loopCell D c) := by
  have h := BicatSquare.IsNatural.trans hA.symm ((Forest.isNatural_whiskerRight_carries
      (Forest.isNatural_cupCarries
        ((ρ_ _).inv ≫ D.unit ◁ D.epsilonDagger ≫ (α_ _ _ _).inv) (Forest.act D.mul q x))
      (Forest.pass D.mul D.assoc D.braid q x c)).trans
    (Forest.respects_loopPadded D.assoc D.braid (D.unit ≫ D.comul) hM).symm)
  convert h using 1
  all_goals first
    | rfl
    | simp only [PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Iso.symm_hom]
      erw [← Canon.HomFunctor.tensorHom₂_comp, ← Canon.HomFunctor.tensorHom₂_comp]
      simp [loopCell, Forest.pairInsert]

/-- **A loop taken out respects a colour carried past it.** -/
theorem unloopCell_respects :
    BicatSquare.IsNatural (Forest.pairCarries D.mul D.assoc D.braid (D.unit ≫ D.comul) c c x)
      (Forest.Carries.id (Forest.act D.mul q x))
      (tensorHom₂ (𝟙 (𝟙 D.obj)) (unloopCell D c)) (unloopCell D c) := by
  have h := BicatSquare.IsNatural.trans
    (Forest.respects_loopPadded D.assoc D.braid (D.unit ≫ D.comul) hM)
    ((Forest.isNatural_whiskerRight_carries
      (Forest.isNatural_cupCarries
        ((α_ _ _ _).hom ≫ D.unit ◁ D.epsilon ≫ (ρ_ _).hom) (Forest.act D.mul q x))
      (Forest.pass D.mul D.assoc D.braid q x c)).trans hA)
  convert h using 1
  · simp only [PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
    erw [← Canon.HomFunctor.tensorHom₂_comp, ← Canon.HomFunctor.tensorHom₂_comp]
    simp [unloopCell, Forest.pairRemove]
  · rfl

end BordismPresentation.Push
