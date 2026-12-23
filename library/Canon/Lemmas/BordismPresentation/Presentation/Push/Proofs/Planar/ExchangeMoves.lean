/-
Exchanges of letters commute with what follows them.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.Products
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.HeadSquares
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.MapSquare

/-!
# Exchanges and moves behind them

A move is a square with an identity side, and a move behind a letter is that square with the letter
in front.  Hence an exchange of two letters by any passage commutes with every move behind them.

## Main definitions

* `Push.Move.square`: a move as a square.

## Main results

* `Push.Move.agrees_of_square`: agreement from compatible squares.
* `Push.Move.pull_exchange_natural`: an exchange commutes with what follows it.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a X Y Y' : M}
  {p p' : tensorObj a X ⟶ X} {f : Y ⟶ X} {f' : Y' ⟶ X}

/-- A move as a square with an identity side. -/
abbrev Move.square (ν : Move f f') : BicatSquare f' f ν.map (𝟙 X) := ν.iso ≪≫ (ρ_ _).symm

/-- A move behind a letter is its square with the letter in front. -/
theorem Move.square_lift (ν : Move f f') :
    (ν.lift (p := p)).square = Forest.stepSquare ν.square (Forest.Carries.id p) := by
  have k := compTensorLeft_comp_id a f'
  have hT : tensorHom₂ (𝟙 (𝟙 a)) (ν.iso.hom ≫ (ρ_ f').inv) =
      tensorHom₂ (𝟙 (𝟙 a)) ν.iso.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) (ρ_ f').inv := by
    rw [← HomFunctor.tensorHom₂_comp, Category.id_comp]
  ext
  change (Move.lift ν).iso.hom ≫ (ρ_ _).inv = (α_ _ _ _).inv ≫
    (BicatSquare.tensor (BicatSquare.id (𝟙 a)) ν.square).hom ▷ _ ≫ (α_ _ _ _).hom ≫
      _ ◁ (Forest.Carries.id p).hom ≫ (α_ _ _ _).inv
  rw [Forest.tensor_id_hom]
  generalize compTensorLeft a f' (𝟙 X) = C at k ⊢
  generalize hJ : tensorId a X = J at k ⊢
  have k' : (ρ_ (tensorHom (𝟙 a) f')).inv = tensorHom₂ (𝟙 (𝟙 a)) (ρ_ f').inv ≫ C.inv ≫
      tensorHom (𝟙 a) f' ◁ J.hom := by
    rw [← cancel_epi (ρ_ (tensorHom (𝟙 a) f')).hom, Iso.hom_inv_id, ← k]
    simp only [Category.assoc]
    erw [reassoc_of% (HomFunctor.tensorHom₂_comp _ _ _ _).symm]
    simp [HomFunctor.tensorHom₂_id]
  simp only [Move.square, Move.lift, Forest.Carries.id, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
    comp_whiskerRight, Category.assoc, hT, hJ]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)))
  calc
    _ = 𝟙 _ ⊗≫ (ρ_ (tensorHom (𝟙 a) f')).inv ▷ p ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [k']; simp only [Iso.symm_inv, whiskerLeftIso_hom, Iso.refl_hom]; bicategory

/-- Identity squares of two actions commute with any passage of them. -/
theorem isCompatible_carriesId_pass (σ : Forest.Carries (Forest.shift p) p p') :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (Forest.Carries.id p'))
        (Forest.Carries.id p))
      (BicatSquare.paste (Forest.Carries.id p).shift (Forest.Carries.id p')) σ σ := by
  have hT : ∀ r : tensorObj a X ⟶ X,
      BicatSquare.tensor (BicatSquare.id (𝟙 a)) (Forest.Carries.id r) =
        BicatSquare.changeSides
          ((tensorId a _).symm ≪≫ tensorIso (Iso.refl _) (tensorId a _).symm)
          (tensorId a _).symm (BicatSquare.idSides (tensorHom (𝟙 a) r)) := fun r => by
    rw [BicatSquare.id_id, ← BicatSquare.changeSides_refl (BicatSquare.idSides (𝟙 a)),
      Forest.Carries.id, BicatSquare.tensor_changeSides, BicatSquare.tensor_idSides,
      BicatSquare.changeSides_changeSides, tensorIso_refl, Iso.trans_refl]
  change BicatSquare.IsCompatible _ (BicatSquare.paste (BicatSquare.paste
    (swapHeadNat (𝟙 a) (𝟙 a) (𝟙 X))
    (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (Forest.Carries.id p)))
    (Forest.Carries.id p')) σ σ
  rw [hT, hT, swapHeadNat_id]
  simp only [Forest.Carries.id, Iso.trans_symm, tensorIso_symm, Iso.refl_symm,
    BicatSquare.paste_changeSides, BicatSquare.paste_idSides]
  exact BicatSquare.isCompatible_changeSides_idSides _

omit [SymmetricMonoidalBicategory M] in
/-- Two composites agree when the squares of the moves are compatible. -/
theorem Move.agrees_of_square {Z Z' X : M} {g : Z ⟶ X} {g' : Z' ⟶ X} {Y Y' : M} {f : Y ⟶ X}
    {f' : Y' ⟶ X} (μ : Move g f) (μ' : Move g' f') (ν : Move f f') (ν' : Move g g')
    (θ : ν.map ≫ μ.map ≅ μ'.map ≫ ν'.map)
    (h : BicatSquare.IsCompatible
      (BicatSquare.paste (θ : BicatSquare μ'.map μ.map ν.map ν'.map) ν'.square)
      ν.square μ'.iso μ.iso) :
    Move.Agrees (μ.comp ν) (ν'.comp μ') := by
  refine ⟨θ, Iso.ext ?_⟩
  simp only [BicatSquare.IsCompatible, BicatSquare.paste, Move.square, Iso.trans_hom,
    Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc] at h
  simp only [Move.comp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  have e := congrArg (fun t => t ≫ (ρ_ f').hom) h
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at e
  rw [e]
  bicategory

/-- **An exchange commutes with what follows it.** -/
theorem Move.pull_exchange_natural (σ : Forest.Carries (Forest.shift p) p p') {Y Y' : M}
    {f : Y ⟶ X} {f' : Y' ⟶ X} (ν : Move f f') (x : Aut (cons p' (cons p f))) :
    ((ν.lift (p := p')).lift).pull ((Move.exchange f σ).pull x) =
      (Move.exchange f' σ).pull (((ν.lift (p := p)).lift (p := p')).pull x) := by
  have h : Move.Agrees ((Move.exchange f σ).comp ((ν.lift (p := p')).lift))
      (((ν.lift (p := p)).lift (p := p')).comp (Move.exchange f' σ)) := by
    refine Move.agrees_of_square _ _ _ _ (swapHeadNat (𝟙 a) (𝟙 a) ν.map) ?_
    simp only [Move.square_lift]
    exact Forest.isCompatible_exchangeHead ν.square (Forest.Carries.id p) (Forest.Carries.id p')
      (isCompatible_carriesId_pass σ)
  rw [← Move.pull_comp, h.pull_eq, Move.pull_comp]

end BordismPresentation.Push
