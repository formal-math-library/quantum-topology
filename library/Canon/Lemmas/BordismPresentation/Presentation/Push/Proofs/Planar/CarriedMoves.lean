/-
Moves past a letter which a further 1-cell carries.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.FlipAbsorbed
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.MoveComposites

/-!
# Moves past a carried letter

A move onto a 1-cell followed by one carrying an action lifts past a letter onto the lifted 1-cell
followed by it.  This lift sends composites with moves in front, and with moves in front of the
carrying 1-cell, to composites with their lifts.

## Main definitions

* `Push.carriesPast`: a carrying 1-cell moved behind the letter.
* `Push.Move.liftAlong`: the lift past the letter.

## Main results

* `Push.Move.agrees_liftAlong_comp`, `Push.Move.agrees_liftAlong_after`.
* `Push.Move.Agrees.after`, `Push.Move.agrees_after_comp`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push

section After

variable {B : Type u} [Bicategory.{w, v} B] {X Z Y Y' Y'' : B} {f : Y ⟶ X} {f' : Y' ⟶ X}
  {f'' : Y'' ⟶ X}

/-- A move agrees with itself. -/
theorem Move.Agrees.rfl {μ : Move f f'} : Agrees μ μ :=
  ⟨Iso.refl _, Iso.ext (by simp)⟩

/-- Equal moves agree. -/
theorem Move.Agrees.of_eq {μ ν : Move f f'} (h : μ = ν) : Agrees μ ν :=
  h ▸ Move.Agrees.rfl

/-- Agreeing moves agree in front of a 1-cell. -/
theorem Move.Agrees.after {μ ν : Move f f'} (h : Agrees μ ν) (t : X ⟶ Z) :
    Agrees (μ.after t) (ν.after t) := by
  obtain ⟨θ, hθ⟩ := h
  exact ⟨θ, Iso.ext (by simp [Move.after, hθ])⟩

/-- Agreeing moves stay so with their targets changed alike. -/
theorem Move.Agrees.retarget {μ ν : Move f f'} (h : Agrees μ ν) {f₁ : Y' ⟶ X} (i : f' ≅ f₁) :
    Agrees (Move.mk μ.map (μ.iso ≪≫ i)) (Move.mk ν.map (ν.iso ≪≫ i)) := by
  obtain ⟨θ, hθ⟩ := h
  exact ⟨θ, by rw [hθ, Iso.trans_assoc]⟩

/-- A composite with its target changed. -/
theorem Move.retarget_comp (μ : Move f f') (ν : Move f' f'') {f₁ : Y'' ⟶ X} (i : f'' ≅ f₁) :
    Move.mk (μ.comp ν).map ((μ.comp ν).iso ≪≫ i) = μ.comp (Move.mk ν.map (ν.iso ≪≫ i)) :=
  congrArg (Move.mk _) (by simp only [Move.comp, Iso.trans_assoc])

/-- The move which changes nothing is neutral in front. -/
theorem Move.agrees_refl_comp (μ : Move f f') : Agrees ((Move.refl f).comp μ) μ :=
  ⟨ρ_ _, Iso.ext (by simp [Move.comp, Move.refl])⟩

/-- A composite in front of a 1-cell is the composite of the moves there. -/
theorem Move.agrees_after_comp (μ : Move f f') (ν : Move f' f'') (t : X ⟶ Z) :
    Agrees ((μ.comp ν).after t) ((μ.after t).comp (ν.after t)) :=
  ⟨Iso.refl _, Iso.ext (by simp [Move.comp, Move.after])⟩

end After

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]
  {a X X' Y Y' W W' : M} {p : tensorObj a X ⟶ X} {p' : tensorObj a X' ⟶ X'} {H : X' ⟶ X}
  {f : W ⟶ X} {f₀ : W' ⟶ X} {g : Y ⟶ X'} {g' : Y' ⟶ X'}

/-- A carrying 1-cell moved behind the letter. -/
def carriesPast (g : Y ⟶ X') (e : Forest.Carries p' p H) :
    cons p (g ≫ H) ≅ cons p' g ≫ H :=
  whiskerRightIso (compTensorLeft a g H).symm p ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ e ≪≫
    (α_ _ _ _).symm

/-- The lift of a move past a letter carried by the 1-cell after its target. -/
def Move.liftAlong (κ : Move f (g ≫ H)) (e : Forest.Carries p' p H) :
    Move (cons p f) (cons p' g ≫ H) where
  map := tensorHom (𝟙 a) κ.map
  iso := (κ.lift (p := p)).iso ≪≫ carriesPast g e

/-- Agreeing moves agree past a carried letter. -/
theorem Move.Agrees.liftAlong {κ κ' : Move f (g ≫ H)} (h : Agrees κ κ')
    (e : Forest.Carries p' p H) : Agrees (κ.liftAlong e) (κ'.liftAlong e) :=
  (h.lift (p := p)).retarget (carriesPast g e)

/-- A move in front lifts by itself. -/
theorem Move.agrees_liftAlong_comp (ν : Move f₀ f) (κ : Move f (g ≫ H))
    (e : Forest.Carries p' p H) :
    Agrees ((ν.comp κ).liftAlong e) ((ν.lift (p := p)).comp (κ.liftAlong e)) := by
  have h := (Move.agrees_lift_comp (p := p) ν κ).retarget (carriesPast g e)
  rwa [Move.retarget_comp] at h

/-- A carrying 1-cell passes a move behind the letter. -/
theorem after_lift_carriesPast (ν : Move g g') (e : Forest.Carries p' p H) :
    ((ν.after H).lift (p := p)).iso ≪≫ carriesPast g' e =
      whiskerLeftIso _ (carriesPast g e) ≪≫ ((ν.lift (p := p')).after H).iso := by
  have h := compTensorLeft_assoc a ν.map g H
  have n := HomFunctor.compTensorLeft_natural_left a ν.iso.hom H
  refine Iso.ext ?_
  simp only [carriesPast, Move.after, Move.lift]
  generalize compTensorLeft a ν.map g = C₁ at h ⊢
  generalize compTensorLeft a ν.map (g ≫ H) = C₂ at h ⊢
  generalize compTensorLeft a g H = C₃ at h ⊢
  generalize compTensorLeft a (ν.map ≫ g) H = C₄ at h n ⊢
  generalize compTensorLeft a g' H = C₅ at n ⊢
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom, Category.assoc, comp_whiskerRight,
    whiskerLeft_comp] at h ⊢
  have h' : C₂.hom = tensorHom (𝟙 a) ν.map ◁ C₃.inv ≫ (α_ _ _ _).inv ≫
      C₁.hom ▷ tensorHom (𝟙 a) H ≫ C₄.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) (α_ ν.map g H).hom := by
    rw [h, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]
  have k : C₂.hom ≫ tensorHom₂ (𝟙 (𝟙 a)) ((α_ ν.map g H).inv ≫ ν.iso.hom ▷ H) ≫ C₅.inv =
      tensorHom (𝟙 a) ν.map ◁ C₃.inv ≫ (α_ _ _ _).inv ≫ C₁.hom ▷ tensorHom (𝟙 a) H ≫
        tensorHom₂ (𝟙 (𝟙 a)) ν.iso.hom ▷ tensorHom (𝟙 a) H := by
    simp only [h', Category.assoc]
    rw [← Category.assoc (tensorHom₂ (𝟙 (𝟙 a)) (α_ ν.map g H).hom), ← HomFunctor.tensorHom₂_comp,
      Category.id_comp, Iso.hom_inv_id_assoc, ← reassoc_of% n, Iso.hom_inv_id, Category.comp_id]
  have k' := congrArg (fun t => (α_ _ _ _).inv ≫ t ▷ p ≫ (α_ _ _ _).hom ≫
    tensorHom (𝟙 a) g' ◁ e.hom ≫ (α_ (tensorHom (𝟙 a) g') p' H).inv) k
  simp only [comp_whiskerRight, Category.assoc] at k'
  refine k'.trans ?_
  change _ = _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ tensorHom₂ (𝟙 (𝟙 a)) ν.iso.hom ▷ p' ▷ H
  generalize tensorHom₂ (𝟙 (𝟙 a)) ν.iso.hom = t
  calc
    _ = 𝟙 _ ⊗≫ tensorHom (𝟙 a) ν.map ◁ C₃.inv ▷ p ⊗≫ ((C₁.hom ≫ t) ▷ (tensorHom (𝟙 a) H ≫ p) ≫
          tensorHom (𝟙 a) g' ◁ e.hom) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- A move in front of the carrying 1-cell lifts by itself. -/
theorem Move.agrees_liftAlong_after (κ : Move f (g ≫ H)) (ν : Move g g')
    (e : Forest.Carries p' p H) :
    Agrees ((κ.comp (ν.after H)).liftAlong e)
      ((κ.liftAlong e).comp ((ν.lift (p := p')).after H)) := by
  have h := (Move.agrees_lift_comp (p := p) κ (ν.after H)).retarget (carriesPast g' e)
  rw [Move.retarget_comp, after_lift_carriesPast] at h
  refine h.trans ⟨Iso.refl _, Iso.ext ?_⟩
  simp [Move.liftAlong, Move.comp, Move.lift, Move.after]

end BordismPresentation.Push
