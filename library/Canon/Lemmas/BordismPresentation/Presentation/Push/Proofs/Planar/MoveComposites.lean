/-
Moves followed by a 1-cell, and squares of moves.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Moves
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.Solve

/-!
# Moves in front of a 1-cell

A move stays one in front of what follows its target.  A square of moves, given as an agreement,
stays one in front of what follows, and a compatible pair of squares gives one.

## Main definitions

* `Push.Move.after`: a move in front of a 1-cell.

## Main results

* `Push.Move.pull_after`: it keeps automorphisms of the target in front of the 1-cell.
* `Push.Move.Agrees.pull_after_square`: a square of moves in front of a 1-cell.
* `Push.Move.agrees_of_compatible`: a square of moves from compatible squares.
-/

universe w v u

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.Push

open MappingClass

variable {B : Type u} [Bicategory.{w, v} B] {X Y Y' W W' Z : B}

/-- A move in front of a 1-cell. -/
def Move.after {f : Y ⟶ X} {f' : Y' ⟶ X} (μ : Move f f') (t : X ⟶ Z) :
    Move (f ≫ t) (f' ≫ t) where
  map := μ.map
  iso := (α_ _ _ _).symm ≪≫ whiskerRightIso μ.iso t

/-- A move in front of a 1-cell carries what is in front of it as the move does. -/
theorem Move.pull_after {f : Y ⟶ X} {f' : Y' ⟶ X} (μ : Move f f') (t : X ⟶ Z) (x : Aut f) :
    (μ.after t).pull (afterHom f t x) = afterHom f' t (μ.pull x) :=
  Iso.ext (by simp [Move.after])

variable {g : W' ⟶ X} {g' : W ⟶ X} {O' : Y' ⟶ X} {O : Y ⟶ X} {P : X ⟶ X}

/-- A square of moves in front of a 1-cell carries all automorphisms alike. -/
theorem Move.Agrees.pull_after_square {μ : Move g g'} {ν : Move O' O} {δ : Move g' (O ≫ P)}
    {δ₀ : Move g (O' ≫ P)} (h : Agrees (μ.comp δ) (δ₀.comp (ν.after P))) (R : X ⟶ Z)
    (z : Aut (g ≫ R)) :
    (Move.mk δ.map
        ((α_ _ _ _).symm ≪≫ whiskerRightIso δ.iso R ≪≫ α_ _ _ _)).pull ((μ.after R).pull z) =
      (ν.after (P ≫ R)).pull ((Move.mk δ₀.map
        ((α_ _ _ _).symm ≪≫ whiskerRightIso δ₀.iso R ≪≫ α_ _ _ _)).pull z) := by
  obtain ⟨θ, hθ⟩ := h
  dsimp only [Move.comp, Move.after] at θ hθ
  rw [← Move.pull_comp, ← Move.pull_comp]
  refine congrArg (fun φ : Aut (g ≫ R) →* _ => φ z) (Move.Agrees.pull_eq ⟨θ, Iso.ext ?_⟩)
  have h' := congrArg (fun e => (α_ _ _ _).inv ≫ e ▷ R ≫ (α_ _ _ _).hom) (congrArg Iso.hom hθ)
  simp only [Move.comp, Move.after, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom] at h' ⊢
  calc
    _ = (α_ _ _ _).inv ≫ ((α_ δ.map μ.map g).hom ≫ δ.map ◁ μ.iso.hom ≫ δ.iso.hom) ▷ R ≫
        (α_ O P R).hom := by bicategory
    _ = _ := h'
    _ = _ := by bicategory

/-- Compatible squares give a square of moves. -/
theorem Move.agrees_of_compatible {k : Y' ⟶ W'} {k' : Y ⟶ W} {f : Y ⟶ Y'} {F : W ⟶ W'}
    (ι : F ≫ g ≅ g') (ν : f ≫ O' ≅ O) (δ : k ≫ g ≅ O' ≫ P) (δ' : k' ≫ g' ≅ O ≫ P)
    (N : Canon.BicatSquare k' k f F)
    (h : Canon.BicatSquare.IsCompatible
      (Canon.BicatSquare.paste N (ι ≪≫ (ρ_ g').symm : Canon.BicatSquare g' g F (𝟙 X)))
      (Canon.BicatSquare.paste (ν ≪≫ (ρ_ O).symm : Canon.BicatSquare O O' f (𝟙 X))
        (Canon.BicatSquare.idSides P))
      δ' δ) :
    Agrees ((Move.mk F ι).comp (Move.mk k' δ'))
      ((Move.mk k δ).comp ((Move.mk f ν).after P)) := by
  refine ⟨N.symm, Iso.ext ?_⟩
  simp only [Canon.BicatSquare.IsCompatible, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom] at h
  simp only [Move.comp, Move.after, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom]
  have h' := congrArg (fun e => N.inv ▷ g ≫ (α_ _ _ _).hom ≫ e ≫ (ρ_ _).hom) h
  calc
    _ = 𝟙 _ ⊗≫ (N.inv ≫ N.hom) ▷ g ⊗≫ k' ◁ ι.hom ⊗≫ δ'.hom := by
      rw [Iso.inv_hom_id]; bicategory
    _ = N.inv ▷ g ≫ (α_ _ _ _).hom ≫ _ ≫ (ρ_ _).hom := by bicategory
    _ = _ := h'.symm
    _ = _ := by bicategory

end BordismPresentation.Push
