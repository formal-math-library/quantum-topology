/-
Three exchanges of letters carry alike in both orders.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.ExchangeMoves
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.ThreeExchanges

/-!
# Three exchanges as moves

Composites of three moves agree when their squares are related by a cell between the composite
1-cells.  So three exchanges of letters in front of any product carry automorphisms as three in the
other order do.

## Main results

* `Push.Move.agrees_of_comp_three`, `Push.Move.pull_exchange_three`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push

/-- Composites of three moves agree when a cell relates their squares. -/
theorem Move.agrees_of_comp_three {B : Type u} [Bicategory.{w, v} B] {X Y₀ Y₁ Y₂ Y₃ Y₁' Y₂' : B}
    {f₀ : Y₀ ⟶ X} {f₁ : Y₁ ⟶ X} {f₂ : Y₂ ⟶ X} {f₃ : Y₃ ⟶ X} {f₁' : Y₁' ⟶ X} {f₂' : Y₂' ⟶ X}
    (r : Move f₀ f₁) (t : Move f₁ f₂) (s : Move f₂ f₃) (r' : Move f₀ f₁') (t' : Move f₁' f₂')
    (s' : Move f₂' f₃) (θ : s.map ≫ t.map ≫ r.map ≅ s'.map ≫ t'.map ≫ r'.map)
    (h : BicatSquare.IsNatural (BicatSquare.comp s.square (BicatSquare.comp t.square r.square))
      (BicatSquare.comp s'.square (BicatSquare.comp t'.square r'.square)) θ.hom (𝟙 _)) :
    Move.Agrees ((r.comp t).comp s) ((r'.comp t').comp s') := by
  refine ⟨θ, Iso.ext ?_⟩
  simp only [BicatSquare.IsNatural, BicatSquare.comp, Move.square] at h
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_id, Category.comp_id] at h
  simp only [Move.comp, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ ((α_ _ _ _).hom ≫ s.map ◁ ((α_ _ _ _).hom ≫ t.map ◁ (r.iso.hom ≫ (ρ_ f₁).inv) ≫
          (α_ _ _ _).inv ≫ (t.iso.hom ≫ (ρ_ f₂).inv) ▷ 𝟙 X ≫ (α_ _ _ _).hom) ≫
          (α_ _ _ _).inv ≫ (s.iso.hom ≫ (ρ_ f₃).inv) ▷ (𝟙 X ≫ 𝟙 X) ≫ (α_ _ _ _).hom) ⊗≫
          𝟙 _ := by bicategory
    _ = _ := by rw [← h]; bicategory

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  {m : tensorObj a a ⟶ a} {q : ℕ}

/-- **Three exchanges carry as three in the other order**, once the passage of the first two colours
goes along the action of the third. -/
theorem Move.pull_exchange_three {c d e : Fin q} {Y : M} (f : Y ⟶ Forest.slots a q)
    {pcd : Forest.Carries (Forest.shift (Forest.act m q c)) (Forest.act m q c) (Forest.act m q d)}
    {pce : Forest.Carries (Forest.shift (Forest.act m q c)) (Forest.act m q c) (Forest.act m q e)}
    {pde : Forest.Carries (Forest.shift (Forest.act m q d)) (Forest.act m q d) (Forest.act m q e)}
    (hp : BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) pde) pce)
      (BicatSquare.paste pce.shift pde)
      ((Forest.swapCarries (Forest.act m q c)).comp pcd.shift) pcd)
    (x : Aut (cons (Forest.act m q e) (cons (Forest.act m q d) (cons (Forest.act m q c) f)))) :
    ((Move.exchange f pde).lift).pull ((Move.exchange (cons _ f) pce).pull
        (((Move.exchange f pcd).lift).pull x)) =
      (Move.exchange (cons _ f) pcd).pull (((Move.exchange f pce).lift).pull
        ((Move.exchange (cons _ f) pde).pull x)) := by
  have h := Forest.threeExchanges_head f hp
  have k : Move.Agrees
      (((Move.exchange (cons _ f) pde).comp ((Move.exchange f pce).lift)).comp
        (Move.exchange (cons _ f) pcd))
      ((((Move.exchange f pcd).lift).comp (Move.exchange (cons _ f) pce)).comp
        ((Move.exchange f pde).lift)) := by
    refine Move.agrees_of_comp_three _ _ _ _ _ _ (swapHeadBraid a a a Y) ?_
    simp only [Move.square_lift]
    exact h
  have e := DFunLike.congr_fun k.pull_eq x
  simp only [Move.pull_comp] at e
  exact e.symm

end BordismPresentation.Push
