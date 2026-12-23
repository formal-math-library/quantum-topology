/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookColourTurns
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.FlipHalfTurn
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.FlipUpright

/-!
# Upright flips and flips turned half round, with colours

With the pairings of a pivotal category the flips of the abstract pairings are flips of cells of
a path.  A cell that bends an edge back and one that shuts it again are two cells at separate
places, so they may be taken in the other order.

## Main results

* `DefectTQFT.BookCells.colour_upright`, `colour_uprightNeg`: the upright flips.
* `DefectTQFT.BookCells.colour_halfTurned`, `colour_halfTurnedNeg`: the flips turned half round.
* `DefectTQFT.BookCells.pairCell_bend_shut`, `pairCell_open_close`: the two exchanges at a saddle.
-/

open CategoryTheory MonoidalCategory Autonomous DefectTQFT.NeutralBraiding
open CategoryTheory.PivotalCategoryB (leftDualPairing pivotalIso)

noncomputable section

universe w v u

namespace DefectTQFT.BookCells

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Renamed edges and objects of one cell after another come out in front and at the end. -/
theorem pairCell_rename {U U' V V' W W' A A' B B' : C} (F : U ⊗ A ⟶ V) (G : V ⊗ B ⟶ W)
    (f : U' ⟶ U) (g : V' ≅ V) (k : W ⟶ W') (φ : A' ⟶ A) (ψ : B' ⟶ B) :
    pairCell ((f ⊗ₘ φ) ≫ F ≫ g.inv) ((g.hom ⊗ₘ ψ) ≫ G ≫ k) =
      (f ⊗ₘ (φ ⊗ₘ ψ)) ≫ pairCell F G ≫ k := by
  calc _ = 𝟙 _ ⊗≫ (f ⊗ₘ φ) ▷ B' ⊗≫ F ▷ B' ⊗≫ (g.inv ≫ g.hom) ▷ B' ⊗≫ V ◁ ψ ⊗≫ G ≫ k := by
        simp only [pairCell, tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ (f ⊗ₘ φ) ▷ B' ⊗≫ (F ▷ B' ≫ V ◁ ψ) ⊗≫ G ≫ k := by
        rw [Iso.inv_hom_id]; monoidal
    _ = _ := by
        rw [← whisker_exchange]; simp only [pairCell, tensorHom_def]; monoidal

/-- An identity for a morphism and two cells after it, with all edges and objects renamed. -/
theorem sweep_rename {U U' V V' W W' A A' B B' P P' : C} {S : P ⟶ A ⊗ B}
    {F : U ⊗ A ⟶ V} {G : V ⊗ B ⟶ W} {R : U ⊗ P ⟶ W} (H : U ◁ S ≫ pairCell F G = R)
    (f : U' ⟶ U) (g : V' ≅ V) (k : W ⟶ W') (φ : A' ⟶ A) (ψ : B' ⟶ B) (χ : P' ⟶ P)
    {S' : P' ⟶ A' ⊗ B'} (hS : S' ≫ (φ ⊗ₘ ψ) = χ ≫ S)
    {F' : U' ⊗ A' ⟶ V'} (hF : F' = (f ⊗ₘ φ) ≫ F ≫ g.inv)
    {G' : V' ⊗ B' ⟶ W'} (hG : G' = (g.hom ⊗ₘ ψ) ≫ G ≫ k) :
    U' ◁ S' ≫ pairCell F' G' = (f ⊗ₘ χ) ≫ R ≫ k := by
  rw [hF, hG, pairCell_rename, tensorHom_def' f (φ ⊗ₘ ψ), Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, hS, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, whisker_exchange_assoc, reassoc_of% H, tensorHom_def' f χ, Category.assoc]

/-- A flip is kept when all edges and objects of its cells are renamed. -/
theorem flip_rename {k : Type w} [Semiring k] [Preadditive C] [Linear k C] {d : k}
    [MonoidalPreadditive C] [MonoidalLinear k C]
    {U U' V V' V₂ V₂' W W' A A' B B' A₂ A₂' B₂ B₂' : C} {S : A₂ ⊗ B₂ ⟶ A ⊗ B}
    {F : U ⊗ A ⟶ V} {G : V ⊗ B ⟶ W} {F₂ : U ⊗ A₂ ⟶ V₂} {G₂ : V₂ ⊗ B₂ ⟶ W}
    (H : U ◁ S ≫ pairCell F G = d • pairCell F₂ G₂) (f : U' ⟶ U) (g : V' ≅ V) (g₂ : V₂' ≅ V₂)
    (k' : W ⟶ W') (φ : A' ⟶ A) (ψ : B' ⟶ B) (φ₂ : A₂' ≅ A₂) (ψ₂ : B₂' ≅ B₂)
    {S' : A₂' ⊗ B₂' ⟶ A' ⊗ B'} (hS : S' ≫ (φ ⊗ₘ ψ) = (φ₂.hom ⊗ₘ ψ₂.hom) ≫ S)
    {F' : U' ⊗ A' ⟶ V'} (hF : F' = (f ⊗ₘ φ) ≫ F ≫ g.inv)
    {G' : V' ⊗ B' ⟶ W'} (hG : G' = (g.hom ⊗ₘ ψ) ≫ G ≫ k')
    {F₂' : U' ⊗ A₂' ⟶ V₂'} (hF₂ : F₂' = (f ⊗ₘ φ₂.hom) ≫ F₂ ≫ g₂.inv)
    {G₂' : V₂' ⊗ B₂' ⟶ W'} (hG₂ : G₂' = (g₂.hom ⊗ₘ ψ₂.hom) ≫ G₂ ≫ k') :
    U' ◁ S' ≫ pairCell F' G' = d • pairCell F₂' G₂' := by
  rw [sweep_rename H f g k' φ ψ (φ₂.hom ⊗ₘ ψ₂.hom) hS hF hG, hF₂, hG₂, pairCell_rename]
  simp [Linear.comp_smul]

/-- An exchange is kept when all edges and objects of its cells are renamed. -/
theorem exchange_rename {U U' V V' V₂ V₂' W W' A A' B B' : C} {b : A ⊗ B ⟶ B ⊗ A}
    {F : U ⊗ A ⟶ V} {G : V ⊗ B ⟶ W} {F₂ : U ⊗ B ⟶ V₂} {G₂ : V₂ ⊗ A ⟶ W}
    (H : pairCell F G = U ◁ b ≫ pairCell F₂ G₂) (f : U' ⟶ U) (g : V' ≅ V) (g₂ : V₂' ≅ V₂)
    (k' : W ⟶ W') (φ : A' ⟶ A) (ψ : B' ⟶ B) {b' : A' ⊗ B' ⟶ B' ⊗ A'}
    (hb : (φ ⊗ₘ ψ) ≫ b = b' ≫ (ψ ⊗ₘ φ))
    {F' : U' ⊗ A' ⟶ V'} (hF : F' = (f ⊗ₘ φ) ≫ F ≫ g.inv)
    {G' : V' ⊗ B' ⟶ W'} (hG : G' = (g.hom ⊗ₘ ψ) ≫ G ≫ k')
    {F₂' : U' ⊗ B' ⟶ V₂'} (hF₂ : F₂' = (f ⊗ₘ ψ) ≫ F₂ ≫ g₂.inv)
    {G₂' : V₂' ⊗ A' ⟶ W'} (hG₂ : G₂' = (g₂.hom ⊗ₘ φ) ≫ G₂ ≫ k') :
    pairCell F' G' = U' ◁ b' ≫ pairCell F₂' G₂' := by
  rw [hF, hG, hF₂, hG₂, pairCell_rename, pairCell_rename, H]
  simp only [Category.assoc]
  rw [← Category.assoc (f ⊗ₘ (φ ⊗ₘ ψ)), ← Category.assoc (U' ◁ b')]
  congr 1
  rw [tensorHom_def f (φ ⊗ₘ ψ), Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hb,
    ← whisker_exchange, MonoidalCategory.whiskerLeft_comp, tensorHom_def' f (ψ ⊗ₘ φ),
    Category.assoc]

/-! ### The exchanges at a saddle -/

section Exchanges

variable (N : NeutralBraiding C)
  {x01 x01' x02 x02' x12 x12' x13 x13' x23 x23' q02 q13 : C}

/-- **A falling cell and a rising one behind it** are a bend and then a shutting. -/
theorem fall_rise_eq_bend_shut (ev02 : x02 ⊗ x02' ⟶ 𝟙_ C) (ev12 : x12 ⊗ x12' ⟶ 𝟙_ C)
    (cvL12 : 𝟙_ C ⟶ x12' ⊗ x12) (ev23 : x23 ⊗ x23' ⟶ 𝟙_ C) (p13 : q13 ⟶ x13)
    (z12 : (𝟙 x12 ⊗≫ x12 ◁ cvL12 ⊗≫ ev12 ▷ x12 ⊗≫ 𝟙 x12) = 𝟙 x12)
    (h : N.mem (triangle x02' x01 x12)) :
    pairCell (rightCell N (fallCell ev02 (x01 ⊗ x12)) h x23 ≫ (α_ x01 x12 x23).hom)
        (leftCell (riseCell ev12 ev23 p13) x01) =
      (x02 ⊗ x23) ◁ (N.β (triangle x02' x01 x12) h ((x23' ⊗ x12') ⊗ q13)).hom ≫
        pairCell (leftCell (bendCell ev12 cvL12 ev23 p13) x02) (shutCell N ev02 ev12 h) := by
  let E : (x01 ⊗ x12) ⊗ (x12' ⊗ x13) ⟶ x01 ⊗ x13 := 𝟙 _ ⊗≫ x01 ◁ ev12 ▷ x13 ⊗≫ 𝟙 _
  have hl : leftCell (bendCell ev12 cvL12 ev23 p13) (x01 ⊗ x12) ≫ E =
      (α_ x01 x12 x23).hom ▷ _ ≫ leftCell (riseCell ev12 ev23 p13) x01 := by
    calc _ = 𝟙 _ ⊗≫ (x01 ⊗ x12) ◁ cvL12 ▷ (x23 ⊗ ((x23' ⊗ x12') ⊗ q13)) ⊗≫
          x01 ◁ ((x12 ⊗ x12') ◁ riseCell ev12 ev23 p13 ≫ ev12 ▷ x13) ⊗≫ 𝟙 _ := by
          simp only [E, bendCell, leftCell]; monoidal
      _ = 𝟙 _ ⊗≫ x01 ◁ (𝟙 x12 ⊗≫ x12 ◁ cvL12 ⊗≫ ev12 ▷ x12 ⊗≫ 𝟙 x12) ▷
            (x23 ⊗ ((x23' ⊗ x12') ⊗ q13)) ⊗≫
          x01 ◁ riseCell ev12 ev23 p13 ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; monoidal
      _ = _ := by rw [z12]; simp only [leftCell]; monoidal
  have hr : shutCell N ev02 ev12 h =
      rightCell N (fallCell ev02 (x01 ⊗ x12)) h (x12' ⊗ x13) ≫ E := by
    simp only [shutCell, E]; monoidal
  have e := congrArg (· ≫ E) (interchange N (fallCell ev02 (x01 ⊗ x12))
    (bendCell (x12' := x12') ev12 cvL12 ev23 p13) h)
  simp only [pairCell, Category.assoc, hl] at e
  rw [hr]
  simp only [pairCell] at e ⊢
  rw [← e]
  monoidal

/-- **An opening and then a closing** are a falling cell behind an edge and a rising one. -/
theorem open_close_eq_fall_rise (ev01 : x01 ⊗ x01' ⟶ 𝟙_ C) (p02 : q02 ⟶ x02)
    (ev12 : x12 ⊗ x12' ⟶ 𝟙_ C) (eR12 : x12' ⊗ x12 ⟶ 𝟙_ C) (cv12 : 𝟙_ C ⟶ x12 ⊗ x12')
    (ev13 : x13 ⊗ x13' ⟶ 𝟙_ C)
    (z12 : (𝟙 x12 ⊗≫ cv12 ▷ x12 ⊗≫ x12 ◁ eR12 ⊗≫ 𝟙 x12) = 𝟙 x12)
    (hP : N.mem ((x12' ⊗ x01') ⊗ q02)) :
    pairCell (openCell N ev01 p02 ev12 cv12 hP) (leftCell (closeCell (x23 := x23) eR12 ev13) x02) =
      (x01 ⊗ x13) ◁ (N.β ((x12' ⊗ x01') ⊗ q02) hP (triangle x13' x12 x23)).hom ≫
        pairCell (leftCell (fallCell ev13 (x12 ⊗ x23)) x01 ≫ (α_ x01 x12 x23).inv)
          (rightCell N (riseCell ev01 ev12 p02) hP x23) := by
  let P : C := (x12' ⊗ x01') ⊗ q02
  let Q : C := triangle x13' x12 x23
  let E : x01 ⊗ x13 ⟶ (x01 ⊗ x12) ⊗ (x12' ⊗ x13) := 𝟙 _ ⊗≫ x01 ◁ cv12 ▷ x13 ⊗≫ 𝟙 _
  have hl : E ▷ P ≫ rightCell N (riseCell ev01 ev12 p02) hP (x12' ⊗ x13) =
      openCell N ev01 p02 ev12 cv12 hP := by
    symm
    calc _ = 𝟙 _ ⊗≫ ((x01 ⊗ 𝟙_ C) ◁ (N.β P hP x13).inv ≫ (x01 ◁ cv12) ▷ (P ⊗ x13)) ⊗≫
          rightCell N (riseCell ev01 ev12 p02) hP x12' ▷ x13 ⊗≫ 𝟙 _ := by
          simp only [openCell, rightCell, P]; monoidal
      _ = _ := by
          rw [whisker_exchange]
          simp only [E, rightCell, β_inv_tensor_right, P]; monoidal
  have hr : E ▷ Q ≫ leftCell (closeCell (x23 := x23) eR12 ev13) (x01 ⊗ x12) =
      leftCell (fallCell ev13 (x12 ⊗ x23)) x01 ≫ (α_ x01 x12 x23).inv := by
    calc _ = 𝟙 _ ⊗≫ x01 ◁ (cv12 ▷ (x13 ⊗ Q) ≫
            (x12 ⊗ x12') ◁ fallCell ev13 (x12 ⊗ x23)) ⊗≫
          (x01 ⊗ x12) ◁ eR12 ▷ x23 ⊗≫ 𝟙 _ := by
          simp only [E, closeCell, leftCell, Q]; monoidal
      _ = 𝟙 _ ⊗≫ x01 ◁ fallCell ev13 (x12 ⊗ x23) ⊗≫
          x01 ◁ (𝟙 x12 ⊗≫ cv12 ▷ x12 ⊗≫ x12 ◁ eR12 ⊗≫ 𝟙 x12) ▷ x23 ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; monoidal
      _ = _ := by rw [z12]; simp only [leftCell, Q]; monoidal
  rw [← hl, ← hr]
  calc _ = E ▷ (P ⊗ Q) ≫ pairCell (rightCell N (riseCell ev01 ev12 p02) hP (x12' ⊗ x13))
        (leftCell (closeCell (x23 := x23) eR12 ev13) x02) := by
        simp only [pairCell]; monoidal
    _ = _ := by
        rw [interchange N (riseCell ev01 ev12 p02) (closeCell (x23 := x23) eR12 ev13) hP,
          ← whisker_exchange_assoc]
        simp only [pairCell]; monoidal

end Exchanges

/-! ### The exchanges with colours -/

variable [RightRigidCategory C] [PivotalCategoryB C] (N : NeutralBraiding C)

variable (x01 x02 x03 x12 x13 x23 : C)
  (h : N.mem (triangle (x02ᘁ : C) x01 x12)) (h' : N.mem ((triangle (x02ᘁ : C) x01 x12)ᘁ : C))

/-- **A falling cell and a rising one behind it**, with colours, are a bend and then a shutting,
up to the braiding of their objects. -/
theorem pairCell_bend_shut :
    pairCell (before N (fallEdge x02 x01 x12) h [x23]) (behind [x01] (riseEdge x13 x12 x23)) =
      path [x02, x23] ◁ (N.β (triangle (x02ᘁ : C) x01 x12) h
          ((triangle (x13ᘁ : C) x12 x23)ᘁ : C)).hom ≫
        pairCell (behind [x02] (bendEdge x13 x12 x23))
          (before N (shutEdge N x02 x01 x12 h) h [x13]) := by
  refine exchange_rename (fall_rise_eq_bend_shut N (leftEv x02) (leftEv x12) _ (leftEv x23)
    (pivotalIso x13).inv (leftEv_snake x12) h) (x02 ◁ (ρ_ x23).hom)
    (whiskerLeftIso x01 (whiskerLeftIso x12 (ρ_ x23)))
    (whiskerLeftIso x02 (whiskerLeftIso (x12ᘁ : C) (ρ_ x13))) (whiskerLeftIso x01 (ρ_ x13)).inv
    (𝟙 _) (triangleDualIso (x13ᘁ : C) x12 x23).hom ?_ ?_
    (behind_riseEdge x01 x13 x12 x23) (behind_bendEdge x02 x13 x12 x23) ?_
  · rw [id_tensorHom, tensorHom_id, N.natural_right]
  · rw [before_fallEdge]; simp [threeRight]
  · rw [before_shutEdge]; simp

/-- **An opening and then a closing**, with colours, are a falling cell behind an edge and a rising
one, up to the braiding of their objects. -/
theorem pairCell_open_close (hP : N.mem (((x12ᘁ : C) ⊗ (x01ᘁ : C)) ⊗ ((x02ᘁ : C)ᘁ : C))) :
    pairCell (before N (openEdge N x02 x01 x12 h') h' [x13])
        (behind [x02] (closeEdge x13 x12 x23)) =
      path [x01, x13] ◁ (N.β ((triangle (x02ᘁ : C) x01 x12)ᘁ : C) h'
          (triangle (x13ᘁ : C) x12 x23)).hom ≫
        pairCell (behind [x01] (fallEdge x13 x12 x23))
          (before N (riseEdge x02 x01 x12) h' [x23]) := by
  have z12 : (𝟙 x12 ⊗≫ η_ x12 (x12ᘁ : C) ▷ x12 ⊗≫ x12 ◁ ε_ x12 (x12ᘁ : C) ⊗≫ 𝟙 x12) = 𝟙 x12 := by
    calc _ = 𝟙 _ ⊗≫ (η_ x12 (x12ᘁ : C) ▷ x12 ⊗≫ x12 ◁ ε_ x12 (x12ᘁ : C)) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal
  refine exchange_rename (open_close_eq_fall_rise N (x23 := x23) (leftEv x01) (pivotalIso x02).inv
    (leftEv x12) (ε_ x12 (x12ᘁ : C)) (η_ x12 (x12ᘁ : C)) (leftEv x13) z12 hP)
    (whiskerLeftIso x01 (ρ_ x13)).hom (whiskerLeftIso x02 (whiskerLeftIso (x12ᘁ : C) (ρ_ x13)))
    (whiskerLeftIso x01 (whiskerLeftIso x12 (ρ_ x23)) ≪≫ (α_ x01 x12 x23).symm)
    (whiskerLeftIso x02 (ρ_ x23)).inv
    (triangleDualIso (x02ᘁ : C) x01 x12).hom (𝟙 _) ?_
    (before_openEdge N x02 x01 x12 x13 h' hP) ?_ ?_ ?_
  · rw [id_tensorHom, tensorHom_id, N.natural_left]
  · rw [behind_closeEdge]; simp
  · rw [behind_fallEdge]; simp [threeLeft, threeRight]
  · rw [before_riseEdge N x02 x01 x12 x23 h' hP]
    rfl

/-! ### The flips -/

variable {k : Type w} [Semiring k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {d : k}

/-- **A positive coupon** with colours: times the loop of `02`. -/
theorem colour_upright (hd : η_ x02 (x02ᘁ : C) ≫ leftEv x02 = d • 𝟙 (𝟙_ C)) :
    path [x03] ◁ N.tetra (x03ᘁ : C) x01 x12 x23 (leftEv x13) (η_ x02 (x02ᘁ : C)) h ≫
        pairCell (fallEdge x03 x02 x23) (before N (fallEdge x02 x01 x12) h [x23]) =
      d • pairCell (fallEdge x03 x01 x13) (behind [x01] (fallEdge x13 x12 x23)) := by
  refine flip_rename (upright_tetra N (leftEv x03) (leftEv x13) (leftEv x02) (η_ x02 (x02ᘁ : C))
    hd h) (ρ_ x03).hom (whiskerLeftIso x02 (ρ_ x23)) (whiskerLeftIso x01 (ρ_ x13))
    ((α_ x01 x12 x23).hom ≫ x01 ◁ (x12 ◁ (ρ_ x23).inv)) (𝟙 _) (𝟙 _) (Iso.refl _) (Iso.refl _)
    ?_ ?_ ?_ ?_ ?_
  · simp
  · simp [fallEdge]
  · rw [before_fallEdge]; simp [threeRight]
  · simp [fallEdge]
  · rw [behind_fallEdge]; simp [threeLeft, threeRight]

/-- **A negative coupon** with colours: times the loop of `13`. -/
theorem colour_uprightNeg (hd : η_ x13 (x13ᘁ : C) ≫ leftEv x13 = d • 𝟙 (𝟙_ C)) :
    path [x03] ◁ N.tetraNeg (x03ᘁ : C) x01 x12 x23 (leftEv x02) (η_ x13 (x13ᘁ : C)) h ≫
        pairCell (fallEdge x03 x01 x13) (behind [x01] (fallEdge x13 x12 x23)) =
      d • pairCell (fallEdge x03 x02 x23) (before N (fallEdge x02 x01 x12) h [x23]) := by
  refine flip_rename (upright_tetraNeg N (leftEv x03) (leftEv x13) (η_ x13 (x13ᘁ : C)) (leftEv x02)
    hd h) (ρ_ x03).hom (whiskerLeftIso x01 (ρ_ x13)) (whiskerLeftIso x02 (ρ_ x23))
    ((α_ x01 x12 x23).hom ≫ x01 ◁ (x12 ◁ (ρ_ x23).inv)) (𝟙 _) (𝟙 _) (Iso.refl _) (Iso.refl _)
    ?_ ?_ ?_ ?_ ?_
  · simp
  · simp [fallEdge]
  · rw [behind_fallEdge]; simp [threeLeft, threeRight]
  · simp [fallEdge]
  · rw [before_fallEdge]; simp [threeRight]

/-- **A negative coupon turned half round**, with colours: times the loop of `02`. -/
theorem colour_halfTurnedNeg (h1 : N.mem (𝟙_ C))
    (hP : N.mem (((x12ᘁ : C) ⊗ (x01ᘁ : C)) ⊗ ((x02ᘁ : C)ᘁ : C)))
    (hd : η_ x02 (x02ᘁ : C) ≫ leftEv x02 = d • 𝟙 (𝟙_ C)) :
    path [x01, x12, x23] ◁ BookPicture.turnRight
        (BookPicture.turnRight
          (N.tetraNeg (x03ᘁ : C) x01 x12 x23 (leftEv x02) (η_ x13 (x13ᘁ : C)) h)
          (η_ (triangle (x02ᘁ : C) x01 x12) ((triangle (x02ᘁ : C) x01 x12)ᘁ : C))
          (ε_ (triangle (x03ᘁ : C) x01 x13) ((triangle (x03ᘁ : C) x01 x13)ᘁ : C)))
        (η_ (triangle (x03ᘁ : C) x02 x23) ((triangle (x03ᘁ : C) x02 x23)ᘁ : C))
        (ε_ (triangle (x13ᘁ : C) x12 x23) ((triangle (x13ᘁ : C) x12 x23)ᘁ : C)) ≫
      pairCell (before N (riseEdge x02 x01 x12) h' [x23]) (riseEdge x03 x02 x23) =
    d • pairCell (behind [x01] (riseEdge x13 x12 x23)) (riseEdge x03 x01 x13) := by
  have H := halfTurned_tetraNeg N (x23 := x23) (leftEv x01) (ε_ x01 (x01ᘁ : C))
    (η_ x01 (x01ᘁ : C)) (leftEv x02) (η_ x02 (x02ᘁ : C)) (η_ (x02ᘁ : C) ((x02ᘁ : C)ᘁ : C))
    (pivotalIso x02).inv (ε_ (x03ᘁ : C) ((x03ᘁ : C)ᘁ : C)) (η_ (x03ᘁ : C) ((x03ᘁ : C)ᘁ : C))
    (pivotalIso x03).inv (leftEv x12) (ε_ x12 (x12ᘁ : C)) (η_ x12 (x12ᘁ : C)) (leftEv x13)
    (ε_ x13 (x13ᘁ : C)) (η_ x13 (x13ᘁ : C)) (ε_ (x13ᘁ : C) ((x13ᘁ : C)ᘁ : C))
    (pivotalIso x13).inv (leftEv x23) (ε_ x23 (x23ᘁ : C)) (η_ x23 (x23ᘁ : C))
    (dual_snake x01) (rise_name_snake x02) (dual_snake (x03ᘁ : C)) (dual_snake x12)
    (dual_snake x13) (name_leftEv _)
    (dual_snake x23) h1 hd h hP
  have H' : ((x01 ⊗ x12) ⊗ x23) ◁ _ ≫ pairCell _ _ = d • pairCell
      ((α_ x01 x12 x23).hom ▷ _ ≫
        leftCell (riseCell (leftEv x12) (leftEv x23) (pivotalIso x13).inv) x01)
      (riseCell (leftEv x01) (leftEv x13) (pivotalIso x03).inv) :=
    H.trans (by congr 1; simp only [pairCell]; monoidal)
  refine flip_rename H' (x01 ◁ (x12 ◁ (ρ_ x23).hom) ≫ (α_ x01 x12 x23).inv)
    (whiskerLeftIso x02 (ρ_ x23)) (whiskerLeftIso x01 (ρ_ x13)) (ρ_ x03).inv
    (triangleDualIso (x02ᘁ : C) x01 x12).hom (triangleDualIso (x03ᘁ : C) x02 x23).hom
    (triangleDualIso (x13ᘁ : C) x12 x23) (triangleDualIso (x03ᘁ : C) x01 x13) ?_
    (before_riseEdge N x02 x01 x12 x23 h' hP) rfl ?_ rfl
  · rw [coevaluation_colour, coevaluation_colour, evaluation_colour, evaluation_colour]
    have e := BookPicture.turnRight_comp
      (N.tetraNeg (x03ᘁ : C) x01 x12 x23 (leftEv x02) (η_ x13 (x13ᘁ : C)) h) (𝟙 _) (𝟙 _)
      (triangleDualIso (x02ᘁ : C) x01 x12).inv (triangleDualIso (x03ᘁ : C) x01 x13).hom
      (coevThreeRight (η_ (x02ᘁ : C) ((x02ᘁ : C)ᘁ : C)) (η_ x01 (x01ᘁ : C)) (η_ x12 (x12ᘁ : C)))
      (evThree (ε_ (x03ᘁ : C) ((x03ᘁ : C)ᘁ : C)) (ε_ x01 (x01ᘁ : C)) (ε_ x13 (x13ᘁ : C)))
    simp only [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      Category.comp_id, tensorHom_id, id_tensorHom] at e
    rw [e, BookPicture.turnRight_comp]
    simp
  · rw [behind_riseEdge]
    simp [tensorHom_def, leftCell, threeRight]
    monoidal

/-- **A positive coupon turned half round**, with colours: times the loop of `13`. -/
theorem colour_halfTurned (h1 : N.mem (𝟙_ C))
    (hP : N.mem (((x12ᘁ : C) ⊗ (x01ᘁ : C)) ⊗ ((x02ᘁ : C)ᘁ : C)))
    (hd : η_ x13 (x13ᘁ : C) ≫ leftEv x13 = d • 𝟙 (𝟙_ C)) :
    path [x01, x12, x23] ◁ BookPicture.turnRight
        (BookPicture.turnRight
          (N.tetra (x03ᘁ : C) x01 x12 x23 (leftEv x13) (η_ x02 (x02ᘁ : C)) h)
          (η_ (triangle (x13ᘁ : C) x12 x23) ((triangle (x13ᘁ : C) x12 x23)ᘁ : C))
          (ε_ (triangle (x03ᘁ : C) x02 x23) ((triangle (x03ᘁ : C) x02 x23)ᘁ : C)))
        (η_ (triangle (x03ᘁ : C) x01 x13) ((triangle (x03ᘁ : C) x01 x13)ᘁ : C))
        (ε_ (triangle (x02ᘁ : C) x01 x12) ((triangle (x02ᘁ : C) x01 x12)ᘁ : C)) ≫
      pairCell (behind [x01] (riseEdge x13 x12 x23)) (riseEdge x03 x01 x13) =
    d • pairCell (before N (riseEdge x02 x01 x12) h' [x23]) (riseEdge x03 x02 x23) := by
  have H := halfTurned_tetra N (x23 := x23) (leftEv x01) (ε_ x01 (x01ᘁ : C))
    (η_ x01 (x01ᘁ : C)) (leftEv x02) (ε_ x02 (x02ᘁ : C)) (η_ x02 (x02ᘁ : C))
    (ε_ (x02ᘁ : C) ((x02ᘁ : C)ᘁ : C)) (pivotalIso x02).inv
    (ε_ (x03ᘁ : C) ((x03ᘁ : C)ᘁ : C)) (η_ (x03ᘁ : C) ((x03ᘁ : C)ᘁ : C))
    (pivotalIso x03).inv (leftEv x12) (ε_ x12 (x12ᘁ : C)) (η_ x12 (x12ᘁ : C)) (leftEv x13)
    (η_ x13 (x13ᘁ : C)) (η_ (x13ᘁ : C) ((x13ᘁ : C)ᘁ : C))
    (pivotalIso x13).inv (leftEv x23) (ε_ x23 (x23ᘁ : C)) (η_ x23 (x23ᘁ : C))
    (dual_snake x01) (dual_snake x02)
    (name_leftEv _) (dual_snake (x03ᘁ : C))
    (dual_snake x12) (rise_name_snake x13) (dual_snake x23) h1 hd h hP
  have H' : (x01 ⊗ (x12 ⊗ x23)) ◁ _ ≫ pairCell _ _ = d • pairCell
      ((α_ x01 x12 x23).inv ▷ _ ≫
        rightCell N (riseCell (leftEv x01) (leftEv x12) (pivotalIso x02).inv) hP x23)
      (riseCell (leftEv x02) (leftEv x23) (pivotalIso x03).inv) :=
    H.trans (by congr 1; simp only [pairCell]; monoidal)
  refine flip_rename H' (x01 ◁ (x12 ◁ (ρ_ x23).hom))
    (whiskerLeftIso x01 (ρ_ x13)) (whiskerLeftIso x02 (ρ_ x23)) (ρ_ x03).inv
    (triangleDualIso (x13ᘁ : C) x12 x23).hom (triangleDualIso (x03ᘁ : C) x01 x13).hom
    (triangleDualIso (x02ᘁ : C) x01 x12) (triangleDualIso (x03ᘁ : C) x02 x23) ?_
    (behind_riseEdge x01 x13 x12 x23) rfl ?_ rfl
  · rw [coevaluation_colour, coevaluation_colour, evaluation_colour, evaluation_colour]
    have e := BookPicture.turnRight_comp
      (N.tetra (x03ᘁ : C) x01 x12 x23 (leftEv x13) (η_ x02 (x02ᘁ : C)) h) (𝟙 _) (𝟙 _)
      (triangleDualIso (x13ᘁ : C) x12 x23).inv (triangleDualIso (x03ᘁ : C) x02 x23).hom
      (coevThreeRight (η_ (x13ᘁ : C) ((x13ᘁ : C)ᘁ : C)) (η_ x12 (x12ᘁ : C)) (η_ x23 (x23ᘁ : C)))
      (evThree (ε_ (x03ᘁ : C) ((x03ᘁ : C)ᘁ : C)) (ε_ x02 (x02ᘁ : C)) (ε_ x23 (x23ᘁ : C)))
    simp only [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      Category.comp_id, tensorHom_id, id_tensorHom] at e
    rw [e, BookPicture.turnRight_comp]
    simp
  · rw [before_riseEdge N x02 x01 x12 x23 h' hP]
    simp [tensorHom_def, rightCell, threeLeft, threeRight]
    monoidal

end DefectTQFT.BookCells
