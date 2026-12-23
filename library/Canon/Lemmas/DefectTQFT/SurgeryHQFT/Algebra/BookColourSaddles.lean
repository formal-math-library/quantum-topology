/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookColours
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.FlipSaddleNeg
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.MoveTurnThree

/-!
# The saddles with colours

The colour of a reversed triangle is the dual of that of the triangle, and its pairings nest those
of the edges.  With these pairings the saddle of a coupon carries the cells of two triangles at the
corners of a quadrilateral to the other two, times the loop of the edge that is left.

The saddle of a negative coupon needs the curl of the middle edge to be straight, and that of a
positive one turned half round needs the two turns of that edge to be inverse; both hold in a
spherical category with non-degenerate traces.

## Main results

* `DefectTQFT.BookCells.colour_saddle`, `colour_saddleNeg`: the two saddles.
* `DefectTQFT.BookCells.colour_saddleTurned`, `colour_saddleTurnedNeg`: the saddles turned half
  round.
-/

open CategoryTheory MonoidalCategory DefectTQFT.NeutralBraiding Autonomous
open CategoryTheory.PivotalCategoryB (leftDualPairing pivotalIso)

noncomputable section

universe w v u

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace BookPicture

/-- Morphisms on the outer legs of a turned coupon may be applied after turning. -/
theorem turnRight_comp {a a₂ b b₁ b₂ c c₁ c₂ d d₂ : C} (t : a ⊗ b ⟶ c ⊗ d)
    (φa : a₂ ⟶ a) (φd : d ⟶ d₂) (φb : b₁ ⟶ b₂) (φc : c₂ ⟶ c₁) (cv : 𝟙_ C ⟶ b ⊗ b₁)
    (ev : c₁ ⊗ c ⟶ 𝟙_ C) :
    turnRight (φa ▷ b ≫ t ≫ c ◁ φd) (cv ≫ b ◁ φb) (φc ▷ c ≫ ev) =
      (φc ⊗ₘ φa) ≫ turnRight t cv ev ≫ (φd ⊗ₘ φb) := by
  let G : c₂ ⊗ (a₂ ⊗ b) ⟶ d₂ :=
    c₂ ◁ φa ▷ b ⊗≫ c₂ ◁ (t ≫ c ◁ φd) ⊗≫ φc ▷ c ▷ d₂ ⊗≫ ev ▷ d₂ ⊗≫ 𝟙 d₂
  calc _ = 𝟙 _ ⊗≫ (c₂ ⊗ a₂) ◁ cv ⊗≫ ((c₂ ⊗ (a₂ ⊗ b)) ◁ φb ≫ G ▷ b₂) ⊗≫ 𝟙 _ := by
        simp only [turnRight, G]; monoidal
    _ = 𝟙 _ ⊗≫ (c₂ ⊗ a₂) ◁ cv ⊗≫ (c₂ ◁ φa ▷ b ⊗≫
          (c₂ ◁ (t ≫ c ◁ φd) ≫ φc ▷ (c ⊗ d₂)) ⊗≫ ev ▷ d₂ ⊗≫ 𝟙 d₂) ▷ b₁ ⊗≫ d₂ ◁ φb := by
        rw [whisker_exchange]; simp only [G]; monoidal
    _ = 𝟙 _ ⊗≫ ((c₂ ⊗ a₂) ◁ cv ≫ (φc ⊗ₘ φa) ▷ (b ⊗ b₁)) ⊗≫
          (c₁ ◁ t ⊗≫ ((c₁ ⊗ c) ◁ φd ≫ ev ▷ d₂) ⊗≫ 𝟙 d₂) ▷ b₁ ⊗≫ d₂ ◁ φb := by
        rw [whisker_exchange φc, tensorHom_def']; monoidal
    _ = _ := by
        rw [whisker_exchange, whisker_exchange]; simp only [turnRight, tensorHom_def]; monoidal

/-- Morphisms on the two legs that are bent in a saddle may be applied outside it. -/
theorem saddle_comp {a b b₁ b₂ c d d₁ d₂ : C} (t : a ⊗ b ⟶ c ⊗ d) {σ : d₁ ⊗ b ⟶ b ⊗ d₁}
    {σ₂ : d₂ ⊗ b ⟶ b ⊗ d₂} {φd : d₂ ⟶ d₁} (hσ : φd ▷ b ≫ σ = σ₂ ≫ b ◁ φd) (φb : b₁ ⟶ b₂)
    (cv : 𝟙_ C ⟶ b ⊗ b₁) (ev : d ⊗ d₁ ⟶ 𝟙_ C) :
    saddle t σ₂ (cv ≫ b ◁ φb) (d ◁ φd ≫ ev) = a ◁ φd ≫ saddle t σ cv ev ≫ c ◁ φb := by
  let G : a ⊗ (d₂ ⊗ b) ⟶ c :=
    a ◁ σ₂ ⊗≫ t ▷ d₂ ⊗≫ c ◁ d ◁ φd ⊗≫ c ◁ ev ⊗≫ 𝟙 c
  calc _ = 𝟙 _ ⊗≫ (a ⊗ d₂) ◁ cv ⊗≫ ((a ⊗ (d₂ ⊗ b)) ◁ φb ≫ G ▷ b₂) ⊗≫ 𝟙 _ := by
        simp only [saddle, G]; monoidal
    _ = 𝟙 _ ⊗≫ (a ⊗ d₂) ◁ cv ⊗≫ (a ◁ σ₂ ⊗≫ (t ▷ d₂ ≫ (c ⊗ d) ◁ φd) ⊗≫ c ◁ ev ⊗≫ 𝟙 c) ▷ b₁ ⊗≫
          c ◁ φb := by
        rw [whisker_exchange]; simp only [G]; monoidal
    _ = 𝟙 _ ⊗≫ (a ⊗ d₂) ◁ cv ⊗≫ (a ◁ (σ₂ ≫ b ◁ φd) ⊗≫ t ▷ d₁ ⊗≫ c ◁ ev ⊗≫ 𝟙 c) ▷ b₁ ⊗≫
          c ◁ φb := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ ((a ⊗ d₂) ◁ cv ≫ (a ◁ φd) ▷ (b ⊗ b₁)) ⊗≫
          (a ◁ σ ⊗≫ t ▷ d₁ ⊗≫ c ◁ ev ⊗≫ 𝟙 c) ▷ b₁ ⊗≫ c ◁ φb := by
        rw [← hσ]; monoidal
    _ = _ := by rw [whisker_exchange]; simp only [saddle]; monoidal

/-- Morphisms on the outer legs of a saddle turned half round may be applied outside it, when
isomorphisms on the bent legs cancel. -/
theorem saddleTurned_comp {b b₁ b₂ d d₁ d₂ c₁ c₂ a₁ a₂ : C} (t : d₁ ⊗ c₁ ⟶ b₁ ⊗ a₁)
    (i : d₂ ≅ d₁) (j : b₂ ≅ b₁) (f : c₂ ⟶ c₁) (g : a₁ ⟶ a₂) {σ : d₁ ⊗ b ⟶ b ⊗ d₁}
    {σ₂ : d₂ ⊗ b ⟶ b ⊗ d₂} (hσ : i.inv ▷ b ≫ σ₂ = σ ≫ b ◁ i.inv) (cv : 𝟙_ C ⟶ d ⊗ d₁)
    (ev : b ⊗ b₁ ⟶ 𝟙_ C) :
    saddleTurned ((i.hom ⊗ₘ f) ≫ t ≫ (j.inv ⊗ₘ g)) σ₂ (cv ≫ d ◁ i.inv) (b ◁ j.hom ≫ ev) =
      b ◁ f ≫ saddleTurned t σ cv ev ≫ d ◁ g := by
  let H : b ⟶ d ⊗ (b ⊗ d₁) := 𝟙 _ ⊗≫ cv ▷ b ⊗≫ d ◁ σ ⊗≫ 𝟙 _
  calc _ = 𝟙 _ ⊗≫ cv ▷ (b ⊗ c₂) ⊗≫ d ◁ (i.inv ▷ b ≫ σ₂) ▷ c₂ ⊗≫ (d ⊗ b) ◁ i.hom ▷ c₂ ⊗≫
          (d ⊗ (b ⊗ d₁)) ◁ f ⊗≫ (d ⊗ b) ◁ t ⊗≫ (d ⊗ (b ⊗ b₁)) ◁ g ⊗≫
          d ◁ (b ◁ (j.inv ≫ j.hom) ≫ ev) ▷ a₂ ⊗≫ 𝟙 _ := by
        rw [tensorHom_def i.hom f, tensorHom_def' j.inv g]
        simp only [saddleTurned]; monoidal
    _ = 𝟙 _ ⊗≫ cv ▷ (b ⊗ c₂) ⊗≫ d ◁ σ ▷ c₂ ⊗≫ (d ⊗ b) ◁ (i.inv ≫ i.hom) ▷ c₂ ⊗≫
          (d ⊗ (b ⊗ d₁)) ◁ f ⊗≫ (d ⊗ b) ◁ t ⊗≫ (d ⊗ (b ⊗ b₁)) ◁ g ⊗≫
          d ◁ (b ◁ (j.inv ≫ j.hom) ≫ ev) ▷ a₂ ⊗≫ 𝟙 _ := by
        rw [hσ]; monoidal
    _ = 𝟙 _ ⊗≫ (H ▷ c₂ ≫ (d ⊗ (b ⊗ d₁)) ◁ f) ⊗≫ (d ⊗ b) ◁ t ⊗≫
          d ◁ ((b ⊗ b₁) ◁ g ≫ ev ▷ a₂) ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id, Iso.inv_hom_id]; simp only [H]; monoidal
    _ = _ := by
        rw [← whisker_exchange, whisker_exchange ev]
        simp only [saddleTurned, H]; monoidal

end BookPicture

namespace BookCells

variable (N : NeutralBraiding C)

/-- A cell beside a piece of path after a morphism of its object is that morphism followed by the
cell beside it. -/
theorem rightCell_comp {A A' U V : C} (g : A ⟶ A') (φ : U ⊗ A' ⟶ V) (hA : N.mem A)
    (hA' : N.mem A') (Q : C) :
    rightCell N (U ◁ g ≫ φ) hA Q = (U ⊗ Q) ◁ g ≫ rightCell N φ hA' Q := by
  calc _ = 𝟙 _ ⊗≫ U ◁ ((N.β A hA Q).inv ≫ g ▷ Q) ⊗≫ φ ▷ Q ⊗≫ 𝟙 _ := by
        simp only [rightCell]; monoidal
    _ = _ := by rw [← N.β_inv_natural_left hA hA' g Q]; simp only [rightCell]; monoidal

/-- A flip is kept when the edges and the objects of its cells are renamed. -/
theorem flip_transfer {k : Type w} [Semiring k] [Preadditive C] [Linear k C]
    {d : k} [MonoidalPreadditive C] [MonoidalLinear k C]
    {U U' V V' V₂ V₂' W W' A A' B B' A₂ A₂' B₂ B₂' : C} {S : A₂ ⊗ B₂ ⟶ A ⊗ B}
    {F : U ⊗ A ⟶ V} {G : V ⊗ B ⟶ W} {F₂ : U ⊗ A₂ ⟶ V₂} {G₂ : V₂ ⊗ B₂ ⟶ W}
    (H : U ◁ S ≫ pairCell F G = d • pairCell F₂ G₂) (f : U' ⟶ U) (g : V' ≅ V) (g₂ : V₂' ≅ V₂)
    (k' : W ⟶ W') (φ : A' ≅ A) (ψ : B' ≅ B) (φ₂ : A₂' ≅ A₂) (ψ₂ : B₂' ≅ B₂)
    {S' : A₂' ⊗ B₂' ⟶ A' ⊗ B'} (hS : S' = (φ₂.hom ⊗ₘ ψ₂.hom) ≫ S ≫ (φ.inv ⊗ₘ ψ.inv))
    {F' : U' ⊗ A' ⟶ V'} (hF : F' = (f ⊗ₘ φ.hom) ≫ F ≫ g.inv)
    {G' : V' ⊗ B' ⟶ W'} (hG : G' = (g.hom ⊗ₘ ψ.hom) ≫ G ≫ k')
    {F₂' : U' ⊗ A₂' ⟶ V₂'} (hF₂ : F₂' = (f ⊗ₘ φ₂.hom) ≫ F₂ ≫ g₂.inv)
    {G₂' : V₂' ⊗ B₂' ⟶ W'} (hG₂ : G₂' = (g₂.hom ⊗ₘ ψ₂.hom) ≫ G₂ ≫ k') :
    U' ◁ S' ≫ pairCell F' G' = d • pairCell F₂' G₂' := by
  have e : ∀ {A A' B B' V V' : C} (F : U ⊗ A ⟶ V) (G : V ⊗ B ⟶ W) (g : V' ≅ V) (φ : A' ⟶ A)
      (ψ : B' ⟶ B), pairCell ((f ⊗ₘ φ) ≫ F ≫ g.inv) ((g.hom ⊗ₘ ψ) ≫ G ≫ k') =
        U' ◁ (φ ⊗ₘ ψ) ≫ f ▷ (A ⊗ B) ≫ pairCell F G ≫ k' := by
    intro A A' B B' V V' F G g φ ψ
    calc _ = 𝟙 _ ⊗≫ ((f ⊗ₘ φ) ≫ F ≫ (g.inv ≫ g.hom)) ▷ B' ⊗≫ V ◁ ψ ⊗≫ G ≫ k' := by
          rw [tensorHom_def g.hom ψ]; simp only [pairCell]; monoidal
      _ = 𝟙 _ ⊗≫ (((f ⊗ₘ φ) ≫ F) ▷ B' ≫ V ◁ ψ) ⊗≫ G ≫ k' := by
          rw [Iso.inv_hom_id]; monoidal
      _ = _ := by
          rw [← whisker_exchange, tensorHom_def' f φ, tensorHom_def' φ ψ]
          simp only [pairCell, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp,
            Category.assoc]
          calc _ = 𝟙 _ ⊗≫ ((U' ⊗ A') ◁ ψ ≫ (U' ◁ φ) ▷ B) ⊗≫ f ▷ A ▷ B ⊗≫
                F ▷ B ≫ G ≫ k' := by monoidal
            _ = _ := by monoidal
  rw [hS, hF, hG, hF₂, hG₂, e, e, ← MonoidalCategory.whiskerLeft_comp_assoc]
  simp only [Category.assoc, tensorHom_comp_tensorHom, Iso.inv_hom_id, id_tensorHom_id,
    Category.comp_id]
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, whisker_exchange_assoc, reassoc_of% H]
  simp [Linear.comp_smul]

variable [RightRigidCategory C]

/-- The coevaluation of the colour of a triangle, on its right. -/
theorem coevaluation_colour [PivotalCategoryB C] (e a b : C) :
    η_ (triangle (eᘁ : C) a b) ((triangle (eᘁ : C) a b)ᘁ : C) =
      coevThreeRight (η_ (eᘁ : C) ((eᘁ : C)ᘁ : C)) (η_ a (aᘁ : C)) (η_ b (bᘁ : C)) ≫
        triangle (eᘁ : C) a b ◁ (triangleDualIso (eᘁ : C) a b).inv := by
  rw [coevaluation_triangle]; rfl

/-- The evaluation of the colour of a triangle. -/
theorem evaluation_colour (e a b : C) :
    ε_ (triangle (eᘁ : C) a b) ((triangle (eᘁ : C) a b)ᘁ : C) =
      (triangleDualIso (eᘁ : C) a b).hom ▷ triangle (eᘁ : C) a b ≫
        evThree (ε_ (eᘁ : C) ((eᘁ : C)ᘁ : C)) (ε_ a (aᘁ : C)) (ε_ b (bᘁ : C)) :=
  evaluation_triangle _ a b

variable [PivotalCategoryB C]

/-- The left-duality evaluation of the colour of a triangle. -/
theorem leftEv_colour (e a b : C) :
    leftEv (triangle (eᘁ : C) a b) = triangle (eᘁ : C) a b ◁ (triangleDualIso (eᘁ : C) a b).hom ≫
      evThreeRight (leftEv (eᘁ : C)) (leftEv a) (leftEv b) :=
  leftDualPairing_evaluation_triangle _ a b

/-- An edge turned down by the coevaluation of its dual and up again is renamed. -/
theorem leftEv_rightDual_snake (x : C) :
    (𝟙 x ⊗≫ x ◁ η_ (xᘁ : C) ((xᘁ : C)ᘁ : C) ⊗≫ leftEv x ▷ ((xᘁ : C)ᘁ : C) ⊗≫
      𝟙 ((xᘁ : C)ᘁ : C)) = (pivotalIso x).hom := by
  change (𝟙 x ⊗≫ x ◁ η_ (xᘁ : C) ((xᘁ : C)ᘁ : C) ⊗≫
      @ExactPairing.evaluation C _ _ (xᘁ : C) x (leftDualPairing x) ▷ ((xᘁ : C)ᘁ : C) ⊗≫
      𝟙 ((xᘁ : C)ᘁ : C)) = _
  rw [PivotalCategoryB.leftDualPairing_evaluation]
  calc _ = 𝟙 _ ⊗≫ (x ◁ η_ (xᘁ : C) ((xᘁ : C)ᘁ : C) ≫
        (pivotalIso x).hom ▷ ((xᘁ : C) ⊗ ((xᘁ : C)ᘁ : C))) ⊗≫
        ε_ (xᘁ : C) ((xᘁ : C)ᘁ : C) ▷ ((xᘁ : C)ᘁ : C) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (pivotalIso x).hom ⊗≫ (((xᘁ : C)ᘁ : C) ◁ η_ (xᘁ : C) ((xᘁ : C)ᘁ : C) ⊗≫
        ε_ (xᘁ : C) ((xᘁ : C)ᘁ : C) ▷ ((xᘁ : C)ᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

/-- The renamed long edge turned down again. -/
theorem rise_name_snake (x : C) :
    (𝟙 x ⊗≫ x ◁ η_ (xᘁ : C) ((xᘁ : C)ᘁ : C) ⊗≫ leftEv x ▷ ((xᘁ : C)ᘁ : C) ⊗≫
      (pivotalIso x).inv) = 𝟙 x := by
  calc _ = (𝟙 x ⊗≫ x ◁ η_ (xᘁ : C) ((xᘁ : C)ᘁ : C) ⊗≫ leftEv x ▷ ((xᘁ : C)ᘁ : C) ⊗≫
      𝟙 ((xᘁ : C)ᘁ : C)) ≫ (pivotalIso x).inv := by monoidal
    _ = _ := by rw [leftEv_rightDual_snake, Iso.hom_inv_id]

/-- An inserted edge evaluated against the name of the long edge. -/
theorem coevaluation_name_snake (x : C) :
    (𝟙 ((xᘁ : C)ᘁ : C) ⊗≫ η_ x (xᘁ : C) ▷ ((xᘁ : C)ᘁ : C) ⊗≫ x ◁ leftEv (xᘁ : C) ⊗≫ 𝟙 x) =
      (pivotalIso x).inv := by
  change (𝟙 ((xᘁ : C)ᘁ : C) ⊗≫ η_ x (xᘁ : C) ▷ ((xᘁ : C)ᘁ : C) ⊗≫
    x ◁ @ExactPairing.evaluation C _ _ ((xᘁ : C)ᘁ : C) (xᘁ : C) (leftDualPairing (xᘁ : C)) ⊗≫
    𝟙 x) = _
  rw [PivotalCategoryB.leftDualPairing_rightDual_evaluation]
  calc _ = 𝟙 _ ⊗≫ (η_ x (xᘁ : C) ▷ ((xᘁ : C)ᘁ : C) ≫
        (x ⊗ (xᘁ : C)) ◁ (pivotalIso x).inv) ⊗≫ x ◁ ε_ x (xᘁ : C) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (pivotalIso x).inv ⊗≫ (η_ x (xᘁ : C) ▷ x ⊗≫ x ◁ ε_ x (xᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- A dual pair and the left-duality evaluation straighten. -/
theorem cvLeft_snake (x : C) :
    (𝟙 (xᘁ : C) ⊗≫ @ExactPairing.coevaluation C _ _ (xᘁ : C) x (leftDualPairing x) ▷ (xᘁ : C) ⊗≫
      (xᘁ : C) ◁ leftEv x ⊗≫ 𝟙 (xᘁ : C)) = 𝟙 (xᘁ : C) := by
  let p := leftDualPairing x
  calc _ = 𝟙 _ ⊗≫ (@ExactPairing.coevaluation C _ _ (xᘁ : C) x p ▷ (xᘁ : C) ⊗≫
        (xᘁ : C) ◁ @ExactPairing.evaluation C _ _ (xᘁ : C) x p) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [@ExactPairing.evaluation_coevaluation'' C _ _ _ _ p]; monoidal

/-- An edge and its dual turned by the coevaluation of the dual, then closed, are evaluated. -/
theorem rightDual_zigzag (x : C) :
    (𝟙 ((xᘁ : C) ⊗ x) ⊗≫ ((xᘁ : C) ⊗ x) ◁ η_ (xᘁ : C) ((xᘁ : C)ᘁ : C) ⊗≫
      (xᘁ : C) ◁ leftEv x ▷ ((xᘁ : C)ᘁ : C) ⊗≫ leftEv (xᘁ : C)) =
      ε_ x (xᘁ : C) := by
  calc _ = (xᘁ : C) ◁ (𝟙 x ⊗≫ x ◁ η_ (xᘁ : C) ((xᘁ : C)ᘁ : C) ⊗≫
      leftEv x ▷ ((xᘁ : C)ᘁ : C) ⊗≫ 𝟙 ((xᘁ : C)ᘁ : C)) ≫ leftEv (xᘁ : C) := by monoidal
    _ = (xᘁ : C) ◁ (pivotalIso x).hom ≫ (xᘁ : C) ◁ (pivotalIso x).inv ≫
        ε_ x (xᘁ : C) := by
      rw [leftEv_rightDual_snake]
      exact congrArg _ (PivotalCategoryB.leftDualPairing_rightDual_evaluation x)
    _ = _ := by simp

/-- An edge and its dual turned by the coevaluation of the dual, then evaluated, are closed. -/
theorem leftEv_zigzag (x : C) :
    (𝟙 (x ⊗ (xᘁ : C)) ⊗≫ x ◁ η_ (xᘁ : C) ((xᘁ : C)ᘁ : C) ▷ (xᘁ : C) ⊗≫
      leftEv x ▷ (((xᘁ : C)ᘁ : C) ⊗ (xᘁ : C)) ⊗≫ ε_ (xᘁ : C) ((xᘁ : C)ᘁ : C)) =
      leftEv x := by
  calc _ = (𝟙 x ⊗≫ x ◁ η_ (xᘁ : C) ((xᘁ : C)ᘁ : C) ⊗≫
      leftEv x ▷ ((xᘁ : C)ᘁ : C) ⊗≫ 𝟙 ((xᘁ : C)ᘁ : C)) ▷ (xᘁ : C) ≫
      ε_ (xᘁ : C) ((xᘁ : C)ᘁ : C) := by monoidal
    _ = _ := by rw [leftEv_rightDual_snake]; rfl

omit [PivotalCategoryB C] in
/-- A coevaluation and an evaluation straighten a dual. -/
theorem dual_snake (x : C) :
    (𝟙 (xᘁ : C) ⊗≫ (xᘁ : C) ◁ η_ x (xᘁ : C) ⊗≫ ε_ x (xᘁ : C) ▷ (xᘁ : C) ⊗≫ 𝟙 (xᘁ : C)) =
      𝟙 (xᘁ : C) := by
  calc _ = 𝟙 _ ⊗≫ ((xᘁ : C) ◁ η_ x (xᘁ : C) ⊗≫ ε_ x (xᘁ : C) ▷ (xᘁ : C)) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal

omit [PivotalCategoryB C] in
/-- A coevaluation and an evaluation straighten an edge. -/
theorem edge_snake (x : C) :
    (𝟙 x ⊗≫ η_ x (xᘁ : C) ▷ x ⊗≫ x ◁ ε_ x (xᘁ : C) ⊗≫ 𝟙 x) = 𝟙 x := by
  calc _ = 𝟙 _ ⊗≫ (η_ x (xᘁ : C) ▷ x ⊗≫ x ◁ ε_ x (xᘁ : C)) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- The two turns of an edge with its own dual pairings are inverse, in a spherical category with
non-degenerate traces. -/
theorem turnIn_comp_turnOut_self [IsSpherical C] [Preadditive C] [MonoidalPreadditive C]
    (hnd : IsNonDegenerate C) (x B : C) (hV : N.mem (x ⊗ B)) (hB : N.mem (B ⊗ x))
    (hW : N.mem (B ⊗ ((xᘁ : C)ᘁ : C))) :
    N.turnIn (η_ x (xᘁ : C)) (leftEv x) B hB ≫ N.turnOut (η_ x (xᘁ : C)) (leftEv x) B hB =
      𝟙 (x ⊗ B) := by
  let i := (pivotalIso x).hom
  let j := (pivotalIso x).inv
  let W : C := B ⊗ ((xᘁ : C)ᘁ : C)
  have eIn : N.turnIn (η_ x (xᘁ : C) ≫ i ▷ (xᘁ : C)) (leftEv x) B hW =
      N.turnIn (η_ x (xᘁ : C)) (leftEv x) B hB ≫ B ◁ i := by
    calc _ = 𝟙 _ ⊗≫ (x ⊗ B) ◁ η_ x (xᘁ : C) ⊗≫
          (x ◁ (B ◁ i) ≫ (N.β W hW x).inv) ▷ (xᘁ : C) ⊗≫ W ◁ leftEv x ⊗≫ 𝟙 _ := by
          simp only [turnIn, W, i]; monoidal
      _ = 𝟙 _ ⊗≫ (x ⊗ B) ◁ η_ x (xᘁ : C) ⊗≫ (N.β (B ⊗ x) hB x).inv ▷ (xᘁ : C) ⊗≫
          ((B ◁ i) ▷ (x ⊗ (xᘁ : C)) ≫ W ◁ leftEv x) ⊗≫ 𝟙 _ := by
          rw [N.β_inv_natural_left hB hW (B ◁ i) x]; monoidal
      _ = _ := by rw [← whisker_exchange]; simp only [turnIn, W, i]; monoidal
  have eOut : N.turnOut (η_ x (xᘁ : C)) (j ▷ (xᘁ : C) ≫ leftEv x) B hW =
      B ◁ j ≫ N.turnOut (η_ x (xᘁ : C)) (leftEv x) B hB := by
    calc _ = 𝟙 _ ⊗≫ W ◁ η_ x (xᘁ : C) ⊗≫
          ((N.β W hW x).hom ≫ x ◁ (B ◁ j)) ▷ (xᘁ : C) ⊗≫ (x ⊗ B) ◁ leftEv x ⊗≫ 𝟙 _ := by
          simp only [turnOut, W, j]; monoidal
      _ = 𝟙 _ ⊗≫ (W ◁ η_ x (xᘁ : C) ≫ (B ◁ j) ▷ (x ⊗ (xᘁ : C))) ⊗≫
          (N.β (B ⊗ x) hB x).hom ▷ (xᘁ : C) ⊗≫ (x ⊗ B) ◁ leftEv x ⊗≫ 𝟙 _ := by
          rw [← N.natural_left hW hB (B ◁ j) x]; monoidal
      _ = _ := by rw [whisker_exchange]; simp only [turnOut, W, j]; monoidal
  have eEv : j ▷ (xᘁ : C) ≫ leftEv x = ε_ (xᘁ : C) ((xᘁ : C)ᘁ : C) := by
    refine (congrArg (j ▷ (xᘁ : C) ≫ ·) (PivotalCategoryB.leftDualPairing_evaluation x)).trans ?_
    simp [j]
  have e := N.turnIn_comp_turnOut hnd x B hV hW
  rw [PivotalCategoryB.leftDualPairing_rightDual_coevaluation] at e
  change N.turnIn _ (leftEv x) B hW ≫ _ = _ at e
  rw [eIn, ← eEv, eOut, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc] at e
  simpa [i, j] using e

/-- An opening before an edge, with the pairings of the edges. -/
theorem before_openEdge (e a b c : C) (h' : N.mem ((triangle (eᘁ : C) a b)ᘁ : C))
    (hP : N.mem (((bᘁ : C) ⊗ (aᘁ : C)) ⊗ ((eᘁ : C)ᘁ : C))) :
    before N (openEdge N e a b h') h' [c] =
      ((whiskerLeftIso a (ρ_ c)).hom ⊗ₘ (triangleDualIso (eᘁ : C) a b).hom) ≫
        openCell N (leftEv a) (pivotalIso e).inv (leftEv b) (η_ b (bᘁ : C)) hP ≫
        e ◁ ((bᘁ : C) ◁ (ρ_ c).inv) := by
  let T' : C := (triangle (eᘁ : C) a b)ᘁ
  let ψ := (triangleDualIso (eᘁ : C) a b).hom
  let R := riseCell (leftEv a) (leftEv b) (pivotalIso e).inv
  let m : a ⟶ (a ⊗ b) ⊗ (bᘁ : C) :=
    (ρ_ a).inv ≫ a ◁ η_ b (bᘁ : C) ≫ (α_ a b (bᘁ : C)).inv
  calc _ = (a ◁ (ρ_ c).hom) ▷ T' ≫
        rightCell N (m ▷ T' ≫ rightCell N ((a ⊗ b) ◁ ψ ≫ R) h' (bᘁ : C)) h' c ≫
        (α_ e (bᘁ : C) c).hom ≫ e ◁ ((bᘁ : C) ◁ (ρ_ c).inv) := by
        simp only [before, openEdge, riseEdge, rightCell, path, List.cons_append,
          List.nil_append, appIso_cons_hom, appIso_cons_inv, appIso_nil_hom, appIso_nil_inv,
          β_inv_tensor_right, β_inv_unit, m, T', ψ, R]
        monoidal
    _ = _ := by
        rw [rightCell_comp N ψ R h' hP, ← whisker_exchange_assoc,
          rightCell_comp N ψ _ h' hP]
        simp only [openCell, m, ψ, R, T', whiskerLeftIso_hom, tensorHom_def, Category.assoc]

/-- A bend behind an edge, with the pairings of the edges. -/
theorem behind_bendEdge (q e a b : C) :
    behind [q] (bendEdge e a b) =
      ((whiskerLeftIso q (ρ_ b)).hom ⊗ₘ (triangleDualIso (eᘁ : C) a b).hom) ≫
        leftCell (bendCell (leftEv a)
          (@ExactPairing.coevaluation C _ _ (aᘁ : C) a (leftDualPairing a)) (leftEv b)
          (pivotalIso e).inv) q ≫
        q ◁ ((aᘁ : C) ◁ (ρ_ e).inv) := by
  let T' : C := (triangle (eᘁ : C) a b)ᘁ
  let ψ := (triangleDualIso (eᘁ : C) a b).hom
  let cl := @ExactPairing.coevaluation C _ _ (aᘁ : C) a (leftDualPairing a)
  change (leftCell (bendEdge e a b) q : (q ⊗ path [b]) ⊗ T' ⟶ q ⊗ path [(aᘁ : C), e]) = _
  calc _ = 𝟙 _ ⊗≫ q ◁ (cl ▷ (path [b] ⊗ T') ≫
        ((aᘁ : C) ⊗ a) ◁ ((ρ_ b).hom ⊗ₘ ψ)) ⊗≫
        q ◁ (aᘁ : C) ◁ riseCell (leftEv a) (leftEv b) (pivotalIso e).inv ⊗≫
        q ◁ ((aᘁ : C) ◁ (ρ_ e).inv) := by
        simp only [leftCell, bendEdge, riseEdge, path, T', ψ, cl]
        monoidal
    _ = _ := by
        rw [← whisker_exchange]
        simp only [leftCell, bendCell, path, T', ψ, cl, whiskerLeftIso_hom]
        monoidal

/-- A closing behind an edge, with the pairings of the edges. -/
theorem behind_closeEdge (q e a b : C) :
    behind [q] (closeEdge e a b) =
      (q ◁ ((aᘁ : C) ◁ (ρ_ e).hom)) ▷ triangle (eᘁ : C) a b ≫
        leftCell (closeCell (ε_ a (aᘁ : C)) (leftEv e)) q ≫ (whiskerLeftIso q (ρ_ b)).inv := by
  change (leftCell (closeEdge e a b) q :
    (q ⊗ path [(aᘁ : C), e]) ⊗ triangle (eᘁ : C) a b ⟶ q ⊗ path [b]) = _
  calc _ = 𝟙 _ ⊗≫ q ◁ (aᘁ : C) ◁ ((ρ_ e).hom ▷ triangle (eᘁ : C) a b ≫
        fallCell (leftEv e) (a ⊗ b)) ⊗≫
        (q ◁ (((aᘁ : C) ⊗ a) ◁ (ρ_ b).inv ≫ ε_ a (aᘁ : C) ▷ path [b])) ⊗≫ 𝟙 _ := by
        simp only [leftCell, closeEdge, fallEdge, behind, path]
        monoidal
    _ = _ := by
        rw [whisker_exchange]
        simp only [leftCell, closeCell, path, whiskerLeftIso_inv]
        monoidal

/-- A shutting before an edge, with the pairings of the edges. -/
theorem before_shutEdge (e a b c : C) (h : N.mem (triangle (eᘁ : C) a b)) :
    before N (shutEdge N e a b h) h [c] =
      (e ◁ ((bᘁ : C) ◁ (ρ_ c).hom)) ▷ triangle (eᘁ : C) a b ≫
        shutCell N (leftEv e) (leftEv b) h ≫ (whiskerLeftIso a (ρ_ c)).inv := by
  simp only [before, shutEdge, shutCell, fallEdge, rightCell, path, List.cons_append,
    List.nil_append, appIso_cons_hom, appIso_cons_inv, appIso_nil_hom, appIso_nil_inv,
    β_inv_tensor_right, β_inv_unit, whiskerLeftIso_inv]
  monoidal

variable (x01 x02 x03 x12 x13 x23 : C)
  {k : Type w} [Semiring k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {d : k}
  (h : N.mem (triangle (x02ᘁ : C) x01 x12)) (h' : N.mem ((triangle (x02ᘁ : C) x01 x12)ᘁ : C))
  (h1 : N.mem (𝟙_ C)) (hP : N.mem (((x12ᘁ : C) ⊗ (x01ᘁ : C)) ⊗ ((x02ᘁ : C)ᘁ : C)))

include h1 hP in
/-- **The saddle of a positive coupon with colours**: it carries the fall of `023` and a bend to
the fall of `013` and an opening, times the loop of `23`. -/
theorem colour_saddle (hd : η_ x23 (x23ᘁ : C) ≫ leftEv x23 = d • 𝟙 (𝟙_ C)) :
    path [x03] ◁ BookPicture.saddle
        (N.tetra (x03ᘁ : C) x01 x12 x23 (leftEv x13) (η_ x02 (x02ᘁ : C)) h)
        (N.β ((triangle (x02ᘁ : C) x01 x12)ᘁ : C) h' (triangle (x13ᘁ : C) x12 x23)).hom
        (η_ (triangle (x13ᘁ : C) x12 x23) ((triangle (x13ᘁ : C) x12 x23)ᘁ : C))
        (leftEv (triangle (x02ᘁ : C) x01 x12)) ≫
      pairCell (fallEdge x03 x02 x23) (behind [x02] (bendEdge x13 x12 x23)) =
    d • pairCell (fallEdge x03 x01 x13)
      (before N (openEdge N x02 x01 x12 h') h' [x13]) := by
  refine flip_transfer
    (saddle_tetra N (leftEv x01) (leftEv x12) (η_ x12 (x12ᘁ : C))
      (@ExactPairing.coevaluation C _ _ (x12ᘁ : C) x12 (leftDualPairing x12)) (leftEv x23)
      (η_ x23 (x23ᘁ : C)) (leftEv x03) (η_ x02 (x02ᘁ : C)) (leftEv (x02ᘁ : C))
      (pivotalIso x02).inv (leftEv x13) (η_ (x13ᘁ : C) ((x13ᘁ : C)ᘁ : C)) (pivotalIso x13).inv
      (coevaluation_name_snake x02) (cvLeft_snake x12) (rise_name_snake x13) h1 h hP hd)
    (ρ_ x03).hom (whiskerLeftIso x02 (ρ_ x23)) (whiskerLeftIso x01 (ρ_ x13))
    (x02 ◁ ((x12ᘁ : C) ◁ (ρ_ x13).inv)) (Iso.refl _)
    (triangleDualIso (x13ᘁ : C) x12 x23)
    (Iso.refl _) (triangleDualIso (x02ᘁ : C) x01 x12) ?_
    (by rw [Iso.refl_hom, tensorHom_id]; rfl) (behind_bendEdge x02 x13 x12 x23)
    (by rw [Iso.refl_hom, tensorHom_id]; rfl)
    (before_openEdge N x02 x01 x12 x13 h' hP)
  simp only [Iso.refl_hom, Iso.refl_inv, id_tensorHom]
  rw [coevaluation_colour, leftEv_colour]
  exact BookPicture.saddle_comp _ (N.natural_left h' hP _ _) _ _ _

include h1 hP in
/-- **The saddle of a negative coupon with colours**: it carries the fall of `013` and an opening
to the fall of `023` and a bend, times the loop of `01`. -/
theorem colour_saddleNeg [IsSpherical C] (hnd : IsNonDegenerate C)
    (hE : N.mem ((x12ᘁ : C) ⊗ x12))
    (hR : N.mem ((x12ᘁ : C) ⊗ ((x01ᘁ : C) ⊗ ((x02ᘁ : C)ᘁ : C))))
    (hQ : N.mem (((x01ᘁ : C) ⊗ ((x02ᘁ : C)ᘁ : C)) ⊗ (x12ᘁ : C)))
    (hd : η_ x01 (x01ᘁ : C) ≫ leftEv x01 = d • 𝟙 (𝟙_ C)) :
    path [x03] ◁ BookPicture.saddle
        (N.tetraNeg (x03ᘁ : C) x01 x12 x23 (leftEv x02) (η_ x13 (x13ᘁ : C)) h)
        (N.β (triangle (x02ᘁ : C) x01 x12) h ((triangle (x13ᘁ : C) x12 x23)ᘁ : C)).inv
        (η_ (triangle (x02ᘁ : C) x01 x12) ((triangle (x02ᘁ : C) x01 x12)ᘁ : C))
        (leftEv (triangle (x13ᘁ : C) x12 x23)) ≫
      pairCell (fallEdge x03 x01 x13) (before N (openEdge N x02 x01 x12 h') h' [x13]) =
    d • pairCell (fallEdge x03 x02 x23) (behind [x02] (bendEdge x13 x12 x23)) := by
  have z12 : (𝟙 x12 ⊗≫ η_ x12 (x12ᘁ : C) ▷ x12 ⊗≫ x12 ◁ ε_ x12 (x12ᘁ : C) ⊗≫ 𝟙 x12) = 𝟙 x12 := by
    calc _ = 𝟙 _ ⊗≫ (η_ x12 (x12ᘁ : C) ▷ x12 ⊗≫ x12 ◁ ε_ x12 (x12ᘁ : C)) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal
  refine flip_transfer
    (saddle_tetraNeg N h1 (leftEv x01) (η_ x01 (x01ᘁ : C)) (leftEv x02)
      (η_ (x02ᘁ : C) ((x02ᘁ : C)ᘁ : C)) (pivotalIso x02).inv (leftEv x12) (ε_ x12 (x12ᘁ : C))
      (η_ x12 (x12ᘁ : C))
      (@ExactPairing.coevaluation C _ _ (x12ᘁ : C) x12 (leftDualPairing x12)) (leftEv x23)
      (leftEv x03) (η_ x13 (x13ᘁ : C)) (leftEv (x13ᘁ : C)) (pivotalIso x13).inv
      (rise_name_snake x02) (coevaluation_name_snake x13) z12 (cvLeft_snake x12) hE
      (swingEval_eq N hnd h1 x12 hE) hR hQ h hP hd)
    (ρ_ x03).hom (whiskerLeftIso x01 (ρ_ x13)) (whiskerLeftIso x02 (ρ_ x23))
    (x02 ◁ ((x12ᘁ : C) ◁ (ρ_ x13).inv)) (Iso.refl _)
    (triangleDualIso (x02ᘁ : C) x01 x12)
    (Iso.refl _) (triangleDualIso (x13ᘁ : C) x12 x23) ?_
    (by rw [Iso.refl_hom, tensorHom_id]; rfl)
    (before_openEdge N x02 x01 x12 x13 h' hP)
    (by rw [Iso.refl_hom, tensorHom_id]; rfl)
    (behind_bendEdge x02 x13 x12 x23)
  simp only [Iso.refl_hom, Iso.refl_inv, id_tensorHom]
  rw [coevaluation_colour, leftEv_colour]
  exact BookPicture.saddle_comp _ (N.β_inv_natural_right _ h _) _ _ _

include h1 hP in
/-- **The saddle of a positive coupon with colours, turned half round**: it carries a shutting
and the rise of `013` to a closing and the rise of `023`, times the loop of `01`. -/
theorem colour_saddleTurned [IsSpherical C] (hnd : IsNonDegenerate C)
    (hV : N.mem (x12 ⊗ ((x02ᘁ : C) ⊗ x01))) (hB : N.mem (((x02ᘁ : C) ⊗ x01) ⊗ x12))
    (hW : N.mem (((x02ᘁ : C) ⊗ x01) ⊗ ((x12ᘁ : C)ᘁ : C)))
    (hd : η_ x01 (x01ᘁ : C) ≫ leftEv x01 = d • 𝟙 (𝟙_ C)) :
    path [x02, (x12ᘁ : C), x13] ◁ BookPicture.saddleTurned
        (BookPicture.turnRight (BookPicture.turnRight
            (N.tetra (x03ᘁ : C) x01 x12 x23 (leftEv x13) (η_ x02 (x02ᘁ : C)) h)
            (η_ (triangle (x13ᘁ : C) x12 x23) ((triangle (x13ᘁ : C) x12 x23)ᘁ : C))
            (ε_ (triangle (x03ᘁ : C) x02 x23) ((triangle (x03ᘁ : C) x02 x23)ᘁ : C)))
          (η_ (triangle (x03ᘁ : C) x01 x13) ((triangle (x03ᘁ : C) x01 x13)ᘁ : C))
          (ε_ (triangle (x02ᘁ : C) x01 x12) ((triangle (x02ᘁ : C) x01 x12)ᘁ : C)))
        (N.β ((triangle (x02ᘁ : C) x01 x12)ᘁ : C) h' (triangle (x13ᘁ : C) x12 x23)).hom
        (η_ (triangle (x02ᘁ : C) x01 x12) ((triangle (x02ᘁ : C) x01 x12)ᘁ : C))
        (leftEv (triangle (x13ᘁ : C) x12 x23)) ≫
      pairCell (before N (shutEdge N x02 x01 x12 h) h [x13]) (riseEdge x03 x01 x13) =
    d • pairCell (behind [x02] (closeEdge x13 x12 x23)) (riseEdge x03 x02 x23) := by
  refine flip_transfer
    (saddleTurned_tetra N (leftEv x01) (ε_ x01 (x01ᘁ : C)) (η_ x01 (x01ᘁ : C))
      (leftEv x02) (ε_ x02 (x02ᘁ : C)) (η_ x02 (x02ᘁ : C)) (η_ (x02ᘁ : C) ((x02ᘁ : C)ᘁ : C))
      (ε_ (x02ᘁ : C) ((x02ᘁ : C)ᘁ : C)) (leftEv x12) (ε_ x12 (x12ᘁ : C)) (η_ x12 (x12ᘁ : C))
      (leftEv x23) (ε_ x23 (x23ᘁ : C)) (η_ x23 (x23ᘁ : C))
      (ε_ (x03ᘁ : C) ((x03ᘁ : C)ᘁ : C)) (η_ (x03ᘁ : C) ((x03ᘁ : C)ᘁ : C)) (pivotalIso x03).inv
      (leftEv x13) (ε_ x13 (x13ᘁ : C)) (η_ x13 (x13ᘁ : C)) (η_ (x13ᘁ : C) ((x13ᘁ : C)ᘁ : C))
      (leftEv (x13ᘁ : C)) (pivotalIso x13).inv
      (edge_snake x01) (edge_snake (x02ᘁ : C)) (dual_snake x02) (edge_snake x12) (dual_snake x12)
      (dual_snake x23) (dual_snake (x03ᘁ : C)) (rise_name_snake x13) (dual_snake x13)
      (PivotalCategoryB.leftDualPairing_rightDual_evaluation x13).symm h1 h hP hB
      (turnIn_comp_turnOut_self N hnd x12 _ hV hB hW) hd)
    (x02 ◁ ((x12ᘁ : C) ◁ (ρ_ x13).hom)) (whiskerLeftIso x01 (ρ_ x13))
    (whiskerLeftIso x02 (ρ_ x23)) (ρ_ x03).inv (Iso.refl _)
    (triangleDualIso (x03ᘁ : C) x01 x13)
    (Iso.refl _) (triangleDualIso (x03ᘁ : C) x02 x23) ?_
    (by rw [Iso.refl_hom, tensorHom_id]; exact before_shutEdge N x02 x01 x12 x13 h) rfl
    (by rw [Iso.refl_hom, tensorHom_id]; exact behind_closeEdge x02 x13 x12 x23) rfl
  simp only [Iso.refl_hom, Iso.refl_inv, id_tensorHom]
  rw [coevaluation_colour, coevaluation_colour, coevaluation_colour, evaluation_colour,
    evaluation_colour, leftEv_colour]
  have e := BookPicture.turnRight_comp
    (N.tetra (x03ᘁ : C) x01 x12 x23 (leftEv x13) (η_ x02 (x02ᘁ : C)) h) (𝟙 _) (𝟙 _)
    (triangleDualIso (x13ᘁ : C) x12 x23).inv (triangleDualIso (x03ᘁ : C) x02 x23).hom
    (coevThreeRight (η_ (x13ᘁ : C) ((x13ᘁ : C)ᘁ : C)) (η_ x12 (x12ᘁ : C)) (η_ x23 (x23ᘁ : C)))
    (evThree (ε_ (x03ᘁ : C) ((x03ᘁ : C)ᘁ : C)) (ε_ x02 (x02ᘁ : C)) (ε_ x23 (x23ᘁ : C)))
  simp only [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    Category.comp_id, tensorHom_id, id_tensorHom] at e
  rw [e, BookPicture.turnRight_comp]
  exact BookPicture.saddleTurned_comp _ _ _ _ _ (N.natural_left hP h' _ _) _ _

include h1 hP in
/-- **The saddle of a negative coupon with colours, turned half round**: it carries the sweep of
`123` and `023` backwards to that of `012` and `013` backwards, times the loop of `23`. -/
theorem colour_saddleTurnedNeg (hd : η_ x23 (x23ᘁ : C) ≫ leftEv x23 = d • 𝟙 (𝟙_ C)) :
    path [x02, (x12ᘁ : C), x13] ◁ BookPicture.saddleTurned
        (BookPicture.turnRight (BookPicture.turnRight
            (N.tetraNeg (x03ᘁ : C) x01 x12 x23 (leftEv x02) (η_ x13 (x13ᘁ : C)) h)
            (η_ (triangle (x02ᘁ : C) x01 x12) ((triangle (x02ᘁ : C) x01 x12)ᘁ : C))
            (ε_ (triangle (x03ᘁ : C) x01 x13) ((triangle (x03ᘁ : C) x01 x13)ᘁ : C)))
          (η_ (triangle (x03ᘁ : C) x02 x23) ((triangle (x03ᘁ : C) x02 x23)ᘁ : C))
          (ε_ (triangle (x13ᘁ : C) x12 x23) ((triangle (x13ᘁ : C) x12 x23)ᘁ : C)))
        (N.β (triangle (x02ᘁ : C) x01 x12) h ((triangle (x13ᘁ : C) x12 x23)ᘁ : C)).inv
        (η_ (triangle (x13ᘁ : C) x12 x23) ((triangle (x13ᘁ : C) x12 x23)ᘁ : C))
        (leftEv (triangle (x02ᘁ : C) x01 x12)) ≫
      pairCell (behind [x02] (closeEdge x13 x12 x23)) (riseEdge x03 x02 x23) =
    d • pairCell (before N (shutEdge N x02 x01 x12 h) h [x13]) (riseEdge x03 x01 x13) := by
  refine flip_transfer
    (saddleTurned_tetraNeg N h1 (leftEv x01) (ε_ x01 (x01ᘁ : C)) (η_ x01 (x01ᘁ : C))
      (leftEv x02) (ε_ x02 (x02ᘁ : C)) (η_ x02 (x02ᘁ : C)) (η_ (x02ᘁ : C) ((x02ᘁ : C)ᘁ : C))
      (leftEv (x02ᘁ : C)) (leftEv x12) (ε_ x12 (x12ᘁ : C)) (η_ x12 (x12ᘁ : C))
      (leftEv x23) (ε_ x23 (x23ᘁ : C)) (η_ x23 (x23ᘁ : C)) (pivotalIso x03).inv
      (ε_ (x03ᘁ : C) ((x03ᘁ : C)ᘁ : C)) (η_ (x03ᘁ : C) ((x03ᘁ : C)ᘁ : C))
      (leftEv x13) (ε_ x13 (x13ᘁ : C)) (η_ x13 (x13ᘁ : C)) (η_ (x13ᘁ : C) ((x13ᘁ : C)ᘁ : C))
      (ε_ (x13ᘁ : C) ((x13ᘁ : C)ᘁ : C))
      (dual_snake x01) (dual_snake x02) (rightDual_zigzag x02) (dual_snake x12) (dual_snake x23)
      (dual_snake (x03ᘁ : C)) (dual_snake x13) (leftEv_zigzag x13) h hP hd)
    (x02 ◁ ((x12ᘁ : C) ◁ (ρ_ x13).hom)) (whiskerLeftIso x02 (ρ_ x23))
    (whiskerLeftIso x01 (ρ_ x13)) (ρ_ x03).inv (Iso.refl _)
    (triangleDualIso (x03ᘁ : C) x02 x23)
    (Iso.refl _) (triangleDualIso (x03ᘁ : C) x01 x13) ?_
    (by rw [Iso.refl_hom, tensorHom_id]; exact behind_closeEdge x02 x13 x12 x23) rfl
    (by rw [Iso.refl_hom, tensorHom_id]; exact before_shutEdge N x02 x01 x12 x13 h) rfl
  simp only [Iso.refl_hom, Iso.refl_inv, id_tensorHom]
  rw [coevaluation_colour, coevaluation_colour, coevaluation_colour, evaluation_colour,
    evaluation_colour, leftEv_colour]
  have e := BookPicture.turnRight_comp
    (N.tetraNeg (x03ᘁ : C) x01 x12 x23 (leftEv x02) (η_ x13 (x13ᘁ : C)) h) (𝟙 _) (𝟙 _)
    (triangleDualIso (x02ᘁ : C) x01 x12).inv (triangleDualIso (x03ᘁ : C) x01 x13).hom
    (coevThreeRight (η_ (x02ᘁ : C) ((x02ᘁ : C)ᘁ : C)) (η_ x01 (x01ᘁ : C)) (η_ x12 (x12ᘁ : C)))
    (evThree (ε_ (x03ᘁ : C) ((x03ᘁ : C)ᘁ : C)) (ε_ x01 (x01ᘁ : C)) (ε_ x13 (x13ᘁ : C)))
  simp only [id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    Category.comp_id, tensorHom_id, id_tensorHom] at e
  rw [e, BookPicture.turnRight_comp]
  exact BookPicture.saddleTurned_comp _ _ _ _ _ (N.β_inv_natural_right _ h _) _ _

end BookCells

end DefectTQFT

end
