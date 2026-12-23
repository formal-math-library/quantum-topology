/-
The counit laws of a label over the pair.
-/
import Canon.Lemmas.DefectTQFT.Walls.Labels.Counit

/-!
# Counit laws over the pair

* `DefectTQFT.Walls.comul_labelCounit_pairUnitAct`,
  `DefectTQFT.Walls.comul_labelCounit_actPairUnit`: the spread counit is a counit for the
  comultiplication.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory
open TensorCat (FrobeniusAlgebraOver)

namespace DefectTQFT.Walls

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E] {A B : E}

/-- A point of a product, moved past `X` from the left. -/
theorem point_swap_right {U U' : E} (c : 𝟙_ E ⟶ U ⊗ U') (X : E) :
    c ▷ X ≫ (α_ U U' X).hom ≫ U ◁ (β_ X U').inv =
      (λ_ X).hom ≫ (ρ_ X).inv ≫ X ◁ c ≫ (α_ X U U').inv ≫ (β_ X U).hom ▷ U' ≫
        (α_ U X U').hom := by
  rw [← cancel_mono (U ◁ (β_ X U').hom ≫ (α_ U U' X).inv)]
  simp only [Category.assoc, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id,
    Category.id_comp, Iso.hom_inv_id, Category.comp_id]
  rw [← braiding_tensor_right_hom, braiding_naturality_right, braiding_tensorUnit_right]
  simp

/-- A point of a product, moved past `X` from the right. -/
theorem point_swap_left {U U' : E} (c : 𝟙_ E ⟶ U ⊗ U') (X : E) :
    X ◁ c ≫ (α_ X U U').inv ≫ (β_ U X).inv ▷ U' =
      (ρ_ X).hom ≫ (λ_ X).inv ≫ c ▷ X ≫ (α_ U U' X).hom ≫ U ◁ (β_ U' X).hom ≫
        (α_ U X U').inv := by
  rw [← cancel_mono ((β_ U X).hom ▷ U' ≫ (α_ X U U').hom)]
  simp only [Category.assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
    Category.id_comp, Category.comp_id]
  rw [← braiding_tensor_left_hom, braiding_naturality_left, braiding_tensorUnit_left]
  simp

variable [FrobeniusObj A] [FrobeniusObj B] (F : FrobeniusAlgebraOver A B)

/-- Spreading by `B` on the first factor and acting on the second undoes the comultiplication. -/
theorem comul_rightCounit_act (hB : Δ[B] ≫ μ[B] = 𝟙 B) :
    Δ[F.obj] ≫ rightCounit F ▷ F.obj ≫ (β_ F.obj B).inv ≫ F.bimodule.actRight = 𝟙 F.obj := by
  let c := η[B] ≫ Δ[B]
  calc _ = 𝟙 _ ⊗≫ Δ[F.obj] ⊗≫ F.obj ◁ (c ▷ F.obj) ⊗≫
        (((F.bimodule.actRight ≫ ε[F.obj]) ▷ (B ⊗ F.obj) ≫ 𝟙_ E ◁ (β_ F.obj B).inv)) ⊗≫
          F.bimodule.actRight := by unfold rightCounit; monoidal
    _ = 𝟙 _ ⊗≫ Δ[F.obj] ⊗≫
        F.obj ◁ (c ▷ F.obj ≫ (α_ B B F.obj).hom ≫ B ◁ (β_ F.obj B).inv) ⊗≫
        (F.bimodule.actRight ≫ ε[F.obj]) ▷ (F.obj ⊗ B) ⊗≫ F.bimodule.actRight := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (Δ[F.obj] ▷ 𝟙_ E ≫ (F.obj ⊗ F.obj) ◁ c) ⊗≫
        (F.obj ◁ (β_ F.obj B).hom ≫ (α_ F.obj B F.obj).inv ≫
          F.bimodule.actRight ▷ F.obj) ▷ B ⊗≫ ε[F.obj] ▷ (F.obj ⊗ B) ⊗≫
            F.bimodule.actRight := by
      rw [point_swap_right]; monoidal
    _ = 𝟙 _ ⊗≫ F.obj ◁ c ⊗≫
        (Δ[F.obj] ▷ B ≫ pairRightFst (labelBimod F) (labelBimod F)) ▷ B ⊗≫
          ε[F.obj] ▷ (F.obj ⊗ B) ⊗≫ F.bimodule.actRight := by
      rw [← whisker_exchange]; unfold pairRightFst; monoidal
    _ = 𝟙 _ ⊗≫ F.obj ◁ c ⊗≫ (F.bimodule.actRight ≫ Δ[F.obj] ≫ ε[F.obj] ▷ F.obj) ▷ B ⊗≫
          F.bimodule.actRight := by
      rw [← actRight_comul_fst]; monoidal
    _ = (ρ_ F.obj).inv ≫ F.obj ◁ c ≫ (α_ F.obj B B).inv ≫ F.bimodule.actRight ▷ B ≫
          F.bimodule.actRight := by
      rw [ComonObj.counit_comul]; monoidal
    _ = 𝟙 F.obj := by
      rw [← F.bimodule.actRight_mul, ← whiskerLeft_comp_assoc, copairing_mul hB,
        F.bimodule.actRight_one, Iso.inv_hom_id]

/-- Spreading by `A` on the second factor and acting on the first undoes the comultiplication. -/
theorem comul_leftCounit_act (hA : Δ[A] ≫ μ[A] = 𝟙 A) :
    Δ[F.obj] ≫ F.obj ◁ leftCounit F ≫ (β_ A F.obj).inv ≫ F.bimodule.actLeft = 𝟙 F.obj := by
  let c := η[A] ≫ Δ[A]
  calc _ = 𝟙 _ ⊗≫ Δ[F.obj] ⊗≫ F.obj ◁ (c ▷ F.obj) ⊗≫
        (((F.obj ⊗ A) ◁ (F.bimodule.actLeft ≫ ε[F.obj]) ≫ (β_ A F.obj).inv ▷ 𝟙_ E)) ⊗≫
          F.bimodule.actLeft := by unfold leftCounit; monoidal
    _ = 𝟙 _ ⊗≫ Δ[F.obj] ⊗≫
        (F.obj ◁ c ≫ (α_ F.obj A A).inv ≫ (β_ A F.obj).inv ▷ A) ▷ F.obj ⊗≫
        (A ⊗ F.obj) ◁ (F.bimodule.actLeft ≫ ε[F.obj]) ⊗≫ F.bimodule.actLeft := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ E ◁ Δ[F.obj] ≫ c ▷ (F.obj ⊗ F.obj)) ⊗≫
        A ◁ ((β_ A F.obj).hom ▷ F.obj ≫ (α_ F.obj A F.obj).hom ≫
          F.obj ◁ F.bimodule.actLeft) ⊗≫ (A ⊗ F.obj) ◁ ε[F.obj] ⊗≫
            F.bimodule.actLeft := by
      rw [point_swap_left]; monoidal
    _ = 𝟙 _ ⊗≫ c ▷ F.obj ⊗≫
        A ◁ (A ◁ Δ[F.obj] ≫ pairLeftSnd (labelBimod F) (labelBimod F)) ⊗≫
          (A ⊗ F.obj) ◁ ε[F.obj] ⊗≫ F.bimodule.actLeft := by
      rw [whisker_exchange]; unfold pairLeftSnd; monoidal
    _ = 𝟙 _ ⊗≫ c ▷ F.obj ⊗≫ A ◁ (F.bimodule.actLeft ≫ Δ[F.obj] ≫ F.obj ◁ ε[F.obj]) ⊗≫
          F.bimodule.actLeft := by
      rw [← actLeft_comul_snd]; monoidal
    _ = (λ_ F.obj).inv ≫ c ▷ F.obj ≫ (α_ A A F.obj).hom ≫ A ◁ F.bimodule.actLeft ≫
          F.bimodule.actLeft := by
      rw [ComonObj.comul_counit]; monoidal
    _ = 𝟙 F.obj := by
      rw [← F.bimodule.mul_actLeft, ← comp_whiskerRight_assoc, copairing_mul hA,
        F.bimodule.one_actLeft, Iso.inv_hom_id]

variable (hA : Δ[A] ≫ μ[A] = 𝟙 A) (hB : Δ[B] ≫ μ[B] = 𝟙 B)

include hA hB in
/-- The left counit law. -/
theorem comul_labelCounit_pairUnitAct :
    Δ[F.obj] ≫ labelCounit F ▷ F.obj ≫ pairUnitAct (labelBimod F) = 𝟙 F.obj := by
  let c := η[A] ≫ Δ[A]
  let G := rightCounit F ▷ F.obj ≫ (β_ F.obj B).inv ≫ F.bimodule.actRight
  calc _ = 𝟙 _ ⊗≫ (𝟙_ E ◁ Δ[F.obj] ≫ c ▷ (F.obj ⊗ F.obj)) ⊗≫
        A ◁ (pairLeftFst (labelBimod F) (labelBimod F) ≫ G) ⊗≫ F.bimodule.actLeft := by
        unfold labelCounit pairUnitAct pairLeftFst; monoidal
    _ = 𝟙 _ ⊗≫ c ▷ F.obj ⊗≫
        A ◁ ((A ◁ Δ[F.obj] ≫ pairLeftFst (labelBimod F) (labelBimod F)) ≫ G) ⊗≫
          F.bimodule.actLeft := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ c ▷ F.obj ⊗≫ A ◁ (F.bimodule.actLeft ≫ (Δ[F.obj] ≫ G)) ⊗≫
          F.bimodule.actLeft := by
      rw [← actLeft_comul_fst, Category.assoc]
    _ = (λ_ F.obj).inv ≫ c ▷ F.obj ≫ (α_ A A F.obj).hom ≫ A ◁ F.bimodule.actLeft ≫
          F.bimodule.actLeft := by
      rw [show Δ[F.obj] ≫ G = 𝟙 F.obj from comul_rightCounit_act F hB]; monoidal
    _ = 𝟙 F.obj := by
      rw [← F.bimodule.mul_actLeft, ← comp_whiskerRight_assoc, copairing_mul hA,
        F.bimodule.one_actLeft, Iso.inv_hom_id]

include hA hB in
/-- The right counit law. -/
theorem comul_labelCounit_actPairUnit :
    Δ[F.obj] ≫ F.obj ◁ labelCounit F ≫ actPairUnit (labelBimod F) = 𝟙 F.obj := by
  let c := η[B] ≫ Δ[B]
  let G := F.obj ◁ leftCounit F ≫ (β_ A F.obj).inv ≫ F.bimodule.actLeft
  calc _ = 𝟙 _ ⊗≫ (Δ[F.obj] ▷ 𝟙_ E ≫ (F.obj ⊗ F.obj) ◁ c) ⊗≫
        (pairRightSnd (labelBimod F) (labelBimod F) ≫ G) ▷ B ⊗≫ F.bimodule.actRight := by
        rw [labelCounit_eq]; unfold actPairUnit pairRightSnd; monoidal
    _ = 𝟙 _ ⊗≫ F.obj ◁ c ⊗≫
        ((Δ[F.obj] ▷ B ≫ pairRightSnd (labelBimod F) (labelBimod F)) ≫ G) ▷ B ⊗≫
          F.bimodule.actRight := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ F.obj ◁ c ⊗≫ (F.bimodule.actRight ≫ (Δ[F.obj] ≫ G)) ▷ B ⊗≫
          F.bimodule.actRight := by
      rw [← actRight_comul_snd, Category.assoc]
    _ = (ρ_ F.obj).inv ≫ F.obj ◁ c ≫ (α_ F.obj B B).inv ≫ F.bimodule.actRight ▷ B ≫
          F.bimodule.actRight := by
      rw [show Δ[F.obj] ≫ G = 𝟙 F.obj from comul_leftCounit_act F hA]; monoidal
    _ = 𝟙 F.obj := by
      rw [← F.bimodule.actRight_mul, ← whiskerLeft_comp_assoc, copairing_mul hB,
        F.bimodule.actRight_one, Iso.inv_hom_id]

end DefectTQFT.Walls
