/-
Maps that slide through bent coupons.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Average.Loop
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.BubbleLoop
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Moves.Bends

/-!
# Maps that slide through bent coupons

A map at a leg of a coupon is the same map, or its dual where the leg is bent, at the end of the
line of that leg in the bent coupon.  A turn of a line beside a coupon gives one of the two
crossed forms.

## Main results

* `FieldTheoryResults.Orbifold.crossedCap_pre_fst` and its partners, `crossedCup_pre_fst` and its partners:
  maps at the legs of the crossed forms.
* `FieldTheoryResults.Orbifold.bentLeftTop_pre_fst`, `bentLeftBottom_post_fst` and their partners: maps at
  the legs of the bent forms.
* `FieldTheoryResults.Orbifold.turnBefore_crossedCap`, `turnBefore_crossedCup`, `turnAfter_crossedCup`: the
  crossed forms with the turn at the other place.
-/

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

open CategoryTheory MonoidalCategory BraidedCategory DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {T : C} (f : T ⊗ T ⟶ T ⊗ T) (h : T ⟶ T)

variable (θ) in
/-- Both mates of a map agree under the twisted coevaluation. -/
theorem coevaluationTwisted_whiskerLeft {X : C} (g : X ⟶ X) :
    TensorCat.coevaluationTwisted θ X ≫ (Xᘁ : C) ◁ g =
      TensorCat.coevaluationTwisted θ X ≫ (gᘁ) ▷ X := by
  have e : η_ X (Xᘁ : C) ≫ g ▷ (Xᘁ : C) = η_ X (Xᘁ : C) ≫ X ◁ (gᘁ) :=
    (coevaluation_comp_rightAdjointMate g).symm
  have hθ : θ.hom.app X ≫ g = g ≫ θ.hom.app X := (θ.hom.naturality g).symm
  simp only [TensorCat.coevaluationTwisted, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp, hθ, MonoidalCategory.whiskerLeft_comp,
    ← braiding_naturality_left_assoc, reassoc_of% e, braiding_naturality_right_assoc,
    whisker_exchange]

/-- A map below the first leg of a crossed cap. -/
theorem crossedCap_pre_fst :
    crossedCap θ (h ▷ T ≫ f) = h ▷ (Tᘁ : C) ≫ crossedCap θ f := by
  simp only [crossedCap]
  calc
    _ = 𝟙 _ ⊗≫ (T ◁ η_ T (Tᘁ : C) ▷ (Tᘁ : C) ≫ h ▷ ((T ⊗ (Tᘁ : C)) ⊗ (Tᘁ : C))) ⊗≫
        f ▷ ((Tᘁ : C) ⊗ (Tᘁ : C)) ⊗≫ T ◁ (β_ (Tᘁ : C) T).inv ▷ (Tᘁ : C) ⊗≫
          (T ⊗ (Tᘁ : C)) ◁ evaluationTwisted θ T ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- A map above the first leg of a crossed cap. -/
theorem crossedCap_post_fst :
    crossedCap θ (f ≫ h ▷ T) = crossedCap θ f ≫ h ▷ (Tᘁ : C) := by
  simp only [crossedCap]
  calc
    _ = 𝟙 _ ⊗≫ T ◁ η_ T (Tᘁ : C) ▷ (Tᘁ : C) ⊗≫ f ▷ ((Tᘁ : C) ⊗ (Tᘁ : C)) ⊗≫
        (h ▷ ((T ⊗ (Tᘁ : C)) ⊗ (Tᘁ : C)) ≫ T ◁ ((β_ (Tᘁ : C) T).inv ▷ (Tᘁ : C) ⊗≫
          (Tᘁ : C) ◁ evaluationTwisted θ T)) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- A map below the bent leg of a crossed cap. -/
theorem crossedCap_pre_snd :
    crossedCap θ (T ◁ h ≫ f) = crossedCap θ f ≫ T ◁ (hᘁ) := by
  let T' : C := (Tᘁ : C)
  have e : η_ T T' ≫ h ▷ T' = η_ T T' ≫ T ◁ (hᘁ) :=
    (coevaluation_comp_rightAdjointMate h).symm
  simp only [crossedCap]
  calc
    _ = 𝟙 _ ⊗≫ T ◁ (η_ T T' ≫ h ▷ T') ▷ T' ⊗≫ f ▷ (T' ⊗ T') ⊗≫
        T ◁ (β_ T' T).inv ▷ T' ⊗≫ (T ⊗ T') ◁ evaluationTwisted θ T ⊗≫ 𝟙 _ := by
      simp only [T']; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ η_ T T' ▷ T' ⊗≫ ((T ⊗ T) ◁ ((hᘁ) ▷ T') ≫ f ▷ (T' ⊗ T')) ⊗≫
        T ◁ (β_ T' T).inv ▷ T' ⊗≫ (T ⊗ T') ◁ evaluationTwisted θ T ⊗≫ 𝟙 _ := by
      rw [e]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ η_ T T' ▷ T' ⊗≫ f ▷ (T' ⊗ T') ⊗≫
        T ◁ (T ◁ (hᘁ) ≫ (β_ T' T).inv) ▷ T' ⊗≫
          (T ⊗ T') ◁ evaluationTwisted θ T ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ η_ T T' ▷ T' ⊗≫ f ▷ (T' ⊗ T') ⊗≫ T ◁ (β_ T' T).inv ▷ T' ⊗≫
        T ◁ ((hᘁ) ▷ (T ⊗ T') ≫ T' ◁ evaluationTwisted θ T) ⊗≫ 𝟙 _ := by
      rw [braiding_inv_naturality_right]; monoidal
    _ = _ := by rw [← whisker_exchange]; simp only [T']; monoidal

/-- A map above the bent leg of a crossed cap. -/
theorem crossedCap_post_snd :
    crossedCap θ (f ≫ T ◁ h) = T ◁ (hᘁ) ≫ crossedCap θ f := by
  let T' : C := (Tᘁ : C)
  simp only [crossedCap]
  calc
    _ = 𝟙 _ ⊗≫ T ◁ η_ T T' ▷ T' ⊗≫ f ▷ (T' ⊗ T') ⊗≫
        T ◁ (h ▷ T' ≫ (β_ T' T).inv) ▷ T' ⊗≫
          (T ⊗ T') ◁ evaluationTwisted θ T ⊗≫ 𝟙 _ := by
      simp only [T']; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ η_ T T' ▷ T' ⊗≫ f ▷ (T' ⊗ T') ⊗≫ T ◁ (β_ T' T).inv ▷ T' ⊗≫
        (T ⊗ T') ◁ (h ▷ T' ≫ evaluationTwisted θ T) ⊗≫ 𝟙 _ := by
      rw [braiding_inv_naturality_left]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ η_ T T' ▷ T' ⊗≫ f ▷ (T' ⊗ T') ⊗≫
        T ◁ ((β_ T' T).inv ▷ T' ≫ (T' ⊗ T) ◁ (hᘁ)) ⊗≫
          (T ⊗ T') ◁ evaluationTwisted θ T ⊗≫ 𝟙 _ := by
      rw [whiskerRight_evaluationTwisted]; simp only [T']; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ η_ T T' ▷ T' ⊗≫ (f ▷ (T' ⊗ T') ≫ (T ⊗ T) ◁ (T' ◁ (hᘁ))) ⊗≫
        T ◁ (β_ T' T).inv ▷ T' ⊗≫ (T ⊗ T') ◁ evaluationTwisted θ T ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ (η_ T T' ▷ T' ≫ (T ⊗ T') ◁ (hᘁ)) ⊗≫ f ▷ (T' ⊗ T') ⊗≫
        T ◁ (β_ T' T).inv ▷ T' ⊗≫ (T ⊗ T') ◁ evaluationTwisted θ T ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [← whisker_exchange]; simp only [T']; monoidal

/-- A map below the first leg of a crossed cup. -/
theorem crossedCup_pre_fst :
    crossedCup θ (h ▷ T ≫ f) = h ▷ (Tᘁ : C) ≫ crossedCup θ f := by
  let T' : C := (Tᘁ : C)
  simp only [crossedCup]
  calc
    _ = 𝟙 _ ⊗≫ (T ◁ (η_ T T' ▷ T' ⊗≫ T ◁ (β_ T' T').inv) ≫ h ▷ (T ⊗ (T' ⊗ T'))) ⊗≫
        f ▷ (T' ⊗ T') ⊗≫ T ◁ evaluationTwisted θ T ▷ T' ⊗≫ 𝟙 _ := by
      simp only [T']; monoidal
    _ = _ := by rw [whisker_exchange]; simp only [T']; monoidal

/-- A map above the first leg of a crossed cup. -/
theorem crossedCup_post_fst :
    crossedCup θ (f ≫ h ▷ T) = crossedCup θ f ≫ h ▷ (Tᘁ : C) := by
  let T' : C := (Tᘁ : C)
  simp only [crossedCup]
  calc
    _ = 𝟙 _ ⊗≫ T ◁ η_ T T' ▷ T' ⊗≫ (T ⊗ T) ◁ (β_ T' T').inv ⊗≫ f ▷ (T' ⊗ T') ⊗≫
        (h ▷ ((T ⊗ T') ⊗ T') ≫ T ◁ (evaluationTwisted θ T ▷ T')) ⊗≫ 𝟙 _ := by
      simp only [T']; monoidal
    _ = _ := by rw [← whisker_exchange]; simp only [T']; monoidal

/-- A map below the bent leg of a crossed cup. -/
theorem crossedCup_pre_snd :
    crossedCup θ (T ◁ h ≫ f) = crossedCup θ f ≫ T ◁ (hᘁ) := by
  let T' : C := (Tᘁ : C)
  have e : η_ T T' ≫ h ▷ T' = η_ T T' ≫ T ◁ (hᘁ) :=
    (coevaluation_comp_rightAdjointMate h).symm
  simp only [crossedCup]
  calc
    _ = 𝟙 _ ⊗≫ T ◁ η_ T T' ▷ T' ⊗≫ T ◁ (T ◁ (β_ T' T').inv ≫ h ▷ (T' ⊗ T')) ⊗≫
        f ▷ (T' ⊗ T') ⊗≫ T ◁ evaluationTwisted θ T ▷ T' ⊗≫ 𝟙 _ := by
      simp only [T']; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ (η_ T T' ≫ h ▷ T') ▷ T' ⊗≫ (T ⊗ T) ◁ (β_ T' T').inv ⊗≫
        f ▷ (T' ⊗ T') ⊗≫ T ◁ evaluationTwisted θ T ▷ T' ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ η_ T T' ▷ T' ⊗≫ (T ⊗ T) ◁ ((hᘁ) ▷ T' ≫ (β_ T' T').inv) ⊗≫
        f ▷ (T' ⊗ T') ⊗≫ T ◁ evaluationTwisted θ T ▷ T' ⊗≫ 𝟙 _ := by
      rw [e]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ η_ T T' ▷ T' ⊗≫ (T ⊗ T) ◁ (β_ T' T').inv ⊗≫
        ((T ⊗ T) ◁ (T' ◁ (hᘁ)) ≫ f ▷ (T' ⊗ T')) ⊗≫
          T ◁ evaluationTwisted θ T ▷ T' ⊗≫ 𝟙 _ := by
      rw [braiding_inv_naturality_left]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ η_ T T' ▷ T' ⊗≫ (T ⊗ T) ◁ (β_ T' T').inv ⊗≫ f ▷ (T' ⊗ T') ⊗≫
        T ◁ ((T ⊗ T') ◁ (hᘁ) ≫ evaluationTwisted θ T ▷ T') ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [whisker_exchange]; simp only [T']; monoidal

/-- A map above the bent leg of a crossed cup. -/
theorem crossedCup_post_snd :
    crossedCup θ (f ≫ T ◁ h) = T ◁ (hᘁ) ≫ crossedCup θ f := by
  let T' : C := (Tᘁ : C)
  simp only [crossedCup]
  calc
    _ = 𝟙 _ ⊗≫ T ◁ η_ T T' ▷ T' ⊗≫ (T ⊗ T) ◁ (β_ T' T').inv ⊗≫ f ▷ (T' ⊗ T') ⊗≫
        T ◁ (h ▷ T' ≫ evaluationTwisted θ T) ▷ T' ⊗≫ 𝟙 _ := by
      simp only [T']; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ η_ T T' ▷ T' ⊗≫ (T ⊗ T) ◁ (β_ T' T').inv ⊗≫
        (f ▷ (T' ⊗ T') ≫ (T ⊗ T) ◁ ((hᘁ) ▷ T')) ⊗≫
          T ◁ evaluationTwisted θ T ▷ T' ⊗≫ 𝟙 _ := by
      rw [whiskerRight_evaluationTwisted]; simp only [T']; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ η_ T T' ▷ T' ⊗≫
        (T ⊗ T) ◁ ((β_ T' T').inv ≫ (hᘁ) ▷ T') ⊗≫ f ▷ (T' ⊗ T') ⊗≫
          T ◁ evaluationTwisted θ T ▷ T' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ (η_ T T' ▷ T' ≫ (T ⊗ T') ◁ (hᘁ)) ⊗≫ (T ⊗ T) ◁ (β_ T' T').inv ⊗≫
        f ▷ (T' ⊗ T') ⊗≫ T ◁ evaluationTwisted θ T ▷ T' ⊗≫ 𝟙 _ := by
      rw [← braiding_inv_naturality_right]; monoidal
    _ = _ := by rw [← whisker_exchange]; simp only [T']; monoidal

omit [BraidedCategory C] in
/-- A map below the first leg of a form bent at the top left. -/
theorem bentLeftTop_pre_fst :
    bentLeftTop (h ▷ T ≫ f) = (Tᘁ : C) ◁ h ≫ bentLeftTop f := by
  let T' : C := (Tᘁ : C)
  simp only [bentLeftTop]
  calc
    _ = 𝟙 _ ⊗≫ T' ◁ (T ◁ η_ T T' ≫ h ▷ (T ⊗ T')) ⊗≫ T' ◁ f ▷ T' ⊗≫
        ε_ T T' ▷ (T ⊗ T') ⊗≫ 𝟙 _ := by simp only [T']; monoidal
    _ = _ := by rw [whisker_exchange]; simp only [T']; monoidal

omit [BraidedCategory C] in
/-- A map below the bent leg of a form bent at the top left. -/
theorem bentLeftTop_pre_snd :
    bentLeftTop (T ◁ h ≫ f) = bentLeftTop f ≫ T ◁ (hᘁ) := by
  let T' : C := (Tᘁ : C)
  have e : η_ T T' ≫ h ▷ T' = η_ T T' ≫ T ◁ (hᘁ) :=
    (coevaluation_comp_rightAdjointMate h).symm
  simp only [bentLeftTop]
  calc
    _ = 𝟙 _ ⊗≫ (T' ⊗ T) ◁ (η_ T T' ≫ h ▷ T') ⊗≫ T' ◁ f ▷ T' ⊗≫
        ε_ T T' ▷ (T ⊗ T') ⊗≫ 𝟙 _ := by simp only [T']; monoidal
    _ = 𝟙 _ ⊗≫ (T' ⊗ T) ◁ η_ T T' ⊗≫ T' ◁ ((T ⊗ T) ◁ (hᘁ) ≫ f ▷ T') ⊗≫
        ε_ T T' ▷ (T ⊗ T') ⊗≫ 𝟙 _ := by rw [e]; monoidal
    _ = 𝟙 _ ⊗≫ (T' ⊗ T) ◁ η_ T T' ⊗≫ T' ◁ f ▷ T' ⊗≫
        ((T' ⊗ T) ◁ (T ◁ (hᘁ)) ≫ ε_ T T' ▷ (T ⊗ T')) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [whisker_exchange]; simp only [T']; monoidal

omit [BraidedCategory C] in
/-- A map above the bent leg of a form bent at the top left. -/
theorem bentLeftTop_post_fst :
    bentLeftTop (f ≫ h ▷ T) = (hᘁ) ▷ T ≫ bentLeftTop f := by
  let T' : C := (Tᘁ : C)
  have e : (hᘁ) ▷ T ≫ ε_ T T' = T' ◁ h ≫ ε_ T T' := rightAdjointMate_comp_evaluation h
  simp only [bentLeftTop]
  calc
    _ = 𝟙 _ ⊗≫ (T' ⊗ T) ◁ η_ T T' ⊗≫ T' ◁ f ▷ T' ⊗≫
        (T' ◁ h ≫ ε_ T T') ▷ (T ⊗ T') ⊗≫ 𝟙 _ := by simp only [T']; monoidal
    _ = 𝟙 _ ⊗≫ (T' ⊗ T) ◁ η_ T T' ⊗≫ (T' ◁ (f ▷ T') ≫ (hᘁ) ▷ ((T ⊗ T) ⊗ T')) ⊗≫
        ε_ T T' ▷ (T ⊗ T') ⊗≫ 𝟙 _ := by rw [← e]; monoidal
    _ = 𝟙 _ ⊗≫ (T' ◁ (T ◁ η_ T T') ≫ (hᘁ) ▷ (T ⊗ (T ⊗ T'))) ⊗≫ T' ◁ f ▷ T' ⊗≫
        ε_ T T' ▷ (T ⊗ T') ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
    _ = _ := by rw [whisker_exchange]; simp only [T']; monoidal

/-- A map below the bent leg of a form bent at the bottom left. -/
theorem bentLeftBottom_pre_fst :
    bentLeftBottom θ (h ▷ T ≫ f) = bentLeftBottom θ f ≫ (hᘁ) ▷ T := by
  let T' : C := (Tᘁ : C)
  let c := TensorCat.coevaluationTwisted θ T
  let ev := evaluationTwisted θ T
  have e : c ≫ T' ◁ h = c ≫ (hᘁ) ▷ T := coevaluationTwisted_whiskerLeft θ h
  simp only [bentLeftBottom]
  calc
    _ = 𝟙 _ ⊗≫ (c ≫ T' ◁ h) ▷ (T ⊗ T') ⊗≫ T' ◁ f ▷ T' ⊗≫ (T' ⊗ T) ◁ ev ⊗≫ 𝟙 _ := by
      simp only [c, ev, T']; monoidal
    _ = 𝟙 _ ⊗≫ c ▷ (T ⊗ T') ⊗≫ ((hᘁ) ▷ ((T ⊗ T) ⊗ T') ≫ T' ◁ (f ▷ T')) ⊗≫
        (T' ⊗ T) ◁ ev ⊗≫ 𝟙 _ := by rw [e]; monoidal
    _ = 𝟙 _ ⊗≫ c ▷ (T ⊗ T') ⊗≫ T' ◁ f ▷ T' ⊗≫
        ((hᘁ) ▷ (T ⊗ (T ⊗ T')) ≫ T' ◁ (T ◁ ev)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [← whisker_exchange]; simp only [c, ev, T']; monoidal

/-- A map above the first leg of a form bent at the bottom left. -/
theorem bentLeftBottom_post_fst :
    bentLeftBottom θ (f ≫ h ▷ T) = bentLeftBottom θ f ≫ (Tᘁ : C) ◁ h := by
  let T' : C := (Tᘁ : C)
  let c := TensorCat.coevaluationTwisted θ T
  let ev := evaluationTwisted θ T
  simp only [bentLeftBottom]
  calc
    _ = 𝟙 _ ⊗≫ c ▷ (T ⊗ T') ⊗≫ T' ◁ f ▷ T' ⊗≫
        T' ◁ (h ▷ (T ⊗ T') ≫ T ◁ ev) ⊗≫ 𝟙 _ := by simp only [c, ev, T']; monoidal
    _ = _ := by rw [← whisker_exchange]; simp only [c, ev, T']; monoidal

/-- A map above the bent leg of a form bent at the bottom left. -/
theorem bentLeftBottom_post_snd :
    bentLeftBottom θ (f ≫ T ◁ h) = T ◁ (hᘁ) ≫ bentLeftBottom θ f := by
  let T' : C := (Tᘁ : C)
  let c := TensorCat.coevaluationTwisted θ T
  simp only [bentLeftBottom]
  calc
    _ = 𝟙 _ ⊗≫ c ▷ (T ⊗ T') ⊗≫ T' ◁ f ▷ T' ⊗≫
        (T' ⊗ T) ◁ (h ▷ T' ≫ evaluationTwisted θ T) ⊗≫ 𝟙 _ := by simp only [c, T']; monoidal
    _ = 𝟙 _ ⊗≫ c ▷ (T ⊗ T') ⊗≫ T' ◁ (f ▷ T' ≫ (T ⊗ T) ◁ (hᘁ)) ⊗≫
        (T' ⊗ T) ◁ evaluationTwisted θ T ⊗≫ 𝟙 _ := by
      rw [whiskerRight_evaluationTwisted]; simp only [T']; monoidal
    _ = 𝟙 _ ⊗≫ (c ▷ (T ⊗ T') ≫ (T' ⊗ T) ◁ (T ◁ (hᘁ))) ⊗≫ T' ◁ f ▷ T' ⊗≫
        (T' ⊗ T) ◁ evaluationTwisted θ T ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
    _ = _ := by rw [← whisker_exchange]; simp only [c, T']; monoidal

/-- A line turned below a coupon, under the line behind, gives the crossed cap. -/
theorem turnBefore_crossedCap :
    (𝟙 (T ⊗ (Tᘁ : C)) ⊗≫ (T ⊗ (Tᘁ : C)) ◁ η_ T (Tᘁ : C) ⊗≫
        T ◁ (β_ T (Tᘁ : C)).inv ▷ (Tᘁ : C) ⊗≫ f ▷ ((Tᘁ : C) ⊗ (Tᘁ : C)) ⊗≫
        T ◁ evaluationTwisted θ T ▷ (Tᘁ : C) ⊗≫ 𝟙 (T ⊗ (Tᘁ : C))) = crossedCap θ f := by
  let T' : C := (Tᘁ : C)
  let ev := evaluationTwisted θ T
  have hp : T' ◁ η_ T T' ≫ (α_ T' T T').inv ≫ (β_ T T').inv ▷ T' ≫ (α_ T T' T').hom =
      (ρ_ T').hom ≫ (λ_ T').inv ≫ η_ T T' ▷ T' ≫ (α_ T T' T').hom ≫ T ◁ (β_ T' T').hom := by
    rw [← reassoc_of% whiskerLeft_braiding_inv_pair (η_ T T') T',
      ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
      Category.comp_id]
  have h1 : (β_ T' T).inv ▷ T' ≫ (α_ T' T T').hom ≫ T' ◁ ev ≫ (ρ_ T').hom =
      (α_ T T' T').hom ≫ T ◁ (β_ T' T').hom ≫ (α_ T T' T').inv ≫ ev ▷ T' ≫ (λ_ T').hom := by
    have h := BraidedCategory.braiding_naturality_right_assoc T' ev (λ_ T').hom
    rw [braiding_tensorUnit_right, braiding_tensor_right_hom] at h
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
    rw [h]; simp [T']
  calc
    _ = 𝟙 _ ⊗≫ T ◁ (T' ◁ η_ T T' ≫ (α_ T' T T').inv ≫ (β_ T T').inv ▷ T' ≫
          (α_ T T' T').hom) ⊗≫ f ▷ (T' ⊗ T') ⊗≫ T ◁ ev ▷ T' ⊗≫ 𝟙 _ := by
      simp only [ev, T']; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ η_ T T' ▷ T' ⊗≫ ((T ⊗ T) ◁ (β_ T' T').hom ≫ f ▷ (T' ⊗ T')) ⊗≫
        T ◁ ev ▷ T' ⊗≫ 𝟙 _ := by rw [hp]; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ η_ T T' ▷ T' ⊗≫ f ▷ (T' ⊗ T') ⊗≫
        T ◁ ((α_ T T' T').hom ≫ T ◁ (β_ T' T').hom ≫ (α_ T T' T').inv ≫ ev ▷ T' ≫
          (λ_ T').hom) ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
    _ = _ := by rw [← h1]; simp only [crossedCap, ev, T']; monoidal

/-- A line turned below a coupon, over the line behind, gives the crossed cup. -/
theorem turnBefore_crossedCup :
    (𝟙 (T ⊗ (Tᘁ : C)) ⊗≫ (T ⊗ (Tᘁ : C)) ◁ η_ T (Tᘁ : C) ⊗≫
        T ◁ (β_ (Tᘁ : C) T).hom ▷ (Tᘁ : C) ⊗≫ f ▷ ((Tᘁ : C) ⊗ (Tᘁ : C)) ⊗≫
        T ◁ evaluationTwisted θ T ▷ (Tᘁ : C) ⊗≫ 𝟙 (T ⊗ (Tᘁ : C))) = crossedCup θ f := by
  let T' : C := (Tᘁ : C)
  let ev := evaluationTwisted θ T
  have hp : T' ◁ η_ T T' ≫ (α_ T' T T').inv ≫ (β_ T' T).hom ▷ T' ≫ (α_ T T' T').hom =
      (ρ_ T').hom ≫ (λ_ T').inv ≫ η_ T T' ▷ T' ≫ (α_ T T' T').hom ≫ T ◁ (β_ T' T').inv := by
    rw [← reassoc_of% whiskerLeft_braiding_pair (η_ T T') T',
      ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
      Category.comp_id]
  calc
    _ = 𝟙 _ ⊗≫ T ◁ (T' ◁ η_ T T' ≫ (α_ T' T T').inv ≫ (β_ T' T).hom ▷ T' ≫
          (α_ T T' T').hom) ⊗≫ f ▷ (T' ⊗ T') ⊗≫ T ◁ ev ▷ T' ⊗≫ 𝟙 _ := by
      simp only [ev, T']; monoidal
    _ = _ := by rw [hp]; simp only [crossedCup, ev, T']; monoidal

/-- A line turned above a coupon gives the crossed cup. -/
theorem turnAfter_crossedCup :
    (𝟙 (T ⊗ (Tᘁ : C)) ⊗≫ T ◁ η_ T (Tᘁ : C) ▷ (Tᘁ : C) ⊗≫
        f ▷ ((Tᘁ : C) ⊗ (Tᘁ : C)) ⊗≫ T ◁ (β_ T (Tᘁ : C)).hom ▷ (Tᘁ : C) ⊗≫
        (T ⊗ (Tᘁ : C)) ◁ evaluationTwisted θ T ⊗≫ 𝟙 (T ⊗ (Tᘁ : C))) = crossedCup θ f := by
  let T' : C := (Tᘁ : C)
  let ev := evaluationTwisted θ T
  have h1 : (β_ T T').hom ▷ T' ≫ (α_ T' T T').hom ≫ T' ◁ ev ≫ (ρ_ T').hom =
      (α_ T T' T').hom ≫ T ◁ (β_ T' T').inv ≫ (α_ T T' T').inv ≫ ev ▷ T' ≫ (λ_ T').hom := by
    have h := BraidedCategory.braiding_naturality_left_assoc ev T' (ρ_ T').hom
    rw [braiding_tensorUnit_left, braiding_tensor_left_hom] at h
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
    rw [h]; simp [T']
  calc
    _ = 𝟙 _ ⊗≫ T ◁ η_ T T' ▷ T' ⊗≫ f ▷ (T' ⊗ T') ⊗≫
        T ◁ ((β_ T T').hom ▷ T' ≫ (α_ T' T T').hom ≫ T' ◁ ev ≫ (ρ_ T').hom) ⊗≫ 𝟙 _ := by
      simp only [ev, T']; monoidal
    _ = 𝟙 _ ⊗≫ T ◁ η_ T T' ▷ T' ⊗≫ (f ▷ (T' ⊗ T') ≫ (T ⊗ T) ◁ (β_ T' T').inv) ⊗≫
        T ◁ ev ▷ T' ⊗≫ 𝟙 _ := by rw [h1]; monoidal
    _ = _ := by rw [← whisker_exchange]; simp only [crossedCup, ev, T']; monoidal

end FieldTheoryResults.Orbifold

end
