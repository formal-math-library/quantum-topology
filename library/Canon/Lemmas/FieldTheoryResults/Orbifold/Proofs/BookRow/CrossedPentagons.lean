/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookRow.CrossedAbsorption

/-!
# The pentagons of crossed flips

Three of the identities that the flips of a letter satisfy have crossed flips in them.  Each is a
pentagon of the weighted vertices, turned, with a pair of turned flips that cancels to a
contraction, and the contraction absorbed by a neighbour.  The derivations use nothing else of
the coupons, so they are made for coupons on any object with these three properties first.

## Main results

* `FieldTheoryResults.Orbifold.crossed_cross_of`, `crossed_end_of`, `crossed_saddle_of`: the derivations.
* `FieldTheoryResults.Orbifold.crossed_cross`: the identity at the crossing of the slits, `hC` of the
  reduction of a letter.
* `FieldTheoryResults.Orbifold.crossed_end`: the identity after it, `hE`.
* `FieldTheoryResults.Orbifold.crossed_saddle`: the identity at the saddle, `hD`.
-/

open CategoryTheory MonoidalCategory BraidedCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum
open DefectTQFT.BookCells (couponFront)
open TangleB.RibbonCat

universe w v u

noncomputable section

namespace FieldTheoryResults.Orbifold

section Rows

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {A A' B B' X : C}

/-- An object comes behind a coupon to the front. -/
@[reassoc]
theorem couponFront_crossInv (f : A ⊗ B ⟶ A' ⊗ B') (X R : C) :
    A ◁ couponFront (β_ X B).inv R ≫ couponFront (β_ X A).inv (B ⊗ R) ≫ X ◁ couponFront f R =
      couponFront f (X ⊗ R) ≫ A' ◁ couponFront (β_ X B').inv R ≫
        couponFront (β_ X A').inv (B' ⊗ R) := by
  simp only [couponFront]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (f ▷ X ≫ (α_ A' B' X).hom ≫ A' ◁ (β_ X B').inv ≫ (α_ A' X B').inv ≫
        (β_ X A').inv ▷ B' ≫ (α_ X A' B').hom) ▷ R ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((β_ X (A ⊗ B)).inv ≫ X ◁ f) ▷ R ⊗≫ 𝟙 _ := by
      rw [← braiding_inv_naturality_left, BraidedCategory.braiding_tensor_right_inv]
    _ = _ := by rw [BraidedCategory.braiding_tensor_right_inv]; monoidal

/-- An inverse crossing undoes a passage. -/
@[reassoc]
theorem passFront_crossInv (A B R : C) :
    passFront A B R ≫ couponFront (β_ A B).inv R = 𝟙 _ := by
  rw [passFront_eq, couponFront_comp, Iso.hom_inv_id]
  simp [couponFront]

/-- A passage undoes an inverse crossing. -/
@[reassoc]
theorem crossInv_passFront (A B R : C) :
    couponFront (β_ A B).inv R ≫ passFront A B R = 𝟙 _ := by
  rw [passFront_eq, couponFront_comp, Iso.inv_hom_id]
  simp [couponFront]

/-- A coupon on the last two of three lines passes two crossings to the first two. -/
@[reassoc]
theorem braiding_onLast {T : C} (f : T ⊗ T ⟶ T ⊗ T) :
    f ▷ T ≫ onLast (β_ T T).hom ≫ (β_ T T).hom ▷ T =
      onLast (β_ T T).hom ≫ (β_ T T).hom ▷ T ≫ onLast f := by
  have h := BraidedCategory.braiding_naturality_left f T
  rw [BraidedCategory.braiding_tensor_left_hom] at h
  rw [← cancel_mono (α_ T T T).hom]
  simp only [onLast, Category.assoc, Iso.inv_hom_id, Category.comp_id] at h ⊢
  simpa using h

/-- A coupon on the first two lines passes two inverse crossings to the last two. -/
@[reassoc]
theorem braiding_inv_onLast {T : C} (f : T ⊗ T ⟶ T ⊗ T) :
    f ▷ T ≫ onLast (β_ T T).inv ≫ (β_ T T).inv ▷ T =
      onLast (β_ T T).inv ≫ (β_ T T).inv ▷ T ≫ onLast f := by
  have h := BraidedCategory.braiding_inv_naturality_left f T
  rw [BraidedCategory.braiding_tensor_right_inv] at h
  rw [← cancel_mono (α_ T T T).hom]
  simp only [onLast, Category.assoc, Iso.inv_hom_id, Category.comp_id] at h ⊢
  simpa using h

/-- A crossing of the first two lines carries a coupon on the last two round. -/
@[reassoc]
theorem braiding_whiskerRight_onLast {T : C} (f : T ⊗ T ⟶ T ⊗ T) :
    (β_ T T).hom ▷ T ≫ onLast f =
      onLast (β_ T T).inv ≫ f ▷ T ≫ onLast (β_ T T).hom ≫ (β_ T T).hom ▷ T := by
  rw [braiding_onLast, onLast_comp_assoc, Iso.inv_hom_id]
  simp [onLast]

end Rows

section Turned

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {T : C}

/-- The mixed pentagon, its ends crossed. -/
theorem cross_mixed_turn {x xb s v : T ⊗ T ⟶ T ⊗ T}
    (h : x ▷ T ≫ onLast s ≫ v ▷ T = onLast xb ≫ x ▷ T ≫ onLast (β_ T T).inv) :
    ((β_ T T).hom ≫ x) ▷ T ≫ onLast s ≫ (v ≫ (β_ T T).inv) ▷ T =
      onLast (β_ T T).inv ≫ (xb ≫ θ.inv.app T ▷ T ≫ (β_ T T).inv) ▷ T ≫
        onLast ((β_ T T).hom ≫ T ◁ θ.hom.app T ≫ x) := by
  let th : T ⟶ T := θ.hom.app T
  let ti : T ⟶ T := θ.inv.app T
  have hth : ti ≫ th = 𝟙 T := θ.inv_hom_id_app T
  calc
    _ = 𝟙 _ ⊗≫ (β_ T T).hom ▷ T ⊗≫ (x ▷ T ≫ onLast s ≫ v ▷ T) ⊗≫ (β_ T T).inv ▷ T ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ ((β_ T T).hom ▷ T ≫ onLast xb) ⊗≫
        (x ▷ T ≫ onLast (β_ T T).inv ≫ (β_ T T).inv ▷ T) ⊗≫ 𝟙 _ := by
      rw [h]; monoidal
    _ = 𝟙 _ ⊗≫ onLast (β_ T T).inv ⊗≫ xb ▷ T ⊗≫
        (onLast (β_ T T).hom ≫ (β_ T T).hom ▷ T ≫ onLast (β_ T T).inv) ⊗≫
        (β_ T T).inv ▷ T ⊗≫ onLast x ⊗≫ 𝟙 _ := by
      rw [braiding_whiskerRight_onLast, braiding_inv_onLast]; monoidal
    _ = 𝟙 _ ⊗≫ onLast (β_ T T).inv ⊗≫ xb ▷ T ⊗≫ (β_ T T).inv ▷ T ⊗≫ onLast (β_ T T).hom ⊗≫
        ((β_ T T).hom ≫ (β_ T T).inv) ▷ T ⊗≫ onLast x ⊗≫ 𝟙 _ := by
      rw [← braiding_onLast (β_ T T).inv]; monoidal
    _ = 𝟙 _ ⊗≫ onLast (β_ T T).inv ⊗≫ xb ▷ T ⊗≫ (β_ T T).inv ▷ T ⊗≫
        onLast ((β_ T T).hom ≫ T ◁ (ti ≫ th)) ⊗≫ onLast x ⊗≫ 𝟙 _ := by
      rw [hth, Iso.hom_inv_id]; simp only [onLast]; monoidal
    _ = 𝟙 _ ⊗≫ onLast (β_ T T).inv ⊗≫ xb ▷ T ⊗≫ ((β_ T T).inv ≫ T ◁ ti) ▷ T ⊗≫
        onLast ((β_ T T).hom ≫ T ◁ th ≫ x) ⊗≫ 𝟙 _ := by
      rw [MonoidalCategory.whiskerLeft_comp, ← braiding_naturality_left_assoc]
      simp only [onLast]; monoidal
    _ = _ := by
      rw [← BraidedCategory.braiding_inv_naturality_left ti T]
      simp only [th, ti, Functor.id_obj, onLast]; monoidal

/-- The pentagon of the coupon that cancels, its ends crossed. -/
theorem cross_pentagon_turn {x xb c s : T ⊗ T ⟶ T ⊗ T}
    (h : onLast xb ≫ c ▷ T ≫ onLast (β_ T T).inv ≫ s ▷ T = x ▷ T ≫ onLast x) :
    onLast (θ.inv.app T ▷ T ≫ xb) ≫ (c ≫ T ◁ θ.hom.app T ≫ (β_ T T).hom) ▷ T ≫ onLast s =
      (T ◁ θ.inv.app T ≫ x) ▷ T ≫ onLast (x ≫ T ◁ θ.hom.app T ≫ (β_ T T).hom) ≫
        (β_ T T).hom ▷ T := by
  let th : T ⟶ T := θ.hom.app T
  let ti : T ⟶ T := θ.inv.app T
  change onLast (ti ▷ T ≫ xb) ≫ (c ≫ T ◁ th ≫ (β_ T T).hom) ▷ T ≫ onLast s =
    (T ◁ ti ≫ x) ▷ T ≫ onLast (x ≫ T ◁ th ≫ (β_ T T).hom) ≫ (β_ T T).hom ▷ T
  calc
    _ = 𝟙 _ ⊗≫ onLast (ti ▷ T) ⊗≫ onLast xb ⊗≫ c ▷ T ⊗≫ onLast (th ▷ T) ⊗≫
        ((β_ T T).hom ▷ T ≫ onLast s) ⊗≫ 𝟙 _ := by
      simp only [onLast]; monoidal
    _ = 𝟙 _ ⊗≫ onLast (ti ▷ T) ⊗≫ onLast xb ⊗≫ c ▷ T ⊗≫
        onLast (th ▷ T ≫ (β_ T T).inv) ⊗≫ s ▷ T ⊗≫ onLast (β_ T T).hom ⊗≫
        (β_ T T).hom ▷ T ⊗≫ 𝟙 _ := by
      rw [braiding_whiskerRight_onLast]; simp only [onLast]; monoidal
    _ = 𝟙 _ ⊗≫ onLast (ti ▷ T) ⊗≫ onLast xb ⊗≫ c ▷ T ⊗≫ onLast (β_ T T).inv ⊗≫
        (onLast (T ◁ th) ≫ s ▷ T) ⊗≫ onLast (β_ T T).hom ⊗≫ (β_ T T).hom ▷ T ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_inv_naturality_left th T]; simp only [onLast]; monoidal
    _ = 𝟙 _ ⊗≫ onLast (ti ▷ T) ⊗≫ (onLast xb ≫ c ▷ T ≫ onLast (β_ T T).inv ≫ s ▷ T) ⊗≫
        onLast (T ◁ th ≫ (β_ T T).hom) ⊗≫ (β_ T T).hom ▷ T ⊗≫ 𝟙 _ := by
      rw [onLast_whiskerLast]; simp only [onLast]; monoidal
    _ = _ := by rw [h]; simp only [onLast]; monoidal

variable [RightRigidCategory C]

/-- Two crossed turns and half a turn, from a pentagon, a cancellation and an absorption. -/
theorem crossed_cross_of (hθ : TensorCat.IsRibbon θ) {x s sb v : T ⊗ T ⟶ T ⊗ T}
    {K : (Tᘁ : C) ⊗ T ⟶ (Tᘁ : C) ⊗ T}
    (hp : x ▷ T ≫ onLast sb ≫ v ▷ T = onLast (β_ T T).hom ≫ v ▷ T ≫ onLast x)
    (hb : transpose T (Tᘁ : C) s ≫ bentLeftBottom θ sb = K)
    (hK : T ◁ K ≫ (α_ T (Tᘁ : C) T).inv ≫ bentLeftBottom θ x ▷ T ≫
        (α_ (Tᘁ : C) T T).hom ≫ (Tᘁ : C) ◁ v =
      (α_ T (Tᘁ : C) T).inv ≫ bentLeftBottom θ x ▷ T ≫ (α_ (Tᘁ : C) T T).hom ≫ (Tᘁ : C) ◁ v)
    (R : C) :
    couponFront (crossTurnBack θ T x) ((Tᘁ : C) ⊗ R) ≫ T ◁ couponFront (halfTurn θ T v) R ≫
        couponFront (leftTurn θ T s) ((Tᘁ : C) ⊗ R) =
      T ◁ couponFront (halfTurn θ T v) R ≫ passFront T (Tᘁ : C) ((Tᘁ : C) ⊗ R) ≫
        (Tᘁ : C) ◁ couponFront (crossTurnBack θ T x) R := by
  have z : T ◁ TensorCat.coevaluationTwisted θ T ≫ (α_ T (Tᘁ : C) T).inv ≫
      evaluationTwisted θ T ▷ T = (ρ_ T).hom ≫ (λ_ T).inv := twisted_zigzag hθ T
  have h₁ := triple_turnLeft x sb v (β_ T T).hom v x (TensorCat.coevaluationTwisted θ T)
    (evaluationTwisted θ T) (TensorCat.coevaluationTwisted θ T) (evaluationTwisted θ T)
    (TensorCat.coevaluationTwisted θ T) (evaluationTwisted θ T) z z
    fun R => by rw [triple_low, triple_high, hp]
  simp only [turnLeft_eq_bentLeftBottom] at h₁
  have h₂ : ∀ R, couponFront (transpose T (Tᘁ : C) s) (T ⊗ R) ≫
      T ◁ couponFront ((β_ T (Tᘁ : C)).inv ≫ bentLeftBottom θ x) R ≫
        couponFront (bentLeftBottom θ v) (T ⊗ R) =
      (Tᘁ : C) ◁ couponFront (β_ T T).inv R ≫
        couponFront ((β_ T (Tᘁ : C)).inv ≫ bentLeftBottom θ x) (T ⊗ R) ≫
          (Tᘁ : C) ◁ couponFront v R := fun R => by
    simp only [← couponFront_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    have e : T ◁ couponFront (bentLeftBottom θ x) R ≫
        couponFront (bentLeftBottom θ v) (T ⊗ R) =
        couponFront (β_ T T).inv ((Tᘁ : C) ⊗ R) ≫ T ◁ couponFront (bentLeftBottom θ sb) R ≫
          couponFront (bentLeftBottom θ x) (T ⊗ R) ≫ (Tᘁ : C) ◁ couponFront v R := by
      rw [← h₁ R, ← passFront_eq, crossInv_passFront_assoc]
    have a : T ◁ couponFront K R ≫ couponFront (bentLeftBottom θ x) (T ⊗ R) ≫
        (Tᘁ : C) ◁ couponFront v R =
        couponFront (bentLeftBottom θ x) (T ⊗ R) ≫ (Tᘁ : C) ◁ couponFront v R := by
      calc
        _ = 𝟙 _ ⊗≫ (T ◁ K ≫ (α_ T (Tᘁ : C) T).inv ≫ bentLeftBottom θ x ▷ T ≫
            (α_ (Tᘁ : C) T T).hom ≫ (Tᘁ : C) ◁ v) ▷ R ⊗≫ 𝟙 _ := by
          simp only [couponFront]; monoidal
        _ = _ := by rw [hK]; simp only [couponFront]; monoidal
    rw [e, couponFront_crossInv_assoc, couponFront_comp_assoc, hb, ← couponFront_crossInv_assoc, a]
  have hn : BookPicture.turnLeft ((β_ T (Tᘁ : C)).inv ≫ bentLeftBottom θ x) (η_ T (Tᘁ : C))
      (evaluationTwisted θ T) = crossTurnBack θ T x := by
    rw [← turnLeft_eq_bentLeftBottom x, ← leftTurn_eq hθ, leftTurn_eq_transpose hθ,
      Iso.inv_hom_id_assoc, turnLeft_transpose_crossing, crossedCap_flat hθ]
  have hr : BookPicture.turnLeft (transpose T (Tᘁ : C) s) (η_ T (Tᘁ : C)) (ε_ T (Tᘁ : C)) = s := by
    rw [← turnRight_eq_transpose]
    exact turnLeft_turnRight _ _ _ _ _ (ExactPairing.evaluation_coevaluation _ _)
      (ExactPairing.evaluation_coevaluation _ _)
  have h₃ := triple_turnLeft (transpose T (Tᘁ : C) s) _ _ (β_ T T).inv _ v
    (η_ T (Tᘁ : C)) (evaluationTwisted θ T) (η_ T (Tᘁ : C)) (ε_ T (Tᘁ : C))
    (TensorCat.coevaluationTwisted θ T) (evaluationTwisted θ T)
    (ExactPairing.coevaluation_evaluation _ _) z h₂
  simp only [turnLeft_eq_bentLeftBottom, hn, hr] at h₃
  have h₄ := triple_turnLeft (β_ T T).inv _ _ _ _ (bentLeftBottom θ v)
    (TensorCat.coevaluationTwisted θ T) (evaluationTwisted θ T)
    (TensorCat.coevaluationTwisted θ T) (evaluationTwisted θ T)
    (TensorCat.coevaluationTwisted θ T) (evaluationTwisted θ T) z z h₃ R
  have hh : halfTurn θ T v = BookPicture.turnLeft (bentLeftBottom θ v)
      (TensorCat.coevaluationTwisted θ T) (evaluationTwisted θ T) := by
    rw [halfTurn_eq_transpose, transpose_transpose_eq_turnLeft hθ, turnLeft_eq_bentLeftBottom]
  rw [turnLeft_braiding_inv _ _ (twisted_zigzag' hθ T)] at h₄
  rw [hh, leftTurn_eq hθ, passFront_eq]
  exact h₄

/-- A saddle with a crossing, a crossed turn and a turn, from a pentagon, a cancellation and an
absorption. -/
theorem crossed_end_of (hθ : TensorCat.IsRibbon θ) {x xb s sb v : T ⊗ T ⟶ T ⊗ T}
    {K : (Tᘁ : C) ⊗ T ⟶ (Tᘁ : C) ⊗ T}
    (hp : x ▷ T ≫ onLast s ≫ v ▷ T = onLast xb ≫ x ▷ T ≫ onLast (β_ T T).inv)
    (hb : transpose T (Tᘁ : C) s ≫ bentLeftBottom θ sb = K)
    (hK : let S : C := (Tᘁ : C)
      let G := transpose T S (transpose T S v) ▷ T ≫ (α_ S S T).hom ≫
        S ◁ transpose T S ((β_ T T).hom ≫ x)
      G ≫ (α_ S T S).inv ≫ K ▷ S ≫ (α_ S T S).hom = G)
    (R : C) :
    couponFront (leftTurn θ T ((β_ T T).inv ≫ θ.inv.app T ▷ T ≫ xb)) ((Tᘁ : C) ⊗ R) ≫
      (Tᘁ : C) ◁ couponFront (crossTurnBack θ T x) R ≫
        passFront (Tᘁ : C) T ((Tᘁ : C) ⊗ R) ≫
          couponFront (leftTurn θ T sb) ((Tᘁ : C) ⊗ R) =
      T ◁ couponFront (halfTurn θ T v) R ≫ passFront T (Tᘁ : C) ((Tᘁ : C) ⊗ R) ≫
        (Tᘁ : C) ◁ couponFront (crossTurnBack θ T (T ◁ θ.inv.app T ≫ x)) R := by
  have z : η_ T (Tᘁ : C) ▷ T ≫ (α_ T (Tᘁ : C) T).hom ≫ T ◁ ε_ T (Tᘁ : C) =
      (λ_ T).hom ≫ (ρ_ T).inv := ExactPairing.evaluation_coevaluation _ _
  have h₁ := triple_turnRight _ _ _ _ _ _ (η_ T (Tᘁ : C)) (ε_ T (Tᘁ : C)) (η_ T (Tᘁ : C))
    (ε_ T (Tᘁ : C)) (η_ T (Tᘁ : C)) (ε_ T (Tᘁ : C)) z z
    fun R => by rw [triple_low, triple_high, cross_mixed_turn (θ := θ) hp]
  simp only [turnRight_eq_transpose] at h₁
  have h₂ := triple_turnRight _ _ _ _ _ _ (η_ T (Tᘁ : C)) (ε_ T (Tᘁ : C)) (η_ T (Tᘁ : C))
    (ε_ T (Tᘁ : C)) (η_ T (Tᘁ : C)) (ε_ T (Tᘁ : C)) z z h₁
  simp only [turnRight_eq_transpose, transpose_transpose_comp, transpose_transpose_braiding_inv,
    ← couponFront_comp, Category.assoc] at h₂
  let h := transpose T (Tᘁ : C) (transpose T (Tᘁ : C) v)
  let t := transpose T (Tᘁ : C) ((β_ T T).hom ≫ x)
  let r := transpose T (Tᘁ : C) s
  let a := transpose T (Tᘁ : C) (xb ≫ θ.inv.app T ▷ T ≫ (β_ T T).inv)
  let V := transpose T (Tᘁ : C) ((β_ T T).hom ≫ T ◁ θ.hom.app T ≫ x)
  have hab : ∀ R, couponFront h (T ⊗ R) ≫ (Tᘁ : C) ◁ couponFront t R ≫
      couponFront K ((Tᘁ : C) ⊗ R) = couponFront h (T ⊗ R) ≫ (Tᘁ : C) ◁ couponFront t R := by
    intro R
    simp only [couponFront]
    calc
      _ = 𝟙 _ ⊗≫ ((h ▷ T ≫ (α_ _ _ T).hom ≫ (Tᘁ : C) ◁ t) ≫ (α_ _ T _).inv ≫ K ▷ (Tᘁ : C) ≫
          (α_ _ T _).hom) ▷ R ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [hK]; monoidal
  have hu : crossTurnBack θ T (T ◁ θ.inv.app T ≫ x) = (β_ T (Tᘁ : C)).hom ≫ t := by
    rw [crossTurnBack_eq_transpose, ← MonoidalCategory.whiskerLeft_comp_assoc]
    simp [t]
    rfl
  have hd : leftTurn θ T ((β_ T T).inv ≫ θ.inv.app T ▷ T ≫ xb) =
      (β_ T (Tᘁ : C)).hom ≫ a ≫ (β_ (Tᘁ : C) T).inv := by
    rw [leftTurn_eq_transpose hθ, flat_eq hθ.1]
    have key : ∀ g g' : T ⟶ T, g ≫ g' = 𝟙 T →
        (β_ T T).hom ≫ T ◁ g ≫ (β_ T T).inv ≫ g' ▷ T = 𝟙 (T ⊗ T) := fun g g' hg => by
      rw [BraidedCategory.braiding_inv_naturality_right_assoc, ← comp_whiskerRight, hg]
      simp
    have e := key (θ.hom.app T) (θ.inv.app T) (θ.hom_inv_id_app T)
    simp only [a, Category.assoc]
    erw [reassoc_of% e]
  have main : ∀ R, T ◁ couponFront h R ≫ passFront T (Tᘁ : C) ((Tᘁ : C) ⊗ R) ≫
        (Tᘁ : C) ◁ couponFront ((β_ T (Tᘁ : C)).hom ≫ t) R ≫ couponFront r ((Tᘁ : C) ⊗ R) =
      couponFront ((β_ T (Tᘁ : C)).hom ≫ a ≫ (β_ (Tᘁ : C) T).inv) ((Tᘁ : C) ⊗ R) ≫
        (Tᘁ : C) ◁ couponFront ((β_ T (Tᘁ : C)).hom ≫ V) R ≫
          passFront (Tᘁ : C) T ((Tᘁ : C) ⊗ R) := fun R => by
    simp only [← couponFront_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      ← passFront_eq]
    calc
      _ = passFront T (Tᘁ : C) ((Tᘁ : C) ⊗ R) ≫ (Tᘁ : C) ◁ passFront T (Tᘁ : C) R ≫
          couponFront h (T ⊗ R) ≫ (Tᘁ : C) ◁ couponFront t R ≫
            couponFront r ((Tᘁ : C) ⊗ R) := by
        rw [passFront_couponFront_assoc]
      _ = passFront T (Tᘁ : C) ((Tᘁ : C) ⊗ R) ≫ (Tᘁ : C) ◁ passFront T (Tᘁ : C) R ≫
          passFront (Tᘁ : C) (Tᘁ : C) (T ⊗ R) ≫ (Tᘁ : C) ◁ couponFront a R ≫
            couponFront V ((Tᘁ : C) ⊗ R) ≫ T ◁ couponFront (β_ (Tᘁ : C) (Tᘁ : C)).inv R := by
        rw [← h₂ R, passFront_crossInv_assoc]
      _ = passFront T (Tᘁ : C) ((Tᘁ : C) ⊗ R) ≫ couponFront a ((Tᘁ : C) ⊗ R) ≫
          couponFront (β_ (Tᘁ : C) T).inv ((Tᘁ : C) ⊗ R) ≫
            (Tᘁ : C) ◁ passFront T (Tᘁ : C) R ≫ passFront (Tᘁ : C) (Tᘁ : C) (T ⊗ R) ≫
              (Tᘁ : C) ◁ passFront (Tᘁ : C) T R ≫ couponFront V ((Tᘁ : C) ⊗ R) ≫
                T ◁ couponFront (β_ (Tᘁ : C) (Tᘁ : C)).inv R := by
        rw [← couponFront_passFront_assoc a,
          couponFront_passFront_assoc (β_ (Tᘁ : C) T).inv,
          ← MonoidalCategory.whiskerLeft_comp_assoc (Tᘁ : C) (couponFront _ R),
          crossInv_passFront, MonoidalCategory.whiskerLeft_id, Category.id_comp]
      _ = _ := by
        rw [← passFront_couponFront_assoc V, ← MonoidalCategory.whiskerLeft_comp,
          passFront_crossInv, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  rw [halfTurn_eq_transpose, hu, hd, crossTurnBack_eq_transpose x, leftTurn_eq hθ,
    turnLeft_eq_bentLeftBottom]
  calc
    _ = (T ◁ couponFront h R ≫ passFront T (Tᘁ : C) ((Tᘁ : C) ⊗ R) ≫
        (Tᘁ : C) ◁ couponFront ((β_ T (Tᘁ : C)).hom ≫ t) R ≫
          couponFront r ((Tᘁ : C) ⊗ R)) ≫
          couponFront (bentLeftBottom θ sb) ((Tᘁ : C) ⊗ R) := by
      rw [main]; simp only [V, Category.assoc]; rfl
    _ = _ := by
      simp only [Category.assoc, couponFront_comp, r, hb]
      simp only [← couponFront_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
        ← passFront_eq, h]
      rw [passFront_couponFront_assoc, hab, ← passFront_couponFront_assoc]
      simp only [← MonoidalCategory.whiskerLeft_comp, passFront_eq, couponFront_comp]
      rfl

/-- Two crossed turns and a turn, from a pentagon, a cancellation and an absorption. -/
theorem crossed_saddle_of (hθ : TensorCat.IsRibbon θ) {x xb c s sb : T ⊗ T ⟶ T ⊗ T}
    {K : T ⊗ (Tᘁ : C) ⟶ T ⊗ (Tᘁ : C)}
    (hp : onLast xb ≫ c ▷ T ≫ onLast (β_ T T).inv ≫ s ▷ T = x ▷ T ≫ onLast x)
    (hb : crossedCup θ sb ≫ crossedCap θ c = K)
    (hK : let S : C := (Tᘁ : C)
      let F := transpose T S s ▷ S ≫ (α_ T S S).hom ≫
        T ◁ transpose T S (transpose T S ((β_ T T).inv ≫ θ.inv.app T ▷ T ≫ xb))
      (α_ S T S).hom ≫ S ◁ K ≫ (α_ S T S).inv ≫ F = F)
    (R : C) :
    couponFront (crossTurnBack θ T (T ◁ θ.inv.app T ≫ x)) (T ⊗ R) ≫
      T ◁ couponFront (rightTurn θ T sb) R ≫ T ◁ passFront T (Tᘁ : C) R ≫
        couponFront (saddleTurnBack θ T x) (T ⊗ R) =
      T ◁ couponFront (rightTurn θ T s) R ≫ passFront T T ((Tᘁ : C) ⊗ R) ≫
        T ◁ couponFront (leftTurn θ T ((β_ T T).inv ≫ θ.inv.app T ▷ T ≫ xb)) R := by
  have z : η_ T (Tᘁ : C) ▷ T ≫ (α_ T (Tᘁ : C) T).hom ≫ T ◁ ε_ T (Tᘁ : C) =
      (λ_ T).hom ≫ (ρ_ T).inv := ExactPairing.evaluation_coevaluation _ _
  have h₁ := triple_turnRight _ _ _ _ _ _ (η_ T (Tᘁ : C)) (ε_ T (Tᘁ : C)) (η_ T (Tᘁ : C))
    (ε_ T (Tᘁ : C)) (η_ T (Tᘁ : C)) (ε_ T (Tᘁ : C)) z z
    fun R => by rw [triple_low, triple_high, cross_pentagon_turn (θ := θ) hp]
  simp only [turnRight_eq_transpose] at h₁
  have h₂ := triple_turnRight _ _ _ _ _ _ (η_ T (Tᘁ : C)) (ε_ T (Tᘁ : C)) (η_ T (Tᘁ : C))
    (ε_ T (Tᘁ : C)) (η_ T (Tᘁ : C)) (ε_ T (Tᘁ : C)) z z h₁
  simp only [turnRight_eq_transpose, transpose_braiding, transpose_braiding_inv,
    ← passFront_eq] at h₂
  let k := transpose T (Tᘁ : C) (T ◁ θ.inv.app T ≫ x) ≫ (β_ (Tᘁ : C) T).inv
  let n := (β_ T (Tᘁ : C)).hom ≫ transpose T (Tᘁ : C) (x ≫ T ◁ θ.hom.app T ≫ (β_ T T).hom)
  let W := transpose T (Tᘁ : C) (transpose T (Tᘁ : C) ((β_ T T).inv ≫ θ.inv.app T ▷ T ≫ xb))
  let r := transpose T (Tᘁ : C) s
  have hW : W = transpose T (Tᘁ : C) (transpose T (Tᘁ : C) (θ.inv.app T ▷ T ≫ xb)) ≫
      (β_ (Tᘁ : C) (Tᘁ : C)).inv := by
    simp only [W, transpose_transpose_comp, transpose_transpose_braiding_inv]
  have h₃ : ∀ R, couponFront r ((Tᘁ : C) ⊗ R) ≫ T ◁ couponFront W R ≫
      couponFront (β_ (Tᘁ : C) T).inv ((Tᘁ : C) ⊗ R) =
        (Tᘁ : C) ◁ couponFront (crossedCup θ sb) R ≫ couponFront k ((Tᘁ : C) ⊗ R) ≫
          (Tᘁ : C) ◁ couponFront n R := fun R => by
    have hZ : couponFront k ((Tᘁ : C) ⊗ R) ≫ (Tᘁ : C) ◁ couponFront n R =
        (Tᘁ : C) ◁ couponFront (crossedCap θ c) R ≫ couponFront r ((Tᘁ : C) ⊗ R) ≫
          T ◁ couponFront W R ≫ couponFront (β_ (Tᘁ : C) T).inv ((Tᘁ : C) ⊗ R) := by
      simp only [crossedCap_eq_transpose, hW, k, n, ← couponFront_comp,
        MonoidalCategory.whiskerLeft_comp, Category.assoc, ← passFront_eq]
      rw [← reassoc_of% h₂ R, ← couponFront_passFront_assoc, ← couponFront_crossInv,
        ← couponFront_passFront_assoc (β_ (Tᘁ : C) T).inv, passFront_crossInv_assoc]
    have a : (Tᘁ : C) ◁ couponFront K R ≫ couponFront r ((Tᘁ : C) ⊗ R) ≫ T ◁ couponFront W R =
        couponFront r ((Tᘁ : C) ⊗ R) ≫ T ◁ couponFront W R := by
      simp only [couponFront]
      calc
        _ = 𝟙 _ ⊗≫ ((α_ _ T _).hom ≫ (Tᘁ : C) ◁ K ≫ (α_ _ T _).inv ≫ r ▷ (Tᘁ : C) ≫
            (α_ T _ _).hom ≫ T ◁ W) ▷ R ⊗≫ 𝟙 _ := by monoidal
        _ = _ := by rw [hK]; monoidal
    rw [hZ, ← MonoidalCategory.whiskerLeft_comp_assoc, couponFront_comp, hb, reassoc_of% a]
  have zt := twisted_zigzag hθ T
  have h₄ := triple_turnRight r W (β_ (Tᘁ : C) T).inv (crossedCup θ sb) k n
    (TensorCat.coevaluationTwisted θ T) (evaluationTwisted θ T)
    (TensorCat.coevaluationTwisted θ T) (evaluationTwisted θ T)
    (η_ T (Tᘁ : C)) (ε_ T (Tᘁ : C)) (twisted_zigzag' hθ T) z h₃ R
  have eb : BookPicture.turnRight (β_ (Tᘁ : C) T).inv (TensorCat.coevaluationTwisted θ T)
      (evaluationTwisted θ T) = (β_ T T).hom := by
    rw [← turnLeft_braiding _ _ (twisted_zigzag' hθ T)]
    exact turnRight_turnLeft _ _ _ _ _ zt zt
  have ew : BookPicture.turnRight W (TensorCat.coevaluationTwisted θ T)
      (evaluationTwisted θ T) = leftTurn θ T ((β_ T T).inv ≫ θ.inv.app T ▷ T ≫ xb) := by
    simp only [W, transpose_transpose_eq_turnLeft hθ]
    rw [leftTurn_eq hθ]
    exact turnRight_turnLeft _ _ _ _ _ zt zt
  rw [← crossTurnBack_eq_turnRight (T ◁ θ.inv.app T ≫ x), turnRight_crossedCup hθ, eb, ew] at h₄
  rw [rightTurn_eq_transpose, rightTurn_eq_transpose, saddleTurnBack_eq_crossedCap,
    crossedCap_eq_transpose, passFront_eq, passFront_eq]
  rw [← couponFront_comp (transpose T (Tᘁ : C) sb), MonoidalCategory.whiskerLeft_comp,
    Category.assoc] at h₄
  exact h₄

end Turned

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- **The identity at the crossing of the slits**: two crossed flips and a half turned one are
three with a passage. -/
theorem crossed_cross (R : C) :
    couponFront (crossTurnBack θ D.T (crossVertex D)) ((D.Tᘁ : C) ⊗ R) ≫
        D.T ◁ couponFront (halfTurn θ D.T D.vertexBar) R ≫
          couponFront (leftTurn θ D.T (sideVertex D)) ((D.Tᘁ : C) ⊗ R) =
      D.T ◁ couponFront (halfTurn θ D.T D.vertexBar) R ≫
        passFront D.T (D.Tᘁ : C) ((D.Tᘁ : C) ⊗ R) ≫
          (D.Tᘁ : C) ◁ couponFront (crossTurnBack θ D.T (crossVertex D)) R :=
  crossed_cross_of D.isRibbon (cross_pair_first D) (bent_sideVertex_sideVertexBar D)
    (absorb_left D (contraction_vertexBar D) (crossVertex_contraction D)) R

/-- **The identity after it**: a saddle with a crossing, a crossed flip and a turned one are three
with a passage. -/
theorem crossed_end (R : C) :
    couponFront
        (leftTurn θ D.T ((β_ D.T D.T).inv ≫ θ.inv.app D.T ▷ D.T ≫ crossVertexBar D))
        ((D.Tᘁ : C) ⊗ R) ≫
      (D.Tᘁ : C) ◁ couponFront (crossTurnBack θ D.T (crossVertex D)) R ≫
        passFront (D.Tᘁ : C) D.T ((D.Tᘁ : C) ⊗ R) ≫
          couponFront (leftTurn θ D.T (sideVertexBar D)) ((D.Tᘁ : C) ⊗ R) =
      D.T ◁ couponFront (halfTurn θ D.T D.vertexBar) R ≫
        passFront D.T (D.Tᘁ : C) ((D.Tᘁ : C) ⊗ R) ≫
          (D.Tᘁ : C) ◁
            couponFront (crossTurnBack θ D.T (D.T ◁ θ.inv.app D.T ≫ crossVertex D)) R :=
  crossed_end_of D.isRibbon (cross_mixed D) (bent_sideVertex_sideVertexBar D)
    (absorb_right D (contraction_vertexBar D) (by rw [Category.assoc, crossVertex_contraction])) R

/-- **The identity at the saddle**: two crossed flips and a turned one are three with a
passage. -/
theorem crossed_saddle (R : C) :
    couponFront (crossTurnBack θ D.T (D.T ◁ θ.inv.app D.T ≫ crossVertex D)) (D.T ⊗ R) ≫
      D.T ◁ couponFront (rightTurn θ D.T (sideVertexBar D)) R ≫
        D.T ◁ passFront D.T (D.Tᘁ : C) R ≫
          couponFront (saddleTurnBack θ D.T (crossVertex D)) (D.T ⊗ R) =
      D.T ◁ couponFront (rightTurn θ D.T (sideVertex D)) R ≫
        passFront D.T D.T ((D.Tᘁ : C) ⊗ R) ≫
          D.T ◁ couponFront
            (leftTurn θ D.T ((β_ D.T D.T).inv ≫ θ.inv.app D.T ▷ D.T ≫ crossVertexBar D)) R :=
  crossed_saddle_of D.isRibbon (cross_pentagon D) (crossedCup_sideVertexBar_cancelVertex D)
    (absorb_middle D (contraction_sideVertex D)
      (by simp only [Category.assoc]; erw [crossVertexBar_contraction])) R

end FieldTheoryResults.Orbifold

end
