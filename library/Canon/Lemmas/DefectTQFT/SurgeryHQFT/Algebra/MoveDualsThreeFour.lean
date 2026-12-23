import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.MoveDuals
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.MoveTurnThree

/-!
# The coupons of the move `{3, 4}` with the duals of a pivotal category

The two sides of the move as they are read from its ball.  The strand of `234` closes at the
right, where its return crosses single strands, as in the ball.

* `DefectTQFT.NeutralBraiding.rightLoop_triangle`: the closed strand with the dual of the triangle.
* `DefectTQFT.NeutralBraiding.threeFour_three_eq_smul_two`: the two sides.
-/

open CategoryTheory MonoidalCategory
open CategoryTheory.PivotalCategoryB (leftDualPairing pivotalIso dim leftTrace rightTrace
  rightTrace_eq)

noncomputable section

universe w v u

namespace DefectTQFT.NeutralBraiding

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (N : NeutralBraiding C)
  [RightRigidCategory C] [PivotalCategoryB C]
  {x01 x02 x03 x04 x12 x13 x14 x23 x24 x34 : C}

/-- The partial trace over a triangle with the reversed first edge, with the dual of the triangle
or with those of its edges. -/
theorem rightLoop_triangle {V V' : C}
    (f : V ⊗ triangle (x24ᘁ : C) x23 x34 ⟶ V' ⊗ triangle (x24ᘁ : C) x23 x34) :
    rightLoop (η_ (triangle (x24ᘁ : C) x23 x34) ((triangle (x24ᘁ : C) x23 x34)ᘁ : C))
        (@ExactPairing.evaluation C _ _ ((triangle (x24ᘁ : C) x23 x34)ᘁ : C)
          (triangle (x24ᘁ : C) x23 x34) (leftDualPairing (triangle (x24ᘁ : C) x23 x34))) f =
      rightLoop (coevThreeRight
          (@ExactPairing.coevaluation C _ _ (x24ᘁ : C) x24 (leftDualPairing x24))
          (η_ x23 (x23ᘁ : C)) (η_ x34 (x34ᘁ : C)))
        (evThreeRight (ε_ x24 (x24ᘁ : C))
          (@ExactPairing.evaluation C _ _ (x23ᘁ : C) x23 (leftDualPairing x23))
          (@ExactPairing.evaluation C _ _ (x34ᘁ : C) x34 (leftDualPairing x34))) f := by
  let a : C := x24ᘁ
  let W := triangle a x23 x34
  let L := ((x34ᘁ : C) ⊗ (x23ᘁ : C))
  let K : (Wᘁ : C) ≅ L ⊗ x24 :=
    triangleDualIso a x23 x34 ≪≫ whiskerLeftIso L (pivotalIso x24).symm
  let cv := coevThreeRight (@ExactPairing.coevaluation C _ _ (x24ᘁ : C) x24 (leftDualPairing x24))
    (η_ x23 (x23ᘁ : C)) (η_ x34 (x34ᘁ : C))
  let ev := evThreeRight (ε_ x24 (x24ᘁ : C))
    (@ExactPairing.evaluation C _ _ (x23ᘁ : C) x23 (leftDualPairing x23))
    (@ExactPairing.evaluation C _ _ (x34ᘁ : C) x34 (leftDualPairing x34))
  have hc : cv = η_ W (Wᘁ : C) ≫ W ◁ K.hom := by
    let w : 𝟙_ C ⟶ (x23 ⊗ x34) ⊗ L :=
      η_ x23 (x23ᘁ : C) ⊗≫ x23 ◁ η_ x34 (x34ᘁ : C) ▷ (x23ᘁ : C) ⊗≫ 𝟙 _
    simp only [cv, PivotalCategoryB.leftDualPairing_coevaluation]
    rw [coevaluation_triangle]
    calc _ = η_ a (aᘁ : C) ⊗≫ a ◁ ((λ_ (aᘁ : C)).inv ≫
          (𝟙_ C ◁ (pivotalIso x24).inv ≫ w ▷ x24)) ⊗≫ 𝟙 _ := by
          simp [coevThreeRight, w, L, a]; monoidal
      _ = η_ a (aᘁ : C) ⊗≫ a ◁ ((λ_ (aᘁ : C)).inv ≫
          (w ▷ (aᘁ : C) ≫ ((x23 ⊗ x34) ⊗ L) ◁ (pivotalIso x24).inv)) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
      _ = _ := by
          simp [K, w, L, W, a]; monoidal
  have he : ev = W ◁ K.inv ≫ @ExactPairing.evaluation C _ _ (Wᘁ : C) W (leftDualPairing W) := by
    let u : W ⊗ L ⟶ a :=
      𝟙 _ ⊗≫ (a ⊗ x23) ◁
        @ExactPairing.evaluation C _ _ (x34ᘁ : C) x34 (leftDualPairing x34) ▷ (x23ᘁ : C) ⊗≫
      a ◁ @ExactPairing.evaluation C _ _ (x23ᘁ : C) x23 (leftDualPairing x23) ⊗≫ 𝟙 _
    rw [leftDualPairing_evaluation_triangle,
      PivotalCategoryB.leftDualPairing_rightDual_evaluation]
    calc _ = 𝟙 _ ⊗≫ u ▷ x24 ⊗≫
          a ◁ ((pivotalIso x24).hom ≫ (pivotalIso x24).inv) ⊗≫ ε_ x24 (x24ᘁ : C) := by
          rw [Iso.hom_inv_id]; simp [ev, evThreeRight, u, L, W, a]; monoidal
      _ = 𝟙 _ ⊗≫ (u ▷ x24 ≫ a ◁ (pivotalIso x24).hom) ⊗≫
          a ◁ (pivotalIso x24).inv ⊗≫ ε_ x24 (x24ᘁ : C) := by monoidal
      _ = _ := by
          rw [← whisker_exchange]
          simp [K, u, L, W, a]; monoidal
  symm
  show rightLoop cv ev f = _
  rw [hc, he]
  clear_value K
  calc _ = 𝟙 _ ⊗≫ V ◁ η_ W (Wᘁ : C) ⊗≫ ((V ⊗ W) ◁ K.hom ≫ f ▷ (L ⊗ x24)) ⊗≫
        V' ◁ (W ◁ K.inv ≫ @ExactPairing.evaluation C _ _ (Wᘁ : C) W (leftDualPairing W)) ⊗≫
        𝟙 _ := by
        simp [rightLoop, W, a]; monoidal
    _ = 𝟙 _ ⊗≫ V ◁ η_ W (Wᘁ : C) ⊗≫ f ▷ (Wᘁ : C) ⊗≫
        (V' ⊗ W) ◁ (K.hom ≫ K.inv) ⊗≫
        V' ◁ @ExactPairing.evaluation C _ _ (Wᘁ : C) W (leftDualPairing W) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
        dsimp only [W, a, L]
        monoidal
    _ = _ := by rw [Iso.hom_inv_id]; simp [rightLoop, W, a]; monoidal

variable [IsSpherical C]

/-- In a spherical category the loop of the pairings is the dimension. -/
theorem coevaluation_comp_evaluation_eq (x : C) :
    η_ x (xᘁ : C) ≫ @ExactPairing.evaluation C _ _ (xᘁ : C) x (leftDualPairing x) = dim x := by
  rw [dim, IsSpherical.leftTrace_eq_rightTrace, rightTrace_eq]
  simp [Pivotal.rightTrace]

variable {k : Type w} [Semiring k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- **The two sides of the move `{3, 4}`**, from `024`, the dual of `023`, `013` to `014`, `124`,
the dual of `123`. -/
theorem threeFour_three_eq_smul_two (hnd : IsNonDegenerate C) (h1 : N.mem (𝟙_ C))
    (h012 : N.mem (triangle (x02ᘁ : C) x01 x12)) (h013 : N.mem (triangle (x03ᘁ : C) x01 x13))
    (h023 : N.mem (triangle (x03ᘁ : C) x02 x23)) (h123 : N.mem (triangle (x13ᘁ : C) x12 x23))
    (h023' : N.mem ((triangle (x03ᘁ : C) x02 x23)ᘁ : C))
    (h123' : N.mem ((triangle (x13ᘁ : C) x12 x23)ᘁ : C))
    (hU : N.mem ((x03ᘁ : C) ⊗ (x01 ⊗ (x12 ⊗ x23))))
    (hE : N.mem ((x23ᘁ : C) ⊗ x23))
    (hQ : N.mem ((x23ᘁ : C) ⊗ (triangle (x02ᘁ : C) x01 x12 ⊗ x23))) {d : k}
    (hd : dim x34 = d • 𝟙 (𝟙_ C)) :
    (𝟙 (triangle (x04ᘁ : C) x02 x24 ⊗ (((triangle (x03ᘁ : C) x02 x23)ᘁ : C) ⊗
          triangle (x03ᘁ : C) x01 x13)) ⊗≫
        triangle (x04ᘁ : C) x02 x24 ◁
          η_ (triangle (x24ᘁ : C) x23 x34) ((triangle (x24ᘁ : C) x23 x34)ᘁ : C) ▷
          (((triangle (x03ᘁ : C) x02 x23)ᘁ : C) ⊗ triangle (x03ᘁ : C) x01 x13) ⊗≫
        N.tetra (x04ᘁ : C) x02 x23 x34
            (@ExactPairing.evaluation C _ _ (x24ᘁ : C) x24 (leftDualPairing x24))
            (η_ x03 (x03ᘁ : C)) h023 ▷
          (((triangle (x24ᘁ : C) x23 x34)ᘁ : C) ⊗
            (((triangle (x03ᘁ : C) x02 x23)ᘁ : C) ⊗ triangle (x03ᘁ : C) x01 x13)) ⊗≫
        triangle (x04ᘁ : C) x03 x34 ◁
          (N.β (triangle (x03ᘁ : C) x02 x23) h023 ((triangle (x24ᘁ : C) x23 x34)ᘁ : C)).hom ▷
          (((triangle (x03ᘁ : C) x02 x23)ᘁ : C) ⊗ triangle (x03ᘁ : C) x01 x13) ⊗≫
        (triangle (x04ᘁ : C) x03 x34 ⊗ ((triangle (x24ᘁ : C) x23 x34)ᘁ : C)) ◁
          @ExactPairing.evaluation C _ _ ((triangle (x03ᘁ : C) x02 x23)ᘁ : C)
            (triangle (x03ᘁ : C) x02 x23) (leftDualPairing (triangle (x03ᘁ : C) x02 x23)) ▷
          triangle (x03ᘁ : C) x01 x13 ⊗≫
        triangle (x04ᘁ : C) x03 x34 ◁
          (N.β (triangle (x03ᘁ : C) x01 x13) h013 ((triangle (x24ᘁ : C) x23 x34)ᘁ : C)).inv ⊗≫
        N.tetraNeg (x04ᘁ : C) x01 x13 x34
            (@ExactPairing.evaluation C _ _ (x03ᘁ : C) x03 (leftDualPairing x03))
            (η_ x14 (x14ᘁ : C)) h013 ▷ ((triangle (x24ᘁ : C) x23 x34)ᘁ : C) ⊗≫
        (triangle (x04ᘁ : C) x01 x14 ⊗ triangle (x14ᘁ : C) x13 x34) ◁
          η_ (triangle (x13ᘁ : C) x12 x23) ((triangle (x13ᘁ : C) x12 x23)ᘁ : C) ▷
          ((triangle (x24ᘁ : C) x23 x34)ᘁ : C) ⊗≫
        triangle (x04ᘁ : C) x01 x14 ◁
          N.tetraNeg (x14ᘁ : C) x12 x23 x34
            (@ExactPairing.evaluation C _ _ (x13ᘁ : C) x13 (leftDualPairing x13))
            (η_ x24 (x24ᘁ : C)) h123 ▷
          (((triangle (x13ᘁ : C) x12 x23)ᘁ : C) ⊗ ((triangle (x24ᘁ : C) x23 x34)ᘁ : C)) ⊗≫
        (triangle (x04ᘁ : C) x01 x14 ⊗ triangle (x14ᘁ : C) x12 x24) ◁
          (N.β ((triangle (x13ᘁ : C) x12 x23)ᘁ : C) h123' (triangle (x24ᘁ : C) x23 x34)).inv ▷
          ((triangle (x24ᘁ : C) x23 x34)ᘁ : C) ⊗≫
        ((triangle (x04ᘁ : C) x01 x14 ⊗ triangle (x14ᘁ : C) x12 x24) ⊗
            ((triangle (x13ᘁ : C) x12 x23)ᘁ : C)) ◁
          @ExactPairing.evaluation C _ _ ((triangle (x24ᘁ : C) x23 x34)ᘁ : C)
            (triangle (x24ᘁ : C) x23 x34) (leftDualPairing (triangle (x24ᘁ : C) x23 x34)) ⊗≫
        𝟙 (triangle (x04ᘁ : C) x01 x14 ⊗ (triangle (x14ᘁ : C) x12 x24 ⊗
          ((triangle (x13ᘁ : C) x12 x23)ᘁ : C)))) =
      d • (𝟙 (triangle (x04ᘁ : C) x02 x24 ⊗ (((triangle (x03ᘁ : C) x02 x23)ᘁ : C) ⊗
          triangle (x03ᘁ : C) x01 x13)) ⊗≫
        (triangle (x04ᘁ : C) x02 x24 ⊗ (((triangle (x03ᘁ : C) x02 x23)ᘁ : C) ⊗
            triangle (x03ᘁ : C) x01 x13)) ◁
          η_ (triangle (x13ᘁ : C) x12 x23) ((triangle (x13ᘁ : C) x12 x23)ᘁ : C) ⊗≫
        (triangle (x04ᘁ : C) x02 x24 ⊗ ((triangle (x03ᘁ : C) x02 x23)ᘁ : C)) ◁
          N.tetra (x03ᘁ : C) x01 x12 x23
            (@ExactPairing.evaluation C _ _ (x13ᘁ : C) x13 (leftDualPairing x13))
            (η_ x02 (x02ᘁ : C)) h012 ▷ ((triangle (x13ᘁ : C) x12 x23)ᘁ : C) ⊗≫
        triangle (x04ᘁ : C) x02 x24 ◁
          ε_ (triangle (x03ᘁ : C) x02 x23) ((triangle (x03ᘁ : C) x02 x23)ᘁ : C) ▷
          (triangle (x02ᘁ : C) x01 x12 ⊗ ((triangle (x13ᘁ : C) x12 x23)ᘁ : C)) ⊗≫
        N.tetraNeg (x04ᘁ : C) x01 x12 x24
            (@ExactPairing.evaluation C _ _ (x02ᘁ : C) x02 (leftDualPairing x02))
            (η_ x14 (x14ᘁ : C)) h012 ▷ ((triangle (x13ᘁ : C) x12 x23)ᘁ : C) ⊗≫
        𝟙 (triangle (x04ᘁ : C) x01 x14 ⊗ (triangle (x14ᘁ : C) x12 x24 ⊗
          ((triangle (x13ᘁ : C) x12 x23)ᘁ : C)))) := by
  let e02 := @ExactPairing.evaluation C _ _ (x02ᘁ : C) x02 (leftDualPairing x02)
  let e03 := @ExactPairing.evaluation C _ _ (x03ᘁ : C) x03 (leftDualPairing x03)
  let e13 := @ExactPairing.evaluation C _ _ (x13ᘁ : C) x13 (leftDualPairing x13)
  let e24 := @ExactPairing.evaluation C _ _ (x24ᘁ : C) x24 (leftDualPairing x24)
  let E := triangle (x04ᘁ : C) x02 x24
  let F := triangle (x03ᘁ : C) x02 x23
  let D := (Fᘁ : C)
  let S := triangle (x03ᘁ : C) x01 x13
  let Q := triangle (x13ᘁ : C) x12 x23
  let K := (Qᘁ : C)
  let W := triangle (x24ᘁ : C) x23 x34
  let W' := (Wᘁ : C)
  let A := triangle (x04ᘁ : C) x03 x34
  let G := triangle (x04ᘁ : C) x01 x14
  let H := triangle (x14ᘁ : C) x13 x34
  let U := triangle (x14ᘁ : C) x12 x24
  have hP : N.mem (D ⊗ (S ⊗ Q)) := N.tensor_mem h023' (N.tensor_mem h013 h123)
  let P := D ⊗ (S ⊗ Q)
  let eW := @ExactPairing.evaluation C _ _ W' W (leftDualPairing W)
  let eF := @ExactPairing.evaluation C _ _ D F (leftDualPairing F)
  let TA := N.tetra (x04ᘁ : C) x02 x23 x34 e24 (η_ x03 (x03ᘁ : C)) h023
  let TB := N.tetraNeg (x04ᘁ : C) x01 x13 x34 e03 (η_ x14 (x14ᘁ : C)) h013
  let TC := N.tetraNeg (x14ᘁ : C) x12 x23 x34 e13 (η_ x24 (x24ᘁ : C)) h123
  let f : (E ⊗ P) ⊗ W ⟶ (G ⊗ U) ⊗ W :=
    (α_ _ _ _).hom ≫ E ◁ (N.β P hP W).hom ≫ (α_ _ _ _).inv ≫ TA ▷ P ≫ (α_ _ _ _).hom ≫
      A ◁ ((α_ _ _ _).inv ≫ eF ▷ (S ⊗ Q) ≫ (λ_ _).hom) ≫ (α_ _ _ _).inv ≫
      TB ▷ Q ≫ (α_ _ _ _).hom ≫ G ◁ TC ≫ (α_ _ _ _).inv
  let pre : E ⊗ (D ⊗ S) ⟶ (G ⊗ H) ⊗ W' :=
    𝟙 _ ⊗≫ E ◁ η_ W W' ▷ (D ⊗ S) ⊗≫ TA ▷ (W' ⊗ (D ⊗ S)) ⊗≫
      A ◁ (N.β F h023 W').hom ▷ (D ⊗ S) ⊗≫ (A ⊗ W') ◁ eF ▷ S ⊗≫
      A ◁ (N.β S h013 W').inv ⊗≫ TB ▷ W' ⊗≫ 𝟙 _
  have hsplit : (N.β P hP W').inv = (α_ _ _ _).inv ≫ (N.β D h023' W').inv ▷ (S ⊗ Q) ≫
      (α_ _ _ _).hom ≫ D ◁ ((α_ _ _ _).inv ≫ (N.β S h013 W').inv ▷ Q ≫
        (α_ _ _ _).hom ≫ S ◁ (N.β Q h123 W').inv ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv := by
    refine Iso.inv_ext ?_
    rw [N.β_tensor_left D (S ⊗ Q) h023' (N.tensor_mem h013 h123) hP W',
      N.β_tensor_left S Q h013 h123 (N.tensor_mem h013 h123) W']
    simp
  have hturn : (F ◁ (N.β D h023' W').inv ≫ (α_ F D W').inv ≫ eF ▷ W' ≫ (λ_ W').hom) =
      (α_ F W' D).inv ≫ (N.β F h023 W').hom ▷ D ≫ (α_ W' F D).hom ≫ W' ◁ eF ≫ (ρ_ W').hom := by
    rw [N.β_turn h1 h023 h023' eF W', Iso.inv_hom_id_assoc]
  have hd' : η_ x34 (x34ᘁ : C) ≫
      @ExactPairing.evaluation C _ _ (x34ᘁ : C) x34 (leftDualPairing x34) = d • 𝟙 (𝟙_ C) :=
    (coevaluation_comp_evaluation_eq x34).trans hd
  have z02 : (𝟙 (x02ᘁ : C) ⊗≫ (x02ᘁ : C) ◁ η_ x02 (x02ᘁ : C) ⊗≫
      ε_ x02 (x02ᘁ : C) ▷ (x02ᘁ : C) ⊗≫ 𝟙 (x02ᘁ : C)) = 𝟙 (x02ᘁ : C) := by
    calc _ = 𝟙 _ ⊗≫ ((x02ᘁ : C) ◁ η_ x02 (x02ᘁ : C) ⊗≫
          ε_ x02 (x02ᘁ : C) ▷ (x02ᘁ : C)) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal
  have z24 : (𝟙 x24 ⊗≫ x24 ◁ @ExactPairing.coevaluation C _ _ (x24ᘁ : C) x24
      (leftDualPairing x24) ⊗≫ e24 ▷ x24 ⊗≫ 𝟙 x24) = 𝟙 x24 := by
    calc _ = 𝟙 _ ⊗≫ (x24 ◁ @ExactPairing.coevaluation C _ _ (x24ᘁ : C) x24
          (leftDualPairing x24) ⊗≫ e24 ▷ x24) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by
          rw [@ExactPairing.coevaluation_evaluation'' C _ _ _ _ (leftDualPairing x24)]; monoidal
  have z24' : (𝟙 x24 ⊗≫ η_ x24 (x24ᘁ : C) ▷ x24 ⊗≫ x24 ◁ ε_ x24 (x24ᘁ : C) ⊗≫ 𝟙 x24) =
      𝟙 x24 := by
    calc _ = 𝟙 _ ⊗≫ (η_ x24 (x24ᘁ : C) ▷ x24 ⊗≫ x24 ◁ ε_ x24 (x24ᘁ : C)) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal
  have h : rightLoop (η_ W W') eW f =
      d • (E ◁ (D ◁ N.tetra (x03ᘁ : C) x01 x12 x23 e13 (η_ x02 (x02ᘁ : C)) h012 ≫
          (α_ _ _ _).inv ≫ ε_ F D ▷ triangle (x02ᘁ : C) x01 x12 ≫ (λ_ _).hom) ≫
        N.tetraNeg (x04ᘁ : C) x01 x12 x24 e02 (η_ x14 (x14ᘁ : C)) h012) :=
    (rightLoop_triangle f).trans
      (N.moveThreeFour_eq (x04' := (x04ᘁ : C)) (x34 := x34) h1 (η_ x02 (x02ᘁ : C)) e02
        (ε_ x02 (x02ᘁ : C)) (η_ x03 (x03ᘁ : C)) e03 e13 (η_ x14 (x14ᘁ : C)) (η_ x23 (x23ᘁ : C))
        (@ExactPairing.evaluation C _ _ (x23ᘁ : C) x23 (leftDualPairing x23))
        (ε_ x23 (x23ᘁ : C)) (η_ x24 (x24ᘁ : C)) e24
        (@ExactPairing.coevaluation C _ _ (x24ᘁ : C) x24 (leftDualPairing x24))
        (ε_ x24 (x24ᘁ : C)) (η_ x34 (x34ᘁ : C))
        (@ExactPairing.evaluation C _ _ (x34ᘁ : C) x34 (leftDualPairing x34))
        z02 z24 z24' _ _ _ evalRight_triangleCap evalLeft_triangleCap h023' h012 h013 h023 h123
        hU hE hQ (N.swingEval_eq hnd h1 x23 hE) hd')
  calc _ = 𝟙 _ ⊗≫ pre ⊗≫ (G ⊗ H) ◁ η_ Q K ▷ W' ⊗≫ G ◁ TC ▷ (K ⊗ W') ⊗≫
          (G ⊗ U) ◁ (N.β K h123' W).inv ▷ W' ⊗≫ ((G ⊗ U) ⊗ K) ◁ eW ⊗≫ 𝟙 _ := by
        simp [pre, TA, TB, TC, eW, eF, e24, e03, e13, E, F, D, S, Q, K, W, W', A, G, H, U]
        monoidal
    _ = 𝟙 _ ⊗≫ pre ⊗≫ (G ⊗ H) ◁ η_ Q K ▷ W' ⊗≫ G ◁ TC ▷ (K ⊗ W') ⊗≫
          (G ⊗ U) ◁ ((α_ W K W').inv ≫ (N.β K h123' W).inv ▷ W' ≫ (α_ K W W').hom ≫
            K ◁ eW ≫ (ρ_ K).hom) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ pre ⊗≫ (G ⊗ H) ◁ η_ Q K ▷ W' ⊗≫
          G ◁ (TC ▷ (K ⊗ W') ≫ (U ⊗ W) ◁ (N.β K h123' W').hom) ⊗≫
          (G ⊗ U) ◁ eW ▷ K ⊗≫ 𝟙 _ := by
        rw [← N.β_ev eW K h123']; monoidal
    _ = 𝟙 _ ⊗≫ pre ⊗≫ (G ⊗ H) ◁ ((λ_ W').inv ≫ η_ Q K ▷ W' ≫ (α_ Q K W').hom ≫
            Q ◁ (N.β K h123' W').hom) ⊗≫
          G ◁ TC ▷ (W' ⊗ K) ⊗≫ (G ⊗ U) ◁ eW ▷ K ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange TC]; monoidal
    _ = 𝟙 _ ⊗≫ (pre ▷ 𝟙_ C ≫ ((G ⊗ H) ⊗ W') ◁ η_ Q K) ⊗≫
          (G ⊗ H) ◁ (N.β Q h123 W').inv ▷ K ⊗≫
          G ◁ TC ▷ (W' ⊗ K) ⊗≫ (G ⊗ U) ◁ eW ▷ K ⊗≫ 𝟙 _ := by
        rw [N.β_turn_coev h1 h123 h123' (η_ Q K) W']; monoidal
    _ = 𝟙 _ ⊗≫ (E ⊗ (D ⊗ S)) ◁ η_ Q K ⊗≫ pre ▷ (Q ⊗ K) ⊗≫
          (G ⊗ H) ◁ (N.β Q h123 W').inv ▷ K ⊗≫
          G ◁ TC ▷ (W' ⊗ K) ⊗≫ (G ⊗ U) ◁ eW ▷ K ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange pre]; monoidal
    _ = 𝟙 _ ⊗≫ (E ⊗ (D ⊗ S)) ◁ η_ Q K ⊗≫
          E ◁ η_ W W' ▷ (P ⊗ K) ⊗≫ TA ▷ (W' ⊗ (P ⊗ K)) ⊗≫
          A ◁ ((α_ F W' D).inv ≫ (N.β F h023 W').hom ▷ D ≫ (α_ W' F D).hom ≫
            W' ◁ eF ≫ (ρ_ W').hom) ▷ ((S ⊗ Q) ⊗ K) ⊗≫
          A ◁ (N.β S h013 W').inv ▷ (Q ⊗ K) ⊗≫
          (TB ▷ (W' ⊗ Q) ≫ (G ⊗ H) ◁ (N.β Q h123 W').inv) ▷ K ⊗≫
          G ◁ TC ▷ (W' ⊗ K) ⊗≫ (G ⊗ U) ◁ eW ▷ K ⊗≫ 𝟙 _ := by
        simp [pre, P]; monoidal
    _ = 𝟙 _ ⊗≫ (E ⊗ (D ⊗ S)) ◁ η_ Q K ⊗≫
          E ◁ η_ W W' ▷ (P ⊗ K) ⊗≫ TA ▷ (W' ⊗ (P ⊗ K)) ⊗≫
          A ◁ (F ◁ (N.β D h023' W').inv) ▷ ((S ⊗ Q) ⊗ K) ⊗≫
          A ◁ (eF ▷ (W' ⊗ (S ⊗ Q)) ≫ 𝟙_ C ◁ ((α_ _ _ _).inv ≫ (N.β S h013 W').inv ▷ Q ≫
            (α_ _ _ _).hom ≫ S ◁ (N.β Q h123 W').inv ≫ (α_ _ _ _).inv)) ▷ K ⊗≫
          TB ▷ ((Q ⊗ W') ⊗ K) ⊗≫
          G ◁ TC ▷ (W' ⊗ K) ⊗≫ (G ⊗ U) ◁ eW ▷ K ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange TB, ← hturn]; monoidal
    _ = 𝟙 _ ⊗≫ (E ⊗ (D ⊗ S)) ◁ η_ Q K ⊗≫ E ◁ η_ W W' ▷ (P ⊗ K) ⊗≫
          (TA ▷ (W' ⊗ P) ≫ (A ⊗ F) ◁ (N.β P hP W').inv) ▷ K ⊗≫
          A ◁ eF ▷ (((S ⊗ Q) ⊗ W') ⊗ K) ⊗≫ TB ▷ ((Q ⊗ W') ⊗ K) ⊗≫
          G ◁ TC ▷ (W' ⊗ K) ⊗≫ (G ⊗ U) ◁ eW ▷ K ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange eF, hsplit]; monoidal
    _ = 𝟙 _ ⊗≫ (E ⊗ (D ⊗ S)) ◁ η_ Q K ⊗≫
          E ◁ ((λ_ P).inv ≫ η_ W W' ▷ P ≫ (α_ W W' P).hom ≫ W ◁ (N.β P hP W').inv) ▷ K ⊗≫
          TA ▷ ((P ⊗ W') ⊗ K) ⊗≫
          A ◁ eF ▷ (((S ⊗ Q) ⊗ W') ⊗ K) ⊗≫ TB ▷ ((Q ⊗ W') ⊗ K) ⊗≫
          G ◁ TC ▷ (W' ⊗ K) ⊗≫ (G ⊗ U) ◁ eW ▷ K ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange TA]; monoidal
    _ = 𝟙 _ ⊗≫ (E ⊗ (D ⊗ S)) ◁ η_ Q K ⊗≫ rightLoop (η_ W W') eW f ▷ K ⊗≫ 𝟙 _ := by
        rw [← N.β_coev (η_ W W') P hP]; simp [rightLoop, f, P]; monoidal
    _ = _ := by
        rw [h]
        simp only [monoidalComp, MonoidalLinear.smul_whiskerRight, Linear.comp_smul,
          Linear.smul_comp]
        congr 1
        simp [e02, e13, E, F, D, S, Q, K]
        monoidal

end DefectTQFT.NeutralBraiding

end
