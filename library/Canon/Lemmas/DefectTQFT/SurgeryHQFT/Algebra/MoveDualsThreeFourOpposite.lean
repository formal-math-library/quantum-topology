import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.MoveDualsThreeFour

/-!
# The coupons of the move `{3, 4}` with the signs changed

The two sides of the move with the signs changed, again with the strand of `234` closed at the
right.

* `DefectTQFT.NeutralBraiding.threeFour_three_eq_smul_two_opposite`: the two sides.
-/

open CategoryTheory MonoidalCategory
open CategoryTheory.PivotalCategoryB (leftDualPairing dim)

noncomputable section

universe w v u

namespace DefectTQFT.NeutralBraiding

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (N : NeutralBraiding C)
  [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C]
  {x01 x02 x03 x04 x12 x13 x14 x23 x24 x34 : C} {k : Type w} [Field k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- **The two sides of the move `{3, 4}` with the signs changed**, from `014`, `124`, the dual of
`123` to `024`, the dual of `023`, `013`. -/
theorem threeFour_three_eq_smul_two_opposite (hnd : IsNonDegenerate C) (h1 : N.mem (𝟙_ C))
    (h012 : N.mem (triangle (x02ᘁ : C) x01 x12)) (h013 : N.mem (triangle (x03ᘁ : C) x01 x13))
    (h023 : N.mem (triangle (x03ᘁ : C) x02 x23)) (h123 : N.mem (triangle (x13ᘁ : C) x12 x23))
    (h023' : N.mem ((triangle (x03ᘁ : C) x02 x23)ᘁ : C))
    (h123' : N.mem ((triangle (x13ᘁ : C) x12 x23)ᘁ : C))
    (hU : N.mem ((x03ᘁ : C) ⊗ (x01 ⊗ (x12 ⊗ x23))))
    (hE : N.mem ((x23ᘁ : C) ⊗ x23))
    (hQ : N.mem ((x23ᘁ : C) ⊗ (triangle (x02ᘁ : C) x01 x12 ⊗ x23))) {d : k}
    (hd : dim x34 = d • 𝟙 (𝟙_ C)) :
    (𝟙 (triangle (x04ᘁ : C) x01 x14 ⊗ (triangle (x14ᘁ : C) x12 x24 ⊗
          ((triangle (x13ᘁ : C) x12 x23)ᘁ : C))) ⊗≫
        ((triangle (x04ᘁ : C) x01 x14 ⊗ triangle (x14ᘁ : C) x12 x24) ⊗
            ((triangle (x13ᘁ : C) x12 x23)ᘁ : C)) ◁
          η_ (triangle (x24ᘁ : C) x23 x34) ((triangle (x24ᘁ : C) x23 x34)ᘁ : C) ⊗≫
        (triangle (x04ᘁ : C) x01 x14 ⊗ triangle (x14ᘁ : C) x12 x24) ◁
          (N.β ((triangle (x13ᘁ : C) x12 x23)ᘁ : C) h123' (triangle (x24ᘁ : C) x23 x34)).hom ▷
          ((triangle (x24ᘁ : C) x23 x34)ᘁ : C) ⊗≫
        triangle (x04ᘁ : C) x01 x14 ◁
          N.tetra (x14ᘁ : C) x12 x23 x34
            (@ExactPairing.evaluation C _ _ (x24ᘁ : C) x24 (leftDualPairing x24))
            (η_ x13 (x13ᘁ : C)) h123 ▷
          (((triangle (x13ᘁ : C) x12 x23)ᘁ : C) ⊗ ((triangle (x24ᘁ : C) x23 x34)ᘁ : C)) ⊗≫
        (triangle (x04ᘁ : C) x01 x14 ⊗ triangle (x14ᘁ : C) x13 x34) ◁
          @ExactPairing.evaluation C _ _ ((triangle (x13ᘁ : C) x12 x23)ᘁ : C)
            (triangle (x13ᘁ : C) x12 x23) (leftDualPairing (triangle (x13ᘁ : C) x12 x23)) ▷
          ((triangle (x24ᘁ : C) x23 x34)ᘁ : C) ⊗≫
        N.tetra (x04ᘁ : C) x01 x13 x34
            (@ExactPairing.evaluation C _ _ (x14ᘁ : C) x14 (leftDualPairing x14))
            (η_ x03 (x03ᘁ : C)) h013 ▷ ((triangle (x24ᘁ : C) x23 x34)ᘁ : C) ⊗≫
        triangle (x04ᘁ : C) x03 x34 ◁
          (N.β (triangle (x03ᘁ : C) x01 x13) h013 ((triangle (x24ᘁ : C) x23 x34)ᘁ : C)).hom ⊗≫
        (triangle (x04ᘁ : C) x03 x34 ⊗ ((triangle (x24ᘁ : C) x23 x34)ᘁ : C)) ◁
          η_ (triangle (x03ᘁ : C) x02 x23) ((triangle (x03ᘁ : C) x02 x23)ᘁ : C) ▷
          triangle (x03ᘁ : C) x01 x13 ⊗≫
        triangle (x04ᘁ : C) x03 x34 ◁
          (N.β (triangle (x03ᘁ : C) x02 x23) h023 ((triangle (x24ᘁ : C) x23 x34)ᘁ : C)).inv ▷
          (((triangle (x03ᘁ : C) x02 x23)ᘁ : C) ⊗ triangle (x03ᘁ : C) x01 x13) ⊗≫
        N.tetraNeg (x04ᘁ : C) x02 x23 x34
            (@ExactPairing.evaluation C _ _ (x03ᘁ : C) x03 (leftDualPairing x03))
            (η_ x24 (x24ᘁ : C)) h023 ▷
          (((triangle (x24ᘁ : C) x23 x34)ᘁ : C) ⊗
            (((triangle (x03ᘁ : C) x02 x23)ᘁ : C) ⊗ triangle (x03ᘁ : C) x01 x13)) ⊗≫
        triangle (x04ᘁ : C) x02 x24 ◁
          @ExactPairing.evaluation C _ _ ((triangle (x24ᘁ : C) x23 x34)ᘁ : C)
            (triangle (x24ᘁ : C) x23 x34) (leftDualPairing (triangle (x24ᘁ : C) x23 x34)) ▷
          (((triangle (x03ᘁ : C) x02 x23)ᘁ : C) ⊗ triangle (x03ᘁ : C) x01 x13) ⊗≫
        𝟙 (triangle (x04ᘁ : C) x02 x24 ⊗ (((triangle (x03ᘁ : C) x02 x23)ᘁ : C) ⊗
          triangle (x03ᘁ : C) x01 x13))) =
      d • (𝟙 (triangle (x04ᘁ : C) x01 x14 ⊗ (triangle (x14ᘁ : C) x12 x24 ⊗
          ((triangle (x13ᘁ : C) x12 x23)ᘁ : C))) ⊗≫
        N.tetra (x04ᘁ : C) x01 x12 x24
            (@ExactPairing.evaluation C _ _ (x14ᘁ : C) x14 (leftDualPairing x14))
            (η_ x02 (x02ᘁ : C)) h012 ▷ ((triangle (x13ᘁ : C) x12 x23)ᘁ : C) ⊗≫
        triangle (x04ᘁ : C) x02 x24 ◁
          @ExactPairing.coevaluation C _ _ ((triangle (x03ᘁ : C) x02 x23)ᘁ : C)
            (triangle (x03ᘁ : C) x02 x23) (leftDualPairing (triangle (x03ᘁ : C) x02 x23)) ▷
          (triangle (x02ᘁ : C) x01 x12 ⊗ ((triangle (x13ᘁ : C) x12 x23)ᘁ : C)) ⊗≫
        (triangle (x04ᘁ : C) x02 x24 ⊗ ((triangle (x03ᘁ : C) x02 x23)ᘁ : C)) ◁
          N.tetraNeg (x03ᘁ : C) x01 x12 x23
            (@ExactPairing.evaluation C _ _ (x02ᘁ : C) x02 (leftDualPairing x02))
            (η_ x13 (x13ᘁ : C)) h012 ▷ ((triangle (x13ᘁ : C) x12 x23)ᘁ : C) ⊗≫
        (triangle (x04ᘁ : C) x02 x24 ⊗ (((triangle (x03ᘁ : C) x02 x23)ᘁ : C) ⊗
            triangle (x03ᘁ : C) x01 x13)) ◁
          @ExactPairing.evaluation C _ _ ((triangle (x13ᘁ : C) x12 x23)ᘁ : C)
            (triangle (x13ᘁ : C) x12 x23) (leftDualPairing (triangle (x13ᘁ : C) x12 x23)) ⊗≫
        𝟙 (triangle (x04ᘁ : C) x02 x24 ⊗ (((triangle (x03ᘁ : C) x02 x23)ᘁ : C) ⊗
          triangle (x03ᘁ : C) x01 x13))) := by
  let e02 := @ExactPairing.evaluation C _ _ (x02ᘁ : C) x02 (leftDualPairing x02)
  let e03 := @ExactPairing.evaluation C _ _ (x03ᘁ : C) x03 (leftDualPairing x03)
  let e14 := @ExactPairing.evaluation C _ _ (x14ᘁ : C) x14 (leftDualPairing x14)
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
  have hR : N.mem (S ⊗ Q) := N.tensor_mem h013 h123
  have hP : N.mem (D ⊗ (S ⊗ Q)) := N.tensor_mem h023' hR
  let P := D ⊗ (S ⊗ Q)
  let eW := @ExactPairing.evaluation C _ _ W' W (leftDualPairing W)
  let eQ := @ExactPairing.evaluation C _ _ K Q (leftDualPairing Q)
  let cF := @ExactPairing.coevaluation C _ _ D F (leftDualPairing F)
  let TA := N.tetraNeg (x04ᘁ : C) x02 x23 x34 e03 (η_ x24 (x24ᘁ : C)) h023
  let TB := N.tetra (x04ᘁ : C) x01 x13 x34 e14 (η_ x03 (x03ᘁ : C)) h013
  let TC := N.tetra (x14ᘁ : C) x12 x23 x34 e24 (η_ x13 (x13ᘁ : C)) h123
  let f : (G ⊗ U) ⊗ W ⟶ (E ⊗ P) ⊗ W :=
    (α_ _ _ _).hom ≫ G ◁ TC ≫ (α_ _ _ _).inv ≫ TB ▷ Q ≫ (α_ _ _ _).hom ≫
      A ◁ ((λ_ _).inv ≫ η_ F D ▷ (S ⊗ Q) ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
      TA ▷ P ≫ (α_ _ _ _).hom ≫ E ◁ (N.β P hP W).inv ≫ (α_ _ _ _).inv
  let post : (G ⊗ H) ⊗ W' ⟶ E ⊗ (D ⊗ S) :=
    TB ▷ W' ⊗≫ A ◁ (N.β S h013 W').hom ⊗≫ (A ⊗ W') ◁ η_ F D ▷ S ⊗≫
      A ◁ (N.β F h023 W').inv ▷ (D ⊗ S) ⊗≫ TA ▷ (W' ⊗ (D ⊗ S)) ⊗≫ E ◁ eW ▷ (D ⊗ S) ⊗≫ 𝟙 _
  have hd' : η_ x34 (x34ᘁ : C) ≫
      @ExactPairing.evaluation C _ _ (x34ᘁ : C) x34 (leftDualPairing x34) = d • 𝟙 (𝟙_ C) :=
    (coevaluation_comp_evaluation_eq x34).trans hd
  have z02 : (𝟙 (x02ᘁ : C) ⊗≫ @ExactPairing.coevaluation C _ _ (x02ᘁ : C) x02
      (leftDualPairing x02) ▷ (x02ᘁ : C) ⊗≫ (x02ᘁ : C) ◁ e02 ⊗≫ 𝟙 (x02ᘁ : C)) =
      𝟙 (x02ᘁ : C) := by
    calc _ = 𝟙 _ ⊗≫ (@ExactPairing.coevaluation C _ _ (x02ᘁ : C) x02
          (leftDualPairing x02) ▷ (x02ᘁ : C) ⊗≫ (x02ᘁ : C) ◁ e02) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by
          rw [@ExactPairing.evaluation_coevaluation'' C _ _ _ _ (leftDualPairing x02)]; monoidal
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
      d • (N.tetra (x04ᘁ : C) x01 x12 x24 e14 (η_ x02 (x02ᘁ : C)) h012 ≫
        E ◁ ((λ_ _).inv ≫ cF ▷ triangle (x02ᘁ : C) x01 x12 ≫ (α_ _ _ _).hom ≫
          D ◁ N.tetraNeg (x03ᘁ : C) x01 x12 x23 e02 (η_ x13 (x13ᘁ : C)) h012)) :=
    (rightLoop_triangle f).trans
      (N.moveThreeFour_eq_opposite (x04' := (x04ᘁ : C)) (x34 := x34) h1 (η_ x02 (x02ᘁ : C)) e02
        (@ExactPairing.coevaluation C _ _ (x02ᘁ : C) x02 (leftDualPairing x02))
        (η_ x03 (x03ᘁ : C)) e03 (η_ x13 (x13ᘁ : C)) e14 (η_ x23 (x23ᘁ : C))
        (@ExactPairing.evaluation C _ _ (x23ᘁ : C) x23 (leftDualPairing x23))
        (@ExactPairing.coevaluation C _ _ (x23ᘁ : C) x23 (leftDualPairing x23))
        (η_ x24 (x24ᘁ : C)) e24
        (@ExactPairing.coevaluation C _ _ (x24ᘁ : C) x24 (leftDualPairing x24))
        (ε_ x24 (x24ᘁ : C)) (η_ x34 (x34ᘁ : C))
        (@ExactPairing.evaluation C _ _ (x34ᘁ : C) x34 (leftDualPairing x34))
        z02 z24 z24' _ _ _ coevalRight_triangleCup coevalLeft_triangleCup h023' h012 h013 h023
        h123 hU hE hQ (N.swingCoev_eq hnd h1 x23 hE) hd')
  calc _ = 𝟙 _ ⊗≫ (G ⊗ U) ◁ ((ρ_ K).inv ≫ K ◁ η_ W W' ≫ (α_ K W W').inv ≫
            (N.β K h123' W).hom ▷ W' ≫ (α_ W K W').hom) ⊗≫
          G ◁ TC ▷ (K ⊗ W') ⊗≫ (G ⊗ H) ◁ eQ ▷ W' ⊗≫ post ⊗≫ 𝟙 _ := by
        simp [post, TA, TB, TC, eW, eQ, e24, e03, e14, E, F, D, S, Q, K, W, W', A, G, H, U]
        monoidal
    _ = 𝟙 _ ⊗≫ (G ⊗ U) ◁ η_ W W' ▷ K ⊗≫
          G ◁ ((U ⊗ W) ◁ (N.β K h123' W').inv ≫ TC ▷ (K ⊗ W')) ⊗≫
          (G ⊗ H) ◁ eQ ▷ W' ⊗≫ post ⊗≫ 𝟙 _ := by
        rw [N.β_coev (η_ W W') K h123']; monoidal
    _ = 𝟙 _ ⊗≫ (G ⊗ U) ◁ η_ W W' ▷ K ⊗≫ G ◁ TC ▷ (W' ⊗ K) ⊗≫
          (G ⊗ H) ◁ ((α_ Q W' K).hom ≫ Q ◁ (N.β K h123' W').inv ≫ (α_ Q K W').inv ≫
            eQ ▷ W' ≫ (λ_ W').hom) ⊗≫ post ⊗≫ 𝟙 _ := by
        rw [whisker_exchange TC]; monoidal
    _ = 𝟙 _ ⊗≫ (G ⊗ U) ◁ η_ W W' ▷ K ⊗≫ G ◁ TC ▷ (W' ⊗ K) ⊗≫
          (G ⊗ H) ◁ (N.β Q h123 W').hom ▷ K ⊗≫
          (((G ⊗ H) ⊗ W') ◁ eQ ≫ post ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        rw [← N.β_turn h1 h123 h123' eQ W']; monoidal
    _ = 𝟙 _ ⊗≫ (G ⊗ U) ◁ η_ W W' ▷ K ⊗≫ G ◁ TC ▷ (W' ⊗ K) ⊗≫
          (G ⊗ H) ◁ (N.β Q h123 W').hom ▷ K ⊗≫ post ▷ (Q ⊗ K) ⊗≫
          (E ⊗ (D ⊗ S)) ◁ eQ ⊗≫ 𝟙 _ := by
        rw [whisker_exchange post]; monoidal
    _ = 𝟙 _ ⊗≫ (G ⊗ U) ◁ η_ W W' ▷ K ⊗≫ G ◁ TC ▷ (W' ⊗ K) ⊗≫
          ((G ⊗ H) ◁ (N.β Q h123 W').hom ≫ TB ▷ (W' ⊗ Q)) ▷ K ⊗≫
          A ◁ (N.β S h013 W').hom ▷ (Q ⊗ K) ⊗≫
          A ◁ ((ρ_ W').inv ≫ W' ◁ η_ F D ≫ (α_ W' F D).inv ≫
            (N.β F h023 W').inv ▷ D ≫ (α_ F W' D).hom) ▷ ((S ⊗ Q) ⊗ K) ⊗≫
          TA ▷ (W' ⊗ (P ⊗ K)) ⊗≫ E ◁ eW ▷ (P ⊗ K) ⊗≫
          (E ⊗ (D ⊗ S)) ◁ eQ ⊗≫ 𝟙 _ := by
        simp [post, P]; monoidal
    _ = 𝟙 _ ⊗≫ (G ⊗ U) ◁ η_ W W' ▷ K ⊗≫ G ◁ TC ▷ (W' ⊗ K) ⊗≫
          TB ▷ ((Q ⊗ W') ⊗ K) ⊗≫
          A ◁ (𝟙_ C ◁ (N.β (S ⊗ Q) hR W').hom ≫ η_ F D ▷ (W' ⊗ (S ⊗ Q))) ▷ K ⊗≫
          A ◁ (F ◁ (N.β D h023' W').hom) ▷ ((S ⊗ Q) ⊗ K) ⊗≫
          TA ▷ (W' ⊗ (P ⊗ K)) ⊗≫ E ◁ eW ▷ (P ⊗ K) ⊗≫
          (E ⊗ (D ⊗ S)) ◁ eQ ⊗≫ 𝟙 _ := by
        rw [whisker_exchange TB, ← N.β_turn_coev h1 h023 h023' (η_ F D) W',
          N.β_tensor_left S Q h013 h123 hR W']
        monoidal
    _ = 𝟙 _ ⊗≫ (G ⊗ U) ◁ η_ W W' ▷ K ⊗≫ G ◁ TC ▷ (W' ⊗ K) ⊗≫
          TB ▷ ((Q ⊗ W') ⊗ K) ⊗≫
          A ◁ η_ F D ▷ (((S ⊗ Q) ⊗ W') ⊗ K) ⊗≫
          ((A ⊗ F) ◁ (N.β P hP W').hom ≫ TA ▷ (W' ⊗ P)) ▷ K ⊗≫
          E ◁ eW ▷ (P ⊗ K) ⊗≫
          (E ⊗ (D ⊗ S)) ◁ eQ ⊗≫ 𝟙 _ := by
        rw [whisker_exchange (η_ F D), N.β_tensor_left D (S ⊗ Q) h023' hR hP W']; monoidal
    _ = 𝟙 _ ⊗≫ (G ⊗ U) ◁ η_ W W' ▷ K ⊗≫ G ◁ TC ▷ (W' ⊗ K) ⊗≫
          TB ▷ ((Q ⊗ W') ⊗ K) ⊗≫
          A ◁ η_ F D ▷ (((S ⊗ Q) ⊗ W') ⊗ K) ⊗≫ TA ▷ ((P ⊗ W') ⊗ K) ⊗≫
          E ◁ (W ◁ (N.β P hP W').hom ≫ (α_ W W' P).inv ≫ eW ▷ P ≫ (λ_ P).hom) ▷ K ⊗≫
          (E ⊗ (D ⊗ S)) ◁ eQ ⊗≫ 𝟙 _ := by
        rw [whisker_exchange TA]; monoidal
    _ = 𝟙 _ ⊗≫ rightLoop (η_ W W') eW f ▷ K ⊗≫ (E ⊗ (D ⊗ S)) ◁ eQ ⊗≫ 𝟙 _ := by
        rw [N.β_ev eW P hP]; simp [rightLoop, f, P]; monoidal
    _ = _ := by
        rw [h]
        simp only [monoidalComp, MonoidalLinear.smul_whiskerRight, Linear.comp_smul,
          Linear.smul_comp]
        congr 1
        simp [e02, e14, cF, eQ, E, F, D, S, Q, K]
        monoidal

end DefectTQFT.NeutralBraiding

end
