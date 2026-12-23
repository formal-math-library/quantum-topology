import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.MoveDualsZeroOne

/-!
# The coupons of the move `{0, 1}` with the signs changed

The two sides of the move with the signs changed.  Again the strand closed round at the left is
swung to the right, where its return crosses single strands.

* `DefectTQFT.NeutralBraiding.zeroOne_closed_opposite`: the closed strand at the right.
* `DefectTQFT.NeutralBraiding.zeroOne_three_eq_smul_two_opposite`: the two sides.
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

/-- The three tetrahedra with the signs changed, the strand of `012` closed at the right. -/
theorem zeroOne_closed_opposite (hnd : IsNonDegenerate C) (h1 : N.mem (𝟙_ C))
    (h012 : N.mem (triangle (x02ᘁ : C) x01 x12)) (h013 : N.mem (triangle (x03ᘁ : C) x01 x13))
    (h023 : N.mem (triangle (x03ᘁ : C) x02 x23)) (h123 : N.mem (triangle (x13ᘁ : C) x12 x23))
    (hU : N.mem ((x03ᘁ : C) ⊗ (x01 ⊗ (x12 ⊗ x23))))
    (hU' : N.mem ((x03ᘁ : C) ⊗ ((x01 ⊗ x12) ⊗ x23)))
    (hV : N.mem (x02 ⊗ ((x12ᘁ : C) ⊗ (x01ᘁ : C))))
    (hV' : N.mem (((x12ᘁ : C) ⊗ (x01ᘁ : C)) ⊗ ((x02ᘁ : C)ᘁ : C))) {d : k}
    (hd : dim x01 = d • 𝟙 (𝟙_ C)) :
    (𝟙 (triangle (x04ᘁ : C) x02 x24 ⊗ (((triangle (x14ᘁ : C) x12 x24)ᘁ : C) ⊗
      (triangle (x14ᘁ : C) x13 x34 ⊗ triangle (x13ᘁ : C) x12 x23))) ⊗≫
        (triangle (x04ᘁ : C) x02 x24 ⊗ (((triangle (x14ᘁ : C) x12 x24)ᘁ : C) ⊗
          (triangle (x14ᘁ : C) x13 x34 ⊗ triangle (x13ᘁ : C) x12 x23))) ◁
          η_ (triangle (x02ᘁ : C) x01 x12) ((triangle (x02ᘁ : C) x01 x12)ᘁ : C) ⊗≫
        triangle (x04ᘁ : C) x02 x24 ◁ (N.β (triangle (x02ᘁ : C) x01 x12) h012
          (((triangle (x14ᘁ : C) x12 x24)ᘁ : C) ⊗
            (triangle (x14ᘁ : C) x13 x34 ⊗ triangle (x13ᘁ : C) x12 x23))).inv ▷
          ((triangle (x02ᘁ : C) x01 x12)ᘁ : C) ⊗≫
        N.tetraNeg (x04ᘁ : C) x01 x12 x24
          (@ExactPairing.evaluation C _ _ (x02ᘁ : C) x02 (leftDualPairing x02))
          (η_ x14 (x14ᘁ : C)) h012 ▷ ((((triangle (x14ᘁ : C) x12 x24)ᘁ : C) ⊗
            (triangle (x14ᘁ : C) x13 x34 ⊗ triangle (x13ᘁ : C) x12 x23)) ⊗
            ((triangle (x02ᘁ : C) x01 x12)ᘁ : C)) ⊗≫
        triangle (x04ᘁ : C) x01 x14 ◁
          @ExactPairing.evaluation C _ _ ((triangle (x14ᘁ : C) x12 x24)ᘁ : C)
            (triangle (x14ᘁ : C) x12 x24) (leftDualPairing (triangle (x14ᘁ : C) x12 x24)) ▷
              ((triangle (x14ᘁ : C) x13 x34 ⊗ triangle (x13ᘁ : C) x12 x23) ⊗
              ((triangle (x02ᘁ : C) x01 x12)ᘁ : C)) ⊗≫
        N.tetra (x04ᘁ : C) x01 x13 x34
          (@ExactPairing.evaluation C _ _ (x14ᘁ : C) x14 (leftDualPairing x14))
          (η_ x03 (x03ᘁ : C)) h013 ▷ (triangle (x13ᘁ : C) x12 x23 ⊗
            ((triangle (x02ᘁ : C) x01 x12)ᘁ : C)) ⊗≫
        triangle (x04ᘁ : C) x03 x34 ◁ N.tetra (x03ᘁ : C) x01 x12 x23
          (@ExactPairing.evaluation C _ _ (x13ᘁ : C) x13 (leftDualPairing x13))
          (η_ x02 (x02ᘁ : C)) h012 ▷ ((triangle (x02ᘁ : C) x01 x12)ᘁ : C) ⊗≫
        (triangle (x04ᘁ : C) x03 x34 ⊗ triangle (x03ᘁ : C) x02 x23) ◁
          @ExactPairing.evaluation C _ _ ((triangle (x02ᘁ : C) x01 x12)ᘁ : C)
            (triangle (x02ᘁ : C) x01 x12) (leftDualPairing (triangle (x02ᘁ : C) x01 x12)) ⊗≫
              𝟙 (triangle (x04ᘁ : C) x03 x34 ⊗ triangle (x03ᘁ : C) x02 x23)) =
      d • (triangle (x04ᘁ : C) x02 x24 ◁ (((triangle (x14ᘁ : C) x12 x24)ᘁ : C) ◁
        N.tetraNeg (x14ᘁ : C) x12 x23 x34
          (@ExactPairing.evaluation C _ _ (x13ᘁ : C) x13 (leftDualPairing x13))
          (η_ x24 (x24ᘁ : C)) h123 ≫ (α_ _ _ _).inv ≫
          ε_ (triangle (x14ᘁ : C) x12 x24) ((triangle (x14ᘁ : C) x12 x24)ᘁ : C) ▷
            triangle (x24ᘁ : C) x23 x34 ≫ (λ_ _).hom) ≫ N.tetra (x04ᘁ : C) x02 x23 x34
          (@ExactPairing.evaluation C _ _ (x24ᘁ : C) x24 (leftDualPairing x24))
          (η_ x03 (x03ᘁ : C)) h023) := by
  let W := triangle (x02ᘁ : C) x01 x12
  let p := leftDualPairing W
  let A := triangle (x04ᘁ : C) x03 x34
  let E := triangle (x04ᘁ : C) x02 x24
  let R := ((triangle (x14ᘁ : C) x12 x24)ᘁ : C) ⊗ (triangle (x14ᘁ : C) x13 x34 ⊗
    triangle (x13ᘁ : C) x12 x23)
  have hd' : @ExactPairing.coevaluation C _ _ (x01ᘁ : C) x01 (leftDualPairing x01) ≫
      ε_ x01 (x01ᘁ : C) = d • 𝟙 (𝟙_ C) := by
    rw [← PivotalCategoryB.dim_eq]; exact hd
  have h := N.moveZeroOne_eq_opposite (x04' := (x04ᘁ : C)) (x34 := x34) (D := ((triangle (x14ᘁ : C)
    x12 x24)ᘁ : C)) h1
    (η_ x02 (x02ᘁ : C)) (@ExactPairing.evaluation C _ _ (x02ᘁ : C) x02 (leftDualPairing x02)) (η_
      x03 (x03ᘁ : C)) (@ExactPairing.evaluation C _ _ (x13ᘁ : C) x13 (leftDualPairing x13))
    (η_ x14 (x14ᘁ : C)) (@ExactPairing.evaluation C _ _ (x14ᘁ : C) x14 (leftDualPairing x14)) (η_
      x24 (x24ᘁ : C)) (@ExactPairing.evaluation C _ _ (x24ᘁ : C) x24 (leftDualPairing x24))
    (@ExactPairing.coevaluation C _ _ ((x02ᘁ : C)ᘁ : C) (x02ᘁ : C) (leftDualPairing (x02ᘁ : C)))
    (ε_ (x02ᘁ : C) ((x02ᘁ : C)ᘁ : C))
    (@ExactPairing.coevaluation C _ _ (x01ᘁ : C) x01 (leftDualPairing x01)) (ε_ x01 (x01ᘁ : C))
    (@ExactPairing.coevaluation C _ _ (x12ᘁ : C) x12 (leftDualPairing x12)) (ε_ x12 (x12ᘁ : C))
    (@ExactPairing.evaluation C _ _ ((triangle (x14ᘁ : C) x12 x24)ᘁ : C)
            (triangle (x14ᘁ : C) x12 x24) (leftDualPairing (triangle (x14ᘁ : C) x12 x24))) (ε_
              (triangle (x14ᘁ : C) x12 x24) ((triangle (x14ᘁ : C) x12 x24)ᘁ : C))
    h012 h013 h023 h123 hU hU' hV' (N.turnIn_comp_turnOut hnd x02 _ hV hV')
    (leftLoop_cupRight x12 x14 x24) hd'
  rw [← h, ← leftPartialTrace_triangle]
  let h0 : (E ⊗ R) ⊗ W ⟶ W ⊗ (A ⊗ triangle (x03ᘁ : C) x02 x23) := (α_ _ _ _).hom ≫
    E ◁ (N.β W h012 R).inv ≫
    (α_ _ _ _).inv ≫ N.tetraNeg (x04ᘁ : C) x01 x12 x24
          (@ExactPairing.evaluation C _ _ (x02ᘁ : C) x02 (leftDualPairing x02))
          (η_ x14 (x14ᘁ : C)) h012 ▷ R ≫ (α_ _ _ _).hom ≫
    triangle (x04ᘁ : C) x01 x14 ◁ ((α_ _ _ _).inv ≫
      @ExactPairing.evaluation C _ _ ((triangle (x14ᘁ : C) x12 x24)ᘁ : C)
            (triangle (x14ᘁ : C) x12 x24) (leftDualPairing (triangle (x14ᘁ : C) x12 x24)) ▷
              (triangle (x14ᘁ : C) x13 x34 ⊗ triangle (x13ᘁ : C) x12 x23) ≫ (λ_ _).hom) ≫
    (α_ _ _ _).inv ≫ N.tetra (x04ᘁ : C) x01 x13 x34
          (@ExactPairing.evaluation C _ _ (x14ᘁ : C) x14 (leftDualPairing x14))
          (η_ x03 (x03ᘁ : C)) h013 ▷ triangle (x13ᘁ : C) x12 x23 ≫ (α_ _ _ _).hom ≫
    A ◁ N.tetra (x03ᘁ : C) x01 x12 x23
          (@ExactPairing.evaluation C _ _ (x13ᘁ : C) x13 (leftDualPairing x13))
          (η_ x02 (x02ᘁ : C)) h012 ≫ (α_ _ _ _).inv ≫
            (N.β W h012 (A ⊗ triangle (x03ᘁ : C) x02 x23)).inv
  calc _ = @Pivotal.rightPartialTrace C _ _ W (Wᘁ : C) _ p (E ⊗ R) (A ⊗ triangle (x03ᘁ : C) x02 x23)
        (h0 ≫ (N.β W h012 (A ⊗ triangle (x03ᘁ : C) x02 x23)).hom) := by
        simp [h0, Pivotal.rightPartialTrace, A, E, R, W]
        monoidal
    _ = @Pivotal.leftPartialTrace C _ _ W (Wᘁ : C) _ p (E ⊗ R) (A ⊗ triangle (x03ᘁ : C) x02 x23)
        ((N.β W h012 (E ⊗ R)).hom ≫ h0) := (N.leftPartialTrace_swing hnd h012 h0).symm
    _ = _ := by
        congr 1
        simp [h0, N.β_tensor_right W h012 E R, A, E, R, W]

/-- **The two sides of the move `{0, 1}` with the signs changed**, from `024`, the dual of `124`,
`134` to `034`, `023`, the dual of `123`. -/
theorem zeroOne_three_eq_smul_two_opposite (hnd : IsNonDegenerate C) (h1 : N.mem (𝟙_ C))
    (h012 : N.mem (triangle (x02ᘁ : C) x01 x12)) (h013 : N.mem (triangle (x03ᘁ : C) x01 x13))
    (h023 : N.mem (triangle (x03ᘁ : C) x02 x23)) (h123 : N.mem (triangle (x13ᘁ : C) x12 x23))
    (h012' : N.mem ((triangle (x02ᘁ : C) x01 x12)ᘁ : C))
    (hU : N.mem ((x03ᘁ : C) ⊗ (x01 ⊗ (x12 ⊗ x23))))
    (hU' : N.mem ((x03ᘁ : C) ⊗ ((x01 ⊗ x12) ⊗ x23)))
    (hV : N.mem (x02 ⊗ ((x12ᘁ : C) ⊗ (x01ᘁ : C))))
    (hV' : N.mem (((x12ᘁ : C) ⊗ (x01ᘁ : C)) ⊗ ((x02ᘁ : C)ᘁ : C))) {d : k}
    (hd : dim x01 = d • 𝟙 (𝟙_ C)) :
    (𝟙 (triangle (x04ᘁ : C) x02 x24 ⊗ (((triangle (x14ᘁ : C) x12 x24)ᘁ : C) ⊗
      triangle (x14ᘁ : C) x13 x34)) ⊗≫
        (triangle (x04ᘁ : C) x02 x24 ⊗ ((triangle (x14ᘁ : C) x12 x24)ᘁ : C)) ◁
          η_ (triangle (x02ᘁ : C) x01 x12) ((triangle (x02ᘁ : C) x01 x12)ᘁ : C) ▷
          triangle (x14ᘁ : C) x13 x34 ⊗≫
        triangle (x04ᘁ : C) x02 x24 ◁ (N.β (triangle (x02ᘁ : C) x01 x12) h012
          ((triangle (x14ᘁ : C) x12 x24)ᘁ : C)).inv ▷ (((triangle (x02ᘁ : C) x01 x12)ᘁ : C) ⊗
          triangle (x14ᘁ : C) x13 x34) ⊗≫
        N.tetraNeg (x04ᘁ : C) x01 x12 x24
          (@ExactPairing.evaluation C _ _ (x02ᘁ : C) x02 (leftDualPairing x02))
          (η_ x14 (x14ᘁ : C)) h012 ▷ (((triangle (x14ᘁ : C) x12 x24)ᘁ : C) ⊗
            (((triangle (x02ᘁ : C) x01 x12)ᘁ : C) ⊗ triangle (x14ᘁ : C) x13 x34)) ⊗≫
        triangle (x04ᘁ : C) x01 x14 ◁
          @ExactPairing.evaluation C _ _ ((triangle (x14ᘁ : C) x12 x24)ᘁ : C)
            (triangle (x14ᘁ : C) x12 x24) (leftDualPairing (triangle (x14ᘁ : C) x12 x24)) ▷
              (((triangle (x02ᘁ : C) x01 x12)ᘁ : C) ⊗ triangle (x14ᘁ : C) x13 x34) ⊗≫
        triangle (x04ᘁ : C) x01 x14 ◁ (N.β ((triangle (x02ᘁ : C) x01 x12)ᘁ : C) h012'
          (triangle (x14ᘁ : C) x13 x34)).hom ⊗≫
        N.tetra (x04ᘁ : C) x01 x13 x34
          (@ExactPairing.evaluation C _ _ (x14ᘁ : C) x14 (leftDualPairing x14))
          (η_ x03 (x03ᘁ : C)) h013 ▷ ((triangle (x02ᘁ : C) x01 x12)ᘁ : C) ⊗≫
        ((triangle (x04ᘁ : C) x03 x34 ⊗ triangle (x03ᘁ : C) x01 x13) ⊗
          ((triangle (x02ᘁ : C) x01 x12)ᘁ : C)) ◁
          η_ (triangle (x13ᘁ : C) x12 x23) ((triangle (x13ᘁ : C) x12 x23)ᘁ : C) ⊗≫
        (triangle (x04ᘁ : C) x03 x34 ⊗ triangle (x03ᘁ : C) x01 x13) ◁
          (N.β ((triangle (x02ᘁ : C) x01 x12)ᘁ : C) h012' (triangle (x13ᘁ : C) x12 x23)).hom ▷
          ((triangle (x13ᘁ : C) x12 x23)ᘁ : C) ⊗≫
        triangle (x04ᘁ : C) x03 x34 ◁ N.tetra (x03ᘁ : C) x01 x12 x23
          (@ExactPairing.evaluation C _ _ (x13ᘁ : C) x13 (leftDualPairing x13))
          (η_ x02 (x02ᘁ : C)) h012 ▷ (((triangle (x02ᘁ : C) x01 x12)ᘁ : C) ⊗
            ((triangle (x13ᘁ : C) x12 x23)ᘁ : C)) ⊗≫
        (triangle (x04ᘁ : C) x03 x34 ⊗ triangle (x03ᘁ : C) x02 x23) ◁
          @ExactPairing.evaluation C _ _ ((triangle (x02ᘁ : C) x01 x12)ᘁ : C)
            (triangle (x02ᘁ : C) x01 x12) (leftDualPairing (triangle (x02ᘁ : C) x01 x12)) ▷
              ((triangle (x13ᘁ : C) x12 x23)ᘁ : C) ⊗≫
              𝟙 (triangle (x04ᘁ : C) x03 x34 ⊗ (triangle (x03ᘁ : C) x02 x23 ⊗
              ((triangle (x13ᘁ : C) x12 x23)ᘁ : C)))) =
      d • (𝟙 (triangle (x04ᘁ : C) x02 x24 ⊗ (((triangle (x14ᘁ : C) x12 x24)ᘁ : C) ⊗
        triangle (x14ᘁ : C) x13 x34)) ⊗≫
        (triangle (x04ᘁ : C) x02 x24 ⊗ (((triangle (x14ᘁ : C) x12 x24)ᘁ : C) ⊗
          triangle (x14ᘁ : C) x13 x34)) ◁
          η_ (triangle (x13ᘁ : C) x12 x23) ((triangle (x13ᘁ : C) x12 x23)ᘁ : C) ⊗≫
        (triangle (x04ᘁ : C) x02 x24 ⊗ ((triangle (x14ᘁ : C) x12 x24)ᘁ : C)) ◁
          N.tetraNeg (x14ᘁ : C) x12 x23 x34
          (@ExactPairing.evaluation C _ _ (x13ᘁ : C) x13 (leftDualPairing x13))
          (η_ x24 (x24ᘁ : C)) h123 ▷ ((triangle (x13ᘁ : C) x12 x23)ᘁ : C) ⊗≫
        triangle (x04ᘁ : C) x02 x24 ◁ ε_ (triangle (x14ᘁ : C) x12 x24)
            ((triangle (x14ᘁ : C) x12 x24)ᘁ : C) ▷ (triangle (x24ᘁ : C) x23 x34 ⊗ ((triangle (x13ᘁ : C) x12 x23)ᘁ : C)) ⊗≫
        N.tetra (x04ᘁ : C) x02 x23 x34
          (@ExactPairing.evaluation C _ _ (x24ᘁ : C) x24 (leftDualPairing x24))
          (η_ x03 (x03ᘁ : C)) h023 ▷ ((triangle (x13ᘁ : C) x12 x23)ᘁ : C) ⊗≫
            𝟙 (triangle (x04ᘁ : C) x03 x34 ⊗ (triangle (x03ᘁ : C) x02 x23 ⊗
            ((triangle (x13ᘁ : C) x12 x23)ᘁ : C)))) := by
  let W := triangle (x02ᘁ : C) x01 x12
  let W' := (Wᘁ : C)
  let K := ((triangle (x13ᘁ : C) x12 x23)ᘁ : C)
  let Q := triangle (x13ᘁ : C) x12 x23
  let S := triangle (x14ᘁ : C) x13 x34
  let D := ((triangle (x14ᘁ : C) x12 x24)ᘁ : C)
  let A := triangle (x04ᘁ : C) x03 x34
  let F := triangle (x03ᘁ : C) x01 x13
  let G := triangle (x04ᘁ : C) x01 x14
  let E := triangle (x04ᘁ : C) x02 x24
  let p := leftDualPairing W
  let ev := @ExactPairing.evaluation C _ _ W' W p
  let tA := N.tetra (x04ᘁ : C) x01 x13 x34
          (@ExactPairing.evaluation C _ _ (x14ᘁ : C) x14 (leftDualPairing x14))
          (η_ x03 (x03ᘁ : C)) h013
  let b : ((A ⊗ F) ⊗ Q) ⊗ W' ⟶ A ⊗ triangle (x03ᘁ : C) x02 x23 :=
    𝟙 _ ⊗≫ A ◁ N.tetra (x03ᘁ : C) x01 x12 x23
          (@ExactPairing.evaluation C _ _ (x13ᘁ : C) x13 (leftDualPairing x13))
          (η_ x02 (x02ᘁ : C)) h012 ▷ W' ⊗≫ (A ⊗ triangle (x03ᘁ : C) x02 x23) ◁ ev ⊗≫ 𝟙 _
  let L : (E ⊗ D) ⊗ W ⟶ G :=
    𝟙 _ ⊗≫ E ◁ (N.β W h012 D).inv ⊗≫ N.tetraNeg (x04ᘁ : C) x01 x12 x24
          (@ExactPairing.evaluation C _ _ (x02ᘁ : C) x02 (leftDualPairing x02))
          (η_ x14 (x14ᘁ : C)) h012 ▷ D ⊗≫ G ◁
            @ExactPairing.evaluation C _ _ ((triangle (x14ᘁ : C) x12 x24)ᘁ : C)
            (triangle (x14ᘁ : C) x12 x24) (leftDualPairing (triangle (x14ᘁ : C) x12 x24)) ⊗≫ 𝟙 _
  let M : (E ⊗ D) ⊗ S ⟶ (A ⊗ F) ⊗ W' :=
    𝟙 _ ⊗≫ (E ⊗ D) ◁ η_ W W' ▷ S ⊗≫ L ▷ (W' ⊗ S) ⊗≫ G ◁ (N.β W' h012' S).hom ⊗≫ tA ▷ W' ⊗≫ 𝟙 _
  have hsplit : (N.β W h012 (D ⊗ (S ⊗ Q))).inv = (α_ _ _ _).hom ≫ D ◁ (N.β W h012 (S ⊗ Q)).inv ≫
      (α_ _ _ _).inv ≫ (N.β W h012 D).inv ▷ (S ⊗ Q) ≫ (α_ _ _ _).hom := by
    refine Iso.inv_ext ?_
    rw [N.β_tensor_right W h012 D (S ⊗ Q)]
    simp
  have hM : d • (triangle (x04ᘁ : C) x02 x24 ◁ (((triangle (x14ᘁ : C) x12 x24)ᘁ : C) ◁
    N.tetraNeg (x14ᘁ : C) x12 x23 x34
          (@ExactPairing.evaluation C _ _ (x13ᘁ : C) x13 (leftDualPairing x13))
          (η_ x24 (x24ᘁ : C)) h123 ≫ (α_ _ _ _).inv ≫
        ε_ (triangle (x14ᘁ : C) x12 x24) ((triangle (x14ᘁ : C) x12 x24)ᘁ : C) ▷
          triangle (x24ᘁ : C) x23 x34 ≫ (λ_ _).hom) ≫ N.tetra (x04ᘁ : C) x02 x23 x34
          (@ExactPairing.evaluation C _ _ (x24ᘁ : C) x24 (leftDualPairing x24))
          (η_ x03 (x03ᘁ : C)) h023) =
      (𝟙 (E ⊗ (D ⊗ (S ⊗ Q))) ⊗≫ M ▷ Q ⊗≫ (A ⊗ F) ◁ (N.β W' h012' Q).hom ⊗≫ b) := by
    refine (N.zeroOne_closed_opposite hnd h1 h012 h013 h023 h123 hU hU' hV hV' hd).symm.trans ?_
    calc _ = 𝟙 _ ⊗≫ (E ⊗ D) ◁ ((ρ_ (S ⊗ Q)).inv ≫ (S ⊗ Q) ◁ η_ W W' ≫ (α_ _ _ _).inv ≫
              (N.β W h012 (S ⊗ Q)).inv ▷ W' ≫ (α_ _ _ _).hom) ⊗≫
            L ▷ ((S ⊗ Q) ⊗ W') ⊗≫ tA ▷ (Q ⊗ W') ⊗≫ b := by
          rw [hsplit]
          simp [b, L, tA, ev, W, W', Q, S, D, E, A, G, F]; monoidal
      _ = 𝟙 _ ⊗≫ (E ⊗ D) ◁ η_ W W' ▷ (S ⊗ Q) ⊗≫
            (((E ⊗ D) ⊗ W) ◁ (N.β W' h012' (S ⊗ Q)).hom ≫ L ▷ ((S ⊗ Q) ⊗ W')) ⊗≫
            tA ▷ (Q ⊗ W') ⊗≫ b := by
          rw [← N.β_turn_coev h1 h012 h012' (η_ W W') (S ⊗ Q)]; monoidal
      _ = 𝟙 _ ⊗≫ (E ⊗ D) ◁ η_ W W' ▷ (S ⊗ Q) ⊗≫ L ▷ (W' ⊗ (S ⊗ Q)) ⊗≫
            G ◁ (N.β W' h012' S).hom ▷ Q ⊗≫
            ((G ⊗ S) ◁ (N.β W' h012' Q).hom ≫ tA ▷ (Q ⊗ W')) ⊗≫ b := by
          rw [whisker_exchange, N.β_tensor_right W' h012' S Q]; monoidal
      _ = 𝟙 _ ⊗≫ M ▷ Q ⊗≫ (A ⊗ F) ◁ (N.β W' h012' Q).hom ⊗≫ b := by
          rw [whisker_exchange]; simp [M]; monoidal
  let rhs := triangle (x04ᘁ : C) x02 x24 ◁ (((triangle (x14ᘁ : C) x12 x24)ᘁ : C) ◁
    N.tetraNeg (x14ᘁ : C) x12 x23 x34
          (@ExactPairing.evaluation C _ _ (x13ᘁ : C) x13 (leftDualPairing x13))
          (η_ x24 (x24ᘁ : C)) h123 ≫ (α_ _ _ _).inv ≫
      ε_ (triangle (x14ᘁ : C) x12 x24) ((triangle (x14ᘁ : C) x12 x24)ᘁ : C) ▷
        triangle (x24ᘁ : C) x23 x34 ≫ (λ_ _).hom) ≫ N.tetra (x04ᘁ : C) x02 x23 x34
          (@ExactPairing.evaluation C _ _ (x24ᘁ : C) x24 (leftDualPairing x24))
          (η_ x03 (x03ᘁ : C)) h023
  calc _ = 𝟙 _ ⊗≫ (M ▷ 𝟙_ C ≫ ((A ⊗ F) ⊗ W') ◁ η_ Q K) ⊗≫
          (A ⊗ F) ◁ (N.β W' h012' Q).hom ▷ K ⊗≫ b ▷ K ⊗≫ 𝟙 _ := by
        dsimp only [b, L, M, tA, ev, W, W', K, Q, S, D, E, A, G, F]; monoidal
    _ = 𝟙 _ ⊗≫ (E ⊗ (D ⊗ S)) ◁ η_ Q K ⊗≫
          (𝟙 (E ⊗ (D ⊗ (S ⊗ Q))) ⊗≫ M ▷ Q ⊗≫ (A ⊗ F) ◁ (N.β W' h012' Q).hom ⊗≫ b) ▷ K ⊗≫
          𝟙 _ := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (E ⊗ (D ⊗ S)) ◁ η_ Q K ⊗≫ (d • rhs) ▷ K ⊗≫ 𝟙 _ := by rw [hM]
    _ = _ := by
        simp only [monoidalComp, MonoidalLinear.smul_whiskerRight, Linear.comp_smul,
          Linear.smul_comp]
        congr 1
        simp [rhs, K, Q, S, D, E]; monoidal

end DefectTQFT.NeutralBraiding

end
