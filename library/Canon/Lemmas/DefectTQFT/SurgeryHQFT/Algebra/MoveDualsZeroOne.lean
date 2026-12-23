import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.MoveDuals
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.MoveTurnCaps

/-!
# The coupons of the move `{0, 1}` with the duals of a pivotal category

The two sides of the move as they are read from its ball.  In a spherical category with
non-degenerate traces the strand closed round at the left may be swung to the right; there the
return crosses single strands, as in the ball.

* `DefectTQFT.NeutralBraiding.zeroOne_closed`: the closed strand at the right.
* `DefectTQFT.NeutralBraiding.zeroOne_three_eq_smul_two`: the two sides.
-/

open CategoryTheory MonoidalCategory
open CategoryTheory.PivotalCategoryB (leftDualPairing dim)

noncomputable section

universe w v u

namespace DefectTQFT.NeutralBraiding

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (N : NeutralBraiding C)
  [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C]
  {x01 x02 x03 x04 x12 x13 x14 x23 x24 x34 : C} {k : Type w} [Semiring k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The three tetrahedra of the move `{0, 1}` with the strand of `012` closed at the right. -/
theorem zeroOne_closed (hnd : IsNonDegenerate C) (h1 : N.mem (𝟙_ C))
    (h012 : N.mem (triangle (x02ᘁ : C) x01 x12)) (h013 : N.mem (triangle (x03ᘁ : C) x01 x13))
    (h023 : N.mem (triangle (x03ᘁ : C) x02 x23)) (h123 : N.mem (triangle (x13ᘁ : C) x12 x23))
    (hU : N.mem ((x03ᘁ : C) ⊗ (x01 ⊗ (x12 ⊗ x23))))
    (hU' : N.mem ((x03ᘁ : C) ⊗ ((x01 ⊗ x12) ⊗ x23)))
    (hV : N.mem (x02 ⊗ ((x12ᘁ : C) ⊗ (x01ᘁ : C))))
    (hV' : N.mem (((x12ᘁ : C) ⊗ (x01ᘁ : C)) ⊗ ((x02ᘁ : C)ᘁ : C))) {d : k}
    (hd : dim x01 = d • 𝟙 (𝟙_ C)) :
    (𝟙 (triangle (x04ᘁ : C) x03 x34 ⊗ triangle (x03ᘁ : C) x02 x23) ⊗≫
        (triangle (x04ᘁ : C) x03 x34 ⊗ triangle (x03ᘁ : C) x02 x23) ◁
          η_ (triangle (x02ᘁ : C) x01 x12) ((triangle (x02ᘁ : C) x01 x12)ᘁ : C) ⊗≫
        triangle (x04ᘁ : C) x03 x34 ◁
          N.tetraNeg (x03ᘁ : C) x01 x12 x23
            (@ExactPairing.evaluation C _ _ (x02ᘁ : C) x02 (leftDualPairing x02))
            (η_ x13 (x13ᘁ : C)) h012 ▷ ((triangle (x02ᘁ : C) x01 x12)ᘁ : C) ⊗≫
        N.tetraNeg (x04ᘁ : C) x01 x13 x34
            (@ExactPairing.evaluation C _ _ (x03ᘁ : C) x03 (leftDualPairing x03))
            (η_ x14 (x14ᘁ : C)) h013 ▷
          (triangle (x13ᘁ : C) x12 x23 ⊗ ((triangle (x02ᘁ : C) x01 x12)ᘁ : C)) ⊗≫
        triangle (x04ᘁ : C) x01 x14 ◁
          η_ (triangle (x14ᘁ : C) x12 x24) ((triangle (x14ᘁ : C) x12 x24)ᘁ : C) ▷
          ((triangle (x14ᘁ : C) x13 x34 ⊗ triangle (x13ᘁ : C) x12 x23) ⊗
            ((triangle (x02ᘁ : C) x01 x12)ᘁ : C)) ⊗≫
        N.tetra (x04ᘁ : C) x01 x12 x24
            (@ExactPairing.evaluation C _ _ (x14ᘁ : C) x14 (leftDualPairing x14))
            (η_ x02 (x02ᘁ : C)) h012 ▷
          ((((triangle (x14ᘁ : C) x12 x24)ᘁ : C) ⊗
            (triangle (x14ᘁ : C) x13 x34 ⊗ triangle (x13ᘁ : C) x12 x23)) ⊗
            ((triangle (x02ᘁ : C) x01 x12)ᘁ : C)) ⊗≫
        triangle (x04ᘁ : C) x02 x24 ◁
          (N.β (triangle (x02ᘁ : C) x01 x12) h012
            (((triangle (x14ᘁ : C) x12 x24)ᘁ : C) ⊗
              (triangle (x14ᘁ : C) x13 x34 ⊗ triangle (x13ᘁ : C) x12 x23))).hom ▷
          ((triangle (x02ᘁ : C) x01 x12)ᘁ : C) ⊗≫
        (triangle (x04ᘁ : C) x02 x24 ⊗ (((triangle (x14ᘁ : C) x12 x24)ᘁ : C) ⊗
            (triangle (x14ᘁ : C) x13 x34 ⊗ triangle (x13ᘁ : C) x12 x23))) ◁
          @ExactPairing.evaluation C _ _ ((triangle (x02ᘁ : C) x01 x12)ᘁ : C)
            (triangle (x02ᘁ : C) x01 x12) (leftDualPairing (triangle (x02ᘁ : C) x01 x12)) ⊗≫
        𝟙 (triangle (x04ᘁ : C) x02 x24 ⊗ (((triangle (x14ᘁ : C) x12 x24)ᘁ : C) ⊗
            (triangle (x14ᘁ : C) x13 x34 ⊗ triangle (x13ᘁ : C) x12 x23)))) =
      d • (N.tetraNeg (x04ᘁ : C) x02 x23 x34
            (@ExactPairing.evaluation C _ _ (x03ᘁ : C) x03 (leftDualPairing x03))
            (η_ x24 (x24ᘁ : C)) h023 ≫
        triangle (x04ᘁ : C) x02 x24 ◁ ((λ_ _).inv ≫
          @ExactPairing.coevaluation C _ _ ((triangle (x14ᘁ : C) x12 x24)ᘁ : C)
            (triangle (x14ᘁ : C) x12 x24) (leftDualPairing (triangle (x14ᘁ : C) x12 x24)) ▷
            triangle (x24ᘁ : C) x23 x34 ≫ (α_ _ _ _).hom ≫
          ((triangle (x14ᘁ : C) x12 x24)ᘁ : C) ◁ N.tetra (x14ᘁ : C) x12 x23 x34
            (@ExactPairing.evaluation C _ _ (x24ᘁ : C) x24 (leftDualPairing x24))
            (η_ x13 (x13ᘁ : C)) h123)) := by
  let W := triangle (x02ᘁ : C) x01 x12
  let p := leftDualPairing W
  let A := triangle (x04ᘁ : C) x03 x34 ⊗ triangle (x03ᘁ : C) x02 x23
  let E := triangle (x04ᘁ : C) x02 x24
  let R := ((triangle (x14ᘁ : C) x12 x24)ᘁ : C) ⊗
    (triangle (x14ᘁ : C) x13 x34 ⊗ triangle (x13ᘁ : C) x12 x23)
  have hd' : @ExactPairing.coevaluation C _ _ (x01ᘁ : C) x01 (leftDualPairing x01) ≫
      ε_ x01 (x01ᘁ : C) = d • 𝟙 (𝟙_ C) := by
    rw [← PivotalCategoryB.dim_eq]; exact hd
  have h := N.moveZeroOne_eq (x04' := (x04ᘁ : C)) (x34 := x34)
    (D := ((triangle (x14ᘁ : C) x12 x24)ᘁ : C)) h1 (η_ x02 (x02ᘁ : C))
    (@ExactPairing.evaluation C _ _ (x02ᘁ : C) x02 (leftDualPairing x02))
    (@ExactPairing.evaluation C _ _ (x03ᘁ : C) x03 (leftDualPairing x03))
    (η_ x13 (x13ᘁ : C)) (η_ x14 (x14ᘁ : C))
    (@ExactPairing.evaluation C _ _ (x14ᘁ : C) x14 (leftDualPairing x14))
    (η_ x24 (x24ᘁ : C)) (@ExactPairing.evaluation C _ _ (x24ᘁ : C) x24 (leftDualPairing x24))
    (@ExactPairing.coevaluation C _ _ ((x02ᘁ : C)ᘁ : C) (x02ᘁ : C) (leftDualPairing (x02ᘁ : C)))
    (ε_ (x02ᘁ : C) ((x02ᘁ : C)ᘁ : C))
    (@ExactPairing.coevaluation C _ _ (x01ᘁ : C) x01 (leftDualPairing x01)) (ε_ x01 (x01ᘁ : C))
    (@ExactPairing.coevaluation C _ _ (x12ᘁ : C) x12 (leftDualPairing x12)) (ε_ x12 (x12ᘁ : C))
    (η_ (triangle (x14ᘁ : C) x12 x24) ((triangle (x14ᘁ : C) x12 x24)ᘁ : C))
    (@ExactPairing.coevaluation C _ _ ((triangle (x14ᘁ : C) x12 x24)ᘁ : C)
      (triangle (x14ᘁ : C) x12 x24) (leftDualPairing (triangle (x14ᘁ : C) x12 x24)))
    h012 h013 h023 h123 hU hU' hV' (N.turnIn_comp_turnOut hnd x02 _ hV hV')
    (leftLoop_capRight x12 x14 x24) hd'
  rw [← h, ← leftPartialTrace_triangle]
  let h0 : A ⊗ W ⟶ W ⊗ (E ⊗ R) := (α_ _ _ _).hom ≫
    triangle (x04ᘁ : C) x03 x34 ◁ N.tetraNeg (x03ᘁ : C) x01 x12 x23
        (@ExactPairing.evaluation C _ _ (x02ᘁ : C) x02 (leftDualPairing x02))
        (η_ x13 (x13ᘁ : C)) h012 ≫ (α_ _ _ _).inv ≫
      N.tetraNeg (x04ᘁ : C) x01 x13 x34
          (@ExactPairing.evaluation C _ _ (x03ᘁ : C) x03 (leftDualPairing x03))
          (η_ x14 (x14ᘁ : C)) h013 ▷ triangle (x13ᘁ : C) x12 x23 ≫ (α_ _ _ _).hom ≫
      triangle (x04ᘁ : C) x01 x14 ◁ ((λ_ _).inv ≫
        η_ (triangle (x14ᘁ : C) x12 x24) ((triangle (x14ᘁ : C) x12 x24)ᘁ : C) ▷
          (triangle (x14ᘁ : C) x13 x34 ⊗ triangle (x13ᘁ : C) x12 x23) ≫ (α_ _ _ _).hom) ≫
      (α_ _ _ _).inv ≫
      N.tetra (x04ᘁ : C) x01 x12 x24
          (@ExactPairing.evaluation C _ _ (x14ᘁ : C) x14 (leftDualPairing x14))
          (η_ x02 (x02ᘁ : C)) h012 ▷ R ≫
      (N.β W h012 E).inv ▷ R ≫ (α_ _ _ _).hom
  refine Eq.trans ?_ (N.leftPartialTrace_swing hnd h012 h0).symm
  simp [h0, Pivotal.rightPartialTrace, N.β_tensor_right W h012 E R, A, E, R, W]
  monoidal

/-- **The two sides of the move `{0, 1}`**, from `034`, `023`, the dual of `123` to `024`, the
dual of `124`, `134`. -/
theorem zeroOne_three_eq_smul_two (hnd : IsNonDegenerate C) (h1 : N.mem (𝟙_ C))
    (h012 : N.mem (triangle (x02ᘁ : C) x01 x12)) (h013 : N.mem (triangle (x03ᘁ : C) x01 x13))
    (h023 : N.mem (triangle (x03ᘁ : C) x02 x23)) (h123 : N.mem (triangle (x13ᘁ : C) x12 x23))
    (h012' : N.mem ((triangle (x02ᘁ : C) x01 x12)ᘁ : C))
    (hU : N.mem ((x03ᘁ : C) ⊗ (x01 ⊗ (x12 ⊗ x23))))
    (hU' : N.mem ((x03ᘁ : C) ⊗ ((x01 ⊗ x12) ⊗ x23)))
    (hV : N.mem (x02 ⊗ ((x12ᘁ : C) ⊗ (x01ᘁ : C))))
    (hV' : N.mem (((x12ᘁ : C) ⊗ (x01ᘁ : C)) ⊗ ((x02ᘁ : C)ᘁ : C))) {d : k}
    (hd : dim x01 = d • 𝟙 (𝟙_ C)) :
    (𝟙 (triangle (x04ᘁ : C) x03 x34 ⊗ (triangle (x03ᘁ : C) x02 x23 ⊗
          ((triangle (x13ᘁ : C) x12 x23)ᘁ : C))) ⊗≫
        (triangle (x04ᘁ : C) x03 x34 ⊗ triangle (x03ᘁ : C) x02 x23) ◁
          η_ (triangle (x02ᘁ : C) x01 x12) ((triangle (x02ᘁ : C) x01 x12)ᘁ : C) ▷
          ((triangle (x13ᘁ : C) x12 x23)ᘁ : C) ⊗≫
        triangle (x04ᘁ : C) x03 x34 ◁
          N.tetraNeg (x03ᘁ : C) x01 x12 x23
            (@ExactPairing.evaluation C _ _ (x02ᘁ : C) x02 (leftDualPairing x02))
            (η_ x13 (x13ᘁ : C)) h012 ▷ (((triangle (x02ᘁ : C) x01 x12)ᘁ : C) ⊗
              ((triangle (x13ᘁ : C) x12 x23)ᘁ : C)) ⊗≫
        (triangle (x04ᘁ : C) x03 x34 ⊗ triangle (x03ᘁ : C) x01 x13) ◁
          (N.β ((triangle (x02ᘁ : C) x01 x12)ᘁ : C) h012' (triangle (x13ᘁ : C) x12 x23)).inv ▷
          ((triangle (x13ᘁ : C) x12 x23)ᘁ : C) ⊗≫
        ((triangle (x04ᘁ : C) x03 x34 ⊗ triangle (x03ᘁ : C) x01 x13) ⊗
            ((triangle (x02ᘁ : C) x01 x12)ᘁ : C)) ◁
          @ExactPairing.evaluation C _ _ ((triangle (x13ᘁ : C) x12 x23)ᘁ : C)
            (triangle (x13ᘁ : C) x12 x23) (leftDualPairing (triangle (x13ᘁ : C) x12 x23)) ⊗≫
        N.tetraNeg (x04ᘁ : C) x01 x13 x34
            (@ExactPairing.evaluation C _ _ (x03ᘁ : C) x03 (leftDualPairing x03))
            (η_ x14 (x14ᘁ : C)) h013 ▷ ((triangle (x02ᘁ : C) x01 x12)ᘁ : C) ⊗≫
        triangle (x04ᘁ : C) x01 x14 ◁
          (N.β ((triangle (x02ᘁ : C) x01 x12)ᘁ : C) h012' (triangle (x14ᘁ : C) x13 x34)).inv ⊗≫
        triangle (x04ᘁ : C) x01 x14 ◁
          η_ (triangle (x14ᘁ : C) x12 x24) ((triangle (x14ᘁ : C) x12 x24)ᘁ : C) ▷
          (((triangle (x02ᘁ : C) x01 x12)ᘁ : C) ⊗ triangle (x14ᘁ : C) x13 x34) ⊗≫
        N.tetra (x04ᘁ : C) x01 x12 x24
            (@ExactPairing.evaluation C _ _ (x14ᘁ : C) x14 (leftDualPairing x14))
            (η_ x02 (x02ᘁ : C)) h012 ▷
          (((triangle (x14ᘁ : C) x12 x24)ᘁ : C) ⊗
            (((triangle (x02ᘁ : C) x01 x12)ᘁ : C) ⊗ triangle (x14ᘁ : C) x13 x34)) ⊗≫
        triangle (x04ᘁ : C) x02 x24 ◁
          (N.β (triangle (x02ᘁ : C) x01 x12) h012 ((triangle (x14ᘁ : C) x12 x24)ᘁ : C)).hom ▷
          (((triangle (x02ᘁ : C) x01 x12)ᘁ : C) ⊗ triangle (x14ᘁ : C) x13 x34) ⊗≫
        (triangle (x04ᘁ : C) x02 x24 ⊗ ((triangle (x14ᘁ : C) x12 x24)ᘁ : C)) ◁
          @ExactPairing.evaluation C _ _ ((triangle (x02ᘁ : C) x01 x12)ᘁ : C)
            (triangle (x02ᘁ : C) x01 x12) (leftDualPairing (triangle (x02ᘁ : C) x01 x12)) ▷
          triangle (x14ᘁ : C) x13 x34 ⊗≫
        𝟙 (triangle (x04ᘁ : C) x02 x24 ⊗
          (((triangle (x14ᘁ : C) x12 x24)ᘁ : C) ⊗ triangle (x14ᘁ : C) x13 x34))) =
      d • (𝟙 (triangle (x04ᘁ : C) x03 x34 ⊗ (triangle (x03ᘁ : C) x02 x23 ⊗
          ((triangle (x13ᘁ : C) x12 x23)ᘁ : C))) ⊗≫
        N.tetraNeg (x04ᘁ : C) x02 x23 x34
            (@ExactPairing.evaluation C _ _ (x03ᘁ : C) x03 (leftDualPairing x03))
            (η_ x24 (x24ᘁ : C)) h023 ▷ ((triangle (x13ᘁ : C) x12 x23)ᘁ : C) ⊗≫
        triangle (x04ᘁ : C) x02 x24 ◁
          @ExactPairing.coevaluation C _ _ ((triangle (x14ᘁ : C) x12 x24)ᘁ : C)
            (triangle (x14ᘁ : C) x12 x24) (leftDualPairing (triangle (x14ᘁ : C) x12 x24)) ▷
          (triangle (x24ᘁ : C) x23 x34 ⊗ ((triangle (x13ᘁ : C) x12 x23)ᘁ : C)) ⊗≫
        (triangle (x04ᘁ : C) x02 x24 ⊗ ((triangle (x14ᘁ : C) x12 x24)ᘁ : C)) ◁
          N.tetra (x14ᘁ : C) x12 x23 x34
            (@ExactPairing.evaluation C _ _ (x24ᘁ : C) x24 (leftDualPairing x24))
            (η_ x13 (x13ᘁ : C)) h123 ▷ ((triangle (x13ᘁ : C) x12 x23)ᘁ : C) ⊗≫
        ((triangle (x04ᘁ : C) x02 x24 ⊗ ((triangle (x14ᘁ : C) x12 x24)ᘁ : C)) ⊗
            triangle (x14ᘁ : C) x13 x34) ◁
          @ExactPairing.evaluation C _ _ ((triangle (x13ᘁ : C) x12 x23)ᘁ : C)
            (triangle (x13ᘁ : C) x12 x23) (leftDualPairing (triangle (x13ᘁ : C) x12 x23)) ⊗≫
        𝟙 (triangle (x04ᘁ : C) x02 x24 ⊗
          (((triangle (x14ᘁ : C) x12 x24)ᘁ : C) ⊗ triangle (x14ᘁ : C) x13 x34))) := by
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
  let evQ := @ExactPairing.evaluation C _ _ K Q (leftDualPairing Q)
  let tB := N.tetraNeg (x04ᘁ : C) x01 x13 x34
    (@ExactPairing.evaluation C _ _ (x03ᘁ : C) x03 (leftDualPairing x03))
    (η_ x14 (x14ᘁ : C)) h013
  let a : A ⊗ triangle (x03ᘁ : C) x02 x23 ⟶ ((A ⊗ F) ⊗ Q) ⊗ W' :=
    𝟙 _ ⊗≫ (A ⊗ triangle (x03ᘁ : C) x02 x23) ◁ η_ W W' ⊗≫
      A ◁ N.tetraNeg (x03ᘁ : C) x01 x12 x23
        (@ExactPairing.evaluation C _ _ (x02ᘁ : C) x02 (leftDualPairing x02))
        (η_ x13 (x13ᘁ : C)) h012 ▷ W' ⊗≫ 𝟙 _
  let L : G ⟶ (E ⊗ D) ⊗ W :=
    𝟙 _ ⊗≫ G ◁ η_ (triangle (x14ᘁ : C) x12 x24) D ⊗≫
      N.tetra (x04ᘁ : C) x01 x12 x24
          (@ExactPairing.evaluation C _ _ (x14ᘁ : C) x14 (leftDualPairing x14))
          (η_ x02 (x02ᘁ : C)) h012 ▷ D ⊗≫ E ◁ (N.β W h012 D).hom ⊗≫ 𝟙 _
  let M : (A ⊗ F) ⊗ W' ⟶ (E ⊗ D) ⊗ S :=
    𝟙 _ ⊗≫ tB ▷ W' ⊗≫ G ◁ (N.β W' h012' S).inv ⊗≫ L ▷ (W' ⊗ S) ⊗≫
      (E ⊗ D) ◁ ev ▷ S ⊗≫ 𝟙 _
  have hpair : ∀ Y : C, (N.β W h012 Y).hom ▷ W' ≫ (α_ Y W W').hom ≫ Y ◁ ev ≫ (ρ_ Y).hom =
      (α_ W Y W').hom ≫ W ◁ (N.β W' h012' Y).inv ≫ (α_ W W' Y).inv ≫ ev ▷ Y ≫ (λ_ Y).hom := by
    intro Y
    rw [← N.β_pair h1 h012 h012' ev Y]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, Iso.hom_inv_id_assoc]
  have hsplit : (N.β W' h012' (S ⊗ Q)).inv = (α_ _ _ _).hom ≫ S ◁ (N.β W' h012' Q).inv ≫
      (α_ _ _ _).inv ≫ (N.β W' h012' S).inv ▷ Q ≫ (α_ _ _ _).hom := by
    refine Iso.inv_ext ?_
    rw [N.β_tensor_right W' h012' S Q]
    simp
  have hM : d • (N.tetraNeg (x04ᘁ : C) x02 x23 x34
          (@ExactPairing.evaluation C _ _ (x03ᘁ : C) x03 (leftDualPairing x03))
          (η_ x24 (x24ᘁ : C)) h023 ≫
        E ◁ ((λ_ _).inv ≫
          @ExactPairing.coevaluation C _ _ D (triangle (x14ᘁ : C) x12 x24)
            (leftDualPairing (triangle (x14ᘁ : C) x12 x24)) ▷ triangle (x24ᘁ : C) x23 x34 ≫
          (α_ _ _ _).hom ≫ D ◁ N.tetra (x14ᘁ : C) x12 x23 x34
            (@ExactPairing.evaluation C _ _ (x24ᘁ : C) x24 (leftDualPairing x24))
            (η_ x13 (x13ᘁ : C)) h123)) =
      a ⊗≫ (A ⊗ F) ◁ (N.β W' h012' Q).inv ⊗≫ M ▷ Q ⊗≫ 𝟙 _ := by
    refine (N.zeroOne_closed hnd h1 h012 h013 h023 h123 hU hU' hV hV' hd).symm.trans ?_
    calc _ = a ⊗≫ tB ▷ (Q ⊗ W') ⊗≫ L ▷ ((S ⊗ Q) ⊗ W') ⊗≫
            (E ⊗ D) ◁ ((N.β W h012 (S ⊗ Q)).hom ▷ W' ≫ (α_ (S ⊗ Q) W W').hom ≫
              (S ⊗ Q) ◁ ev ≫ (ρ_ (S ⊗ Q)).hom) ⊗≫ 𝟙 _ := by
          simp [a, L, tB, ev, W, W', Q, S, D, E, A, G, F, N.β_tensor_right W h012 D (S ⊗ Q)]
          monoidal
      _ = a ⊗≫ tB ▷ (Q ⊗ W') ⊗≫
            (L ▷ ((S ⊗ Q) ⊗ W') ≫ ((E ⊗ D) ⊗ W) ◁ (N.β W' h012' (S ⊗ Q)).inv) ⊗≫
            (E ⊗ D) ◁ ev ▷ (S ⊗ Q) ⊗≫ 𝟙 _ := by
          rw [hpair]; monoidal
      _ = a ⊗≫ (tB ▷ (Q ⊗ W') ≫ (G ⊗ S) ◁ (N.β W' h012' Q).inv) ⊗≫
            G ◁ (N.β W' h012' S).inv ▷ Q ⊗≫ L ▷ (W' ⊗ (S ⊗ Q)) ⊗≫
            (E ⊗ D) ◁ ev ▷ (S ⊗ Q) ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange L, hsplit]; monoidal
      _ = a ⊗≫ (A ⊗ F) ◁ (N.β W' h012' Q).inv ⊗≫ M ▷ Q ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange tB]; simp [M]; monoidal
  let rhs := N.tetraNeg (x04ᘁ : C) x02 x23 x34
      (@ExactPairing.evaluation C _ _ (x03ᘁ : C) x03 (leftDualPairing x03))
      (η_ x24 (x24ᘁ : C)) h023 ≫
    E ◁ ((λ_ _).inv ≫
      @ExactPairing.coevaluation C _ _ D (triangle (x14ᘁ : C) x12 x24)
        (leftDualPairing (triangle (x14ᘁ : C) x12 x24)) ▷ triangle (x24ᘁ : C) x23 x34 ≫
      (α_ _ _ _).hom ≫ D ◁ N.tetra (x14ᘁ : C) x12 x23 x34
        (@ExactPairing.evaluation C _ _ (x24ᘁ : C) x24 (leftDualPairing x24))
        (η_ x13 (x13ᘁ : C)) h123)
  calc _ = 𝟙 _ ⊗≫ a ▷ K ⊗≫ (A ⊗ F) ◁ (N.β W' h012' Q).inv ▷ K ⊗≫
          (((A ⊗ F) ⊗ W') ◁ evQ ≫ M ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        simp [a, L, M, tB, ev, evQ, W, W', K, Q, S, D, E, A, G, F]; monoidal
    _ = 𝟙 _ ⊗≫ (a ⊗≫ (A ⊗ F) ◁ (N.β W' h012' Q).inv ⊗≫ M ▷ Q ⊗≫ 𝟙 (E ⊗ (D ⊗ (S ⊗ Q)))) ▷ K ⊗≫
          (E ⊗ (D ⊗ S)) ◁ evQ ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (d • rhs) ▷ K ⊗≫ (E ⊗ (D ⊗ S)) ◁ evQ ⊗≫ 𝟙 _ := by
        rw [hM]
    _ = _ := by
        simp only [monoidalComp, MonoidalLinear.smul_whiskerRight, Linear.comp_smul,
          Linear.smul_comp]
        congr 1
        simp [rhs, evQ, K, Q, S, D, E]; monoidal

end DefectTQFT.NeutralBraiding

end
