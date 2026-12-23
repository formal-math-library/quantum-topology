import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.MoveDualsThreeFourOpposite
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.NeutralMoves

/-!
# The move `{3, 4}` among neutral objects

In the braided category of neutral objects the two sides of the move differ by the dimension of
the colour of the edge that goes away.

* `DefectTQFT.NeutralBraiding.threeFourHom_three_eq_smul_two`,
  `DefectTQFT.NeutralBraiding.threeFourHom_three_eq_smul_two_opposite`: the two sides.
-/

open CategoryTheory MonoidalCategory
open CategoryTheory.PivotalCategoryB (leftDualPairing dim)

noncomputable section

universe w v u

namespace DefectTQFT.NeutralBraiding

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (N : NeutralBraiding C)
  [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C]
  {P : ObjectProperty C} [P.IsMonoidal] (hP : ∀ {X : C}, P X → N.mem X)
  [BraidedCategory P.FullSubcategory] {x01 x02 x03 x04 x12 x13 x14 x23 x24 x34 : C}
  (h012 : P (triangle (x02ᘁ : C) x01 x12)) (h013 : P (triangle (x03ᘁ : C) x01 x13))
  (h014 : P (triangle (x04ᘁ : C) x01 x14)) (h023 : P (triangle (x03ᘁ : C) x02 x23))
  (h024 : P (triangle (x04ᘁ : C) x02 x24)) (h034 : P (triangle (x04ᘁ : C) x03 x34))
  (h123 : P (triangle (x13ᘁ : C) x12 x23)) (h124 : P (triangle (x14ᘁ : C) x12 x24))
  (h134 : P (triangle (x14ᘁ : C) x13 x34)) (h234 : P (triangle (x24ᘁ : C) x23 x34))

/-- **The two sides of the move `{3, 4}` among neutral objects.** -/
theorem threeFourHom_three_eq_smul_two {k : Type w} [Semiring k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (hnd : IsNonDegenerate C)
    (hdual : ∀ X : C, P X → P (Xᘁ : C))
    (hβ : ∀ X Y : P.FullSubcategory, (β_ X Y).hom.hom = (N.β X.obj (hP X.property) Y.obj).hom)
    (h1 : N.mem (𝟙_ C))
    (hU : N.mem ((x03ᘁ : C) ⊗ (x01 ⊗ (x12 ⊗ x23))))
    (hE : N.mem ((x23ᘁ : C) ⊗ x23))
    (hQ : N.mem ((x23ᘁ : C) ⊗ (triangle (x02ᘁ : C) x01 x12 ⊗ x23))) {d : k}
    (hd : dim x34 = d • 𝟙 (𝟙_ C)) :
    letI := P.rightRigidFullSubcategory hdual
    letI := P.pivotalFullSubcategory hdual
    (𝟙 ((face h024) ⊗ (((face h023)ᘁ) ⊗ (face h013))) ⊗≫
        (face h024) ◁ η_ (face h234) ((face h234)ᘁ) ▷ (((face h023)ᘁ) ⊗ (face h013)) ⊗≫
        N.tetraHom hP (leftEv x24)
          (η_ x03 (x03ᘁ : C)) h024 h234 h034 h023
            ▷ (((face h234)ᘁ) ⊗ (((face h023)ᘁ) ⊗ (face h013))) ⊗≫
        (face h034) ◁ (β_ (face h023) ((face h234)ᘁ)).hom ▷ (((face h023)ᘁ) ⊗ (face h013)) ⊗≫
        ((face h034) ⊗ ((face h234)ᘁ)) ◁
          @ExactPairing.evaluation P.FullSubcategory _ _ ((face h023)ᘁ) (face h023)
          (leftDualPairing (face h023)) ▷ (face h013) ⊗≫
        (face h034) ◁ (β_ (face h013) ((face h234)ᘁ)).inv ⊗≫
        N.tetraNegHom hP (leftEv x03)
          (η_ x14 (x14ᘁ : C)) h034 h013 h014 h134 ▷ ((face h234)ᘁ) ⊗≫
        ((face h014) ⊗ (face h134)) ◁ η_ (face h123) ((face h123)ᘁ) ▷ ((face h234)ᘁ) ⊗≫
        (face h014) ◁ N.tetraNegHom hP (leftEv x13)
          (η_ x24 (x24ᘁ : C)) h134 h123 h124 h234 ▷ (((face h123)ᘁ) ⊗ ((face h234)ᘁ)) ⊗≫
        ((face h014) ⊗ (face h124)) ◁ (β_ ((face h123)ᘁ) (face h234)).inv ▷ ((face h234)ᘁ) ⊗≫
        (((face h014) ⊗ (face h124)) ⊗ ((face h123)ᘁ)) ◁
          @ExactPairing.evaluation P.FullSubcategory _ _ ((face h234)ᘁ) (face h234)
          (leftDualPairing (face h234)) ⊗≫
        𝟙 ((face h014) ⊗ ((face h124) ⊗ ((face h123)ᘁ)))) =
      d • (𝟙 ((face h024) ⊗ (((face h023)ᘁ) ⊗ (face h013))) ⊗≫
        ((face h024) ⊗ (((face h023)ᘁ) ⊗ (face h013))) ◁ η_ (face h123) ((face h123)ᘁ) ⊗≫
        ((face h024) ⊗ ((face h023)ᘁ)) ◁ N.tetraHom hP (leftEv x13)
          (η_ x02 (x02ᘁ : C)) h013 h123 h023 h012 ▷ ((face h123)ᘁ) ⊗≫
        (face h024) ◁ ε_ (face h023) ((face h023)ᘁ) ▷ ((face h012) ⊗ ((face h123)ᘁ)) ⊗≫
        N.tetraNegHom hP (leftEv x02)
          (η_ x14 (x14ᘁ : C)) h024 h012 h014 h124 ▷ ((face h123)ᘁ) ⊗≫
        𝟙 ((face h014) ⊗ ((face h124) ⊗ ((face h123)ᘁ)))) := by
  let _ := P.rightRigidFullSubcategory hdual
  let _ := P.pivotalFullSubcategory hdual
  have h := N.threeFour_three_eq_smul_two hnd h1 (hP h012) (hP h013) (hP h023) (hP h123)
    (hP (hdual _ h023)) (hP (hdual _ h123)) hU hE hQ hd (x04 := x04) (x14 := x14) (x24 := x24)
  have e1 : (β_ (face h023) ((face h234)ᘁ)).hom.hom = (N.β (triangle (x03ᘁ : C) x02 x23)
      (hP h023) ((triangle (x24ᘁ : C) x23 x34)ᘁ : C)).hom := hβ _ _
  have e2 : (β_ (face h013) ((face h234)ᘁ)).inv.hom = (N.β (triangle (x03ᘁ : C) x01 x13)
      (hP h013) ((triangle (x24ᘁ : C) x23 x34)ᘁ : C)).inv := N.braiding_inv_hom hP hβ _ _
  have e3 : (β_ ((face h123)ᘁ) (face h234)).inv.hom = (N.β ((triangle (x13ᘁ : C) x12 x23)ᘁ : C)
      (hP (hdual _ h123)) (triangle (x24ᘁ : C) x23 x34)).inv := N.braiding_inv_hom hP hβ _ _
  rw [← e1, ← e2, ← e3] at h
  apply ObjectProperty.hom_ext
  refine Eq.trans ?_ (h.trans ?_)
  · simp [monoidalComp, triangle, tetraNegHom, tetraHom, ObjectProperty.rightDual_obj,
      coevaluation_fullSubcategory, leftDualPairing_evaluation_fullSubcategory]
    monoidal
  · simp [monoidalComp, triangle, tetraNegHom, tetraHom, ObjectProperty.rightDual_obj,
      coevaluation_fullSubcategory, evaluation_fullSubcategory]
    congr 1
    simp [triangle, ObjectProperty.rightDual_obj]
    monoidal

/-- **The two sides of the move `{3, 4}` among neutral objects, the other signs.** -/
theorem threeFourHom_three_eq_smul_two_opposite {k : Type w} [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (hnd : IsNonDegenerate C)
    (hdual : ∀ X : C, P X → P (Xᘁ : C))
    (hβ : ∀ X Y : P.FullSubcategory, (β_ X Y).hom.hom = (N.β X.obj (hP X.property) Y.obj).hom)
    (h1 : N.mem (𝟙_ C))
    (hU : N.mem ((x03ᘁ : C) ⊗ (x01 ⊗ (x12 ⊗ x23))))
    (hE : N.mem ((x23ᘁ : C) ⊗ x23))
    (hQ : N.mem ((x23ᘁ : C) ⊗ (triangle (x02ᘁ : C) x01 x12 ⊗ x23))) {d : k}
    (hd : dim x34 = d • 𝟙 (𝟙_ C)) :
    letI := P.rightRigidFullSubcategory hdual
    letI := P.pivotalFullSubcategory hdual
    (𝟙 ((face h014) ⊗ ((face h124) ⊗ ((face h123)ᘁ))) ⊗≫
        (((face h014) ⊗ (face h124)) ⊗ ((face h123)ᘁ)) ◁ η_ (face h234) ((face h234)ᘁ) ⊗≫
        ((face h014) ⊗ (face h124)) ◁ (β_ ((face h123)ᘁ) (face h234)).hom ▷ ((face h234)ᘁ) ⊗≫
        (face h014) ◁ N.tetraHom hP (leftEv x24)
          (η_ x13 (x13ᘁ : C)) h124 h234 h134 h123 ▷ (((face h123)ᘁ) ⊗ ((face h234)ᘁ)) ⊗≫
        ((face h014) ⊗ (face h134)) ◁
          @ExactPairing.evaluation P.FullSubcategory _ _ ((face h123)ᘁ) (face h123)
          (leftDualPairing (face h123)) ▷ ((face h234)ᘁ) ⊗≫
        N.tetraHom hP (leftEv x14)
          (η_ x03 (x03ᘁ : C)) h014 h134 h034 h013 ▷ ((face h234)ᘁ) ⊗≫
        (face h034) ◁ (β_ (face h013) ((face h234)ᘁ)).hom ⊗≫
        ((face h034) ⊗ ((face h234)ᘁ)) ◁ η_ (face h023) ((face h023)ᘁ) ▷ (face h013) ⊗≫
        (face h034) ◁ (β_ (face h023) ((face h234)ᘁ)).inv ▷ (((face h023)ᘁ) ⊗ (face h013)) ⊗≫
        N.tetraNegHom hP (leftEv x03)
          (η_ x24 (x24ᘁ : C)) h034 h023 h024 h234
            ▷ (((face h234)ᘁ) ⊗ (((face h023)ᘁ) ⊗ (face h013))) ⊗≫
        (face h024) ◁ @ExactPairing.evaluation P.FullSubcategory _ _ ((face h234)ᘁ) (face h234)
          (leftDualPairing (face h234)) ▷ (((face h023)ᘁ) ⊗ (face h013)) ⊗≫
        𝟙 ((face h024) ⊗ (((face h023)ᘁ) ⊗ (face h013)))) =
      d • (𝟙 ((face h014) ⊗ ((face h124) ⊗ ((face h123)ᘁ))) ⊗≫
        N.tetraHom hP (leftEv x14)
          (η_ x02 (x02ᘁ : C)) h014 h124 h024 h012 ▷ ((face h123)ᘁ) ⊗≫
        (face h024) ◁ @ExactPairing.coevaluation P.FullSubcategory _ _ ((face h023)ᘁ) (face h023)
          (leftDualPairing (face h023)) ▷ ((face h012) ⊗ ((face h123)ᘁ)) ⊗≫
        ((face h024) ⊗ ((face h023)ᘁ)) ◁ N.tetraNegHom hP (leftEv x02)
          (η_ x13 (x13ᘁ : C)) h023 h012 h013 h123 ▷ ((face h123)ᘁ) ⊗≫
        ((face h024) ⊗ (((face h023)ᘁ) ⊗ (face h013))) ◁
          @ExactPairing.evaluation P.FullSubcategory _ _ ((face h123)ᘁ) (face h123)
          (leftDualPairing (face h123)) ⊗≫
        𝟙 ((face h024) ⊗ (((face h023)ᘁ) ⊗ (face h013)))) := by
  let _ := P.rightRigidFullSubcategory hdual
  let _ := P.pivotalFullSubcategory hdual
  have h := N.threeFour_three_eq_smul_two_opposite hnd h1 (hP h012) (hP h013) (hP h023) (hP h123)
    (hP (hdual _ h023)) (hP (hdual _ h123)) hU hE hQ hd (x04 := x04) (x14 := x14) (x24 := x24)
  have e1 : (β_ (face h023) ((face h234)ᘁ)).inv.hom = (N.β (triangle (x03ᘁ : C) x02 x23)
      (hP h023) ((triangle (x24ᘁ : C) x23 x34)ᘁ : C)).inv := N.braiding_inv_hom hP hβ _ _
  have e2 : (β_ (face h013) ((face h234)ᘁ)).hom.hom = (N.β (triangle (x03ᘁ : C) x01 x13)
      (hP h013) ((triangle (x24ᘁ : C) x23 x34)ᘁ : C)).hom := hβ _ _
  have e3 : (β_ ((face h123)ᘁ) (face h234)).hom.hom = (N.β ((triangle (x13ᘁ : C) x12 x23)ᘁ : C)
      (hP (hdual _ h123)) (triangle (x24ᘁ : C) x23 x34)).hom := hβ _ _
  rw [← e1, ← e2, ← e3] at h
  apply ObjectProperty.hom_ext
  refine Eq.trans ?_ (h.trans ?_)
  · simp [monoidalComp, triangle, tetraNegHom, tetraHom, ObjectProperty.rightDual_obj,
      coevaluation_fullSubcategory, leftDualPairing_evaluation_fullSubcategory]
    monoidal
  · simp [monoidalComp, triangle, tetraNegHom, tetraHom, ObjectProperty.rightDual_obj,
      leftDualPairing_coevaluation_fullSubcategory, leftDualPairing_evaluation_fullSubcategory]
    congr 1
    simp [triangle, ObjectProperty.rightDual_obj]
    monoidal

end DefectTQFT.NeutralBraiding

end
