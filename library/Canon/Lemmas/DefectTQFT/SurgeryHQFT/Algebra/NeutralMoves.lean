import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.MoveDualsZeroOneOpposite
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.NeutralPentagon

/-!
# The moves `{1, 4}`, `{0, 1}` among neutral objects

When the neutral objects form a braided category by their half-braidings, with the duals and
pivotal structure of the category, the identities of the coupons of the two moves hold there.

* `DefectTQFT.NeutralBraiding.oneFourHom_three_eq_smul_two`,
  `DefectTQFT.NeutralBraiding.oneFourHom_three_eq_smul_two_opposite`: the move `{1, 4}`.
* `DefectTQFT.NeutralBraiding.zeroOneHom_three_eq_smul_two`,
  `DefectTQFT.NeutralBraiding.zeroOneHom_three_eq_smul_two_opposite`: the move `{0, 1}`.
-/

open CategoryTheory MonoidalCategory
open CategoryTheory.PivotalCategoryB (leftDualPairing dim rightTrace)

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

section Pairings

variable (hdual : ∀ X : C, P X → P (Xᘁ : C)) (X : P.FullSubcategory)

omit [IsSpherical C] [PivotalCategoryB C] [BraidedCategory P.FullSubcategory] in
/-- The coevaluation among neutral objects. -/
theorem coevaluation_fullSubcategory :
    letI := P.rightRigidFullSubcategory hdual
    (η_ X (Xᘁ : P.FullSubcategory)).hom = η_ X.obj (X.objᘁ : C) :=
  rfl

omit [IsSpherical C] [PivotalCategoryB C] [BraidedCategory P.FullSubcategory] in
/-- The evaluation among neutral objects. -/
theorem evaluation_fullSubcategory :
    letI := P.rightRigidFullSubcategory hdual
    (ε_ X (Xᘁ : P.FullSubcategory)).hom = ε_ X.obj (X.objᘁ : C) :=
  rfl

omit [IsSpherical C] [BraidedCategory P.FullSubcategory] in
/-- The left-duality coevaluation among neutral objects. -/
theorem leftDualPairing_coevaluation_fullSubcategory :
    letI := P.rightRigidFullSubcategory hdual
    letI := P.pivotalFullSubcategory hdual
    (@ExactPairing.coevaluation P.FullSubcategory _ _ (Xᘁ : P.FullSubcategory) X
        (leftDualPairing X)).hom =
      @ExactPairing.coevaluation C _ _ (X.objᘁ : C) X.obj (leftDualPairing X.obj) :=
  rfl

omit [IsSpherical C] [BraidedCategory P.FullSubcategory] in
/-- The left-duality evaluation among neutral objects. -/
theorem leftDualPairing_evaluation_fullSubcategory :
    letI := P.rightRigidFullSubcategory hdual
    letI := P.pivotalFullSubcategory hdual
    (@ExactPairing.evaluation P.FullSubcategory _ _ (Xᘁ : P.FullSubcategory) X
        (leftDualPairing X)).hom =
      @ExactPairing.evaluation C _ _ (X.objᘁ : C) X.obj (leftDualPairing X.obj) :=
  rfl

end Pairings

omit [IsSpherical C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- The inverse of the braiding among neutral objects is the inverse half-braiding. -/
theorem braiding_inv_hom
    (hβ : ∀ X Y : P.FullSubcategory, (β_ X Y).hom.hom = (N.β X.obj (hP X.property) Y.obj).hom)
    (X Y : P.FullSubcategory) :
    (β_ X Y).inv.hom = (N.β X.obj (hP X.property) Y.obj).inv := by
  rw [← cancel_epi (N.β X.obj (hP X.property) Y.obj).hom, Iso.hom_inv_id, ← hβ X Y]
  exact congrArg (fun f => f.hom) (β_ X Y).hom_inv_id

/-- The neutral object of a triangle. -/
abbrev face {a b c : C} (h : P (triangle a b c)) : P.FullSubcategory := ⟨_, h⟩

/-- The evaluation of the left duality of an object. -/
abbrev leftEv (x : C) : x ⊗ (xᘁ : C) ⟶ 𝟙_ C :=
  @ExactPairing.evaluation C _ _ (xᘁ : C) x (leftDualPairing x)

omit [IsSpherical C] in
/-- **The two sides of the move `{1, 4}` among neutral objects.** -/
theorem oneFourHom_three_eq_smul_two {k : Type w} [Semiring k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C]
    (hβ : ∀ X Y : P.FullSubcategory, (β_ X Y).hom.hom = (N.β X.obj (hP X.property) Y.obj).hom)
    (hU : N.mem ((x03ᘁ : C) ⊗ (x01 ⊗ (x12 ⊗ x23))))
    (hU' : N.mem ((x03ᘁ : C) ⊗ ((x01 ⊗ x12) ⊗ x23))) {d : k}
    (hd : rightTrace (𝟙 x14) = d • 𝟙 (𝟙_ C)) :
    (α_ (face h034) (face h013) (face h123)).inv ≫ N.tetraNegHom hP (leftEv x03)
          (η_ x14 (x14ᘁ : C)) h034 h013 h014 h134 ▷ face h123 ≫ (α_ _ _ _).hom ≫
        face h014 ◁ N.tetraNegHom hP (leftEv x13)
          (η_ x24 (x24ᘁ : C)) h134 h123 h124 h234 ≫ (α_ _ _ _).inv ≫ N.tetraHom hP (leftEv x14)
          (η_ x02 (x02ᘁ : C)) h014 h124 h024 h012 ▷ face h234 ≫ (α_ _ _ _).hom =
      d • (face h034 ◁ N.tetraHom hP (leftEv x13)
          (η_ x02 (x02ᘁ : C)) h013 h123 h023 h012 ≫ (α_ _ _ _).inv ≫ N.tetraNegHom hP (leftEv x03)
          (η_ x24 (x24ᘁ : C)) h034 h023 h024 h234 ▷ face h012 ≫ (α_ _ _ _).hom ≫
        face h024 ◁ (β_ (face h012) (face h234)).inv) := by
  have h := N.oneFour_three_eq_smul_two (hP h012) (hP h013) (hP h023) (hP h123) hU hU' hd
    (x04 := x04) (x24 := x24) (x34 := x34)
  have e : (β_ (face h012) (face h234)).inv.hom = (N.β (triangle (x02ᘁ : C) x01 x12) (hP h012)
      (triangle (x24ᘁ : C) x23 x34)).inv := N.braiding_inv_hom hP hβ _ _
  rw [← e] at h
  exact ObjectProperty.hom_ext _ h

omit [IsSpherical C] in
/-- **The two sides of the move `{1, 4}` among neutral objects, the other signs.** -/
theorem oneFourHom_three_eq_smul_two_opposite {k : Type w} [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C]
    (hβ : ∀ X Y : P.FullSubcategory, (β_ X Y).hom.hom = (N.β X.obj (hP X.property) Y.obj).hom)
    (hU : N.mem ((x03ᘁ : C) ⊗ (x01 ⊗ (x12 ⊗ x23))))
    (hU' : N.mem ((x03ᘁ : C) ⊗ ((x01 ⊗ x12) ⊗ x23))) {d : k}
    (hd : rightTrace (𝟙 x14) = d • 𝟙 (𝟙_ C)) :
    (α_ (face h024) (face h012) (face h234)).inv ≫ N.tetraNegHom hP (leftEv x02)
          (η_ x14 (x14ᘁ : C)) h024 h012 h014 h124 ▷ face h234 ≫ (α_ _ _ _).hom ≫
        face h014 ◁ N.tetraHom hP (leftEv x24)
          (η_ x13 (x13ᘁ : C)) h124 h234 h134 h123 ≫ (α_ _ _ _).inv ≫ N.tetraHom hP (leftEv x14)
          (η_ x03 (x03ᘁ : C)) h014 h134 h034 h013 ▷ face h123 ≫ (α_ _ _ _).hom =
      d • (face h024 ◁ (β_ (face h012) (face h234)).hom ≫ (α_ _ _ _).inv ≫
        N.tetraHom hP (leftEv x24)
          (η_ x03 (x03ᘁ : C)) h024 h234 h034 h023 ▷ face h012 ≫ (α_ _ _ _).hom ≫
        face h034 ◁ N.tetraNegHom hP (leftEv x02)
          (η_ x13 (x13ᘁ : C)) h023 h012 h013 h123) := by
  have h := N.oneFour_three_eq_smul_two_opposite (hP h012) (hP h013) (hP h023) (hP h123) hU hU' hd
    (x04 := x04) (x24 := x24) (x34 := x34)
  have e : (β_ (face h012) (face h234)).hom.hom = (N.β (triangle (x02ᘁ : C) x01 x12) (hP h012)
      (triangle (x24ᘁ : C) x23 x34)).hom := hβ _ _
  rw [← e] at h
  exact ObjectProperty.hom_ext _ h

/-- **The two sides of the move `{0, 1}` among neutral objects.** -/
theorem zeroOneHom_three_eq_smul_two {k : Type w} [Semiring k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (hnd : IsNonDegenerate C)
    (hdual : ∀ X : C, P X → P (Xᘁ : C))
    (hβ : ∀ X Y : P.FullSubcategory, (β_ X Y).hom.hom = (N.β X.obj (hP X.property) Y.obj).hom)
    (h1 : N.mem (𝟙_ C))
    (hU : N.mem ((x03ᘁ : C) ⊗ (x01 ⊗ (x12 ⊗ x23))))
    (hU' : N.mem ((x03ᘁ : C) ⊗ ((x01 ⊗ x12) ⊗ x23)))
    (hV : N.mem (x02 ⊗ ((x12ᘁ : C) ⊗ (x01ᘁ : C))))
    (hV' : N.mem (((x12ᘁ : C) ⊗ (x01ᘁ : C)) ⊗ ((x02ᘁ : C)ᘁ : C))) {d : k}
    (hd : dim x01 = d • 𝟙 (𝟙_ C)) :
    letI := P.rightRigidFullSubcategory hdual
    letI := P.pivotalFullSubcategory hdual
    (𝟙 (face h034 ⊗ (face h023 ⊗ ((face h123)ᘁ))) ⊗≫
        (face h034 ⊗ face h023) ◁ η_ (face h012) ((face h012)ᘁ) ▷ ((face h123)ᘁ) ⊗≫
        face h034 ◁ N.tetraNegHom hP (leftEv x02)
          (η_ x13 (x13ᘁ : C)) h023 h012 h013 h123 ▷ (((face h012)ᘁ) ⊗ ((face h123)ᘁ)) ⊗≫
        (face h034 ⊗ face h013) ◁ (β_ ((face h012)ᘁ) (face h123)).inv ▷ ((face h123)ᘁ) ⊗≫
        ((face h034 ⊗ face h013) ⊗ ((face h012)ᘁ)) ◁
          @ExactPairing.evaluation P.FullSubcategory _ _ ((face h123)ᘁ) (face h123)
          (leftDualPairing (face h123)) ⊗≫
        N.tetraNegHom hP (leftEv x03)
          (η_ x14 (x14ᘁ : C)) h034 h013 h014 h134 ▷ ((face h012)ᘁ) ⊗≫
        face h014 ◁ (β_ ((face h012)ᘁ) (face h134)).inv ⊗≫
        face h014 ◁ η_ (face h124) ((face h124)ᘁ) ▷ (((face h012)ᘁ) ⊗ face h134) ⊗≫
        N.tetraHom hP (leftEv x14)
          (η_ x02 (x02ᘁ : C)) h014 h124 h024 h012 ▷
            (((face h124)ᘁ) ⊗ (((face h012)ᘁ) ⊗ face h134)) ⊗≫
        face h024 ◁ (β_ (face h012) ((face h124)ᘁ)).hom ▷ (((face h012)ᘁ) ⊗ face h134) ⊗≫
        (face h024 ⊗ ((face h124)ᘁ)) ◁ @ExactPairing.evaluation P.FullSubcategory _ _
          ((face h012)ᘁ) (face h012)
          (leftDualPairing (face h012)) ▷ face h134 ⊗≫
        𝟙 (face h024 ⊗ (((face h124)ᘁ) ⊗ face h134))) =
      d • (𝟙 (face h034 ⊗ (face h023 ⊗ ((face h123)ᘁ))) ⊗≫
        N.tetraNegHom hP (leftEv x03)
          (η_ x24 (x24ᘁ : C)) h034 h023 h024 h234 ▷ ((face h123)ᘁ) ⊗≫
        face h024 ◁ @ExactPairing.coevaluation P.FullSubcategory _ _ ((face h124)ᘁ) (face h124)
          (leftDualPairing (face h124)) ▷ (face h234 ⊗ ((face h123)ᘁ)) ⊗≫
        (face h024 ⊗ ((face h124)ᘁ)) ◁ N.tetraHom hP (leftEv x24)
          (η_ x13 (x13ᘁ : C)) h124 h234 h134 h123 ▷ ((face h123)ᘁ) ⊗≫
        ((face h024 ⊗ ((face h124)ᘁ)) ⊗ face h134) ◁
          @ExactPairing.evaluation P.FullSubcategory _ _ ((face h123)ᘁ) (face h123)
          (leftDualPairing (face h123)) ⊗≫
        𝟙 (face h024 ⊗ (((face h124)ᘁ) ⊗ face h134))) := by
  let _ := P.rightRigidFullSubcategory hdual
  let _ := P.pivotalFullSubcategory hdual
  have h := N.zeroOne_three_eq_smul_two hnd h1 (hP h012) (hP h013) (hP h023) (hP h123)
    (hP (hdual _ h012)) hU hU' hV hV' hd (x04 := x04) (x14 := x14) (x24 := x24) (x34 := x34)
  have e1 : (β_ ((face h012)ᘁ) (face h123)).inv.hom = (N.β ((triangle (x02ᘁ : C) x01 x12)ᘁ : C)
      (hP (hdual _ h012)) (triangle (x13ᘁ : C) x12 x23)).inv := N.braiding_inv_hom hP hβ _ _
  have e2 : (β_ ((face h012)ᘁ) (face h134)).inv.hom = (N.β ((triangle (x02ᘁ : C) x01 x12)ᘁ : C)
      (hP (hdual _ h012)) (triangle (x14ᘁ : C) x13 x34)).inv := N.braiding_inv_hom hP hβ _ _
  have e3 : (β_ (face h012) ((face h124)ᘁ)).hom.hom = (N.β (triangle (x02ᘁ : C) x01 x12)
      (hP h012) ((triangle (x14ᘁ : C) x12 x24)ᘁ : C)).hom := hβ _ _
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

/-- **The two sides of the move `{0, 1}` among neutral objects, the other signs.** -/
theorem zeroOneHom_three_eq_smul_two_opposite {k : Type w} [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (hnd : IsNonDegenerate C)
    (hdual : ∀ X : C, P X → P (Xᘁ : C))
    (hβ : ∀ X Y : P.FullSubcategory, (β_ X Y).hom.hom = (N.β X.obj (hP X.property) Y.obj).hom)
    (h1 : N.mem (𝟙_ C))
    (hU : N.mem ((x03ᘁ : C) ⊗ (x01 ⊗ (x12 ⊗ x23))))
    (hU' : N.mem ((x03ᘁ : C) ⊗ ((x01 ⊗ x12) ⊗ x23)))
    (hV : N.mem (x02 ⊗ ((x12ᘁ : C) ⊗ (x01ᘁ : C))))
    (hV' : N.mem (((x12ᘁ : C) ⊗ (x01ᘁ : C)) ⊗ ((x02ᘁ : C)ᘁ : C))) {d : k}
    (hd : dim x01 = d • 𝟙 (𝟙_ C)) :
    letI := P.rightRigidFullSubcategory hdual
    letI := P.pivotalFullSubcategory hdual
    (𝟙 (face h024 ⊗ (((face h124)ᘁ) ⊗ face h134)) ⊗≫
        (face h024 ⊗ ((face h124)ᘁ)) ◁ η_ (face h012) ((face h012)ᘁ) ▷ face h134 ⊗≫
        face h024 ◁ (β_ (face h012) ((face h124)ᘁ)).inv ▷ (((face h012)ᘁ) ⊗ face h134) ⊗≫
        N.tetraNegHom hP (leftEv x02)
          (η_ x14 (x14ᘁ : C)) h024 h012 h014 h124 ▷
            (((face h124)ᘁ) ⊗ (((face h012)ᘁ) ⊗ face h134)) ⊗≫
        face h014 ◁ @ExactPairing.evaluation P.FullSubcategory _ _ ((face h124)ᘁ) (face h124)
          (leftDualPairing (face h124)) ▷ (((face h012)ᘁ) ⊗ face h134) ⊗≫
        face h014 ◁ (β_ ((face h012)ᘁ) (face h134)).hom ⊗≫
        N.tetraHom hP (leftEv x14)
          (η_ x03 (x03ᘁ : C)) h014 h134 h034 h013 ▷ ((face h012)ᘁ) ⊗≫
        ((face h034 ⊗ face h013) ⊗ ((face h012)ᘁ)) ◁ η_ (face h123) ((face h123)ᘁ) ⊗≫
        (face h034 ⊗ face h013) ◁ (β_ ((face h012)ᘁ) (face h123)).hom ▷ ((face h123)ᘁ) ⊗≫
        face h034 ◁ N.tetraHom hP (leftEv x13)
          (η_ x02 (x02ᘁ : C)) h013 h123 h023 h012 ▷ (((face h012)ᘁ) ⊗ ((face h123)ᘁ)) ⊗≫
        (face h034 ⊗ face h023) ◁ @ExactPairing.evaluation P.FullSubcategory _ _
          ((face h012)ᘁ) (face h012)
          (leftDualPairing (face h012)) ▷ ((face h123)ᘁ) ⊗≫
            𝟙 (face h034 ⊗ (face h023 ⊗ ((face h123)ᘁ)))) =
      d • (𝟙 (face h024 ⊗ (((face h124)ᘁ) ⊗ face h134)) ⊗≫
        (face h024 ⊗ (((face h124)ᘁ) ⊗ face h134)) ◁ η_ (face h123) ((face h123)ᘁ) ⊗≫
        (face h024 ⊗ ((face h124)ᘁ)) ◁ N.tetraNegHom hP (leftEv x13)
          (η_ x24 (x24ᘁ : C)) h134 h123 h124 h234 ▷ ((face h123)ᘁ) ⊗≫
        face h024 ◁ ε_ (face h124) ((face h124)ᘁ) ▷ (face h234 ⊗ ((face h123)ᘁ)) ⊗≫
        N.tetraHom hP (leftEv x24)
          (η_ x03 (x03ᘁ : C)) h024 h234 h034 h023 ▷ ((face h123)ᘁ) ⊗≫
            𝟙 (face h034 ⊗ (face h023 ⊗ ((face h123)ᘁ)))) := by
  let _ := P.rightRigidFullSubcategory hdual
  let _ := P.pivotalFullSubcategory hdual
  have h := N.zeroOne_three_eq_smul_two_opposite hnd h1 (hP h012) (hP h013) (hP h023) (hP h123)
    (hP (hdual _ h012)) hU hU' hV hV' hd (x04 := x04) (x14 := x14) (x24 := x24) (x34 := x34)
  have e1 : (β_ ((face h012)ᘁ) (face h123)).hom.hom = (N.β ((triangle (x02ᘁ : C) x01 x12)ᘁ : C)
      (hP (hdual _ h012)) (triangle (x13ᘁ : C) x12 x23)).hom := hβ _ _
  have e2 : (β_ ((face h012)ᘁ) (face h134)).hom.hom = (N.β ((triangle (x02ᘁ : C) x01 x12)ᘁ : C)
      (hP (hdual _ h012)) (triangle (x14ᘁ : C) x13 x34)).hom := hβ _ _
  have e3 : (β_ (face h012) ((face h124)ᘁ)).inv.hom = (N.β (triangle (x02ᘁ : C) x01 x12)
      (hP h012) ((triangle (x14ᘁ : C) x12 x24)ᘁ : C)).inv := N.braiding_inv_hom hP hβ _ _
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

end DefectTQFT.NeutralBraiding

end
