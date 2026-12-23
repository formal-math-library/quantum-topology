import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.MoveTurn
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.MoveZeroOne

/-!
# Turning the strand of a face down at either end

With the dual pairings of a pivotal category the two ways of turning the strand of a face of the
move `{0, 1}` down, one edge at the left or one at the right, differ by closing the middle edge.

* `DefectTQFT.NeutralBraiding.leftLoop_capRight`: turned down.
* `DefectTQFT.NeutralBraiding.leftLoop_cupRight`: turned up.
-/

open CategoryTheory MonoidalCategory
open CategoryTheory.PivotalCategoryB (leftDualPairing pivotalIso coevaluation_tensor_eq
  leftDualPairing_tensor_coevaluation leftDualPairing_tensor_evaluation)

noncomputable section

universe v u

namespace DefectTQFT.NeutralBraiding

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The dual of a triangle as the product of the duals of its edges in the opposite order. -/
def triangleDualIso (a b c : C) :
    ((triangle a b c)ᘁ : C) ≅ ((cᘁ : C) ⊗ (bᘁ : C)) ⊗ (aᘁ : C) :=
  rightDualTensorIso a (b ⊗ c) ≪≫ whiskerRightIso (rightDualTensorIso b c) (aᘁ : C)

/-- The coevaluation of a triangle nests those of its edges. -/
theorem coevaluation_triangle [PivotalCategoryB C] (a b c : C) :
    η_ (triangle a b c) ((triangle a b c)ᘁ : C) =
      (η_ a (aᘁ : C) ⊗≫ a ◁ η_ b (bᘁ : C) ▷ (aᘁ : C) ⊗≫
          (a ⊗ b) ◁ η_ c (cᘁ : C) ▷ ((bᘁ : C) ⊗ (aᘁ : C)) ⊗≫
          𝟙 (triangle a b c ⊗ (((cᘁ : C) ⊗ (bᘁ : C)) ⊗ (aᘁ : C)))) ≫
        triangle a b c ◁ (triangleDualIso a b c).inv := by
  rw [coevaluation_tensor_eq, coevaluation_tensor_eq]
  simp [triangleDualIso]
  monoidal

variable [PivotalCategoryB C]

/-- The left-duality coevaluation of a triangle nests those of its edges. -/
theorem leftDualPairing_coevaluation_triangle (a b c : C) :
    @ExactPairing.coevaluation C _ _ ((triangle a b c)ᘁ : C) (triangle a b c)
        (leftDualPairing (triangle a b c)) =
      coevThree (@ExactPairing.coevaluation C _ _ (aᘁ : C) a (leftDualPairing a))
          (@ExactPairing.coevaluation C _ _ (bᘁ : C) b (leftDualPairing b))
          (@ExactPairing.coevaluation C _ _ (cᘁ : C) c (leftDualPairing c)) ≫
        (triangleDualIso a b c).inv ▷ triangle a b c := by
  have h : ∀ X Y : C,
      @ExactPairing.coevaluation C _ _ ((X ⊗ Y)ᘁ : C) (X ⊗ Y) (leftDualPairing (X ⊗ Y)) =
      (@ExactPairing.coevaluation C _ _ (Yᘁ : C) Y (leftDualPairing Y) ⊗≫
        (Yᘁ : C) ◁ @ExactPairing.coevaluation C _ _ (Xᘁ : C) X (leftDualPairing X) ▷ Y ⊗≫
        𝟙 (((Yᘁ : C) ⊗ (Xᘁ : C)) ⊗ (X ⊗ Y))) ≫ (rightDualTensorIso X Y).inv ▷ (X ⊗ Y) := by
    intro X Y
    let pX := leftDualPairing X
    let pY := leftDualPairing Y
    have e := leftDualPairing_tensor_coevaluation X Y
    rw [ExactPairing.tensor_coevaluation] at e
    refine Eq.trans ?_ (congrArg (fun q => q ≫ (rightDualTensorIso X Y).inv ▷ (X ⊗ Y))
      (e.trans (by monoidal)))
    rw [Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.comp_id]
  let ca := @ExactPairing.coevaluation C _ _ (aᘁ : C) a (leftDualPairing a)
  let cb := @ExactPairing.coevaluation C _ _ (bᘁ : C) b (leftDualPairing b)
  let cc := @ExactPairing.coevaluation C _ _ (cᘁ : C) c (leftDualPairing c)
  rw [h, h]
  calc _ = 𝟙 _ ⊗≫ (cc ⊗≫ (cᘁ : C) ◁ cb ▷ c ⊗≫ 𝟙 (((cᘁ : C) ⊗ (bᘁ : C)) ⊗ (b ⊗ c))) ⊗≫
        ((rightDualTensorIso b c).inv ▷ 𝟙_ C ≫ ((b ⊗ c)ᘁ : C) ◁ ca) ▷ (b ⊗ c) ⊗≫
        (rightDualTensorIso a (b ⊗ c)).inv ▷ (a ⊗ (b ⊗ c)) ⊗≫ 𝟙 _ := by
        simp [ca, cb, cc]; monoidal
    _ = _ := by
        rw [← whisker_exchange]
        simp [triangleDualIso, coevThree, ca, cb, cc]
        monoidal

variable (x12 x14 x24 : C)

/-- The hypothesis `hcap` of the move `{0, 1}` with the dual pairings. -/
theorem leftLoop_capRight :
    leftLoop (@ExactPairing.coevaluation C _ _ (x12ᘁ : C) x12 (leftDualPairing x12))
        (ε_ x12 (x12ᘁ : C))
        (𝟙 (x12 ⊗ 𝟙_ C) ⊗≫
          capRight (η_ x14 (x14ᘁ : C))
            (@ExactPairing.evaluation C _ _ (x14ᘁ : C) x14 (leftDualPairing x14))
            (η_ (triangle (x14ᘁ : C) x12 x24) ((triangle (x14ᘁ : C) x12 x24)ᘁ : C)) ▷ x12 ⊗≫
          𝟙 (x12 ⊗ (x24 ⊗ (((triangle (x14ᘁ : C) x12 x24)ᘁ : C) ⊗ ((x14ᘁ : C) ⊗ x12))))) =
      capLeft (η_ x24 (x24ᘁ : C))
        (@ExactPairing.evaluation C _ _ (x24ᘁ : C) x24 (leftDualPairing x24))
        (@ExactPairing.coevaluation C _ _ ((triangle (x14ᘁ : C) x12 x24)ᘁ : C)
          (triangle (x14ᘁ : C) x12 x24) (leftDualPairing (triangle (x14ᘁ : C) x12 x24))) := by
  let a : C := x14ᘁ
  let p12 := leftDualPairing x12
  let p24 := leftDualPairing x24
  let cb := @ExactPairing.coevaluation C _ _ (x12ᘁ : C) x12 p12
  let cc := @ExactPairing.coevaluation C _ _ (x24ᘁ : C) x24 p24
  let ec := @ExactPairing.evaluation C _ _ (x24ᘁ : C) x24 p24
  let ψ := (triangleDualIso a x12 x24).inv
  let m : 𝟙_ C ⟶ (aᘁ : C) ⊗ a := η_ x14 (x14ᘁ : C) ≫ (pivotalIso x14).hom ▷ a
  let R : 𝟙_ C ⟶ x24 ⊗ (((triangle a x12 x24)ᘁ : C) ⊗ (a ⊗ x12)) :=
    η_ x24 (x24ᘁ : C) ⊗≫ x24 ◁ ((x24ᘁ : C) ◁ (cb ⊗≫ (x12ᘁ : C) ◁ m ▷ x12)) ⊗≫
      x24 ◁ ψ ▷ (a ⊗ x12) ⊗≫ 𝟙 _
  have hL : capLeft (η_ x24 (x24ᘁ : C)) ec
      (@ExactPairing.coevaluation C _ _ ((triangle a x12 x24)ᘁ : C)
        (triangle a x12 x24) (leftDualPairing (triangle a x12 x24))) = R := by
    rw [leftDualPairing_coevaluation_triangle,
      PivotalCategoryB.leftDualPairing_rightDual_coevaluation]
    calc _ = η_ x24 (x24ᘁ : C) ⊗≫ x24 ◁ cc ▷ (x24ᘁ : C) ⊗≫
          ((x24 ⊗ (x24ᘁ : C)) ◁ ((λ_ x24).inv ≫ (cb ⊗≫ (x12ᘁ : C) ◁ m ▷ x12) ▷ x24) ⊗≫
            x24 ◁ ψ ▷ (a ⊗ (x12 ⊗ x24))) ▷ (x24ᘁ : C) ⊗≫
          (x24 ⊗ (((triangle a x12 x24)ᘁ : C) ⊗ (a ⊗ x12))) ◁ ec ⊗≫ 𝟙 _ := by
          simp [capLeft, coevThree, a, cb, cc, ec, ψ, m]; monoidal
      _ = η_ x24 (x24ᘁ : C) ⊗≫ x24 ◁ cc ▷ (x24ᘁ : C) ⊗≫
          ((x24 ⊗ (x24ᘁ : C)) ◁ (cb ⊗≫ (x12ᘁ : C) ◁ m ▷ x12) ⊗≫
              x24 ◁ ψ ▷ (a ⊗ x12)) ▷ (x24 ⊗ (x24ᘁ : C)) ⊗≫
          (x24 ⊗ (((triangle a x12 x24)ᘁ : C) ⊗ (a ⊗ x12))) ◁ ec ⊗≫ 𝟙 _ := by monoidal
      _ = η_ x24 (x24ᘁ : C) ⊗≫ x24 ◁ cc ▷ (x24ᘁ : C) ⊗≫
          (((x24 ⊗ (x24ᘁ : C)) ◁ (cb ⊗≫ (x12ᘁ : C) ◁ m ▷ x12) ⊗≫
              x24 ◁ ψ ▷ (a ⊗ x12)) ▷ (x24 ⊗ (x24ᘁ : C)) ≫
            (x24 ⊗ (((triangle a x12 x24)ᘁ : C) ⊗ (a ⊗ x12))) ◁ ec) ⊗≫ 𝟙 _ := by monoidal
      _ = η_ x24 (x24ᘁ : C) ⊗≫ x24 ◁ (cc ▷ (x24ᘁ : C) ⊗≫ (x24ᘁ : C) ◁ ec) ⊗≫
          ((x24 ⊗ (x24ᘁ : C)) ◁ (cb ⊗≫ (x12ᘁ : C) ◁ m ▷ x12) ⊗≫ x24 ◁ ψ ▷ (a ⊗ x12)) ⊗≫
          𝟙 _ := by
          rw [← whisker_exchange]; monoidal
      _ = _ := by
          rw [@ExactPairing.evaluation_coevaluation'' C _ _ _ _ p24]; simp [R]; monoidal
  rw [hL, coevaluation_triangle]
  let G : (aᘁ : C) ⊗ a ⟶ x12 ⊗ (x24 ⊗ (((triangle a x12 x24)ᘁ : C) ⊗ a)) :=
    𝟙 _ ⊗≫ η_ x12 (x12ᘁ : C) ▷ ((aᘁ : C) ⊗ a) ⊗≫
      x12 ◁ η_ x24 (x24ᘁ : C) ▷ ((x12ᘁ : C) ⊗ ((aᘁ : C) ⊗ a)) ⊗≫
      (x12 ⊗ x24) ◁ ψ ▷ a ⊗≫ 𝟙 _
  calc _ = cb ⊗≫ (x12ᘁ : C) ◁
        (η_ x14 (x14ᘁ : C) ⊗≫ x14 ◁ η_ a (aᘁ : C) ▷ a ⊗≫
          ((x14 ⊗ a) ◁ G ≫
            @ExactPairing.evaluation C _ _ (x14ᘁ : C) x14 (leftDualPairing x14) ▷
              (x12 ⊗ (x24 ⊗ (((triangle a x12 x24)ᘁ : C) ⊗ a)))) ⊗≫
          𝟙 (x12 ⊗ (x24 ⊗ (((triangle a x12 x24)ᘁ : C) ⊗ a)))) ▷ x12 ⊗≫
        ε_ x12 (x12ᘁ : C) ▷ (x24 ⊗ (((triangle a x12 x24)ᘁ : C) ⊗ (a ⊗ x12))) ⊗≫ 𝟙 _ := by
        simp [leftLoop, capRight, a, cb, ψ, G]
        monoidal
    _ = cb ⊗≫ (x12ᘁ : C) ◁
        (η_ x14 (x14ᘁ : C) ⊗≫
          (x14 ◁ η_ a (aᘁ : C) ⊗≫
            @ExactPairing.evaluation C _ _ (x14ᘁ : C) x14 (leftDualPairing x14) ▷ (aᘁ : C) ⊗≫
            𝟙 (aᘁ : C)) ▷ a) ▷ x12 ⊗≫
        (x12ᘁ : C) ◁ η_ x12 (x12ᘁ : C) ▷ (((aᘁ : C) ⊗ a) ⊗ x12) ⊗≫
        ((x12ᘁ : C) ⊗ x12) ◁ η_ x24 (x24ᘁ : C) ▷ ((x12ᘁ : C) ⊗ (((aᘁ : C) ⊗ a) ⊗ x12)) ⊗≫
        (((x12ᘁ : C) ⊗ x12) ◁ (x24 ◁ ψ ▷ (a ⊗ x12)) ≫
          ε_ x12 (x12ᘁ : C) ▷ (x24 ⊗ (((triangle a x12 x24)ᘁ : C) ⊗ (a ⊗ x12)))) ⊗≫
        𝟙 _ := by
        rw [whisker_exchange]
        simp [a, ψ, G]
        monoidal
    _ = cb ⊗≫ (x12ᘁ : C) ◁
        (η_ x14 (x14ᘁ : C) ⊗≫
          (x14 ◁ η_ a (aᘁ : C) ⊗≫
            @ExactPairing.evaluation C _ _ (x14ᘁ : C) x14 (leftDualPairing x14) ▷ (aᘁ : C) ⊗≫
            𝟙 (aᘁ : C)) ▷ a) ▷ x12 ⊗≫
        (x12ᘁ : C) ◁ η_ x12 (x12ᘁ : C) ▷ (((aᘁ : C) ⊗ a) ⊗ x12) ⊗≫
        (((x12ᘁ : C) ⊗ x12) ◁ (η_ x24 (x24ᘁ : C) ▷ ((x12ᘁ : C) ⊗ (((aᘁ : C) ⊗ a) ⊗ x12))) ≫
          ε_ x12 (x12ᘁ : C) ▷ _) ⊗≫ x24 ◁ ψ ▷ (a ⊗ x12) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = cb ⊗≫ (x12ᘁ : C) ◁
        (η_ x14 (x14ᘁ : C) ⊗≫
          (x14 ◁ η_ a (aᘁ : C) ⊗≫
            @ExactPairing.evaluation C _ _ (x14ᘁ : C) x14 (leftDualPairing x14) ▷ (aᘁ : C) ⊗≫
            𝟙 (aᘁ : C)) ▷ a) ▷ x12 ⊗≫
        ((x12ᘁ : C) ◁ η_ x12 (x12ᘁ : C) ⊗≫ ε_ x12 (x12ᘁ : C) ▷ (x12ᘁ : C)) ▷
          (((aᘁ : C) ⊗ a) ⊗ x12) ⊗≫
        η_ x24 (x24ᘁ : C) ▷ ((x12ᘁ : C) ⊗ (((aᘁ : C) ⊗ a) ⊗ x12)) ⊗≫
        x24 ◁ ψ ▷ (a ⊗ x12) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (cb ⊗≫ (x12ᘁ : C) ◁ m ▷ x12) ≫
          η_ x24 (x24ᘁ : C) ▷ ((x12ᘁ : C) ⊗ (((aᘁ : C) ⊗ a) ⊗ x12))) ⊗≫
        x24 ◁ ψ ▷ (a ⊗ x12) ⊗≫ 𝟙 _ := by
        have z : (x14 ◁ η_ a (aᘁ : C) ⊗≫
            @ExactPairing.evaluation C _ _ (x14ᘁ : C) x14 (leftDualPairing x14) ▷ (aᘁ : C) ⊗≫
            𝟙 (aᘁ : C)) = (ρ_ x14).hom ≫ (pivotalIso x14).hom := by
          rw [PivotalCategoryB.leftDualPairing_evaluation]
          calc _ = 𝟙 _ ⊗≫ (x14 ◁ η_ a (aᘁ : C) ≫
                (pivotalIso x14).hom ▷ (a ⊗ (aᘁ : C))) ⊗≫
                ε_ a (aᘁ : C) ▷ (aᘁ : C) ⊗≫ 𝟙 _ := by simp [a]; monoidal
            _ = 𝟙 _ ⊗≫ (pivotalIso x14).hom ⊗≫
                ((aᘁ : C) ◁ η_ a (aᘁ : C) ⊗≫ ε_ a (aᘁ : C) ▷ (aᘁ : C)) ⊗≫ 𝟙 _ := by
              rw [whisker_exchange]; monoidal
            _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal
        rw [z, ExactPairing.coevaluation_evaluation'']
        simp [m, a]
        monoidal
    _ = R := by
        rw [whisker_exchange]; simp [R]; monoidal

/-- The left-duality evaluation of a triangle nests those of its edges. -/
theorem leftDualPairing_evaluation_triangle (a b c : C) :
    @ExactPairing.evaluation C _ _ ((triangle a b c)ᘁ : C) (triangle a b c)
        (leftDualPairing (triangle a b c)) =
      triangle a b c ◁ (triangleDualIso a b c).hom ≫
        (𝟙 _ ⊗≫ (a ⊗ b) ◁
            @ExactPairing.evaluation C _ _ (cᘁ : C) c (leftDualPairing c) ▷ ((bᘁ : C) ⊗ (aᘁ : C)) ⊗≫
          a ◁ @ExactPairing.evaluation C _ _ (bᘁ : C) b (leftDualPairing b) ▷ (aᘁ : C) ⊗≫
          @ExactPairing.evaluation C _ _ (aᘁ : C) a (leftDualPairing a)) := by
  have h : ∀ X Y : C,
      @ExactPairing.evaluation C _ _ ((X ⊗ Y)ᘁ : C) (X ⊗ Y) (leftDualPairing (X ⊗ Y)) =
      (X ⊗ Y) ◁ (rightDualTensorIso X Y).hom ≫
        (𝟙 ((X ⊗ Y) ⊗ ((Yᘁ : C) ⊗ (Xᘁ : C))) ⊗≫
          X ◁ @ExactPairing.evaluation C _ _ (Yᘁ : C) Y (leftDualPairing Y) ▷ (Xᘁ : C) ⊗≫
          @ExactPairing.evaluation C _ _ (Xᘁ : C) X (leftDualPairing X)) := by
    intro X Y
    let pX := leftDualPairing X
    let pY := leftDualPairing Y
    have e := leftDualPairing_tensor_evaluation X Y
    rw [ExactPairing.tensor_evaluation] at e
    refine Eq.trans ?_ (congrArg (fun q => (X ⊗ Y) ◁ (rightDualTensorIso X Y).hom ≫ q)
      (e.trans (by monoidal)))
    rw [← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]
  rw [h, h]
  simp [triangleDualIso]
  monoidal

omit [PivotalCategoryB C] in
/-- The evaluation of a triangle nests those of its edges. -/
theorem evaluation_triangle (a b c : C) :
    ε_ (triangle a b c) ((triangle a b c)ᘁ : C) =
      (triangleDualIso a b c).hom ▷ triangle a b c ≫
        (𝟙 ((((cᘁ : C) ⊗ (bᘁ : C)) ⊗ (aᘁ : C)) ⊗ triangle a b c) ⊗≫
          ((cᘁ : C) ⊗ (bᘁ : C)) ◁ ε_ a (aᘁ : C) ▷ (b ⊗ c) ⊗≫
          (cᘁ : C) ◁ ε_ b (bᘁ : C) ▷ c ⊗≫ ε_ c (cᘁ : C)) := by
  have h : ∀ X Y : C, ε_ (X ⊗ Y) ((X ⊗ Y)ᘁ : C) =
      (rightDualTensorIso X Y).hom ▷ (X ⊗ Y) ≫
        (𝟙 (((Yᘁ : C) ⊗ (Xᘁ : C)) ⊗ (X ⊗ Y)) ⊗≫ (Yᘁ : C) ◁ ε_ X (Xᘁ : C) ▷ Y ⊗≫
          ε_ Y (Yᘁ : C)) := by
    intro X Y
    refine (PivotalCategoryB.rightDualIso_hom_whiskerRight_evaluation _
      (ExactPairing.tensor (X₁ := X) (Y₁ := (Xᘁ : C)) (X₂ := Y) (Y₂ := (Yᘁ : C)))).symm.trans ?_
    rw [ExactPairing.tensor_evaluation]
    simp [rightDualTensorIso]
  rw [h]
  calc _ = (rightDualTensorIso a (b ⊗ c)).hom ▷ triangle a b c ⊗≫
        ((b ⊗ c)ᘁ : C) ◁ ε_ a (aᘁ : C) ▷ (b ⊗ c) ⊗≫
        (rightDualTensorIso b c).hom ▷ (b ⊗ c) ⊗≫
        (cᘁ : C) ◁ ε_ b (bᘁ : C) ▷ c ⊗≫ ε_ c (cᘁ : C) := by
        rw [h b c]; monoidal
    _ = (rightDualTensorIso a (b ⊗ c)).hom ▷ triangle a b c ⊗≫
        (((b ⊗ c)ᘁ : C) ◁ ε_ a (aᘁ : C) ≫ (rightDualTensorIso b c).hom ▷ 𝟙_ C) ▷ (b ⊗ c) ⊗≫
        (cᘁ : C) ◁ ε_ b (bᘁ : C) ▷ c ⊗≫ ε_ c (cᘁ : C) := by monoidal
    _ = _ := by
        rw [whisker_exchange]
        simp [triangleDualIso]
        monoidal

/-- The hypothesis `hcup` of the move `{0, 1}` with the dual pairings. -/
theorem leftLoop_cupRight :
    leftLoop (@ExactPairing.coevaluation C _ _ (x12ᘁ : C) x12 (leftDualPairing x12))
        (ε_ x12 (x12ᘁ : C))
        (𝟙 (x12 ⊗ (x24 ⊗ (((triangle (x14ᘁ : C) x12 x24)ᘁ : C) ⊗ ((x14ᘁ : C) ⊗ x12)))) ⊗≫
          cupRight (η_ x14 (x14ᘁ : C))
            (@ExactPairing.evaluation C _ _ (x14ᘁ : C) x14 (leftDualPairing x14))
            (@ExactPairing.evaluation C _ _ ((triangle (x14ᘁ : C) x12 x24)ᘁ : C)
              (triangle (x14ᘁ : C) x12 x24)
              (leftDualPairing (triangle (x14ᘁ : C) x12 x24))) ▷ x12 ⊗≫
          𝟙 (x12 ⊗ 𝟙_ C)) =
      cupLeft (η_ x24 (x24ᘁ : C))
        (@ExactPairing.evaluation C _ _ (x24ᘁ : C) x24 (leftDualPairing x24))
        (ε_ (triangle (x14ᘁ : C) x12 x24) ((triangle (x14ᘁ : C) x12 x24)ᘁ : C)) := by
  let a : C := x14ᘁ
  let p12 := leftDualPairing x12
  let cb := @ExactPairing.coevaluation C _ _ (x12ᘁ : C) x12 p12
  let eb := @ExactPairing.evaluation C _ _ (x12ᘁ : C) x12 p12
  let ec := @ExactPairing.evaluation C _ _ (x24ᘁ : C) x24 (leftDualPairing x24)
  let e14 := @ExactPairing.evaluation C _ _ (x14ᘁ : C) x14 (leftDualPairing x14)
  let ψ := (triangleDualIso a x12 x24).hom
  let u : ((x12ᘁ : C) ⊗ (aᘁ : C)) ⊗ (a ⊗ x12) ⟶ 𝟙_ C :=
    𝟙 _ ⊗≫ (x12ᘁ : C) ◁ ε_ a (aᘁ : C) ▷ x12 ⊗≫ ε_ x12 (x12ᘁ : C)
  let R : x24 ⊗ (((triangle a x12 x24)ᘁ : C) ⊗ (a ⊗ x12)) ⟶ 𝟙_ C :=
    x24 ◁ ψ ▷ (a ⊗ x12) ⊗≫ ec ▷ (((x12ᘁ : C) ⊗ (aᘁ : C)) ⊗ (a ⊗ x12)) ⊗≫ u
  have hR : cupRight (η_ x14 (x14ᘁ : C)) e14
      (@ExactPairing.evaluation C _ _ ((triangle a x12 x24)ᘁ : C) (triangle a x12 x24)
        (leftDualPairing (triangle a x12 x24))) =
      x12 ◁ (x24 ◁ ψ ▷ a) ⊗≫ x12 ◁ ec ▷ (((x12ᘁ : C) ⊗ (aᘁ : C)) ⊗ a) ⊗≫
        eb ▷ ((aᘁ : C) ⊗ a) ⊗≫ ε_ a (aᘁ : C) := by
    let g : x12 ⊗ (x24 ⊗ (((triangle a x12 x24)ᘁ : C) ⊗ a)) ⟶ (aᘁ : C) ⊗ a :=
      x12 ◁ (x24 ◁ ψ ▷ a) ⊗≫ x12 ◁ ec ▷ (((x12ᘁ : C) ⊗ (aᘁ : C)) ⊗ a) ⊗≫
        eb ▷ ((aᘁ : C) ⊗ a) ⊗≫ 𝟙 _
    rw [leftDualPairing_evaluation_triangle,
      PivotalCategoryB.leftDualPairing_rightDual_evaluation]
    calc _ = 𝟙 _ ⊗≫ (η_ x14 (x14ᘁ : C) ▷ (x12 ⊗ (x24 ⊗ (((triangle a x12 x24)ᘁ : C) ⊗ a))) ≫
          (x14 ⊗ (x14ᘁ : C)) ◁ g) ⊗≫
          x14 ◁ (a ◁ (pivotalIso x14).inv ≫ ε_ x14 (x14ᘁ : C)) ▷ a ⊗≫ e14 := by
          simp [cupRight, g, a, ψ, ec, eb]; monoidal
      _ = 𝟙 _ ⊗≫ g ⊗≫ (η_ x14 (x14ᘁ : C) ▷ (aᘁ : C) ≫
            (x14 ⊗ (x14ᘁ : C)) ◁ (pivotalIso x14).inv) ▷ a ⊗≫
          x14 ◁ ε_ x14 (x14ᘁ : C) ▷ a ⊗≫ e14 := by
          rw [← whisker_exchange]; simp [a]; monoidal
      _ = 𝟙 _ ⊗≫ g ⊗≫ ((pivotalIso x14).inv ⊗≫
            (η_ x14 (x14ᘁ : C) ▷ x14 ⊗≫ x14 ◁ ε_ x14 (x14ᘁ : C))) ▷ a ⊗≫ e14 := by
          rw [← whisker_exchange]; monoidal
      _ = g ≫ ((pivotalIso x14).inv ▷ a ≫ e14) := by
          rw [ExactPairing.evaluation_coevaluation'']; monoidal
      _ = _ := by
          simp only [e14, a, PivotalCategoryB.leftDualPairing_evaluation,
            ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
          simp [g, a]
          monoidal
  have hL : cupLeft (η_ x24 (x24ᘁ : C)) ec
      (ε_ (triangle a x12 x24) ((triangle a x12 x24)ᘁ : C)) = R := by
    let h : x24 ⊗ (((triangle a x12 x24)ᘁ : C) ⊗ (a ⊗ x12)) ⟶ x24 ⊗ (x24ᘁ : C) :=
      x24 ◁ ψ ▷ (a ⊗ x12) ⊗≫ (x24 ⊗ (x24ᘁ : C)) ◁ u ⊗≫ 𝟙 _
    rw [evaluation_triangle]
    calc _ = 𝟙 _ ⊗≫ ((x24 ⊗ (((triangle a x12 x24)ᘁ : C) ⊗ (a ⊗ x12))) ◁ η_ x24 (x24ᘁ : C) ≫
          h ▷ (x24 ⊗ (x24ᘁ : C))) ⊗≫ x24 ◁ ε_ x24 (x24ᘁ : C) ▷ (x24ᘁ : C) ⊗≫ ec := by
          simp [cupLeft, h, u, a, ψ, ec]; monoidal
      _ = h ⊗≫ x24 ◁ ((x24ᘁ : C) ◁ η_ x24 (x24ᘁ : C) ⊗≫ ε_ x24 (x24ᘁ : C) ▷ (x24ᘁ : C)) ⊗≫
          ec := by
          rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ x24 ◁ ψ ▷ (a ⊗ x12) ⊗≫ ((x24 ⊗ (x24ᘁ : C)) ◁ u ≫ ec ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
          rw [ExactPairing.coevaluation_evaluation'']; simp [h]; monoidal
      _ = _ := by
          rw [whisker_exchange]; simp [R]; monoidal
  rw [hL, hR]
  let v : x24 ⊗ (((triangle a x12 x24)ᘁ : C) ⊗ (a ⊗ x12)) ⟶
      (x12ᘁ : C) ⊗ ((aᘁ : C) ⊗ (a ⊗ x12)) :=
    x24 ◁ ψ ▷ (a ⊗ x12) ⊗≫ ec ▷ (((x12ᘁ : C) ⊗ (aᘁ : C)) ⊗ (a ⊗ x12)) ⊗≫ 𝟙 _
  calc _ = 𝟙 _ ⊗≫ (cb ▷ (x24 ⊗ (((triangle a x12 x24)ᘁ : C) ⊗ (a ⊗ x12))) ≫
        ((x12ᘁ : C) ⊗ x12) ◁ v) ⊗≫ (x12ᘁ : C) ◁ eb ▷ ((aᘁ : C) ⊗ (a ⊗ x12)) ⊗≫
        (x12ᘁ : C) ◁ ε_ a (aᘁ : C) ▷ x12 ⊗≫ ε_ x12 (x12ᘁ : C) := by
        simp [leftLoop, v, cb, eb, ψ, ec, a]; monoidal
    _ = v ⊗≫ (cb ▷ (x12ᘁ : C) ⊗≫ (x12ᘁ : C) ◁ eb) ▷ ((aᘁ : C) ⊗ (a ⊗ x12)) ⊗≫
        (x12ᘁ : C) ◁ ε_ a (aᘁ : C) ▷ x12 ⊗≫ ε_ x12 (x12ᘁ : C) := by
        rw [← whisker_exchange]; monoidal
    _ = R := by
        rw [@ExactPairing.evaluation_coevaluation'' C _ _ _ _ p12]
        simp [v, R, u]
        monoidal

end DefectTQFT.NeutralBraiding

end
