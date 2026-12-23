import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.MoveThreeFour
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.MoveTurnCaps

/-!
# Turning the strand of a face down in the move `{3, 4}`

With the dual pairings of a pivotal category the dual of the triangle of `023` and the reversed
edge `03` are the reversed edges `23` and `02`, and in a spherical category with non-degenerate
traces a closed neutral pair swings round.

* `DefectTQFT.NeutralBraiding.triangleCap`, `DefectTQFT.NeutralBraiding.triangleCup`: the maps
  between the dual triangle with its first edge and the other two edges.
* `DefectTQFT.NeutralBraiding.evalRight_triangleCap`,
  `DefectTQFT.NeutralBraiding.evalLeft_triangleCap`,
  `DefectTQFT.NeutralBraiding.coevalRight_triangleCup`,
  `DefectTQFT.NeutralBraiding.coevalLeft_triangleCup`: the hypotheses on the strand turned down.
* `DefectTQFT.NeutralBraiding.swingEval_eq`, `DefectTQFT.NeutralBraiding.swingCoev_eq`: the
  swung pairs are the pairings.
-/

open CategoryTheory MonoidalCategory
open CategoryTheory.PivotalCategoryB (leftDualPairing pivotalIso leftTrace rightTrace)

noncomputable section

universe v u

namespace DefectTQFT.NeutralBraiding

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (N : NeutralBraiding C)
  [RightRigidCategory C] {x02 x03 x23 : C}

/-- The dual of the triangle with the reversed first edge is the pair of the other reversed
edges. -/
def triangleCap (x03 x02 x23 : C) :
    ((triangle (x03ᘁ : C) x02 x23)ᘁ : C) ⊗ (x03ᘁ : C) ⟶ (x23ᘁ : C) ⊗ (x02ᘁ : C) :=
  (triangleDualIso (x03ᘁ : C) x02 x23).hom ▷ (x03ᘁ : C) ≫ (α_ _ _ _).hom ≫
    ((x23ᘁ : C) ⊗ (x02ᘁ : C)) ◁ ε_ (x03ᘁ : C) ((x03ᘁ : C)ᘁ : C) ≫ (ρ_ _).hom

variable [PivotalCategoryB C]

/-- `triangleCap` read backwards. -/
def triangleCup (x03 x02 x23 : C) :
    (x23ᘁ : C) ⊗ (x02ᘁ : C) ⟶ ((triangle (x03ᘁ : C) x02 x23)ᘁ : C) ⊗ (x03ᘁ : C) :=
  (ρ_ _).inv ≫
    ((x23ᘁ : C) ⊗ (x02ᘁ : C)) ◁ (η_ x03 (x03ᘁ : C) ≫ (pivotalIso x03).hom ▷ (x03ᘁ : C)) ≫
    (α_ _ _ _).inv ≫ (triangleDualIso (x03ᘁ : C) x02 x23).inv ▷ (x03ᘁ : C)

/-- The hypothesis `hκR` of the move `{3, 4}` with the dual pairings. -/
theorem evalRight_triangleCap :
    (𝟙 ((x02 ⊗ x23) ⊗ (((triangle (x03ᘁ : C) x02 x23)ᘁ : C) ⊗ (x03ᘁ : C))) ⊗≫
        η_ x03 (x03ᘁ : C) ▷
          ((x02 ⊗ x23) ⊗ (((triangle (x03ᘁ : C) x02 x23)ᘁ : C) ⊗ (x03ᘁ : C))) ⊗≫
        x03 ◁ @ExactPairing.evaluation C _ _ ((triangle (x03ᘁ : C) x02 x23)ᘁ : C)
          (triangle (x03ᘁ : C) x02 x23) (leftDualPairing (triangle (x03ᘁ : C) x02 x23)) ▷
            (x03ᘁ : C) ⊗≫
        @ExactPairing.evaluation C _ _ (x03ᘁ : C) x03 (leftDualPairing x03)) =
      (𝟙 ((x02 ⊗ x23) ⊗ (((triangle (x03ᘁ : C) x02 x23)ᘁ : C) ⊗ (x03ᘁ : C))) ⊗≫
        (x02 ⊗ x23) ◁ triangleCap x03 x02 x23 ⊗≫
        x02 ◁ @ExactPairing.evaluation C _ _ (x23ᘁ : C) x23 (leftDualPairing x23) ▷ (x02ᘁ : C) ⊗≫
        @ExactPairing.evaluation C _ _ (x02ᘁ : C) x02 (leftDualPairing x02)) := by
  let a : C := x03ᘁ
  let ψ := (triangleDualIso a x02 x23).hom
  let ec := @ExactPairing.evaluation C _ _ (x23ᘁ : C) x23 (leftDualPairing x23)
  let eb := @ExactPairing.evaluation C _ _ (x02ᘁ : C) x02 (leftDualPairing x02)
  let e03 := @ExactPairing.evaluation C _ _ (x03ᘁ : C) x03 (leftDualPairing x03)
  let u : (x02 ⊗ x23) ⊗ ((triangle a x02 x23)ᘁ : C) ⟶ (aᘁ : C) :=
    (x02 ⊗ x23) ◁ ψ ⊗≫ x02 ◁ ec ▷ ((x02ᘁ : C) ⊗ (aᘁ : C)) ⊗≫ eb ▷ (aᘁ : C) ⊗≫ 𝟙 _
  let k : (x02 ⊗ x23) ⊗ ((x23ᘁ : C) ⊗ (x02ᘁ : C)) ⟶ 𝟙_ C :=
    𝟙 _ ⊗≫ x02 ◁ ec ▷ (x02ᘁ : C) ⊗≫ eb
  rw [leftDualPairing_evaluation_triangle,
    PivotalCategoryB.leftDualPairing_rightDual_evaluation]
  calc _ = 𝟙 _ ⊗≫ (η_ x03 (x03ᘁ : C) ▷ (((x02 ⊗ x23) ⊗ ((triangle a x02 x23)ᘁ : C)) ⊗ a) ≫
          (x03 ⊗ (x03ᘁ : C)) ◁ (u ▷ a)) ⊗≫
          x03 ◁ (a ◁ (pivotalIso x03).inv ≫ ε_ x03 (x03ᘁ : C)) ▷ a ⊗≫ e03 := by
        simp [u, a, ψ, ec, eb, e03]; monoidal
    _ = 𝟙 _ ⊗≫ u ▷ a ⊗≫ (η_ x03 (x03ᘁ : C) ▷ (aᘁ : C) ≫
          (x03 ⊗ (x03ᘁ : C)) ◁ (pivotalIso x03).inv) ▷ a ⊗≫
          x03 ◁ ε_ x03 (x03ᘁ : C) ▷ a ⊗≫ e03 := by
        rw [← whisker_exchange]; simp [a]; monoidal
    _ = 𝟙 _ ⊗≫ u ▷ a ⊗≫ ((pivotalIso x03).inv ⊗≫
          (η_ x03 (x03ᘁ : C) ▷ x03 ⊗≫ x03 ◁ ε_ x03 (x03ᘁ : C))) ▷ a ⊗≫ e03 := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ u ▷ a ⊗≫ ((pivotalIso x03).inv ▷ a ≫ e03) := by
        rw [ExactPairing.evaluation_coevaluation'']; monoidal
    _ = 𝟙 _ ⊗≫ (x02 ⊗ x23) ◁ ψ ▷ a ⊗≫
          (k ▷ ((aᘁ : C) ⊗ a) ≫ 𝟙_ C ◁ ε_ a (aᘁ : C)) ⊗≫ 𝟙 _ := by
        simp only [e03, a, PivotalCategoryB.leftDualPairing_evaluation,
          ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
        simp [u, k, a, ψ, ec, eb]; monoidal
    _ = _ := by
        rw [← whisker_exchange]
        simp [triangleCap, k, a, ψ, ec, eb]; monoidal

omit [PivotalCategoryB C] in
/-- The hypothesis `hκL` of the move `{3, 4}` with the dual pairings. -/
theorem evalLeft_triangleCap :
    (α_ ((triangle (x03ᘁ : C) x02 x23)ᘁ : C) (x03ᘁ : C) (x02 ⊗ x23)).hom ≫
        ε_ (triangle (x03ᘁ : C) x02 x23) ((triangle (x03ᘁ : C) x02 x23)ᘁ : C) =
      (triangleCap x03 x02 x23 ▷ (x02 ⊗ x23) ⊗≫
        (x23ᘁ : C) ◁ ε_ x02 (x02ᘁ : C) ▷ x23 ⊗≫ ε_ x23 (x23ᘁ : C)) := by
  rw [evaluation_triangle]
  simp [triangleCap]
  monoidal

/-- The hypothesis `hκR` of the opposite move `{3, 4}` with the dual pairings. -/
theorem coevalRight_triangleCup :
    (η_ x03 (x03ᘁ : C) ⊗≫
        x03 ◁ η_ (triangle (x03ᘁ : C) x02 x23) ((triangle (x03ᘁ : C) x02 x23)ᘁ : C) ▷
          (x03ᘁ : C) ⊗≫
        @ExactPairing.evaluation C _ _ (x03ᘁ : C) x03 (leftDualPairing x03) ▷
          ((x02 ⊗ x23) ⊗ (((triangle (x03ᘁ : C) x02 x23)ᘁ : C) ⊗ (x03ᘁ : C))) ⊗≫
        𝟙 ((x02 ⊗ x23) ⊗ (((triangle (x03ᘁ : C) x02 x23)ᘁ : C) ⊗ (x03ᘁ : C)))) =
      (η_ x02 (x02ᘁ : C) ⊗≫ x02 ◁ η_ x23 (x23ᘁ : C) ▷ (x02ᘁ : C) ⊗≫
        (x02 ⊗ x23) ◁ triangleCup x03 x02 x23 ⊗≫
        𝟙 ((x02 ⊗ x23) ⊗ (((triangle (x03ᘁ : C) x02 x23)ᘁ : C) ⊗ (x03ᘁ : C)))) := by
  let a : C := x03ᘁ
  let ψ := (triangleDualIso a x02 x23).inv
  let e03 := @ExactPairing.evaluation C _ _ (x03ᘁ : C) x03 (leftDualPairing x03)
  let w : 𝟙_ C ⟶ (x02 ⊗ x23) ⊗ ((x23ᘁ : C) ⊗ (x02ᘁ : C)) :=
    η_ x02 (x02ᘁ : C) ⊗≫ x02 ◁ η_ x23 (x23ᘁ : C) ▷ (x02ᘁ : C) ⊗≫ 𝟙 _
  let m : 𝟙_ C ⟶ (aᘁ : C) ⊗ a := η_ x03 (x03ᘁ : C) ≫ (pivotalIso x03).hom ▷ a
  let t : (aᘁ : C) ⊗ a ⟶ (x02 ⊗ x23) ⊗ (((triangle a x02 x23)ᘁ : C) ⊗ a) :=
    𝟙 _ ⊗≫ w ▷ ((aᘁ : C) ⊗ a) ⊗≫ (x02 ⊗ x23) ◁ ψ ▷ a ⊗≫ 𝟙 _
  have z : (x03 ◁ η_ a (aᘁ : C) ⊗≫ e03 ▷ (aᘁ : C) ⊗≫ 𝟙 (aᘁ : C)) =
      (ρ_ x03).hom ≫ (pivotalIso x03).hom := by
    simp only [e03]
    rw [PivotalCategoryB.leftDualPairing_evaluation]
    calc _ = 𝟙 _ ⊗≫ (x03 ◁ η_ a (aᘁ : C) ≫
          (pivotalIso x03).hom ▷ (a ⊗ (aᘁ : C))) ⊗≫
          ε_ a (aᘁ : C) ▷ (aᘁ : C) ⊗≫ 𝟙 _ := by simp [a]; monoidal
      _ = 𝟙 _ ⊗≫ (pivotalIso x03).hom ⊗≫
          ((aᘁ : C) ◁ η_ a (aᘁ : C) ⊗≫ ε_ a (aᘁ : C) ▷ (aᘁ : C)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal
  rw [coevaluation_triangle]
  calc _ = η_ x03 (x03ᘁ : C) ⊗≫ x03 ◁ η_ a (aᘁ : C) ▷ a ⊗≫
        ((x03 ⊗ a) ◁ t ≫
          e03 ▷ ((x02 ⊗ x23) ⊗ (((triangle a x02 x23)ᘁ : C) ⊗ a))) ⊗≫ 𝟙 _ := by
        simp [t, w, a, ψ, e03]; monoidal
    _ = η_ x03 (x03ᘁ : C) ⊗≫
        (x03 ◁ η_ a (aᘁ : C) ⊗≫ e03 ▷ (aᘁ : C) ⊗≫ 𝟙 (aᘁ : C)) ▷ a ⊗≫ t ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ m ≫ w ▷ ((aᘁ : C) ⊗ a)) ⊗≫ (x02 ⊗ x23) ◁ ψ ▷ a ⊗≫ 𝟙 _ := by
        rw [z]; simp [t, m, a]; monoidal
    _ = _ := by
        rw [whisker_exchange]
        simp [triangleCup, w, m, a, ψ]; monoidal

/-- The hypothesis `hκL` of the opposite move `{3, 4}` with the dual pairings. -/
theorem coevalLeft_triangleCup :
    @ExactPairing.coevaluation C _ _ ((triangle (x03ᘁ : C) x02 x23)ᘁ : C)
        (triangle (x03ᘁ : C) x02 x23) (leftDualPairing (triangle (x03ᘁ : C) x02 x23)) ≫
        (α_ ((triangle (x03ᘁ : C) x02 x23)ᘁ : C) (x03ᘁ : C) (x02 ⊗ x23)).inv =
      (@ExactPairing.coevaluation C _ _ (x23ᘁ : C) x23 (leftDualPairing x23) ⊗≫
        (x23ᘁ : C) ◁ @ExactPairing.coevaluation C _ _ (x02ᘁ : C) x02 (leftDualPairing x02) ▷ x23 ⊗≫
        triangleCup x03 x02 x23 ▷ (x02 ⊗ x23)) := by
  rw [leftDualPairing_coevaluation_triangle,
    PivotalCategoryB.leftDualPairing_rightDual_coevaluation]
  simp [coevThree, triangleCup]
  monoidal

variable [IsSpherical C] [Preadditive C] [MonoidalPreadditive C]

/-- The hypothesis `hswing` of the move `{3, 4}` with the dual pairings. -/
theorem swingEval_eq (hnd : IsNonDegenerate C) (h1 : N.mem (𝟙_ C)) (x : C)
    (hE : N.mem ((xᘁ : C) ⊗ x)) :
    N.swingEval (η_ x (xᘁ : C))
      (@ExactPairing.evaluation C _ _ (xᘁ : C) x (leftDualPairing x)) hE = ε_ x (xᘁ : C) := by
  let p := leftDualPairing x
  let cv := @ExactPairing.coevaluation C _ _ (xᘁ : C) x p
  let ev := @ExactPairing.evaluation C _ _ (xᘁ : C) x p
  refine hnd.eq_of_leftTrace_comp fun u => ?_
  rw [PivotalCategoryB.leftTrace_comp_comm, PivotalCategoryB.leftTrace_comp_comm _ u]
  refine congrArg leftTrace ?_
  let g : x ⟶ x := 𝟙 x ⊗≫ x ◁ u ⊗≫ ev ▷ x ⊗≫ 𝟙 x
  have hb : (xᘁ : C) ◁ u ≫ (N.β ((xᘁ : C) ⊗ x) hE (xᘁ : C)).inv =
      (ρ_ (xᘁ : C)).hom ≫ (λ_ (xᘁ : C)).inv ≫ u ▷ (xᘁ : C) := by
    have hn := N.natural_left h1 hE u (xᘁ : C)
    rw [N.β_unit h1] at hn
    rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, hn]
    simp
  calc u ≫ N.swingEval (η_ x (xᘁ : C)) ev hE
      = 𝟙 _ ⊗≫ (𝟙_ C ◁ u ≫ η_ x (xᘁ : C) ▷ ((xᘁ : C) ⊗ x)) ⊗≫
          x ◁ (N.β ((xᘁ : C) ⊗ x) hE (xᘁ : C)).inv ⊗≫ ev ▷ (x ⊗ (xᘁ : C)) ⊗≫ ev := by
        simp [swingEval]; monoidal
    _ = η_ x (xᘁ : C) ⊗≫ x ◁ ((xᘁ : C) ◁ u ≫ (N.β ((xᘁ : C) ⊗ x) hE (xᘁ : C)).inv) ⊗≫
          ev ▷ (x ⊗ (xᘁ : C)) ⊗≫ ev := by
        rw [whisker_exchange]; monoidal
    _ = rightTrace g := by
        rw [hb, PivotalCategoryB.rightTrace_eq]
        simp [Pivotal.rightTrace, g, ev]; monoidal
    _ = leftTrace g := (IsSpherical.leftTrace_eq_rightTrace g).symm
    _ = 𝟙 _ ⊗≫ (cv ▷ 𝟙_ C ≫ ((xᘁ : C) ⊗ x) ◁ u) ⊗≫
          (xᘁ : C) ◁ ev ▷ x ⊗≫ ε_ x (xᘁ : C) := by
        rw [PivotalCategoryB.leftTrace_eq]
        simp [Pivotal.leftTrace, g, cv, ev]; monoidal
    _ = u ⊗≫ (cv ▷ (xᘁ : C) ⊗≫ (xᘁ : C) ◁ ev) ▷ x ⊗≫ ε_ x (xᘁ : C) := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by
        rw [@ExactPairing.evaluation_coevaluation'' C _ _ _ _ p]; monoidal

/-- The hypothesis `hswing` of the opposite move `{3, 4}` with the dual pairings. -/
theorem swingCoev_eq (hnd : IsNonDegenerate C) (h1 : N.mem (𝟙_ C)) (x : C)
    (hE : N.mem ((xᘁ : C) ⊗ x)) :
    N.swingCoev (η_ x (xᘁ : C))
        (@ExactPairing.evaluation C _ _ (xᘁ : C) x (leftDualPairing x)) hE =
      @ExactPairing.coevaluation C _ _ (xᘁ : C) x (leftDualPairing x) := by
  let p := leftDualPairing x
  let cv := @ExactPairing.coevaluation C _ _ (xᘁ : C) x p
  let ev := @ExactPairing.evaluation C _ _ (xᘁ : C) x p
  refine hnd.eq_of_leftTrace_comp fun v => congrArg leftTrace ?_
  let g : x ⟶ x := 𝟙 x ⊗≫ η_ x (xᘁ : C) ▷ x ⊗≫ x ◁ v ⊗≫ 𝟙 x
  have hb : (N.β ((xᘁ : C) ⊗ x) hE (xᘁ : C)).hom ≫ (xᘁ : C) ◁ v =
      v ▷ (xᘁ : C) ≫ (λ_ (xᘁ : C)).hom ≫ (ρ_ (xᘁ : C)).inv := by
    have hn := N.natural_left hE h1 v (xᘁ : C)
    rw [N.β_unit h1] at hn
    exact hn.symm
  calc N.swingCoev (η_ x (xᘁ : C)) ev hE ≫ v
      = η_ x (xᘁ : C) ⊗≫ η_ x (xᘁ : C) ▷ (x ⊗ (xᘁ : C)) ⊗≫
          x ◁ (N.β ((xᘁ : C) ⊗ x) hE (xᘁ : C)).hom ⊗≫
          (ev ▷ ((xᘁ : C) ⊗ x) ≫ 𝟙_ C ◁ v) ⊗≫ 𝟙 _ := by
        simp [swingCoev]; monoidal
    _ = η_ x (xᘁ : C) ⊗≫ η_ x (xᘁ : C) ▷ (x ⊗ (xᘁ : C)) ⊗≫
          x ◁ ((N.β ((xᘁ : C) ⊗ x) hE (xᘁ : C)).hom ≫ (xᘁ : C) ◁ v) ⊗≫ ev := by
        rw [← whisker_exchange]; monoidal
    _ = rightTrace g := by
        rw [hb, PivotalCategoryB.rightTrace_eq]
        simp [Pivotal.rightTrace, g, ev]; monoidal
    _ = leftTrace g := (IsSpherical.leftTrace_eq_rightTrace g).symm
    _ = cv ⊗≫ (xᘁ : C) ◁ η_ x (xᘁ : C) ▷ x ⊗≫
          (((xᘁ : C) ⊗ x) ◁ v ≫ ε_ x (xᘁ : C) ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        rw [PivotalCategoryB.leftTrace_eq]
        simp [Pivotal.leftTrace, g, cv]; monoidal
    _ = cv ⊗≫ ((xᘁ : C) ◁ η_ x (xᘁ : C) ⊗≫ ε_ x (xᘁ : C) ▷ (xᘁ : C)) ▷ x ⊗≫ v := by
        rw [whisker_exchange]; monoidal
    _ = _ := by
        rw [ExactPairing.coevaluation_evaluation'']; simp [cv]; monoidal

end DefectTQFT.NeutralBraiding

end
