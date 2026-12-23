import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.NeutralPentagon
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.OneFour
import Canon.Lemmas.TensorCat.FullSubcategory
import Canon.Lemmas.TensorCat.PivotalTrace

/-!
# The one-to-four identity among neutral objects

In a pivotal category the strand of the face `034` closes up by the partial trace over its
object. With every new edge of some dimension, the four tetrahedra at the new vertex act as the
old one, up to the product of these dimensions, also among neutral objects.

* `DefectTQFT.NeutralBraiding.tetraNegHom`: the morphism at a negative tetrahedron, among neutral
  objects.
* `DefectTQFT.NeutralBraiding.pillowHom_eq_smul_id`: the identity of the pillow.
* `DefectTQFT.NeutralBraiding.fourHom_eq_smul_oneHom`: the one-to-four identity.
-/

open CategoryTheory MonoidalCategory
open CategoryTheory.PivotalCategoryB (leftDualPairing rightTrace dim dim_eq rightTrace_eq
  leftDualPairing_tensor_coevaluation rightDualIso_hom_whiskerRight_evaluation)

noncomputable section

universe w v u

namespace DefectTQFT.NeutralBraiding

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (N : NeutralBraiding C)

section Pivotal

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- The pivotal partial trace over a tensor product, one factor after the other. -/
theorem leftPartialTrace_tensor_rightDual (X Y : C) {V W : C}
    (f : (X ⊗ Y) ⊗ V ⟶ (X ⊗ Y) ⊗ W) :
    @Pivotal.leftPartialTrace C _ _ (X ⊗ Y) ((X ⊗ Y)ᘁ : C) _ (leftDualPairing (X ⊗ Y)) V W f =
      @Pivotal.leftPartialTrace C _ _ Y (Yᘁ : C) _ (leftDualPairing Y) V W
        (@Pivotal.leftPartialTrace C _ _ X (Xᘁ : C) _ (leftDualPairing X) (Y ⊗ V) (Y ⊗ W)
          ((α_ X Y V).inv ≫ f ≫ (α_ X Y W).hom)) := by
  rw [← @Pivotal.leftPartialTrace_tensor C _ _ X (Xᘁ : C) Y (Yᘁ : C) _ (leftDualPairing X) _
    (leftDualPairing Y)]
  dsimp only [Pivotal.leftPartialTrace]
  rw [← leftDualPairing_tensor_coevaluation,
    ← rightDualIso_hom_whiskerRight_evaluation (HasRightDual.exact (X := X ⊗ Y))
      (ExactPairing.tensor (X₁ := X) (Y₁ := (Xᘁ : C)) (X₂ := Y) (Y₂ := (Yᘁ : C)))]
  simp only [comp_whiskerRight, Category.assoc]
  congr 2
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc]
  rfl

/-- The partial trace over the object of a triangle closes its three edges one by one. -/
theorem leftPartialTrace_triangle (a b c : C) {V W : C}
    (f : triangle a b c ⊗ V ⟶ triangle a b c ⊗ W) :
    @Pivotal.leftPartialTrace C _ _ (triangle a b c) ((triangle a b c)ᘁ : C) _
        (leftDualPairing (triangle a b c)) V W f =
      leftLoop
        (coevThree (@ExactPairing.coevaluation C _ _ (aᘁ : C) a (leftDualPairing a))
          (@ExactPairing.coevaluation C _ _ (bᘁ : C) b (leftDualPairing b))
          (@ExactPairing.coevaluation C _ _ (cᘁ : C) c (leftDualPairing c)))
        (evThree (ε_ a (aᘁ : C)) (ε_ b (bᘁ : C)) (ε_ c (cᘁ : C))) f := by
  rw [leftPartialTrace_tensor_rightDual, leftPartialTrace_tensor_rightDual]
  simp only [Pivotal.leftPartialTrace, leftLoop, coevThree, evThree]
  monoidal

/-- The two ways of turning a strand round are inverse to each other. -/
theorem turn_rightDual (x : C) :
    (𝟙 (xᘁ : C) ⊗≫ @ExactPairing.coevaluation C _ _ (xᘁ : C) x (leftDualPairing x) ▷ (xᘁ : C) ⊗≫
        (xᘁ : C) ◁
          (@ExactPairing.evaluation C _ _ (xᘁ : C) x (leftDualPairing x) ≫ η_ x (xᘁ : C)) ⊗≫
        ε_ x (xᘁ : C) ▷ (xᘁ : C) ⊗≫ 𝟙 (xᘁ : C)) = 𝟙 (xᘁ : C) := by
  calc
    _ = 𝟙 _ ⊗≫
        (@ExactPairing.coevaluation C _ _ (xᘁ : C) x (leftDualPairing x) ▷ (xᘁ : C) ⊗≫
          (xᘁ : C) ◁ @ExactPairing.evaluation C _ _ (xᘁ : C) x (leftDualPairing x)) ⊗≫
        ((xᘁ : C) ◁ η_ x (xᘁ : C) ⊗≫ ε_ x (xᘁ : C) ▷ (xᘁ : C)) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation'',
        @ExactPairing.evaluation_coevaluation'' C _ _ _ _ (leftDualPairing x)]
      monoidal

variable {x01 x02 x03 x04 x12 x13 x14 x23 x24 x34 : C}

/-- The one-to-four identity with the duals of a pivotal category: the partial trace over the
object of the face `034` of the four tetrahedra at the vertex `4`. -/
theorem four_eq_smul_one_rightDual {k : Type w} [CommSemiring k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C]
    (h012 : N.mem (triangle (x02ᘁ : C) x01 x12)) (h013 : N.mem (triangle (x03ᘁ : C) x01 x13))
    (h023 : N.mem (triangle (x03ᘁ : C) x02 x23)) (h123 : N.mem (triangle (x13ᘁ : C) x12 x23))
    (hU : N.mem ((x03ᘁ : C) ⊗ (x01 ⊗ (x12 ⊗ x23))))
    (hU' : N.mem ((x03ᘁ : C) ⊗ ((x01 ⊗ x12) ⊗ x23))) {d04 d14 d24 d34 : k}
    (hd04 : dim (x04ᘁ : C) = d04 • 𝟙 (𝟙_ C)) (hd14 : rightTrace (𝟙 x14) = d14 • 𝟙 (𝟙_ C))
    (hd24 : rightTrace (𝟙 x24) = d24 • 𝟙 (𝟙_ C)) (hd34 : dim x34 = d34 • 𝟙 (𝟙_ C)) :
    @Pivotal.leftPartialTrace C _ _ (triangle (x04ᘁ : C) x03 x34)
        ((triangle (x04ᘁ : C) x03 x34)ᘁ : C) _
        (leftDualPairing (triangle (x04ᘁ : C) x03 x34)) _ _
      ((α_ _ _ _).inv ≫
        N.tetraNeg (x04ᘁ : C) x01 x13 x34
            (@ExactPairing.evaluation C _ _ (x03ᘁ : C) x03 (leftDualPairing x03))
            (η_ x14 (x14ᘁ : C)) h013 ▷ triangle (x13ᘁ : C) x12 x23 ≫
        (α_ _ _ _).hom ≫ triangle (x04ᘁ : C) x01 x14 ◁
          N.tetraNeg (x14ᘁ : C) x12 x23 x34
            (@ExactPairing.evaluation C _ _ (x13ᘁ : C) x13 (leftDualPairing x13))
            (η_ x24 (x24ᘁ : C)) h123 ≫
        (α_ _ _ _).inv ≫
        (N.tetra (x04ᘁ : C) x01 x12 x24
            (@ExactPairing.evaluation C _ _ (x14ᘁ : C) x14 (leftDualPairing x14))
            (η_ x02 (x02ᘁ : C)) h012 ▷ triangle (x24ᘁ : C) x23 x34 ≫ (α_ _ _ _).hom ≫
          triangle (x04ᘁ : C) x02 x24 ◁
            (N.β (triangle (x02ᘁ : C) x01 x12) h012 (triangle (x24ᘁ : C) x23 x34)).hom ≫
          (α_ _ _ _).inv ≫
          N.tetra (x04ᘁ : C) x02 x23 x34
            (@ExactPairing.evaluation C _ _ (x24ᘁ : C) x24 (leftDualPairing x24))
            (η_ x03 (x03ᘁ : C)) h023 ▷ triangle (x02ᘁ : C) x01 x12 ≫
          (α_ _ _ _).hom)) =
      (d04 * d14 * d24 * d34) • N.tetra (x03ᘁ : C) x01 x12 x23
        (@ExactPairing.evaluation C _ _ (x13ᘁ : C) x13 (leftDualPairing x13))
        (η_ x02 (x02ᘁ : C)) h012 := by
  rw [leftPartialTrace_triangle]
  refine N.four_eq_smul_one _ _ _ _ _ _ _ _ _ _ _ _ _ _ h012 h013 h023 h123 hU hU' ?_ ?_ ?_ ?_ ?_
  · exact turn_rightDual x03
  · rw [← dim_eq]; exact hd04
  · rw [rightTrace_eq] at hd14; simpa [Pivotal.rightTrace] using hd14
  · rw [rightTrace_eq] at hd24; simpa [Pivotal.rightTrace] using hd24
  · rw [← dim_eq]; exact hd34

/-- The pillow with the duals of a pivotal category. -/
theorem pillow_eq_smul_id_rightDual {k : Type w} [CommSemiring k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C]
    (h023 : N.mem (triangle (x03ᘁ : C) x02 x23)) {d04 d24 d34 : k}
    (hd04 : dim (x04ᘁ : C) = d04 • 𝟙 (𝟙_ C)) (hd24 : rightTrace (𝟙 x24) = d24 • 𝟙 (𝟙_ C))
    (hd34 : dim x34 = d34 • 𝟙 (𝟙_ C)) :
    @Pivotal.leftPartialTrace C _ _ (triangle (x04ᘁ : C) x03 x34)
        ((triangle (x04ᘁ : C) x03 x34)ᘁ : C) _
        (leftDualPairing (triangle (x04ᘁ : C) x03 x34)) _ _
      (N.tetraNeg (x04ᘁ : C) x02 x23 x34
          (@ExactPairing.evaluation C _ _ (x03ᘁ : C) x03 (leftDualPairing x03))
          (η_ x24 (x24ᘁ : C)) h023 ≫
        N.tetra (x04ᘁ : C) x02 x23 x34
          (@ExactPairing.evaluation C _ _ (x24ᘁ : C) x24 (leftDualPairing x24))
          (η_ x03 (x03ᘁ : C)) h023) =
      (d04 * d24 * d34) • 𝟙 (triangle (x03ᘁ : C) x02 x23) := by
  rw [leftPartialTrace_triangle]
  refine N.pillow_eq_smul_id _ _ _ _ _ _ _ _ _ _ h023 (turn_rightDual x03) ?_ ?_ ?_
  · rw [← dim_eq]; exact hd04
  · rw [rightTrace_eq] at hd24; simpa [Pivotal.rightTrace] using hd24
  · rw [← dim_eq]; exact hd34

end Pivotal

variable {P : ObjectProperty C} [P.IsMonoidal] (hP : ∀ {X : C}, P X → N.mem X)

/-- The morphism at a negative tetrahedron, as a morphism between neutral objects. -/
def tetraNegHom {x02 x02' x13 x13' : C} {x03' x01 x12 x23 : C} (ev : x02 ⊗ x02' ⟶ 𝟙_ C)
    (cv : 𝟙_ C ⟶ x13 ⊗ x13') (h023 : P (triangle x03' x02 x23))
    (h012 : P (triangle x02' x01 x12)) (h013 : P (triangle x03' x01 x13))
    (h123 : P (triangle x13' x12 x23)) :
    ((⟨_, h023⟩ : P.FullSubcategory) ⊗ ⟨_, h012⟩) ⟶ (⟨_, h013⟩ : P.FullSubcategory) ⊗ ⟨_, h123⟩ :=
  ObjectProperty.homMk (N.tetraNeg x03' x01 x12 x23 ev cv (hP h012))

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- **The pillow among neutral objects.** Two opposite coupons `0234` with the strands at the
vertex `4` joined, that of the face `034` closed up, are the dimensions of the three edges at `4`
times the identity of the face `023`. -/
theorem pillowHom_eq_smul_id {k : Type w} [CommSemiring k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (hdual : ∀ X : C, P X → P (Xᘁ : C))
    {x02 x03 x04 x23 x24 x34 : C}
    (h034 : P (triangle (x04ᘁ : C) x03 x34)) (h023 : P (triangle (x03ᘁ : C) x02 x23))
    (h024 : P (triangle (x04ᘁ : C) x02 x24)) (h234 : P (triangle (x24ᘁ : C) x23 x34))
    {d04 d24 d34 : k} (hd04 : dim (x04ᘁ : C) = d04 • 𝟙 (𝟙_ C))
    (hd24 : rightTrace (𝟙 x24) = d24 • 𝟙 (𝟙_ C)) (hd34 : dim x34 = d34 • 𝟙 (𝟙_ C)) :
    letI := P.rightRigidFullSubcategory hdual
    letI := P.pivotalFullSubcategory hdual
    @Pivotal.leftPartialTrace P.FullSubcategory _ _ ⟨_, h034⟩ ((⟨_, h034⟩ : P.FullSubcategory)ᘁ) _
        (leftDualPairing (⟨_, h034⟩ : P.FullSubcategory)) _ _
      (N.tetraNegHom hP (@ExactPairing.evaluation C _ _ (x03ᘁ : C) x03 (leftDualPairing x03))
          (η_ x24 (x24ᘁ : C)) h034 h023 h024 h234 ≫
        N.tetraHom hP (@ExactPairing.evaluation C _ _ (x24ᘁ : C) x24 (leftDualPairing x24))
          (η_ x03 (x03ᘁ : C)) h024 h234 h034 h023) =
      (d04 * d24 * d34) • 𝟙 (⟨_, h023⟩ : P.FullSubcategory) := by
  let _ := P.rightRigidFullSubcategory hdual
  let _ := P.pivotalFullSubcategory hdual
  apply ObjectProperty.hom_ext
  exact N.pillow_eq_smul_id_rightDual (hP h023) (x04 := x04) (x24 := x24) (x34 := x34)
    hd04 hd24 hd34

variable [BraidedCategory P.FullSubcategory]

/-- **The one-to-four identity among neutral objects.** The four coupons at the new vertex `4`,
with the strand of the face `034` closed up, have the value of the coupon of `0123` times the
dimensions of the four new edges. -/
theorem fourHom_eq_smul_oneHom {k : Type w} [CommSemiring k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] (hdual : ∀ X : C, P X → P (Xᘁ : C))
    (hβ : ∀ X Y : P.FullSubcategory, (β_ X Y).hom.hom = (N.β X.obj (hP X.property) Y.obj).hom)
    {x01 x02 x03 x04 x12 x13 x14 x23 x24 x34 : C}
    (h014 : P (triangle (x04ᘁ : C) x01 x14)) (h124 : P (triangle (x14ᘁ : C) x12 x24))
    (h234 : P (triangle (x24ᘁ : C) x23 x34)) (h034 : P (triangle (x04ᘁ : C) x03 x34))
    (h024 : P (triangle (x04ᘁ : C) x02 x24)) (h134 : P (triangle (x14ᘁ : C) x13 x34))
    (h012 : P (triangle (x02ᘁ : C) x01 x12)) (h013 : P (triangle (x03ᘁ : C) x01 x13))
    (h023 : P (triangle (x03ᘁ : C) x02 x23)) (h123 : P (triangle (x13ᘁ : C) x12 x23))
    (hU : N.mem ((x03ᘁ : C) ⊗ (x01 ⊗ (x12 ⊗ x23))))
    (hU' : N.mem ((x03ᘁ : C) ⊗ ((x01 ⊗ x12) ⊗ x23))) {d04 d14 d24 d34 : k}
    (hd04 : dim (x04ᘁ : C) = d04 • 𝟙 (𝟙_ C)) (hd14 : rightTrace (𝟙 x14) = d14 • 𝟙 (𝟙_ C))
    (hd24 : rightTrace (𝟙 x24) = d24 • 𝟙 (𝟙_ C)) (hd34 : dim x34 = d34 • 𝟙 (𝟙_ C)) :
    letI := P.rightRigidFullSubcategory hdual
    letI := P.pivotalFullSubcategory hdual
    @Pivotal.leftPartialTrace P.FullSubcategory _ _ ⟨_, h034⟩ ((⟨_, h034⟩ : P.FullSubcategory)ᘁ) _
        (leftDualPairing (⟨_, h034⟩ : P.FullSubcategory)) _ _
      ((α_ (⟨_, h034⟩ : P.FullSubcategory) ⟨_, h013⟩ ⟨_, h123⟩).inv ≫
        N.tetraNegHom hP (@ExactPairing.evaluation C _ _ (x03ᘁ : C) x03 (leftDualPairing x03))
            (η_ x14 (x14ᘁ : C)) h034 h013 h014 h134 ▷ (⟨_, h123⟩ : P.FullSubcategory) ≫
        (α_ _ _ _).hom ≫ (⟨_, h014⟩ : P.FullSubcategory) ◁
          N.tetraNegHom hP (@ExactPairing.evaluation C _ _ (x13ᘁ : C) x13 (leftDualPairing x13))
            (η_ x24 (x24ᘁ : C)) h134 h123 h124 h234 ≫
        (α_ _ _ _).inv ≫
        (N.tetraHom hP (@ExactPairing.evaluation C _ _ (x14ᘁ : C) x14 (leftDualPairing x14))
            (η_ x02 (x02ᘁ : C)) h014 h124 h024 h012 ▷ (⟨_, h234⟩ : P.FullSubcategory) ≫
          (α_ _ _ _).hom ≫ (⟨_, h024⟩ : P.FullSubcategory) ◁
            (β_ (⟨_, h012⟩ : P.FullSubcategory) ⟨_, h234⟩).hom ≫ (α_ _ _ _).inv ≫
          N.tetraHom hP (@ExactPairing.evaluation C _ _ (x24ᘁ : C) x24 (leftDualPairing x24))
            (η_ x03 (x03ᘁ : C)) h024 h234 h034 h023 ▷ (⟨_, h012⟩ : P.FullSubcategory) ≫
          (α_ _ _ _).hom)) =
      (d04 * d14 * d24 * d34) •
        N.tetraHom hP (@ExactPairing.evaluation C _ _ (x13ᘁ : C) x13 (leftDualPairing x13))
          (η_ x02 (x02ᘁ : C)) h013 h123 h023 h012 := by
  let _ := P.rightRigidFullSubcategory hdual
  let _ := P.pivotalFullSubcategory hdual
  apply ObjectProperty.hom_ext
  refine Eq.trans ?_ (N.four_eq_smul_one_rightDual (hP h012) (hP h013) (hP h023) (hP h123) hU hU'
    (x04 := x04) (x34 := x34) hd04 hd14 hd24 hd34)
  rw [← hβ ⟨_, h012⟩ ⟨_, h234⟩]
  rfl

end DefectTQFT.NeutralBraiding

end
