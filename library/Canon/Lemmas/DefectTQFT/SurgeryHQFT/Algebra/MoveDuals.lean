import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.MoveOneFour
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.NeutralOneFour

/-!
# The coupons of the move `{1, 4}` with the duals of a pivotal category

The two sides of the move as they are read from its ball, bottom to top, with the pairings of the
coupons: three tetrahedra have the value of two, times the dimension of the edge `14`.

* `DefectTQFT.NeutralBraiding.oneFour_three_eq_smul_two`: first sign `+` on the side of two.
* `DefectTQFT.NeutralBraiding.oneFour_three_eq_smul_two_opposite`: the other signs.
-/

open CategoryTheory MonoidalCategory
open CategoryTheory.PivotalCategoryB (leftDualPairing rightTrace rightTrace_eq)

noncomputable section

universe w v u

namespace DefectTQFT.NeutralBraiding

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (N : NeutralBraiding C)
  [RightRigidCategory C] [PivotalCategoryB C] {x01 x02 x03 x04 x12 x13 x14 x23 x24 x34 : C}

/-- **The two sides of the move `{1, 4}`**, from `034`, `013`, `123` to `024`, `012`, `234`. -/
theorem oneFour_three_eq_smul_two {k : Type w} [Semiring k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C]
    (h012 : N.mem (triangle (x02ᘁ : C) x01 x12)) (h013 : N.mem (triangle (x03ᘁ : C) x01 x13))
    (h023 : N.mem (triangle (x03ᘁ : C) x02 x23)) (h123 : N.mem (triangle (x13ᘁ : C) x12 x23))
    (hU : N.mem ((x03ᘁ : C) ⊗ (x01 ⊗ (x12 ⊗ x23))))
    (hU' : N.mem ((x03ᘁ : C) ⊗ ((x01 ⊗ x12) ⊗ x23))) {d : k}
    (hd : rightTrace (𝟙 x14) = d • 𝟙 (𝟙_ C)) :
    (α_ _ _ _).inv ≫
        N.tetraNeg (x04ᘁ : C) x01 x13 x34
            (@ExactPairing.evaluation C _ _ (x03ᘁ : C) x03 (leftDualPairing x03))
            (η_ x14 (x14ᘁ : C)) h013 ▷ triangle (x13ᘁ : C) x12 x23 ≫
        (α_ _ _ _).hom ≫ triangle (x04ᘁ : C) x01 x14 ◁
          N.tetraNeg (x14ᘁ : C) x12 x23 x34
            (@ExactPairing.evaluation C _ _ (x13ᘁ : C) x13 (leftDualPairing x13))
            (η_ x24 (x24ᘁ : C)) h123 ≫
        (α_ _ _ _).inv ≫
        N.tetra (x04ᘁ : C) x01 x12 x24
            (@ExactPairing.evaluation C _ _ (x14ᘁ : C) x14 (leftDualPairing x14))
            (η_ x02 (x02ᘁ : C)) h012 ▷ triangle (x24ᘁ : C) x23 x34 ≫
        (α_ _ _ _).hom =
      d • (triangle (x04ᘁ : C) x03 x34 ◁
          N.tetra (x03ᘁ : C) x01 x12 x23
            (@ExactPairing.evaluation C _ _ (x13ᘁ : C) x13 (leftDualPairing x13))
            (η_ x02 (x02ᘁ : C)) h012 ≫
        (α_ _ _ _).inv ≫
        N.tetraNeg (x04ᘁ : C) x02 x23 x34
            (@ExactPairing.evaluation C _ _ (x03ᘁ : C) x03 (leftDualPairing x03))
            (η_ x24 (x24ᘁ : C)) h023 ▷ triangle (x02ᘁ : C) x01 x12 ≫
        (α_ _ _ _).hom ≫ triangle (x04ᘁ : C) x02 x24 ◁
          (N.β (triangle (x02ᘁ : C) x01 x12) h012 (triangle (x24ᘁ : C) x23 x34)).inv) := by
  have hd' : η_ x14 (x14ᘁ : C) ≫
      @ExactPairing.evaluation C _ _ (x14ᘁ : C) x14 (leftDualPairing x14) = d • 𝟙 (𝟙_ C) := by
    rw [rightTrace_eq] at hd; simpa [Pivotal.rightTrace] using hd
  have h := N.moveOneFour_eq (x04' := (x04ᘁ : C)) (x34 := x34) (η_ x02 (x02ᘁ : C))
    (@ExactPairing.evaluation C _ _ (x03ᘁ : C) x03 (leftDualPairing x03))
    (@ExactPairing.evaluation C _ _ (x13ᘁ : C) x13 (leftDualPairing x13))
    (η_ x14 (x14ᘁ : C)) (@ExactPairing.evaluation C _ _ (x14ᘁ : C) x14 (leftDualPairing x14))
    (η_ x24 (x24ᘁ : C)) h012 h013 h023 h123 hU hU' hd'
  have h' := congrArg (· ≫ triangle (x04ᘁ : C) x02 x24 ◁
    (N.β (triangle (x02ᘁ : C) x01 x12) h012 (triangle (x24ᘁ : C) x23 x34)).inv) h
  simp only [Category.assoc, Linear.smul_comp, ← MonoidalCategory.whiskerLeft_comp,
    Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.comp_id] at h'
  exact h'

/-- **The two sides of the move `{1, 4}` with the signs changed**, from `024`, `012`, `234` to
`034`, `013`, `123`. -/
theorem oneFour_three_eq_smul_two_opposite {k : Type w} [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C]
    (h012 : N.mem (triangle (x02ᘁ : C) x01 x12)) (h013 : N.mem (triangle (x03ᘁ : C) x01 x13))
    (h023 : N.mem (triangle (x03ᘁ : C) x02 x23)) (h123 : N.mem (triangle (x13ᘁ : C) x12 x23))
    (hU : N.mem ((x03ᘁ : C) ⊗ (x01 ⊗ (x12 ⊗ x23))))
    (hU' : N.mem ((x03ᘁ : C) ⊗ ((x01 ⊗ x12) ⊗ x23))) {d : k}
    (hd : rightTrace (𝟙 x14) = d • 𝟙 (𝟙_ C)) :
    (α_ _ _ _).inv ≫
        N.tetraNeg (x04ᘁ : C) x01 x12 x24
            (@ExactPairing.evaluation C _ _ (x02ᘁ : C) x02 (leftDualPairing x02))
            (η_ x14 (x14ᘁ : C)) h012 ▷ triangle (x24ᘁ : C) x23 x34 ≫
        (α_ _ _ _).hom ≫ triangle (x04ᘁ : C) x01 x14 ◁
          N.tetra (x14ᘁ : C) x12 x23 x34
            (@ExactPairing.evaluation C _ _ (x24ᘁ : C) x24 (leftDualPairing x24))
            (η_ x13 (x13ᘁ : C)) h123 ≫
        (α_ _ _ _).inv ≫
        N.tetra (x04ᘁ : C) x01 x13 x34
            (@ExactPairing.evaluation C _ _ (x14ᘁ : C) x14 (leftDualPairing x14))
            (η_ x03 (x03ᘁ : C)) h013 ▷ triangle (x13ᘁ : C) x12 x23 ≫
        (α_ _ _ _).hom =
      d • (triangle (x04ᘁ : C) x02 x24 ◁
          (N.β (triangle (x02ᘁ : C) x01 x12) h012 (triangle (x24ᘁ : C) x23 x34)).hom ≫
        (α_ _ _ _).inv ≫
        N.tetra (x04ᘁ : C) x02 x23 x34
            (@ExactPairing.evaluation C _ _ (x24ᘁ : C) x24 (leftDualPairing x24))
            (η_ x03 (x03ᘁ : C)) h023 ▷ triangle (x02ᘁ : C) x01 x12 ≫
        (α_ _ _ _).hom ≫ triangle (x04ᘁ : C) x03 x34 ◁
          N.tetraNeg (x03ᘁ : C) x01 x12 x23
            (@ExactPairing.evaluation C _ _ (x02ᘁ : C) x02 (leftDualPairing x02))
            (η_ x13 (x13ᘁ : C)) h012) := by
  have hd' : η_ x14 (x14ᘁ : C) ≫
      @ExactPairing.evaluation C _ _ (x14ᘁ : C) x14 (leftDualPairing x14) = d • 𝟙 (𝟙_ C) := by
    rw [rightTrace_eq] at hd; simpa [Pivotal.rightTrace] using hd
  have h := N.moveOneFour_eq_opposite (x04' := (x04ᘁ : C)) (x34 := x34)
    (@ExactPairing.evaluation C _ _ (x02ᘁ : C) x02 (leftDualPairing x02))
    (η_ x03 (x03ᘁ : C)) (η_ x13 (x13ᘁ : C)) (η_ x14 (x14ᘁ : C))
    (@ExactPairing.evaluation C _ _ (x14ᘁ : C) x14 (leftDualPairing x14))
    (@ExactPairing.evaluation C _ _ (x24ᘁ : C) x24 (leftDualPairing x24))
    h012 h013 h023 h123 hU hU' hd'
  have h' := congrArg (triangle (x04ᘁ : C) x02 x24 ◁
    (N.β (triangle (x02ᘁ : C) x01 x12) h012 (triangle (x24ᘁ : C) x23 x34)).hom ≫ ·) h
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, Linear.comp_smul, Iso.hom_inv_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp] at h'
  exact h'

end DefectTQFT.NeutralBraiding

end
