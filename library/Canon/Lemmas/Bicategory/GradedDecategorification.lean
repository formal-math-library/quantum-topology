/-
The action of Laurent polynomials on classes of shifted 1-morphisms.
-/
import Canon.Bicategory.GradedDecategorification

/-!
# The action of Laurent polynomials on classes of shifted 1-morphisms

In the split Grothendieck category of the shifted 1-morphisms of a graded bicategory, the
monomial `T ^ n` acts on the class `[f{t}, e]` by the grading shift by `n`.
-/

namespace CategoryTheory.Bicategory

universe w v u

open Bicategory

namespace SplitGrothendieck

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]

/-- The monomial `T ^ n` goes to the central element whose components are the classes of the
identity 1-morphisms shifted by `n`. -/
theorem laurentToCenter_T (n : ℤ) (a : Shifted B) :
    (laurentToCenter B (LaurentPolynomial.T n)).app (mk a) =
      classOf (Shifted.idShift a n) := by
  rw [← shiftCenter_zpow_app]
  have h : laurentToCenter B (LaurentPolynomial.T n) =
      ((shiftCenter B ^ n : (CatCenter (SplitGrothendieck (Shifted B)))ˣ) :
        CatCenter (SplitGrothendieck (Shifted B))) := by
    show (AddMonoidAlgebra.lift ℤ (CatCenter (SplitGrothendieck (Shifted B))) ℤ _)
      (AddMonoidAlgebra.single n 1) = _
    rw [AddMonoidAlgebra.lift_single, one_smul]
    simp
  rw [h]

/-- The monomial `T ^ n` acts by the grading shift by `n`: `T ^ n • [f{t}, e] = [f{t + n}, e]`.
For `n = 1` this is the rule that the variable acts by the shift by one. -/
theorem T_smul_classOfShiftedIdem {a b : B} (f : a ⟶ b) (t n : ℤ) (e : f ⟶ f) (he : e ≫ e = e)
    (hdeg : e ∈ Grading.deg f f 0) :
    (LaurentPolynomial.T n : LaurentPolynomial ℤ) •
        classOfShiftedIdem f t e he hdeg =
      classOfShiftedIdem f (t + n) e he hdeg := by
  show (laurentToCenter B (LaurentPolynomial.T n)).app _ ≫ _ = _
  rw [laurentToCenter_T]
  unfold classOf classOfShiftedIdem
  rw [classOfIdem_comp]
  refine classOfIdem_eq_of_factor _ _
    (⟨(λ_ f).hom ≫ e, Grading.mem_of_eq (by
      show (0 : ℤ) + 0 = (n + t) - (t + n)
      omega) (Grading.comp_mem (Grading.leftUnitor_hom_mem _) hdeg)⟩ :
      Shifted.idShift (Shifted.mk a) n ≫
          (Shifted.Hom.mk f t : Shifted.Hom (Shifted.mk a) (Shifted.mk b)) ⟶
        Shifted.Hom.mk f (t + n))
    ⟨e ≫ (λ_ f).inv, Grading.mem_of_eq (by
      show (0 : ℤ) + 0 = (t + n) - (n + t)
      omega) (Grading.comp_mem hdeg (Grading.leftUnitor_inv_mem _))⟩ (Subtype.ext ?_)
    (Subtype.ext ?_)
  · show ((λ_ f).hom ≫ e) ≫ e ≫ (λ_ f).inv = 𝟙 (𝟙 a) ▷ f ≫ 𝟙 a ◁ e
    rw [Category.assoc, ← Category.assoc e e, he, id_whiskerRight, Category.id_comp,
      ← Category.assoc, ← leftUnitor_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · show (e ≫ (λ_ f).inv) ≫ (λ_ f).hom ≫ e = e
    rw [Category.assoc, Iso.inv_hom_id_assoc, he]

/-- The variable acts by the grading shift by one on the class of a shifted 1-morphism. -/
theorem T_one_smul_classOf {a b : B} (f : a ⟶ b) (t : ℤ) :
    (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) •
        classOf (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b)
          (Shifted.Hom.mk f t : Shifted.Hom (Shifted.mk a) (Shifted.mk b)) =
      classOf (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b)
        (Shifted.Hom.mk f (t + 1) : Shifted.Hom (Shifted.mk a) (Shifted.mk b)) :=
  T_smul_classOfShiftedIdem f t 1 (𝟙 f) (Category.id_comp _) (Grading.id_mem f)

end SplitGrothendieck

end CategoryTheory.Bicategory
