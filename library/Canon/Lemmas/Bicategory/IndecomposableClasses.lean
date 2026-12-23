/-
Classes of indecomposable 1-morphisms in the algebra `K₀` of a graded bicategory.
-/
import Canon.Bicategory.DecategorificationAlgebra
import Canon.Lemmas.Bicategory.Indecomposable

/-!
# Classes of indecomposable 1-morphisms

Lemmas for the tests of the sets `[Ḃ]` of the idempotented algebra `K₀` of a graded bicategory.

* `ofHom_classOfShiftedIdem_mem_indecomposableClasses`: the class of a 1-morphism with a
  primitive idempotent of degree zero is the class of an indecomposable 1-morphism;
* `indecomposableClasses_eq_empty_of_subsingleton`: without nonzero 2-morphisms there is no
  such class;
* `of_karComp_karIdShift`, `T_smul_mem_indecomposableClasses`: the class of a shift is a power
  of `T` times the class, and the classes of indecomposable 1-morphisms are stable under the
  powers of `T`.
-/

namespace CategoryTheory.Bicategory.SplitGrothendieck.Total

open Bicategory Idempotents KTheory Limits

universe w v u

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable (B : Type u) [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
  [DecidableEq B]

/-- The class `[f{t}, e]` of a 1-morphism with a grading shift and a nonzero idempotent `e` of
degree zero that dominates no idempotent of degree zero other than zero and itself is the class
of an indecomposable 1-morphism. -/
theorem ofHom_classOfShiftedIdem_mem_indecomposableClasses {a b : B} (f : a ⟶ b) (t : ℤ)
    (e : f ⟶ f) (he : e ≫ e = e) (hdeg : e ∈ Grading.deg f f 0) (h1 : e ≠ 0)
    (h : ∀ g : f ⟶ f, g ∈ Grading.deg f f 0 → g ≫ g = g → e ≫ g ≫ e = g → g = 0 ∨ g = e) :
    ofHom B a b (classOfShiftedIdem f t e he hdeg) ∈ indecomposableClasses B := by
  refine ⟨a, b, _, indecomposable_karoubi_embedding
    (C := ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b)) (F := Shifted.Hom.mk f t)
    (⟨e, Grading.mem_of_eq (sub_self t).symm hdeg⟩ :
      (Shifted.Hom.mk f t : (Shifted.mk a : Shifted B) ⟶ Shifted.mk b) ⟶ Shifted.Hom.mk f t)
    (Subtype.ext he) (fun h0 => h1 (congrArg Subtype.val h0)) fun g hgg hge => ?_, rfl⟩
  rcases h g.1 (Grading.mem_of_eq (sub_self t) g.2) (congrArg Subtype.val hgg)
    (congrArg Subtype.val hge) with h0 | h0
  · exact Or.inl (Subtype.ext h0)
  · exact Or.inr (Subtype.ext h0)

/-- If all the groups of 2-morphisms of `B` are trivial, no 1-morphism is indecomposable. -/
theorem indecomposableClasses_eq_empty_of_subsingleton
    [∀ (a b : B) (f g : a ⟶ b), Subsingleton (f ⟶ g)] : indecomposableClasses B = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨a, b, P, hP, -⟩ := hx
  have : ∀ X Y : ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b), Subsingleton (X ⟶ Y) :=
    fun X Y => ⟨fun η θ => Subtype.ext (Subsingleton.elim _ _)⟩
  exact not_indecomposable_karoubi_of_subsingleton P hP

/-- The class of the shift by `n` of a completed 1-morphism `P` is `T ^ n` times the class of
`P`; the shift is the composite with the identity 1-morphism shifted by `n`. -/
theorem of_karComp_karIdShift {a b : B}
    (P : Karoubi (Mat_ ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b))) (n : ℤ) :
    ofHom B a b (SplitK0.of (karComp (Shifted.karIdShift (Shifted.mk a) n) P)) =
      (LaurentPolynomial.T n : LaurentPolynomial ℤ) • ofHom B a b (SplitK0.of P) := by
  rw [← map_smul]
  congr 1
  symm
  show (laurentToCenter B (LaurentPolynomial.T n)).app _ ≫ _ = _
  rw [laurentToCenter_T]
  exact of_comp_of _ _

/-- The classes of the indecomposable 1-morphisms are stable under the powers of `T`: a grading
shift of an indecomposable 1-morphism is indecomposable. -/
theorem T_smul_mem_indecomposableClasses {c : Total B} (hc : c ∈ indecomposableClasses B)
    (n : ℤ) : (LaurentPolynomial.T n : LaurentPolynomial ℤ) • c ∈ indecomposableClasses B := by
  obtain ⟨a, b, P, hP, rfl⟩ := hc
  exact ⟨a, b, karComp (Shifted.karIdShift (Shifted.mk a) n) P,
    Indecomposable.map_of_inverse (karCompLeft (Shifted.karIdShift _ n) _)
      (karCompLeft (Shifted.karIdShift _ (-n)) _)
      (fun X => ⟨Shifted.karIdShiftCancel X (neg_add_cancel n)⟩)
      (fun Y => ⟨Shifted.karIdShiftCancel Y (add_neg_cancel n)⟩) hP,
    (of_karComp_karIdShift B P n).symm⟩

end CategoryTheory.Bicategory.SplitGrothendieck.Total
