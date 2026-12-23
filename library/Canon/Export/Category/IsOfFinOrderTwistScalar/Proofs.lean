import Canon.Export.Category.IsOfFinOrderTwistScalar.Statements
import Canon.Lemmas.Export.Category.TwistFiniteOrder

/-!
# Vafa's theorem: proof

Proof of `Export.isOfFinOrder_twistScalar`.
-/

open CategoryTheory MonoidalCategory

namespace Export

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- In a modular category over an algebraically closed field the twist of a simple object is a
non-zero scalar and a root of unity.

Route: Vafa's argument as in Bakalov–Kirillov, Theorem 3.1.19: Schur's lemma gives the scalar,
the Anderson–Moore–Vafa equation is `TensorCat.amv_equation`, and the weighted sum of these
equations is `ModularData.sq_dim_mul_smul_eq_zero_of_amv`. Departures: the weights are the
Frobenius–Perron dimensions in place of the categorical ones (`Export.isOfFinOrder_of_amv_real`),
so the field may have any characteristic and the non-degeneracy of the S-matrix is not used; the
older `isOfFinOrder_twistScalar` assumed characteristic zero. -/
theorem isOfFinOrder_twistScalar_proved (θ : 𝟭 C ≅ 𝟭 C) (hθ : TensorCat.IsModular k θ)
    (X : C) [Simple X] :
    θ.hom.app X = TensorCat.twistScalar k θ X • 𝟙 X ∧ TensorCat.twistScalar k θ X ≠ 0 ∧
      ∃ N : ℕ, 0 < N ∧ TensorCat.twistScalar k θ X ^ N = 1 := by
  have := hθ.1.1
  obtain ⟨h1, h2, h3⟩ := twistScalar_spec_of_simple k hθ.1.2.1 X
  exact ⟨h1, h2, isOfFinOrder_iff_pow_eq_one.mp h3⟩

end Export
