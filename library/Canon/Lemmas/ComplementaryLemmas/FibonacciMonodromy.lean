import Canon.Lemmas.ComplementaryLemmas.QuotientMonodromy
import Canon.Lemmas.StatementNotions.LyubashenkoRepresentation.Factorizable
import Canon.Lemmas.StatementNotions.LyubashenkoRepresentation.FibonacciCoend
import Canon.Lemmas.StatementNotions.LyubashenkoRepresentation.Monodromy

/-!
# The right monodromies of the coend of the Fibonacci category

The Fibonacci category is a ribbon category with a coend `F`, whose twist is not the identity.

## Main results

* `ComplementaryLemmas.Fibonacci.exists_rightMonodromy`
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat StatementNotions FSymbol.Fibonacci

namespace ComplementaryLemmas.Fibonacci

/-- **The Fibonacci category.**  It has duals, a ribbon structure, a coend `F` with all right
monodromies, and a point of `F ⊗ F` that the twist of the second factor moves; the twist of `F`
is not the identity. -/
theorem exists_rightMonodromy : ∃ (_ : RigidCategory (Fib complexDatum))
    (_ : RibbonCategory (Fib complexDatum)) (F : Fib complexDatum)
    (i : ∀ X : Fib complexDatum, X ⊗ (ᘁX : Fib complexDatum) ⟶ F)
    (R : ∀ X : Fib complexDatum, F ⊗ X ≅ F ⊗ X),
    (∀ X, IsQuotientRightMonodromy (𝟭 _) i (𝟙 F) X (R X)) ∧
      (BalancedCategory.twist F).hom ≠ 𝟙 F ∧ ∃ v : 𝟙_ (Fib complexDatum) ⟶ F ⊗ F ⊗ 𝟙_ _,
        v ≫ F ◁ (BalancedCategory.twist (F ⊗ 𝟙_ (Fib complexDatum))).hom ≠ v := by
  obtain ⟨hR⟩ := Fib.nonempty_rigidCategory complexDatum
  have := Fib.isFusion complexDatum
  have hθ := Fib.isRibbon_twist complexDatum zeta_cyclotomic rfl
  let θ := Fib.twist complexDatum zeta zeta_cyclotomic
  let _ : RibbonCategory (Fib complexDatum) :=
    { twist := fun X => θ.app X
      twist_naturality := fun f => θ.hom.naturality f
      twist_tensor := hθ.1
      twist_rightDual := fun X => (hθ.2 X).symm }
  obtain ⟨F, i, hF⟩ := exists_isDualCoend ℂ (C := Fib complexDatum)
  choose R hR using exists_rightMonodromyIso hF
  exact ⟨_, inferInstance, F, i, R, fun X => isQuotientRightMonodromy_id.2 (hR X),
    Fibonacci.twist_coend_ne_id hF, Fibonacci.exists_comp_whiskerLeft_twist_ne hF⟩

end ComplementaryLemmas.Fibonacci

end
