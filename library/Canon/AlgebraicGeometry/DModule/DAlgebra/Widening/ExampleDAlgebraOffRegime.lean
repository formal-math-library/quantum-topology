import Canon.AlgebraicGeometry.DModule.DAlgebra
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Derivation

noncomputable section

namespace DAlgebraOffRegime

open Polynomial

/-- Off the regime (the base `ℤ` is not a field, so `Spec ℤ[X]` is no variety over a field): there
is a `D_X`-algebra structure on `O_X = ℤ[X]` whose connection along `∂` is nonzero, `∇_∂ X = 1`.
Catalogue: rt-def-d-module-algebra. -/
theorem exists_dAlgebra_int_polynomial :
    ∃ D : Algebra.DAlgebra ℤ ℤ[X] ℤ[X], D.conn (derivative' (R := ℤ)) X = 1 := by
  obtain ⟨D, hD⟩ : ∃ D : Algebra.DAlgebra ℤ ℤ[X] ℤ[X], ∀ η b, D.conn η b = η b :=
    ⟨{ conn :=
        { toFun := fun η => (η : Module.End ℤ ℤ[X])
          map_add' := fun _ _ => LinearMap.ext fun _ => rfl
          map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }
       conn_algebraMap := fun _ _ => rfl
       conn_mul := fun η x y => by
         show η (x * y) = η x * y + x * η y
         rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
       conn_lie := fun _ _ => Derivation.commutator_coe_linear_map }, fun _ _ => rfl⟩
  refine ⟨D, ?_⟩
  rw [hD, derivative'_apply, derivative_X]

/-- Off the regime (`Spec ℚ[ε]` is not smooth): the dual numbers carry the vector field
`ε ∂_ε` (`a + b ε ↦ b ε`), and there is a `D_X`-algebra structure on `O_X = ℚ[ε]` with
`∇_ξ ε = ε ≠ 0`.
Catalogue: rt-def-d-module-algebra. -/
theorem exists_dAlgebra_dualNumber :
    ∃ (ξ : Derivation ℚ (DualNumber ℚ) (DualNumber ℚ))
      (D : Algebra.DAlgebra ℚ (DualNumber ℚ) (DualNumber ℚ)),
      ξ DualNumber.eps = DualNumber.eps ∧ D.conn ξ DualNumber.eps = DualNumber.eps := by
  obtain ⟨ξ, hξ⟩ : ∃ ξ : Derivation ℚ (DualNumber ℚ) (DualNumber ℚ),
      ξ DualNumber.eps = DualNumber.eps := by
    refine ⟨Derivation.mk' ((TrivSqZeroExt.inrHom ℚ ℚ) ∘ₗ (TrivSqZeroExt.sndHom ℚ ℚ)) ?_, ?_⟩
    · intro x y
      refine TrivSqZeroExt.ext ?_ ?_
      · simp
      · simp [TrivSqZeroExt.snd_mul]
        ring
    · refine TrivSqZeroExt.ext ?_ ?_ <;> simp
  obtain ⟨D, hD⟩ : ∃ D : Algebra.DAlgebra ℚ (DualNumber ℚ) (DualNumber ℚ),
      ∀ η b, D.conn η b = η b :=
    ⟨{ conn :=
        { toFun := fun η => (η : Module.End ℚ (DualNumber ℚ))
          map_add' := fun _ _ => LinearMap.ext fun _ => rfl
          map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }
       conn_algebraMap := fun _ _ => rfl
       conn_mul := fun η x y => by
         show η (x * y) = η x * y + x * η y
         rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
       conn_lie := fun _ _ => Derivation.commutator_coe_linear_map }, fun _ _ => rfl⟩
  exact ⟨ξ, D, hξ, (hD ξ _).trans hξ⟩

/-- Off the regime (`Spec ℚ[ε]` is not smooth): on `Y = X = Spec ℚ[ε]`, there are a vector field `ξ`
and a `D_XΩ/X`-complex, with degree zero identified with `O_X`, whose connection along `ξ` sends `ε`
(in degree zero) to `ε ≠ 0`.
Catalogue: rt-def-d-x-x-complex-d-x-scheme. -/
theorem exists_omegaComplex_dualNumber :
    ∃ (ξ : Derivation ℚ (DualNumber ℚ) (DualNumber ℚ))
      (D : Algebra.DAlgebra ℚ (DualNumber ℚ) (DualNumber ℚ)) (C : D.OmegaComplex)
      (e : C.obj 0 ≅ ModuleCat.of (DualNumber ℚ) (DualNumber ℚ)),
      e.toLinearEquiv (C.conn 0 ξ (e.toLinearEquiv.symm DualNumber.eps)) = DualNumber.eps := by
  obtain ⟨ξ, hξ⟩ : ∃ ξ : Derivation ℚ (DualNumber ℚ) (DualNumber ℚ),
      ξ DualNumber.eps = DualNumber.eps := by
    refine ⟨Derivation.mk' ((TrivSqZeroExt.inrHom ℚ ℚ) ∘ₗ (TrivSqZeroExt.sndHom ℚ ℚ)) ?_, ?_⟩
    · intro x y
      refine TrivSqZeroExt.ext ?_ ?_
      · simp
      · simp [TrivSqZeroExt.snd_mul]
        ring
    · refine TrivSqZeroExt.ext ?_ ?_ <;> simp
  obtain ⟨D, hD⟩ : ∃ D : Algebra.DAlgebra ℚ (DualNumber ℚ) (DualNumber ℚ),
      ∀ η b, D.conn η b = η b :=
    ⟨{ conn :=
        { toFun := fun η => (η : Module.End ℚ (DualNumber ℚ))
          map_add' := fun _ _ => LinearMap.ext fun _ => rfl
          map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }
       conn_algebraMap := fun _ _ => rfl
       conn_mul := fun η x y => by
         show η (x * y) = η x * y + x * η y
         rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
       conn_lie := fun _ _ => Derivation.commutator_coe_linear_map }, fun _ _ => rfl⟩
  refine ⟨ξ, D, { obj := fun _ => ModuleCat.of (DualNumber ℚ) (DualNumber ℚ)
                  d := fun _ => 0
                  d_d := fun _ _ => rfl
                  act := fun _ => 0
                  act_act := fun _ _ _ => rfl
                  d_smul := fun _ b m => by simp
                  d_act := fun _ _ _ => by simp
                  conn := fun _ η => η.toLinearMap.toAddMonoidHom
                  conn_add := fun _ _ _ _ => rfl
                  conn_smul := fun _ _ _ _ => rfl
                  conn_leibniz := fun _ η b m => by
                    show η (b * m) = D.conn η b * m + b * η m
                    rw [hD, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
                  conn_d := fun _ _ _ => by simp
                  conn_act := fun _ _ _ _ => by simp
                  conn_lie := fun _ _ _ m => Derivation.commutator_apply m },
    CategoryTheory.Iso.refl _, ?_⟩
  exact hξ

end DAlgebraOffRegime
