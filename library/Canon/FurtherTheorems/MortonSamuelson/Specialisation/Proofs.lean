/-
The coloured HOMFLYPT invariants of iterated cables as values of three-variable functions: proof.
-/
import Canon.Homfly.TorusSkein.Proofs
import Canon.Lemmas.FurtherTheorems.MortonSamuelson.DiagonalHall
import Canon.Lemmas.FurtherTheorems.MortonSamuelson.HallValue
import Canon.FurtherTheorems.MortonSamuelson.Specialisation.Statements

/-!
# The specialisation of `J^E` at `q = t = s⁻²`, `u = v²`: proof

## Main results

* `FurtherTheorems.MortonSamuelson.exists_monomial_mul_value_eq_proved`: the specialisation.
-/

noncomputable section

namespace FurtherTheorems.MortonSamuelson

open EllipticHall Homfly MvPolynomial SkeinStructure

/-- The coloured HOMFLYPT invariants of the iterated cables of the unknot are the values of the
invariants `J^E` at `q = t = s⁻²`, `u = v²`, up to monomials.

Route: the first part is `exists_monomial_mul_value`.  There `J^H` is the evaluation at the unknot
of the composed cabling maps of the skein of the solid torus, `IsHomflyptInvariant.exists_eq`; `J^E`
is the principal specialisation of a composed cabling of `P_μ`, which exists and is unique by
`FurtherTheory.existsUnique_isMacdonaldRepresentation` and `FurtherTheory.isCableValue_iff`.  As in
the source the two cablings and the two evaluations are compared at `q = t`,
`exists_monomial_eval_macdonald`; that `J^E` is defined there is part of this comparison.  The
isomorphism of the algebras is `Homfly.TorusAlgebra.exists_algEquiv_diagonalAlgebra_proved`, with
the relations of the elliptic Hall algebra at `q = t` by
`nonempty_algEquiv_diagonalAlgebra_hallAlgebra`. -/
theorem exists_monomial_mul_value_eq_proved {K : Type} [Field K] [CharZero K]
    [Algebra (MvPolynomial (Fin 2) ℚ) K] [IsFractionRing (MvPolynomial (Fin 2) ℚ) K]
    (s v : Kˣ) (hs : (s : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (X 0))
    (hv : (v : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (X 1))
    (q t u : FractionRing (MvPolynomial (Fin 3) ℚ))
    (hq : q = algebraMap (MvPolynomial (Fin 3) ℚ) _ (X 0))
    (ht : t = algebraMap (MvPolynomial (Fin 3) ℚ) _ (X 1))
    (hu : u = algebraMap (MvPolynomial (Fin 3) ℚ) _ (X 2)) :
    (∀ xs : List (ℤ × ℤ), (∀ x ∈ xs, 0 < x.1 ∧ IsCoprime x.1 x.2) → ∀ d : ℕ, ∃ a b : ℤ,
      ∀ μ : YoungDiagram, μ.cells.card = d →
        (∃! J, IsHallInvariant q t u xs μ J) ∧ (∃! J, IsHomflyptInvariant v s xs μ J) ∧
        ∀ J J', IsHallInvariant q t u xs μ J → IsHomflyptInvariant v s xs μ J' →
          ∃ z : K, IsRationalValue ![(s : K)⁻¹ ^ 2, (s : K)⁻¹ ^ 2, (v : K) ^ 2] J z ∧
            (v : K) ^ a * (s : K) ^ b * z = J') ∧
      ∀ σ σ' : K, σ = (s : K)⁻¹ ^ 2 → σ'⁻¹ = (s : K)⁻¹ ^ 2 →
        σ' = (s : K) ^ 2 ∧ σ * σ' = 1 ∧ Nonempty (TorusAlgebra v s ≃ₐ[K] HallAlgebra σ σ'⁻¹) := by
  refine ⟨exists_monomial_mul_value s v hs hv q t u hq ht hu, ?_⟩
  rintro _ σ' rfl hσ
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  have hs2 : (s : K) ^ 2 ≠ 1 := fun h => zpow_parameter_ne_one hs (n := 2) two_ne_zero
    (Units.ext (by rw [zpow_ofNat, Units.val_pow_eq_pow_val, h, Units.val_one]))
  have e : σ' = (s : K) ^ 2 := by rw [← inv_inv σ', hσ, inv_pow, inv_inv]
  refine ⟨e, by rw [e]; field_simp, ?_⟩
  rw [hσ]
  obtain ⟨Φ, -⟩ := (TorusAlgebra.exists_algEquiv_diagonalAlgebra_proved s v hs hv).1
  exact (nonempty_algEquiv_diagonalAlgebra_hallAlgebra hs2).map Φ.trans

end FurtherTheorems.MortonSamuelson

end
