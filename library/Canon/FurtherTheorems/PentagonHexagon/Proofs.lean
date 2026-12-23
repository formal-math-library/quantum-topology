import Canon.Lemmas.FurtherTheorems.Furusho.Parameter
import Canon.FurtherTheorems.PentagonHexagon.Statements

/-!
# Furusho's theorem over a field of characteristic zero: proofs

A series over a field `k` that is group-like and satisfies the pentagon equation stays so when it is
read over the algebraic closure of `k`.  There the hexagon equations hold exactly for the square
roots of `24 c₂`.

## Main results

* `FurtherTheorems.PentagonHexagon.satisfiesHexagons_iff_sq_eq_proved`: the value of the constant.
* `FurtherTheorems.PentagonHexagon.exists_satisfiesHexagons_unique_up_to_sign_proved`: existence, and
  uniqueness up to sign.
-/

namespace FurtherTheorems.PentagonHexagon

open Associator

/-- The terms of a series that is read over an extension field are the changes of coefficients of
its terms. -/
theorem component_extendScalars {k : Type*} [Field k] (K : Type*) [Field K] [Algebra k K]
    (φ : KV.Ass k (Fin 2)) (d : ℕ) :
    GradedCompletion.component (FreeAlgebra.gradedPart K (Fin 2)) d (extendScalars K φ) =
      Furusho.freeMap k K (Fin 2)
        (GradedCompletion.component (FreeAlgebra.gradedPart k (Fin 2)) d φ) :=
  congrArg (fun v => FreeAlgebra.lift k v _) (funext fun i => by fin_cases i <;> rfl)

/-- The value of the hexagon constant: over the algebraic closure the hexagon equations hold exactly
for the square roots of `24 c₂(φ)`.

Route: the equations pass to the algebraic closure by
`FurtherTheorems.Furusho.satisfiesPentagon_of_component_eq` and
`FurtherTheorems.Furusho.isGroupLike_of_component_eq`. Furusho's comparison of the coefficients of
degree two is `Associator.hexagon_parameter_sq_eq`, his two-cycle relation
`Associator.eval_mul_eval_swap`. The hexagon equations for the square roots of `24 c₂(φ)` are
`Associator.hexagonSide_eq_expSeries`, where an induction on the degree replaces his passage
through the Lie algebra and the torsor of associators. -/
theorem satisfiesHexagons_iff_sq_eq_proved {k : Type*} [Field k] [CharZero k]
    (φ : KV.Ass k (Fin 2)) (hφ : IsGroupLike φ) (h5 : SatisfiesPentagon φ)
    (μ : AlgebraicClosure k) :
    SatisfiesHexagons μ (extendScalars (AlgebraicClosure k) φ) ↔
      μ ^ 2 = 24 * algebraMap k (AlgebraicClosure k) (c₂ φ) := by
  have hc := component_extendScalars (AlgebraicClosure k) φ
  rw [Furusho.satisfiesHexagons_iff_sq_eq (Furusho.isGroupLike_of_component_eq hc hφ)
    (Furusho.satisfiesPentagon_of_component_eq hc h5)]
  exact Eq.congr_right (congrArg (24 * ·) ((congrArg (fun a =>
    (FreeAlgebra.basisFreeMonoid _ _).repr a (FreeMonoid.ofList [0, 1])) (hc 2)).trans
      (Furusho.repr_freeMap _ _)))

/-- Furusho's theorem over a field of characteristic zero: a hexagon constant exists in the
algebraic closure and is unique up to sign.

Route: the hexagon constants are the square roots of `24 c₂(φ)`, by
`FurtherTheorems.PentagonHexagon.satisfiesHexagons_iff_sq_eq_proved`, and the algebraic closure
contains them. -/
theorem exists_satisfiesHexagons_unique_up_to_sign_proved {k : Type*} [Field k] [CharZero k]
    (φ : KV.Ass k (Fin 2)) (hφ : IsGroupLike φ) (h5 : SatisfiesPentagon φ) :
    ∃ μ : AlgebraicClosure k, SatisfiesHexagons μ (extendScalars (AlgebraicClosure k) φ) ∧
      ∀ ν : AlgebraicClosure k, SatisfiesHexagons ν (extendScalars (AlgebraicClosure k) φ) →
        ν = μ ∨ ν = -μ := by
  simp only [satisfiesHexagons_iff_sq_eq_proved φ hφ h5]
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq
    (24 * algebraMap k (AlgebraicClosure k) (c₂ φ)) (n := 2) (by norm_num)
  exact ⟨μ, hμ, fun ν hν => sq_eq_sq_iff_eq_or_eq_neg.1 (hν.trans hμ.symm)⟩

end FurtherTheorems.PentagonHexagon
