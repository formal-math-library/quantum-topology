import Canon.AlgebraicGeometry.Group.Algebraic.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.NumberTheory.Real.Irrational

noncomputable section

namespace AlgebraicGeometry.FunctorOfPoints.KStructureWidening

open CategoryTheory

/-- The widening at `ℚ → ℝ`: `ℝ` is not algebraically closed, and for the affine line over `ℝ`
with the `ℚ`-form `Hom_ℚ(ℚ[X], -)`, the `ℚ`-rational points are not all the `ℝ`-points. -/
theorem widening_rat_real :
    ¬ IsAlgClosed ℝ ∧
      ({ form := coyoneda.obj (.op (CommAlgCat.of ℚ (Polynomial ℚ))), hom := 𝟙 _ } :
        RationalStructure ℚ (CommAlgCat.restrictScalarsToBase ℚ (K := ℝ) ⋙
          coyoneda.obj (.op (CommAlgCat.of ℚ (Polynomial ℚ))))).rationalPoints ≠ Set.univ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self (-1 : ℝ)
    nlinarith [mul_self_nonneg z]
  · let f : CommAlgCat.of ℚ (Polynomial ℚ) ⟶
        (CommAlgCat.restrictScalarsToBase ℚ (K := ℝ)).obj (.of ℝ ℝ) :=
      CommAlgCat.ofHom (Polynomial.aeval (R := ℚ)
        (A := (CommAlgCat.restrictScalarsToBase ℚ (K := ℝ)).obj (.of ℝ ℝ)) (Real.sqrt 2 : ℝ))
    obtain ⟨x, hx⟩ := h.symm ▸ Set.mem_univ f
    have h1 := congrArg (fun ψ => ψ.hom Polynomial.X) hx
    simp only [f] at h1
    refine irrational_sqrt_two ⟨x.hom Polynomial.X, ?_⟩
    exact h1.trans (Polynomial.aeval_X _)

/-- The printed case: over the algebraic closure of `ℚ`, the affine line with its `ℚ`-form
`Hom_ℚ(ℚ[X], -)` and the identity comparison is a `ℚ`-structure. -/
theorem printed_algebraicClosure :
    Nonempty (RationalStructure ℚ
      (CommAlgCat.restrictScalarsToBase ℚ (K := AlgebraicClosure ℚ) ⋙
        coyoneda.obj (.op (CommAlgCat.of ℚ (Polynomial ℚ))))) :=
  ⟨{ form := coyoneda.obj (.op (CommAlgCat.of ℚ (Polynomial ℚ))), hom := 𝟙 _ }⟩

end AlgebraicGeometry.FunctorOfPoints.KStructureWidening
