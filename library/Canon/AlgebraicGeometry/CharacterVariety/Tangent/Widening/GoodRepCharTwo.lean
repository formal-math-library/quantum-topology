import Canon.AlgebraicGeometry.CharacterVariety.Tangent
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.FinCases

noncomputable section

open Matrix Matrix.GeneralLinearGroup

namespace Matrix.GeneralLinearGroup.TangentWideningGoodRep

/-- `2 = 0` in the algebraic closure of `𝔽₂`.
Catalogue: qt-def-good-representation. -/
theorem two_eq_zero_algebraicClosure : (2 : AlgebraicClosure (ZMod 2)) = 0 :=
  CharTwo.two_eq_zero

/-- The field of the instance is not `ℂ`: there is no ring isomorphism from the algebraic closure
of `𝔽₂` onto `ℂ`, since `2 = 0` on one side and `2 ≠ 0` on the other.
Catalogue: qt-def-good-representation. -/
theorem not_nonempty_ringEquiv_complex :
    ¬ Nonempty (AlgebraicClosure (ZMod 2) ≃+* ℂ) := by
  rintro ⟨e⟩
  have h := congrArg e two_eq_zero_algebraicClosure
  rw [map_ofNat, map_zero] at h
  exact two_ne_zero h

/-- `GL₁(K)` is commutative.
Catalogue: qt-def-good-representation. -/
theorem gl1_comm {K : Type} [Field K] (x y : (⊤ : Subgroup (GL (Fin 1) K))) :
    x * y = y * x := by
  refine Subtype.ext (Units.ext ?_)
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply, mul_comm]

/-- Every representation of any group into `GL₁(K)` is good, `K` any algebraically closed field.
Catalogue: qt-def-good-representation. -/
theorem isGoodRep_gl1 {K : Type} [Field K] [IsAlgClosed K] {Δ : Type} [Group Δ]
    (ρ : Δ →* (⊤ : Subgroup (GL (Fin 1) K))) : IsGoodRep ρ := by
  refine ⟨fun c _ => eq_top_iff.2 fun x _ => ?_, ?_⟩
  · rw [Cocharacter.mem_parabolic]
    intro i j h
    exact absurd h (by rw [Subsingleton.elim i j]; exact lt_irrefl _)
  · ext x
    simp only [repCentralizer, Subgroup.mem_centralizer_iff, Subgroup.mem_center_iff]
    exact ⟨fun _ g => gl1_comm g x, fun _ h _ => gl1_comm h x⟩

/-- The witness. (1) Every representation `ℤ → GL₁(K₂)`, `K₂` the algebraic closure of `𝔽₂`, is
good; (2) at that same instance the field is not `ℂ`.
Catalogue: qt-def-good-representation. -/
theorem widening_isGoodRep_charTwo :
    (∀ ρ : Multiplicative ℤ →* (⊤ : Subgroup (GL (Fin 1) (AlgebraicClosure (ZMod 2)))),
      IsGoodRep ρ) ∧
    ¬ Nonempty (AlgebraicClosure (ZMod 2) ≃+* ℂ) :=
  ⟨fun ρ => isGoodRep_gl1 ρ, not_nonempty_ringEquiv_complex⟩

/-- The printed case given back: every representation `ℤ → GL₁(ℂ)` is good.
Catalogue: qt-def-good-representation. -/
theorem isGoodRep_int_gl1_complex
    (ρ : Multiplicative ℤ →* (⊤ : Subgroup (GL (Fin 1) ℂ))) : IsGoodRep ρ :=
  isGoodRep_gl1 ρ

end Matrix.GeneralLinearGroup.TangentWideningGoodRep
