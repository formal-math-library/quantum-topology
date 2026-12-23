import Canon.AlgebraicGeometry.CharacterVariety.Tangent
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.FinCases


noncomputable section

open Matrix Matrix.GeneralLinearGroup

namespace Matrix.GeneralLinearGroup.TangentWideningGoodLocus

theorem two_eq_zero_algebraicClosure : (2 : AlgebraicClosure (ZMod 2)) = 0 :=
  CharTwo.two_eq_zero

theorem not_nonempty_ringEquiv_complex :
    ¬ Nonempty (AlgebraicClosure (ZMod 2) ≃+* ℂ) := by
  rintro ⟨e⟩
  have h := congrArg e two_eq_zero_algebraicClosure
  rw [map_ofNat, map_zero] at h
  exact two_ne_zero h

theorem gl1_comm {K : Type} [Field K] (x y : (⊤ : Subgroup (GL (Fin 1) K))) :
    x * y = y * x := by
  refine Subtype.ext (Units.ext ?_)
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply, mul_comm]

theorem isGoodRep_gl1 {K : Type} [Field K] [IsAlgClosed K] {Δ : Type} [Group Δ]
    (ρ : Δ →* (⊤ : Subgroup (GL (Fin 1) K))) : IsGoodRep ρ := by
  refine ⟨fun c _ => eq_top_iff.2 fun x _ => ?_, ?_⟩
  · rw [Cocharacter.mem_parabolic]
    intro i j h
    exact absurd h (by rw [Subsingleton.elim i j]; exact lt_irrefl _)
  · ext x
    simp only [repCentralizer, Subgroup.mem_centralizer_iff, Subgroup.mem_center_iff]
    exact ⟨fun _ g => gl1_comm g x, fun _ h _ => gl1_comm h x⟩

theorem goodLocus_int_gl1_charTwo :
    goodLocus (Multiplicative ℤ) (⊤ : Subgroup (GL (Fin 1) (AlgebraicClosure (ZMod 2)))) =
      Set.univ :=
  Set.eq_univ_of_forall fun ρ => isGoodRep_gl1 ρ

theorem exists_ne_goodCharacterVariety_charTwo :
    ∃ x y : GoodCharacterVariety (Multiplicative ℤ)
      (⊤ : Subgroup (GL (Fin 1) (AlgebraicClosure (ZMod 2)))), x ≠ y := by
  classical
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (AlgebraicClosure (ZMod 2)))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  let u : GL (Fin 1) (AlgebraicClosure (ZMod 2)) :=
    Units.map (Matrix.scalar (Fin 1) :
      AlgebraicClosure (ZMod 2) →+* Matrix (Fin 1) (Fin 1) (AlgebraicClosure (ZMod 2))).toMonoidHom
      (Units.mk0 a ha.1)
  let ρ : Multiplicative ℤ →* (⊤ : Subgroup (GL (Fin 1) (AlgebraicClosure (ZMod 2)))) :=
    zpowersHom _ ⟨u, Subgroup.mem_top _⟩
  refine ⟨Quotient.mk _ ⟨1, isGoodRep_gl1 1⟩, Quotient.mk _ ⟨ρ, isGoodRep_gl1 ρ⟩, fun h => ?_⟩
  obtain ⟨g, hg⟩ := Quotient.exact h
  have h2 := congrArg (fun σ : Multiplicative ℤ →*
      (⊤ : Subgroup (GL (Fin 1) (AlgebraicClosure (ZMod 2)))) =>
    (((σ (Multiplicative.ofAdd 1) : (⊤ : Subgroup (GL (Fin 1) (AlgebraicClosure (ZMod 2))))) :
      GL (Fin 1) (AlgebraicClosure (ZMod 2))) :
        Matrix (Fin 1) (Fin 1) (AlgebraicClosure (ZMod 2))) 0 0) hg
  simp [ρ, u, repConj_apply] at h2
  exact ha.2 h2

theorem widening_goodCharacterVariety_charTwo :
    goodLocus (Multiplicative ℤ) (⊤ : Subgroup (GL (Fin 1) (AlgebraicClosure (ZMod 2)))) =
      Set.univ ∧
    (∃ x y : GoodCharacterVariety (Multiplicative ℤ)
      (⊤ : Subgroup (GL (Fin 1) (AlgebraicClosure (ZMod 2)))), x ≠ y) ∧
    ¬ Nonempty (AlgebraicClosure (ZMod 2) ≃+* ℂ) :=
  ⟨goodLocus_int_gl1_charTwo, exists_ne_goodCharacterVariety_charTwo,
    not_nonempty_ringEquiv_complex⟩

theorem goodLocus_int_gl1_complex :
    goodLocus (Multiplicative ℤ) (⊤ : Subgroup (GL (Fin 1) ℂ)) = Set.univ :=
  Set.eq_univ_of_forall fun ρ => isGoodRep_gl1 ρ

end Matrix.GeneralLinearGroup.TangentWideningGoodLocus
