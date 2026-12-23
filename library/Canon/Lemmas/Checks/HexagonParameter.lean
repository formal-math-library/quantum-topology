import Canon.Associator.Hexagon
import Canon.Lemmas.Associator.PentagonHexagon.Main
import Canon.Lemmas.RingTheory.FreeSeriesCoeff

/-!
# The parameter of the hexagon equations

The hexagon equations of a pair `(μ, φ)` contain inverses of values of `φ`. This file shows that
they are the values of the inverse series, as in the source, and proves the source's formula for
the parameter: for a group-like solution `φ` of the pentagon equation over an algebraically closed
field of characteristic zero the hexagon equations hold exactly if `μ² = 24 c`, where `c` is the
coefficient of `AB` in `φ`.
-/

open Associator ChordDiagram FreeAlgebra

namespace Checks.HexagonParameter

/-- If `ψ` is the inverse of the series `φ`, then the values of `ψ` are the inverses of those of
`φ`. -/
theorem inverse_eval {k : Type*} [CommRing k] {φ ψ : GradedCompletion (gradedPart k (Fin 2))}
    (h : φ * ψ = 1) (h' : ψ * φ = 1) {S : Type*} [Ring S] [Algebra k S] (a b : S) :
    Ring.inverse (eval φ a b) = eval ψ a b := by
  have key {φ ψ : GradedCompletion (gradedPart k (Fin 2))} (h : φ * ψ = 1) :
      eval φ a b * eval ψ a b = 1 := by
    rw [eval, eval, ← map_mul, ← Subalgebra.coe_mul, h]
    exact map_one _
  exact Ring.inverse_unit (⟨eval φ a b, eval ψ a b, key h, key h'⟩ : (PowerSeries S)ˣ)

variable {K : Type*} [Field K] [CharZero K] [Algebra ℚ K] [IsAlgClosed K]

/-- A group-like solution `φ` of the pentagon equation satisfies the hexagon equations with `μ`
exactly if `μ² = 24 c`, where `c` is the coefficient of `AB` in `φ`. -/
theorem satisfiesHexagons_iff {φ : GradedCompletion (gradedPart K (Fin 2))} (hφ : IsGroupLike φ)
    (h : SatisfiesPentagon φ) {μ : K} :
    SatisfiesHexagons μ φ ↔ μ ^ 2 = 24 * wordCoeffL K (.of 0 * .of 1) φ := by
  have hi (a b : HorizontalAlgebra K 3) : Ring.inverse (eval φ a b) = eval φ b a :=
    Ring.inverse_unit (⟨eval φ a b, eval φ b a, eval_mul_eval_swap h hφ b a,
      eval_mul_eval_swap h hφ a b⟩ : (PowerSeries (HorizontalAlgebra K 3))ˣ)
  obtain ⟨γ, h2⟩ := exists_component_two_eq hφ (component_one_eq_zero h hφ)
  have hγ : wordCoeffL K (.of 0 * .of 1) φ = γ := by
    have e (i j : Fin 2) : ι K i * ι K j = basisFreeMonoid K (Fin 2) (.of i * .of j) := by
      simp [basisFreeMonoid_apply]
    have hne : FreeMonoid.of (0 : Fin 2) * .of 1 ≠ .of 1 * .of 0 :=
      (by decide : ([0, 1] : List (Fin 2)) ≠ [1, 0])
    rw [wordCoeffL_apply_of_length (d := 2) rfl, h2, e, e, map_smul, map_sub]
    simp [Finsupp.single_eq_of_ne hne]
  have hc : ((2⁻¹ : ℚ) • μ) ^ 2 = 6 * γ ↔ μ ^ 2 = 24 * γ := by
    rw [Algebra.smul_def, map_inv₀, map_ofNat]
    exact ⟨fun h => by linear_combination 4 * h, fun h => by linear_combination 4⁻¹ * h⟩
  rw [hγ, ← hc]
  have key {c : K} (hc : c ^ 2 = 6 * γ) : SatisfiesHexagons ((2 : ℚ) • c) φ := by
    unfold SatisfiesHexagons
    rw [smul_smul, inv_mul_cancel₀ (two_ne_zero' ℚ), one_smul]
    simp only [hi]
    have key (i j l : Fin 3) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
        expSeries c (HorizontalAlgebra.chord K i j hij + HorizontalAlgebra.chord K i l hil) =
          eval φ (HorizontalAlgebra.chord K i l hil) (HorizontalAlgebra.chord K j l hjl) *
            expSeries c (HorizontalAlgebra.chord K i l hil) *
            eval φ (HorizontalAlgebra.chord K i j hij) (HorizontalAlgebra.chord K i l hil) *
            expSeries c (HorizontalAlgebra.chord K i j hij) *
            eval φ (HorizontalAlgebra.chord K j l hjl) (HorizontalAlgebra.chord K i j hij) := by
      refine (hexagonSide_eq_expSeries h hφ h2 hc ?_ ?_).symm
      · exact commute_total_chord_three i j l hij hil hjl
      · convert commute_total_chord_three (K := K) i l j hil hij hjl.symm using 1
        rw [HorizontalAlgebra.chord_comm (k := K) l j]
        abel
    constructor
    · have := key 2 1 0 (by decide) (by decide) (by decide)
      rwa [HorizontalAlgebra.chord_comm (k := K) (2 : Fin 3) 1,
        HorizontalAlgebra.chord_comm (k := K) (2 : Fin 3) 0,
        HorizontalAlgebra.chord_comm (k := K) (1 : Fin 3) 0, add_comm] at this
    · exact key 0 1 2 (by decide) (by decide) (by decide)
  constructor
  · intro H
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (6 * γ) (n := 2) (by norm_num)
    have H' := key hc
    unfold SatisfiesHexagons at H H'
    rw [smul_smul, inv_mul_cancel₀ (two_ne_zero' ℚ), one_smul] at H'
    simp only [hi] at H H'
    rw [← hc]
    exact hexagon_parameter_sq_eq h hφ H.1 H'.1
  · intro H
    have := key H
    rwa [smul_smul, mul_inv_cancel₀ (two_ne_zero' ℚ), one_smul] at this

end Checks.HexagonParameter
