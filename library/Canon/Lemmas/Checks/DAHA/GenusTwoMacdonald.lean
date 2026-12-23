/-
The three recursive relations of the genus two Macdonald polynomials.
-/
import Canon.DAHA.GenusTwo.Macdonald
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The recursion of the genus two Macdonald polynomials, relation by relation

The source writes a family of Laurent polynomials in `x₁₂, x₁₃, x₂₃` with three integer labels and
three separate relations; a triple is admissible when its entries are non-negative, its sum is even
and `|j₁ - j₂| ≤ j₃ ≤ j₁ + j₂`.  The library has one relation for the entry left out, and admissible
triples by three triangle inequalities.  The two definitions are shown to agree.

## Main results

* `Checks.GenusTwoMacdonald.isMacdonaldFamily_iff`: the definition of the source.
-/

noncomputable section

open GenusTwoDAHA

namespace Checks.GenusTwoMacdonald

variable {K : Type*} [Field K]

/-- Admissible triples, as in the source. -/
def Admissible (j₁ j₂ j₃ : ℤ) : Prop :=
  0 ≤ j₁ ∧ 0 ≤ j₂ ∧ 0 ≤ j₃ ∧ |j₁ - j₂| ≤ j₃ ∧ j₃ ≤ j₁ + j₂ ∧ Even (j₁ + j₂ + j₃)

/-- The variable `x₁₂`. -/
def x12 : RatFun K := X 2

/-- The variable `x₁₃`. -/
def x13 : RatFun K := X 1

/-- The variable `x₂₃`. -/
def x23 : RatFun K := X 0

/-- The two forms of admissibility agree. -/
theorem isAdmissible_iff (j : Fin 3 → ℤ) : IsAdmissible j ↔ Admissible (j 0) (j 1) (j 2) := by
  rw [Admissible, abs_le]
  constructor
  · rintro ⟨h0, h1, h2⟩
    have h3 : j 0 ≤ j 1 + j 2 := h1 0
    have h4 : j 1 ≤ j 2 + j 0 := h1 1
    have h5 : j 2 ≤ j 0 + j 1 := h1 2
    exact ⟨h0 0, h0 1, h0 2, ⟨by linarith, by linarith⟩, h5, h2⟩
  · rintro ⟨h0, h1, h2, ⟨h3, h4⟩, h5, h6⟩
    refine ⟨fun k => ?_, fun k => ?_, h6⟩
    · fin_cases k <;> assumption
    · fin_cases k
      · change j 0 ≤ j 1 + j 2
        linarith
      · change j 1 ≤ j 2 + j 0
        linarith
      · exact h5

/-- The Laurent polynomials are the rational functions that the variables and their inverses
generate. -/
theorem range_lift_monomialHom :
    (AddMonoidAlgebra.lift K (RatFun K) (Fin 3 → ℤ) monomialHom).range =
      Algebra.adjoin K {x12, x12⁻¹, x13, x13⁻¹, x23, x23⁻¹} := by
  apply le_antisymm
  · rintro _ ⟨p, rfl⟩
    have hz : ∀ (k : Fin 3) (n : ℤ), (X k : RatFun K) ^ n ∈
        Algebra.adjoin K ({x12, x12⁻¹, x13, x13⁻¹, x23, x23⁻¹} : Set (RatFun K)) := by
      intro k n
      obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
      · rw [zpow_natCast]
        exact pow_mem (Algebra.subset_adjoin (by fin_cases k <;> simp [x12, x13, x23])) m
      · rw [zpow_neg, zpow_natCast, ← inv_pow]
        exact pow_mem (Algebra.subset_adjoin (by fin_cases k <;> simp [x12, x13, x23])) m
    induction p using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact zero_mem _
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | single e c =>
      change AddMonoidAlgebra.lift K (RatFun K) (Fin 3 → ℤ) monomialHom _ ∈ _
      rw [AddMonoidAlgebra.lift_single]
      exact Subalgebra.smul_mem _
        (show ∏ i, (X i : RatFun K) ^ e i ∈ _ from prod_mem fun k _ => hz k _) c
  · refine Algebra.adjoin_le ?_
    have hX : ∀ (k : Fin 3) (n : ℤ), (X k : RatFun K) ^ n ∈
        (AddMonoidAlgebra.lift K (RatFun K) (Fin 3 → ℤ) monomialHom).range := fun k n =>
      ⟨AddMonoidAlgebra.single (Pi.single k n) 1, by
        change AddMonoidAlgebra.lift K (RatFun K) (Fin 3 → ℤ) monomialHom _ = _
        rw [AddMonoidAlgebra.lift_single, one_smul]
        change ∏ i, (X i : RatFun K) ^ (Pi.single k n : Fin 3 → ℤ) i = _
        rw [Fintype.prod_eq_single k fun i hi => by simp [hi], Pi.single_eq_same]⟩
    have hpos : ∀ k, (X k : RatFun K) ∈
        (AddMonoidAlgebra.lift K (RatFun K) (Fin 3 → ℤ) monomialHom).range := fun k =>
      zpow_one (X k : RatFun K) ▸ hX k 1
    have hneg : ∀ k, (X k : RatFun K)⁻¹ ∈
        (AddMonoidAlgebra.lift K (RatFun K) (Fin 3 → ℤ) monomialHom).range := fun k =>
      zpow_neg_one (X k : RatFun K) ▸ hX k (-1)
    rintro _ (rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [hpos 2, hneg 2, hpos 1, hneg 1, hpos 0, hneg 0]

/-- **The definition of the source**: a family `Φ` with three integer labels is a family of genus
two Macdonald polynomials when its members are Laurent polynomials in `x₁₂, x₁₃, x₂₃`, it vanishes
off the admissible triples, it is `1` at `(0, 0, 0)`, and it satisfies the three relations. -/
theorem isMacdonaldFamily_iff (u w : Kˣ) (Φ : ℤ → ℤ → ℤ → RatFun K) :
    IsMacdonaldFamily u w (fun j => Φ (j 0) (j 1) (j 2)) ↔
      (∀ j₁ j₂ j₃, Φ j₁ j₂ j₃ ∈ Algebra.adjoin K {x12, x12⁻¹, x13, x13⁻¹, x23, x23⁻¹}) ∧
        (∀ j₁ j₂ j₃, ¬ Admissible j₁ j₂ j₃ → Φ j₁ j₂ j₃ = 0) ∧ Φ 0 0 0 = 1 ∧
        ∀ j₁ j₂ j₃, Admissible j₁ j₂ j₃ →
          (x12 + x12⁻¹) * Φ j₁ j₂ j₃ = ∑ a ∈ {-1, 1}, ∑ b ∈ {-1, 1},
              pieriCoefficient u w a b j₁ j₂ j₃ • Φ (j₁ + a) (j₂ + b) j₃ ∧
            (x13 + x13⁻¹) * Φ j₁ j₂ j₃ = ∑ a ∈ {-1, 1}, ∑ b ∈ {-1, 1},
              pieriCoefficient u w a b j₁ j₃ j₂ • Φ (j₁ + a) j₂ (j₃ + b) ∧
            (x23 + x23⁻¹) * Φ j₁ j₂ j₃ = ∑ a ∈ {-1, 1}, ∑ b ∈ {-1, 1},
              pieriCoefficient u w a b j₂ j₃ j₁ • Φ j₁ (j₂ + a) (j₃ + b) := by
  have hcomm : ∀ a b i j k : ℤ,
      pieriCoefficient u w a b i j k = pieriCoefficient u w b a j i k := by
    intro a b i j k
    unfold pieriCoefficient
    ring_nf
  have h2 : ∀ j : Fin 3 → ℤ, pieriRightSide u w (fun j => Φ (j 0) (j 1) (j 2)) j 2 =
      ∑ a ∈ {-1, 1}, ∑ b ∈ {-1, 1},
        pieriCoefficient u w a b (j 0) (j 1) (j 2) • Φ (j 0 + a) (j 1 + b) (j 2) := by
    intro j
    rw [pieriRightSide, Finset.pair_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp [show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
  have h1 : ∀ j : Fin 3 → ℤ, pieriRightSide u w (fun j => Φ (j 0) (j 1) (j 2)) j 1 =
      ∑ a ∈ {-1, 1}, ∑ b ∈ {-1, 1},
        pieriCoefficient u w a b (j 0) (j 2) (j 1) • Φ (j 0 + a) (j 1) (j 2 + b) := by
    intro j
    rw [pieriRightSide, Finset.pair_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hcomm]
    simp [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl]
  have h0 : ∀ j : Fin 3 → ℤ, pieriRightSide u w (fun j => Φ (j 0) (j 1) (j 2)) j 0 =
      ∑ a ∈ {-1, 1}, ∑ b ∈ {-1, 1},
        pieriCoefficient u w a b (j 1) (j 2) (j 0) • Φ (j 0) (j 1 + a) (j 2 + b) := by
    intro j
    rw [pieriRightSide, Finset.pair_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp
  have key : ∀ p : (Fin 3 → ℤ) → Prop, (∀ j, p j) ↔ ∀ j₁ j₂ j₃, p ![j₁, j₂, j₃] := fun p =>
    ⟨fun h _ _ _ => h _, fun h j => by
      have := h (j 0) (j 1) (j 2)
      rwa [show ![j 0, j 1, j 2] = j from funext fun k => by fin_cases k <;> rfl] at this⟩
  have hL : ∀ z : RatFun K, z ∈ Set.range
      (AddMonoidAlgebra.lift K (RatFun K) (Fin 3 → ℤ) monomialHom) ↔
        z ∈ Algebra.adjoin K ({x12, x12⁻¹, x13, x13⁻¹, x23, x23⁻¹} : Set (RatFun K)) := fun z => by
    rw [← range_lift_monomialHom]
    exact Iff.rfl
  have hk : ∀ p : Fin 3 → Prop, (∀ k, p k) ↔ p 0 ∧ p 1 ∧ p 2 := fun p =>
    ⟨fun h => ⟨h 0, h 1, h 2⟩, fun h k => by fin_cases k; exacts [h.1, h.2.1, h.2.2]⟩
  simp only [IsMacdonaldFamily, hL, isAdmissible_iff, hk, h0, h1, h2, key, Matrix.cons_val,
    Pi.zero_apply]
  constructor
  · rintro ⟨ha, ho, hr, hp⟩
    exact ⟨hp, ha, ho, fun _ _ _ h => ⟨(hr _ _ _ h).2.2, (hr _ _ _ h).2.1, (hr _ _ _ h).1⟩⟩
  · rintro ⟨hp, ha, ho, hr⟩
    exact ⟨ha, ho, fun _ _ _ h => ⟨(hr _ _ _ h).2.2, (hr _ _ _ h).2.1, (hr _ _ _ h).1⟩, hp⟩

end Checks.GenusTwoMacdonald

end
