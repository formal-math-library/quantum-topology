import Canon.GPPV.Statements
import Canon.Lemmas.Plumbing.BlowUpLabel

/-!
# Proof of the integrality and convergence of `Ẑ_b`

The exponents of a class lie in one coset of `ℤ` and are bounded below, a bound on the exponent
bounds every entry of the vector, and the vertex coefficients are half integers that grow
polynomially.
-/

open Matrix

-- the instance that the statement was elaborated with
attribute [local instance 10] CommCStarAlgebra.toNormedCommRing

namespace Plumbing.Graph

/-- **Integrality and convergence of `Ẑ_b`** (Gukov–Pei–Putrov–Vafa).

Route: the source states the claim with the definition, without proof. The exponent at
`b + 2 M n` differs from that at `b` by an integer (`zhatExponent_add`) and is at least the
prefactor, the entries are bounded through it (`abs_le_zhatExponent`), twice a vertex coefficient
is an integer (`exists_int_two_mul_vertexCoeff`) and it grows polynomially
(`abs_vertexCoeff_le`); so `c = s` and the power series has polynomially bounded coefficients
(`exists_zhat_powerSeries`). -/
theorem exists_twoPow_mul_zhatCoeff_eq_powerSeries_proved {s : ℕ} (Γ : Graph s)
    (htree : Γ.graph.IsTree) (hneg : Γ.IsNegativeDefinite) :
    (∀ b, Γ.IsSpinCLabel b → ∀ x : ℚ, {l : Fin s → ℤ | Γ.SameSpinCLabel b l ∧
      -dotProduct (fun v => (l v : ℚ))
        ((Γ.linkingMatrix.map (Int.cast : ℤ → ℚ))⁻¹.mulVec fun v => (l v : ℚ)) / 4 = x}.Finite) ∧
    (∀ b b', Γ.IsSpinCLabel b → Γ.SameSpinCLabel b b' →
      ∀ e : ℚ, Γ.zhatCoeff (-b) e = Γ.zhatCoeff (-b') e) ∧
    ∃ c : ℕ, ∀ b, Γ.IsSpinCLabel b → ∃ (Δ : ℚ) (a : ℕ → ℤ),
      (∀ n : ℕ, Γ.zhatCoeff (-b) (Δ + n) = (a n : ℚ) / 2 ^ c) ∧
      (∀ e : ℚ, (∀ n : ℕ, e ≠ Δ + n) → Γ.zhatCoeff (-b) e = 0) ∧
      ∀ q : ℂ, ‖q‖ < 1 → Summable fun n => (a n : ℂ) * q ^ n := by
  refine ⟨fun b _ x => ?_, fun b b' _ h e => (zhatCoeff_congr h.neg e).symm, s, fun b _ => ?_⟩
  · refine (finite_zhatExponent_le hneg
      ((-3 * (s : ℚ) - ∑ v, (Γ.weight v : ℚ)) / 4 + x)).subset fun l hl => ?_
    rw [Set.mem_ofPred_eq, zhatExponent_eq hneg, ← hl.2]
    exact le_of_eq (by ring)
  · obtain ⟨Δ, a, ha, hsupp, hsum⟩ := exists_zhat_powerSeries hneg (-b)
    refine ⟨Δ, a, ha, fun e he => ?_, hsum⟩
    by_contra h
    obtain ⟨n, hn⟩ := hsupp e h
    exact he n hn

end Plumbing.Graph
