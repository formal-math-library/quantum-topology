/-
The condition on factors of type G₂ in the standing assumption at a root of unity.
-/
import Canon.ChainFactorization.RootOfUnityAssumption
import Canon.Lemmas.RootSystem.SemisimpleCoprime

/-!
# Factors of type `G₂` and the standing assumption at a root of unity

For an odd order `ℓ` to be prime to the symmetrizers of a reductive group is the condition that
`ℓ` is not divisible by `3` if there is a factor of type `G₂`.

## Main results

* `ChainFactorization.isFrobeniusOrder_iff`: the condition on the order.
* `ChainFactorization.satisfiesRootOfUnityAssumption_iff`: the standing assumption in the three
  conditions of the source.
-/

open QuantumGroup

namespace ChainFactorization

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- The order of `q` is odd, above one and prime to the symmetrizers if and only if it is odd,
above one and not divisible by three if there is a factor of type `G₂`. -/
theorem isFrobeniusOrder_iff :
    G.IsFrobeniusOrder q ↔
      1 < orderOf q ∧ Odd (orderOf q) ∧ (G.cartan.HasFactorG2 → ¬ 3 ∣ orderOf q) := by
  refine and_congr_right fun _ => and_congr_right fun hodd =>
    ⟨fun h ⟨i, j, hij, hji, _⟩ h3 => ?_, fun h =>
      CartanDatum.IsSemisimple.coprime_d ⟨G.isFiniteType, G.isNormalized⟩ hodd h⟩
  have hd : G.cartan.d j = 3 * G.cartan.d i := by
    have hs := G.cartan.symm i j
    rw [hij, hji] at hs
    omega
  exact Nat.not_coprime_of_dvd_of_dvd (by norm_num) h3 (hd ▸ dvd_mul_right 3 _) (h j)

/-- **The standing assumption in the words of the source**: the order `ℓ > 1` of `q` is odd, the
group is a product of general linear groups and simple groups whose Cartan determinant is prime to
`ℓ`, and `3` does not divide `ℓ` if there is a factor of type `G₂`. -/
theorem satisfiesRootOfUnityAssumption_iff :
    SatisfiesRootOfUnityAssumption G q ↔
      1 < orderOf q ∧ Odd (orderOf q) ∧ IsAllowedProduct G (orderOf q) ∧
        (G.cartan.HasFactorG2 → ¬ 3 ∣ orderOf q) := by
  refine ⟨fun ⟨h, h'⟩ => ?_, fun ⟨h1, hodd, h', h3⟩ => ⟨isFrobeniusOrder_iff.2 ⟨h1, hodd, h3⟩, h'⟩⟩
  obtain ⟨h1, hodd, h3⟩ := isFrobeniusOrder_iff.1 h
  exact ⟨h1, hodd, h', h3⟩

end ChainFactorization
