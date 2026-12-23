/-
Symmetrizers that are coprime over the whole diagram but not on every simple factor.
-/
import Canon.Lemmas.QuantumGroup.RestrictedRelations
import Canon.Lemmas.QuantumGroup.SemisimpleFrobenius
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Why the symmetrizers have to be coprime on every simple factor

The quantum Frobenius homomorphism and the tensor product theorem are stated for Cartan data whose
symmetrizers `d_i` are coprime on every simple factor.  For `𝔰𝔩₂ × 𝔰𝔩₂` the symmetrizers `1` and `3`
are coprime as well, but not on the second factor, and at a primitive cube root of unity `q` there
is no quantum Frobenius homomorphism for them: `q ^ 3 = 1`, so that `E₂ ^ 3 = 6 E₂^(3)`, and `E₂`
would have to go to `0` and `E₂^(3)` to `e₂`.

## Main results

* `Checks.OverallSymmetrizers.not_exists_isQuantumFrobenius`
-/

open QuantumGroup CartanDatum

namespace Checks.OverallSymmetrizers

/-- The Cartan datum of `𝔰𝔩₂ × 𝔰𝔩₂` with the symmetrizers `1` and `3`. -/
def datum : CartanDatum (Fin 2) where
  cartan := !![2, 0; 0, 2]
  d := ![1, 3]
  cartan_diag := by decide
  cartan_nonpos := by intro i j; fin_cases i <;> fin_cases j <;> decide
  d_pos := by decide
  symm := by decide

/-- The generator `e₂` of the enveloping algebra is not zero. -/
theorem e_one_ne_zero : Enveloping.e datum 1 ≠ 0 := by
  obtain ⟨φ, -, hE, -⟩ : ∃ φ : datum.Enveloping →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ,
      (∀ i, φ (Enveloping.h datum i) = ![0, !![1, 0; 0, -1]] i) ∧
        (∀ i, φ (Enveloping.e datum i) = ![0, !![0, 1; 0, 0]] i) ∧
          ∀ i, φ (Enveloping.f datum i) = ![0, !![0, 0; 1, 0]] i := by
    apply Enveloping.exists_lift <;> intro i j <;> ext a b <;> fin_cases i <;> fin_cases j <;>
      fin_cases a <;> fin_cases b <;> simp [datum]
    all_goals norm_num
  exact fun h => by
    simpa using congrFun (congrFun ((hE 1).symm.trans ((congrArg φ h).trans (map_zero φ))) 0) 1

/-- **The symmetrizers `1`, `3` of `𝔰𝔩₂ × 𝔰𝔩₂` are coprime, and at a primitive cube root of unity
there is no quantum Frobenius homomorphism for them.** -/
theorem not_exists_isQuantumFrobenius {q : ℂˣ} (hq : IsPrimitiveRoot q 3) :
    datum.IsFiniteType ∧ Nat.Coprime (datum.d 0) (datum.d 1) ∧
      ¬ ∃ Fr : datum.lusztigQuantumGroup ℂ q →ₐc[ℂ] datum.Enveloping,
        datum.IsQuantumFrobenius q Fr := by
  refine ⟨fun β hβ => ?_, by decide, ?_⟩
  · have h : datum.rootNorm β = 2 * β 0 ^ 2 + 6 * β 1 ^ 2 := by
      simp [rootNorm, CartanDatum.form, toWeight, simpleRoot, datum, Fin.sum_univ_two]
      ring
    rw [h]
    by_cases h0 : β 0 = 0
    · have h1 : β 1 ≠ 0 := fun h1 => hβ (by ext i; fin_cases i; exacts [h0, h1])
      positivity
    · positivity
  rintro ⟨Fr, hF, -⟩
  have h3 : orderOf q = 3 := hq.eq_orderOf.symm
  have h0 : Fr (lusztigQuantumGroup.E datum ℂ q 1 1) = 0 := by rw [hF, h3, if_neg (by decide)]
  have h1 : Fr (lusztigQuantumGroup.E datum ℂ q 1 3) = Enveloping.e datum 1 := by
    rw [hF, h3, if_pos dvd_rfl]
    simp
  have h : lusztigQuantumGroup.E datum ℂ q 1 1 ^ 3 =
      qFactorial (q ^ datum.d 1) 3 • lusztigQuantumGroup.E datum ℂ q 1 3 :=
    RestrictedUq.E_one_pow _ ℂ q 1 3
  rw [show q ^ datum.d 1 = 1 from hq.pow_eq_one, qFactorial_one_unit] at h
  have h6 := congrArg Fr h
  rw [map_pow, map_smul, h0, h1, zero_pow three_ne_zero] at h6
  exact e_one_ne_zero ((smul_eq_zero.1 h6.symm).resolve_left (by norm_num [Nat.factorial]))

end Checks.OverallSymmetrizers
