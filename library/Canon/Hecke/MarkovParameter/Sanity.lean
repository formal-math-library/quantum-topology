import Canon.Hecke.MarkovParameter
import Canon.Lemmas.Hecke.LimitLift
import Canon.Lemmas.Hecke.LimitTrace
import Canon.Lemmas.Hecke.MarkovFamily
import Canon.Lemmas.Hecke.SymmetricModel
import Mathlib.Tactic.LinearCombination

/-!
# Tests for Markov traces with a given parameter

The one-dimensional representation by a root `r` is the Markov trace with parameter `r`, and no
other parameter; the regular trace at `q = 1` has parameter `0`; the parameter is the value on
the first generator and on all later ones; there is exactly one such trace for each `z`,
and for `1 + q ≠ 0` its idempotent factor is `η = (q - z) / (1 + q)`.
-/

namespace HeckeAlgebraB.MarkovParameterSanity

variable {k : Type*} [Field k]

/-- The parameter is the value on the first generator. -/
theorem parameter_eq {q z : k} {tr : Limit k (q - 1) q →ₗ[k] k}
    (h : IsMarkovTraceWithParameter q z tr) :
    tr (toLimit (q - 1) q 2 (T (q - 1) q 0)) = z := by
  simpa [h.1.1] using h.2 0 1

/-- The parameter is the value on every last generator. -/
theorem apply_T_last {q z : k} {tr : Limit k (q - 1) q →ₗ[k] k}
    (h : IsMarkovTraceWithParameter q z tr) (n : ℕ) :
    tr (toLimit (q - 1) q (n + 2) (T (q - 1) q (Fin.last n))) = z := by
  simpa [h.1.1] using h.2 n 1

/-- The representations `g ↦ q` and `g ↦ -1` are the traces with parameters `q` and `-1`. -/
theorem character_parameters (q : k) (hq : 1 + q ≠ 0) :
    IsMarkovTraceWithParameter q q (limitCharacter (q - 1) q q (by ring)).toLinearMap ∧
      IsMarkovTraceWithParameter q (-1)
        (limitCharacter (q - 1) q (-1) (by ring)).toLinearMap := by
  have key : ∀ (r : k) (hr : r * r = (q - 1) * r + q),
      IsMarkovTraceWithParameter q r (limitCharacter (q - 1) q r hr).toLinearMap := by
    intro r hr
    refine ⟨⟨?_, fun x y => ?_, (q - r) / (1 + q), fun n x => ?_⟩, fun n x => ?_⟩
    · simp
    · simp [mul_comm]
    · simp [idem, character_T, limitCharacter_toLimit]
      field_simp
    · simp [character_T, limitCharacter_toLimit, mul_comm]
  exact ⟨key q (by ring), key (-1) (by ring)⟩

/-- The representation `g ↦ q` has no parameter other than `q`. -/
theorem not_parameter (q z : k) (h : z ≠ q) :
    ¬ IsMarkovTraceWithParameter q z (limitCharacter (q - 1) q q (by ring)).toLinearMap :=
  fun h' => h (by simpa [limitCharacter_toLimit, character_T] using (parameter_eq h').symm)

/-- The zero functional has no parameter. -/
theorem not_zero (q z : k) :
    ¬ IsMarkovTraceWithParameter q z (0 : Limit k (q - 1) q →ₗ[k] k) := fun h =>
  zero_ne_one h.1.1

/-- At `q = 1` the regular trace of the symmetric groups has parameter `0`. -/
theorem regularTrace_parameter :
    IsMarkovTraceWithParameter (1 : k) 0 (regularTrace ((1 : k) - 1) 1 (sub_self 1) rfl) := by
  refine ⟨⟨regularTrace_one _ _ _ _, regularTrace_mul_comm _ _ _ _, 2⁻¹, fun n x => ?_⟩,
    fun n x => ?_⟩
  · rw [idem, map_smul, mul_smul_comm, map_smul, one_smul, map_sub, map_one, mul_sub, mul_one,
      map_sub, regularTrace_mul_T, sub_zero, one_add_one_eq_two, smul_eq_mul]
  · rw [regularTrace_mul_T, zero_mul]

/-- For `1 + q ≠ 0` it is the Markov trace with the factor `η = (q - z) / (1 + q)` on the first
idempotent: the source's parameter. -/
theorem iff_weight {q z : k} (hq : 1 + q ≠ 0) {tr : Limit k (q - 1) q →ₗ[k] k} :
    IsMarkovTraceWithParameter q z tr ↔
      IsMarkovTrace q tr ∧ tr (toLimit (q - 1) q 2 (idem q 0)) = (q - z) / (1 + q) := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    simp only [idem, map_smul, map_sub, map_one, h.1.1, parameter_eq h, smul_eq_mul]
    ring
  · intro h
    refine ⟨h.1, fun n x => ?_⟩
    have hm := (isMarkovTrace_and_apply_idem_iff.mp h).2.2 n x
    rw [T_eq_sub_smul_idem q hq (n := n + 2) (Fin.last n), map_sub, map_smul, map_smul, map_one,
      mul_sub, mul_smul_comm, mul_smul_comm, mul_one, map_sub, map_smul, map_smul, hm,
      smul_eq_mul, smul_eq_mul]
    field_simp
    ring

/-- There is exactly one Markov trace with each parameter. -/
theorem existsUnique (q z : k) :
    ∃! tr : Limit k (q - 1) q →ₗ[k] k, IsMarkovTraceWithParameter q z tr := by
  obtain ⟨tr, h1, h2, h3⟩ := exists_limit_trace (q - 1) q z
  refine ⟨tr, ⟨⟨h1, h2, (q - z) / (1 + q), fun n x => ?_⟩, h3⟩,
    fun tr' h' => limit_trace_unique h'.1.1 h'.1.2.1 h'.2 h1 h2 h3⟩
  rw [idem, map_smul, map_sub, map_smul, map_one, mul_smul_comm, mul_sub, mul_smul_comm, mul_one,
    map_smul, map_sub, map_smul, h3, smul_eq_mul, smul_eq_mul]
  ring

/-- The two-sided form of Ocneanu's property: `tr (u g v) = z * tr (u v)`. -/
theorem two_sided {q z : k} {tr : Limit k (q - 1) q →ₗ[k] k}
    (h : IsMarkovTraceWithParameter q z tr) (n : ℕ)
    (u v : HeckeAlgebraB k (q - 1) q (n + 1)) :
    tr (toLimit (q - 1) q (n + 1) u * toLimit (q - 1) q (n + 2) (T (q - 1) q (Fin.last n)) *
        toLimit (q - 1) q (n + 1) v) =
      z * tr (toLimit (q - 1) q (n + 1) (u * v)) := by
  rw [h.1.2.1, ← mul_assoc, ← map_mul, h.2, map_mul, h.1.2.1, ← map_mul]

end HeckeAlgebraB.MarkovParameterSanity
