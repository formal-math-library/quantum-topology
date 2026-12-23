/-
The evaluation of the type A double affine Hecke algebra by substitution.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.Representation

/-!
# The evaluation by substitution

Cherednik defines the evaluation on products of an element of the `X`, one of the Hecke algebra and
one of the `Y`, in this order, by giving values to the three factors.  The functional with these
values is `DAHA.TypeA.evaluation`.

## Main results

* `DAHA.TypeA.eq_evaluation_iff`
-/

noncomputable section

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ} {q v : Kˣ} {ℓ : Algebra n q v →ₗ[K] K}

/-- A functional that sees the `T_i` on the right as `v` sees the product of the first `k` of them
as `v ^ k`. -/
theorem apply_mul_down
    (hT : ∀ (a : Algebra n q v), ∀ i < n, ℓ (a * (tUnit i : (Algebra n q v)ˣ)) = v * ℓ a) {k : ℕ}
    (hk : k ≤ n) (a : Algebra n q v) :
    ℓ (a * (Words.down tUnit k : (Algebra n q v)ˣ)) = ((v ^ k : Kˣ) : K) * ℓ a := by
  induction k generalizing a with
  | zero => simp [Words.down]
  | succ k ih =>
    rw [Words.down, Units.val_mul, ← mul_assoc, ih (by omega), hT a k (by omega), ← mul_assoc,
      pow_succ, Units.val_mul]

/-- **The evaluation is the substitution of Cherednik.**  It is the one linear functional on the
algebra that gives `f(X)` the value of `f` at `t^(-ρ)`, with every factor `T_i` on the right
replaced by `t^(1/2)` and every factor `Y_(i+1)` on the right by `t^((n - 2 i) / 2)`. -/
theorem eq_evaluation_iff :
    ℓ = evaluation n q v ↔
      (∀ f : Laurent K n, ℓ (ofLaurent f) = evalRho v f) ∧
      (∀ (a : Algebra n q v), ∀ i < n, ℓ (a * (tUnit i : (Algebra n q v)ˣ)) = v * ℓ a) ∧
      ∀ (a : Algebra n q v), ∀ i ≤ n, ℓ (a * (y i : (Algebra n q v)ˣ)) =
        ((v ^ ((n : ℤ) - 2 * i) : Kˣ) : K) * ℓ a := by
  constructor
  · rintro rfl
    refine ⟨fun f => ?_, fun a i hi => evaluation_mul_tUnit a hi, fun a i hi => ?_⟩
    · change evalRho v (scaledRep n q 1 v (scaledOfLaurent f) 1) = _
      rw [polynomialRep_ofLaurent, mul_one]
    · have hT : ∀ (a : Algebra n q v), ∀ i < n,
          evaluation n q v (a * (tUnit i : (Algebra n q v)ˣ)) = v * evaluation n q v a :=
        fun a i hi => evaluation_mul_tUnit a hi
      have hTi : ∀ (a : Algebra n q v), ∀ i < n,
          evaluation n q v (a * ((tUnit i)⁻¹ : (Algebra n q v)ˣ)) =
            ((v⁻¹ : Kˣ) : K) * evaluation n q v a := fun a i hi => by
        have h := hT (a * ((tUnit i)⁻¹ : (Algebra n q v)ˣ)) i hi
        rw [Units.inv_mul_cancel_right] at h
        rw [h, Units.inv_mul_cancel_left]
      induction i generalizing a with
      | zero =>
        rw [y, Units.val_mul, ← mul_assoc, apply_mul_down hT le_rfl, evaluation_mul_piUnit]
        simp
      | succ i ih =>
        rw [y, Units.val_mul, Units.val_mul, ← mul_assoc, ← mul_assoc, hTi _ i (by omega),
          ih _ (by omega), hTi _ i (by omega), ← mul_assoc, ← mul_assoc, ← Units.val_mul,
          ← Units.val_mul]
        congr 2
        push_cast
        group
  · rintro ⟨hf, hT, hY⟩
    have hp : ∀ a, ℓ (a * (piUnit : (Algebra n q v)ˣ)) = ℓ a := fun a => by
      have h := hY a 0 n.zero_le
      rw [y, Units.val_mul, ← mul_assoc, apply_mul_down hT le_rfl] at h
      simpa using h
    refine LinearMap.ext fun a => ?_
    have h := apply_mul_ofLaurent ℓ hT hp a 1 1
    rw [map_one, mul_one, one_mul, one_mul] at h
    exact h.trans (hf _)

end DAHA.TypeA
