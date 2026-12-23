import Canon.Lemmas.Braid.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A skein relation at several crossings

A function `F` on the braid group with a skein relation
`F(α σᵢ γ) - F(α σᵢ⁻¹ γ) = z F(α γ)` turns every marked crossing of a braid into a factor `z`:
for a braid `u₀ σ^{±1} u₁ σ^{±1} ⋯ u_{d-1} σ^{±1} v` with `d` marked crossings, the alternating
sum of the values of `F` over the `2^d` choices of the signs of the marked crossings is `z^d`
times the value at the braid `u₀ u₁ ⋯ u_{d-1} v`, in which the marked crossings are removed.
The `2^d` braids are the resolutions of a singular braid with `d` double points, so this is how
a skein relation makes the coefficients of a polynomial invariant into invariants of finite type.

## Main statement

* `Braid.sum_resolutions_of_skein`: the alternating sum over the resolutions is `z^d F`.
-/

namespace Braid

open BraidGroup (σ)

variable {R : Type*} [CommRing R] {m : ℕ}

/-- **A skein relation at `d` marked crossings.**  Let `F` be a function on the braid group on
`m` strands with `F(α σᵢ γ) - F(α σᵢ⁻¹ γ) = z F(α γ)`.  For braids `u₀, …, u_{d-1}, v` and
generators `i₀, …, i_{d-1}`, the alternating sum over the signs `ε` of the values of `F` at the
braids `u₀ σ_{i₀}^{ε₀} u₁ σ_{i₁}^{ε₁} ⋯ u_{d-1} σ_{i_{d-1}}^{ε_{d-1}} v`, each with the sign
`(-1)^{number of negative crossings}`, is `z^d F(u₀ u₁ ⋯ u_{d-1} v)`. -/
theorem sum_resolutions_of_skein {z : R} {F : BraidGroup m → R}
    (hS : ∀ (α γ : BraidGroup m) (i : Fin (m - 1)),
      F (α * σ i * γ) - F (α * (σ i)⁻¹ * γ) = z * F (α * γ))
    {d : ℕ} (u : Fin d → BraidGroup m) (i : Fin d → Fin (m - 1)) (v : BraidGroup m) :
    ∑ ε : Fin d → Bool, (∏ j, if ε j then (1 : R) else -1) *
        F ((List.ofFn fun j => u j * if ε j then σ (i j) else (σ (i j))⁻¹).prod * v) =
      z ^ d * F ((List.ofFn u).prod * v) := by
  induction d generalizing v with
  | zero => simp
  | succ d ih =>
    rw [← (Fin.snocEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fin.snocEquiv_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
      List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton, if_true,
      Bool.false_eq_true, if_false]
    rw [← Finset.sum_add_distrib]
    have h : ∀ ε : Fin d → Bool,
        (∏ j, if ε j then (1 : R) else -1) * 1 *
            F ((List.ofFn fun j : Fin d =>
                u j.castSucc * if ε j then σ (i j.castSucc) else (σ (i j.castSucc))⁻¹).prod *
              (u (Fin.last d) * σ (i (Fin.last d))) * v) +
          (∏ j, if ε j then (1 : R) else -1) * -1 *
            F ((List.ofFn fun j : Fin d =>
                u j.castSucc * if ε j then σ (i j.castSucc) else (σ (i j.castSucc))⁻¹).prod *
              (u (Fin.last d) * (σ (i (Fin.last d)))⁻¹) * v) =
        z * ((∏ j, if ε j then (1 : R) else -1) *
          F ((List.ofFn fun j : Fin d =>
              u j.castSucc * if ε j then σ (i j.castSucc) else (σ (i j.castSucc))⁻¹).prod *
            (u (Fin.last d) * v))) := by
      intro ε
      have h1 := hS ((List.ofFn fun j : Fin d =>
        u j.castSucc * if ε j then σ (i j.castSucc) else (σ (i j.castSucc))⁻¹).prod *
          u (Fin.last d)) v (i (Fin.last d))
      simp only [mul_assoc] at h1 ⊢
      linear_combination (∏ j, if ε j then (1 : R) else -1) * h1
    rw [Finset.sum_congr rfl (fun ε _ => h ε), ← Finset.mul_sum,
      ih (fun j => u j.castSucc) (fun j => i j.castSucc) (u (Fin.last d) * v)]
    simp only [mul_assoc]
    ring

end Braid
