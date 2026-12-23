/-
Polynomial functions of one variable with values in a vector space, and their linear coefficients.
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Linear terms of polynomial functions

A function `f : k → M` on an infinite field that is given by a polynomial with coefficients in the
vector space `M` has a well defined linear coefficient, its derivative at `0`. This file has the
rules for it that a calculus of functions on an infinite-dimensional space needs, where no topology
is at hand.

* `ComplementaryLemmas.GelfandDickey.HasLinearTerm f c`: the function `f` is given by a polynomial whose
  linear coefficient is `c`.
* `ComplementaryLemmas.GelfandDickey.HasLinearTerm.unique`: the linear coefficient is unique.
* `ComplementaryLemmas.GelfandDickey.HasLinearTerm.bilin`: the product rule for every bilinear map.
-/

namespace ComplementaryLemmas.GelfandDickey

open Polynomial

variable {k M N Q : Type*} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  [AddCommGroup Q] [Module k Q]

/-- The function `f` of one variable is given by a polynomial with coefficients in `M` whose linear
coefficient is `c`. -/
def HasLinearTerm (f : k → M) (c : M) : Prop :=
  ∃ q : ℕ →₀ M, (∀ s, f s = q.sum fun i m => s ^ i • m) ∧ q 1 = c

/-- For functions with values in the field, the polynomial is one of Mathlib's. -/
theorem hasLinearTerm_iff {f : k → k} {c : k} :
    HasLinearTerm f c ↔ ∃ q : k[X], (∀ s, f s = q.eval s) ∧ q.coeff 1 = c := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨⟨⟨q⟩⟩, fun s => ?_, rfl⟩
    rw [hq, eval_eq_sum, Polynomial.sum_def]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · rintro ⟨q, hq, rfl⟩
    refine ⟨q.toFinsupp.coeff, fun s => ?_, rfl⟩
    rw [hq, eval_eq_sum, Polynomial.sum_def]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The value at `0` of a polynomial. -/
theorem sum_zero (p : ℕ →₀ M) : (p.sum fun i m => (0 : k) ^ i • m) = p 0 := by
  rw [Finsupp.sum, Finset.sum_eq_single 0 (fun i _ hi => by simp [zero_pow hi]) fun h => by
    simpa using h]
  simp

namespace HasLinearTerm

variable {f g : k → M} {c d : M}

/-- Another expression for the function and for its linear coefficient. -/
theorem congr (h : HasLinearTerm f c) (hf : ∀ s, g s = f s) (hc : d = c) : HasLinearTerm g d := by
  rw [hc, funext hf]
  exact h

/-- A constant has no linear term. -/
theorem const (m : M) : HasLinearTerm (fun _ : k => m) 0 :=
  ⟨Finsupp.single 0 m, fun s => by simp, by simp⟩

/-- The linear term of a sum. -/
theorem add (hf : HasLinearTerm f c) (hg : HasLinearTerm g d) :
    HasLinearTerm (fun s => f s + g s) (c + d) := by
  obtain ⟨p, hp, rfl⟩ := hf
  obtain ⟨q, hq, rfl⟩ := hg
  refine ⟨p + q, fun s => ?_, rfl⟩
  beta_reduce
  rw [hp, hq, Finsupp.sum_add_index' (fun i => smul_zero _) fun i => smul_add _]

/-- The linear term of the image under a linear map. -/
theorem map (T : M →ₗ[k] N) (hf : HasLinearTerm f c) : HasLinearTerm (fun s => T (f s)) (T c) := by
  obtain ⟨p, hp, rfl⟩ := hf
  refine ⟨p.mapRange T (map_zero T), fun s => ?_, by simp⟩
  beta_reduce
  rw [hp, Finsupp.sum_mapRange_index fun i => smul_zero _, map_finsuppSum]
  simp

/-- The linear term of `- f`. -/
theorem neg (hf : HasLinearTerm f c) : HasLinearTerm (fun s => -f s) (-c) :=
  hf.map (-LinearMap.id)

/-- The linear term of a difference. -/
theorem sub (hf : HasLinearTerm f c) (hg : HasLinearTerm g d) :
    HasLinearTerm (fun s => f s - g s) (c - d) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- The linear term of `s ↦ s • f s` is the value of `f` at `0`. -/
theorem id_smul (hf : HasLinearTerm f c) : HasLinearTerm (fun s => s • f s) (f 0) := by
  obtain ⟨p, hp, rfl⟩ := hf
  refine ⟨p.mapDomain Nat.succ, fun s => ?_, ?_⟩
  · beta_reduce
    rw [hp, Finsupp.sum_mapDomain_index (fun i => smul_zero _) fun i => smul_add _,
      Finsupp.smul_sum]
    exact Finsupp.sum_congr fun i _ => by rw [pow_succ', mul_smul]
  · rw [Finsupp.mapDomain_apply Nat.succ_injective (a := 0), hp, sum_zero]

/-- The linear coefficient of an affine function. -/
theorem affine (m v : M) : HasLinearTerm (fun s : k => m + s • v) v := by
  simpa using (const m).add (const v).id_smul

/-- **The product rule** for a bilinear map. -/
theorem bilin (β : M →ₗ[k] N →ₗ[k] Q) {g : k → N} {d : N} (hf : HasLinearTerm f c)
    (hg : HasLinearTerm g d) :
    HasLinearTerm (fun s => β (f s) (g s)) (β c (g 0) + β (f 0) d) := by
  obtain ⟨p, hp, rfl⟩ := hf
  have key : ∀ p : ℕ →₀ M, HasLinearTerm (fun s => β (p.sum fun i m => s ^ i • m) (g s))
      (β (p 1) (g 0) + β (p 0) d) := fun p => by
    induction p using Finsupp.induction_linear with
    | zero => simpa using const (0 : Q)
    | add p q hp hq =>
      refine (hp.add hq).congr (fun s => ?_) ?_
      · rw [Finsupp.sum_add_index' (fun i => smul_zero _) fun i => smul_add _, map_add,
          LinearMap.add_apply]
      · simp only [Finsupp.add_apply, map_add, LinearMap.add_apply]
        abel
    | single i m =>
      have h (s : k) : β ((Finsupp.single i m).sum fun i m => s ^ i • m) (g s) =
          s ^ i • β m (g s) := by
        rw [Finsupp.sum_single_index (by simp), map_smul, LinearMap.smul_apply]
      simp only [h]
      have h₁ := hg.map (β m)
      match i with
      | 0 => simpa using h₁
      | 1 => simpa using h₁.id_smul
      | i + 2 =>
        have h₂ : ∀ j : ℕ, ∃ e, HasLinearTerm (fun s => s ^ j • β m (g s)) e := fun j => by
          induction j with
          | zero => exact ⟨_, by simpa using h₁⟩
          | succ j ih =>
            obtain ⟨e, he⟩ := ih
            exact ⟨_, by simpa only [pow_succ', mul_smul] using he.id_smul⟩
        obtain ⟨e, he⟩ := h₂ (i + 1)
        simpa [pow_succ', mul_smul] using he.id_smul
  have h₀ : f 0 = p 0 := (hp 0).trans (sum_zero p)
  simpa only [← hp, h₀] using key p

/-- The linear coefficient is unique over an infinite field. -/
theorem unique [Infinite k] (hf : HasLinearTerm f c) (hf' : HasLinearTerm f d) : c = d := by
  refine (Module.forall_dual_apply_eq_zero_iff k (c - d)).1 (fun φ => ?_) |> sub_eq_zero.1
  obtain ⟨p, hp, hc⟩ := hasLinearTerm_iff.1 (hf.map φ)
  obtain ⟨q, hq, hd⟩ := hasLinearTerm_iff.1 (hf'.map φ)
  rw [map_sub, ← hc, ← hd, Polynomial.funext fun s => (hp s).symm.trans (hq s), sub_self]

/-- The linear coefficient of a function with values in a subspace lies in that subspace. -/
theorem mem [Infinite k] {W : Submodule k M} (hf : HasLinearTerm f c) (h : ∀ s, f s ∈ W) :
    c ∈ W := by
  rw [← Submodule.Quotient.mk_eq_zero]
  refine (hf.map W.mkQ).unique ?_
  simpa [(Submodule.Quotient.mk_eq_zero W).2 (h _)] using const (0 : M ⧸ W)

end HasLinearTerm

end ComplementaryLemmas.GelfandDickey
