import Canon.CobordismGeneral.Generation.Proofs.Classes.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A negative subspace bounds the index from below

When the Hessian is negative on a subspace of dimension `k`, its vectors cannot all be killed by
the projection to fewer negative directions, so a Morse point has index at least `k` and a birth
index at least `k - 1`.  So such data are not among those of the filtration at `k`.

## Main results

* `CobordismGeneral.CriticalData.IsMorse.le_of_neg`, `IsBirth.le_succ_of_neg`,
  `IsBirth.le_succ_of_nonpos`.
* `CobordismGeneral.CriticalData.not_isInFiltration_of_neg`.
-/

open scoped Matrix

namespace CobordismGeneral.CriticalData

open Generation (Coord)

variable {n k i : ℕ} {J : CriticalData n} {f : (Fin k → ℝ) →ₗ[ℝ] Coord n}

/-- A Morse point has at least the index of each negative subspace. -/
theorem IsMorse.le_of_neg (hJ : J.IsMorse i) (hf : Function.Injective f)
    (hneg : ∀ x, x ≠ 0 → J.hessian (f x) (f x) < 0) : k ≤ i := by
  obtain ⟨-, P, hP, hpos, -⟩ := hJ
  refine not_lt.1 fun hlt ↦ ?_
  have hdim : Module.finrank ℝ (LinearMap.range P) < Module.finrank ℝ (Fin k → ℝ) := by
    rw [hP.finrank_range, Module.finrank_fin_fun]
    exact hlt
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1
    (LinearMap.ker_ne_bot_of_finrank_lt (f := P.rangeRestrict ∘ₗ f) hdim)
  have hu : P (f x) = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 hx)
  exact (hpos _ hu ((map_ne_zero_iff f hf).2 hx0)).not_gt (hneg x hx0)

/-- Above the index of a birth, plus one, each subspace has a vector on which the Hessian is
positive. -/
theorem IsBirth.exists_hessian_pos (hJ : J.IsBirth i) (hf : Function.Injective f)
    (hlt : i + 1 < k) : ∃ x, x ≠ 0 ∧ 0 < J.hessian (f x) (f x) := by
  obtain ⟨-, P, v, z, hP, -, -, -, hpos, -⟩ := hJ
  let dot : Coord n →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ u ⬝ᵥ v
      map_add' := fun u w ↦ add_dotProduct u w v
      map_smul' := fun r u ↦ smul_dotProduct r u v }
  have hdim : Module.finrank ℝ (LinearMap.range P × ℝ) < Module.finrank ℝ (Fin k → ℝ) := by
    rw [Module.finrank_prod, hP.finrank_range, Module.finrank_self, Module.finrank_fin_fun]
    exact hlt
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1
    (LinearMap.ker_ne_bot_of_finrank_lt (f := (P.rangeRestrict.prod dot) ∘ₗ f) hdim)
  have hu : P (f x) = 0 := congrArg (fun y ↦ (y.1 : Coord n)) (LinearMap.mem_ker.1 hx)
  have hv : f x ⬝ᵥ v = 0 := congrArg Prod.snd (LinearMap.mem_ker.1 hx)
  exact ⟨x, hx0, hpos _ hu hv ((map_ne_zero_iff f hf).2 hx0)⟩

/-- A birth has at least the index of each subspace on which the Hessian is not positive, less
one. -/
theorem IsBirth.le_succ_of_nonpos (hJ : J.IsBirth i) (hf : Function.Injective f)
    (hle : ∀ x, J.hessian (f x) (f x) ≤ 0) : k ≤ i + 1 :=
  not_lt.1 fun hlt ↦
    let ⟨x, _, hpos⟩ := hJ.exists_hessian_pos hf hlt
    (hle x).not_gt hpos

/-- A birth has at least the index of each negative subspace, less one. -/
theorem IsBirth.le_succ_of_neg (hJ : J.IsBirth i) (hf : Function.Injective f)
    (hneg : ∀ x, x ≠ 0 → J.hessian (f x) (f x) < 0) : k ≤ i + 1 :=
  not_lt.1 fun hlt ↦
    let ⟨x, hx0, hpos⟩ := hJ.exists_hessian_pos hf hlt
    (hneg x hx0).not_gt hpos

/-- Data with a negative subspace of dimension `k` are not among those of the filtration at
`k`. -/
theorem not_isInFiltration_of_neg (hf : Function.Injective f)
    (hneg : ∀ x, x ≠ 0 → J.hessian (f x) (f x) < 0) : ¬ IsInFiltration k J := by
  rintro ⟨i, rfl, ⟨j, hj, hm⟩ | ⟨j, hj, hb⟩⟩
  · have := hm.le_of_neg hf hneg
    omega
  · have := hb.le_succ_of_neg hf hneg
    omega

end CobordismGeneral.CriticalData
