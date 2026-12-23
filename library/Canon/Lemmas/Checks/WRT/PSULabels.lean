import Canon.Lemmas.QuantumInvariant.ColourModule
import Canon.Lemmas.QuantumInvariant.ModuleIndependence
import Canon.Lemmas.QuantumInvariant.Sl2ClassicalLimit
import Canon.Lemmas.QuantumInvariant.TypeACabling.Weights
import Canon.Lemmas.QuantumInvariant.WordTrace
import Canon.Lemmas.RootSystem.FiniteType
import Canon.WRT.PSUInvariant

/-!
# The quantum `PSU(n)` invariant needs modular labels

The labels of the quantum `PSU(n)` invariant are the weights of a level in the root lattice, which
for `n ≥ 2` is not the whole weight lattice.  If they are not modular, in one module or, what is
the same, in all of them, no manifold has a value.

## Main results

* `Checks.rootWeights_ne_top`: the root lattice is not the weight lattice.
* `Checks.not_isPSUValue_of_not_isModular`: without modular labels there is no value.
-/

open scoped Manifold ContDiff
open QuantumGroup QuantumInvariant WRT WRT.Lie

namespace Checks

/-- For `n ≥ 2` the root lattice of `sl_n` is not the whole weight lattice. -/
theorem rootWeights_ne_top {n : ℕ} (hn : 2 ≤ n) : IsPSUValue.rootWeights n ≠ ⊤ := by
  intro h
  have key : ∀ x ∈ IsPSUValue.rootWeights n, ∃ β, (CartanDatum.typeA (n - 1)).toWeight β = x := by
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact ⟨_, rfl⟩
    | zero => exact ⟨0, by simp [CartanDatum.toWeight]⟩
    | add a b _ _ ha hb =>
      obtain ⟨β, rfl⟩ := ha
      obtain ⟨γ, rfl⟩ := hb
      exact ⟨β + γ, by simp [CartanDatum.toWeight, add_smul, Finset.sum_add_distrib]⟩
    | neg a _ ha =>
      obtain ⟨β, rfl⟩ := ha
      exact ⟨-β, by simp [CartanDatum.toWeight]⟩
  choose B hB using fun i : Fin (n - 1) => key (Pi.single i 1) (h ▸ AddSubgroup.mem_top _)
  have hmul : (CartanDatum.typeA (n - 1)).cartan * (Matrix.of B).transpose = 1 := by
    ext i j
    have h1 := congrFun (hB j) i
    rw [CartanDatum.toWeight_apply] at h1
    rw [Matrix.mul_apply, Matrix.one_apply, ← Pi.single_apply, ← h1]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  have hi : (CartanDatum.typeA (n - 1)).cartan.det = n := by
    have := CartanDatum.index_typeA (n - 1)
    rw [CartanDatum.index] at this
    rw [this]
    push_cast [Nat.cast_sub (show 1 ≤ n by omega)]
    ring
  rw [hi] at hdet
  have := Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ hdet)
  omega

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : ℕ}
  {L : AddSubgroup (I → ℤ)} {N N' : ℕ}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {ρ' : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
    Matrix (Fin N') (Fin N') (RatFunc ℂ)}
  {col : Fin N → I → ℤ} {col' : Fin N' → I → ℤ} {w₀ w₀' : List I}

/-- Labels that are modular in one module are modular in every other one. -/
theorem isModular_of_isModule (h : IsLevelValue.IsModule C k ρ col w₀)
    (h' : IsLevelValue.IsModule C k ρ' col' w₀')
    (hm : IsLevelValue.IsModular C k L ρ col (braiding C ratParam ρ ρ w₀)) :
    IsLevelValue.IsModular C k L ρ' col' (braiding C ratParam ρ' ρ' w₀') := by
  classical
  have hq : ∀ n : ℕ, n ≠ 0 → (ratParam ^ C.index : (RatFunc ℂ)ˣ) ^ n ≠ 1 := fun n hn =>
    pow_index_pow_ne_one C ratParam (CartanDatum.IsLongestWord.isFiniteType C h.2.1)
      not_isOfFinOrder_ratFuncX n hn
  intro μ hμ hμL hμ0
  obtain ⟨ν, hν, hνL, hν0, hne⟩ := hm μ hμ hμL hμ0
  refine ⟨ν, hν, hνL, hν0, fun he => hne ?_⟩
  rw [quantumDim_eq_of_isHighestWeightSum C ratParam ρ ρ' hq h.1 h'.1 h.2.1 (h.2.2 hν)
      (h'.2.2 hν),
    quantumDim_eq_of_isHighestWeightSum C ratParam ρ ρ' hq h.1 h'.1 h.2.1 (h.2.2 hμ)
      (h'.2.2 hμ), ← he]
  refine congrArg _ (braidValue_eq_of_isHighestWeightSum C ratParam ρ ρ' hq h.1 h'.1 h.2.1 h'.2.1
    _ _ fun j x hx => ?_)
  split_ifs at hx with hj
  · obtain rfl : x = ν := by_contra fun hne => hx (Pi.single_eq_of_ne hne 1)
    exact ⟨h.2.2 hν, h'.2.2 hν⟩
  · obtain rfl : x = μ := by_contra fun hne => hx (Pi.single_eq_of_ne hne 1)
    exact ⟨h.2.2 hμ, h'.2.2 hμ⟩

/-- Without modular labels the quantum `PSU(n)` invariant has no value. -/
theorem not_isPSUValue_of_not_isModular {n r N : ℕ}
    {ρ : Uq (RatFunc ℂ) (ratParam ^ (CartanDatum.typeA (n - 1)).index)
        (RootDatum.rootLattice (CartanDatum.typeA (n - 1))) →ₐ[RatFunc ℂ]
      Matrix (Fin N) (Fin N) (RatFunc ℂ)}
    {col : Fin N → Fin (n - 1) → ℤ} {w₀ : List (Fin (n - 1))}
    (h : IsLevelValue.IsModule (CartanDatum.typeA (n - 1)) (r - n) ρ col w₀)
    (hm : ¬ IsLevelValue.IsModular (CartanDatum.typeA (n - 1)) (r - n)
      (IsPSUValue.rootWeights n) ρ col (braiding (CartanDatum.typeA (n - 1)) ratParam ρ ρ w₀))
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {z : ℂ} :
    ¬ IsPSUValue n r M o z := by
  rintro ⟨hn, -, -, -, -, N', ρ', col', w₀', m, w, h', hL, -⟩
  exact hm (isModular_of_isModule h' h (hL.resolve_left (rootWeights_ne_top hn)))

end Checks
