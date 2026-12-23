/-
Ladders of subspaces in integrable modules of quantum `sl₂`.
-/
import Canon.Lemmas.Crystal.Sl2Tensor
import Canon.Lemmas.Crystal.KashiwaraModule

/-!
# Ladders in modules of quantum `sl₂`

A *ladder* in an integrable module of quantum `sl₂` is a sequence of subspaces `U 0, U 1, …`
such that `F` maps `U k` into `U (k + 1)`, `E` maps `U (k + 1)` into `U k` and kills `U 0`, and
`T` acts on `U k` by the scalar `v ^ (c - 2 k)`: for instance the weight spaces of weights
`μ - k α` of a module of a quantum group, along a simple root `α`.

* `Crystal.IsLadder.le_span_ladderStrings`: the decomposition into strings is homogeneous, every
  vector of `U k` is a sum of vectors `F^(j) u` with `u` in `U (k - j)` killed by `E`.
* `Crystal.IsLadder.lowerTilde_mem`, `Crystal.IsLadder.raiseTilde_mem`: Kashiwara's operators
  move along the ladder.
-/

namespace Crystal

open QuantumGroup

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {v : Kˣ} {E F T : Module.End K V}

/-- A ladder of subspaces of a module of quantum `sl₂`: `F` maps `U k` into `U (k + 1)`, `E`
maps `U (k + 1)` into `U k` and kills `U 0`, and `T` acts on `U k` by `v ^ (c - 2 k)`. -/
structure IsLadder (v : Kˣ) (E F T : Module.End K V) (U : ℕ → Submodule K V) (c : ℤ) :
    Prop where
  /-- `F` goes one step down the ladder. -/
  lower : ∀ k, ∀ x ∈ U k, F x ∈ U (k + 1)
  /-- `E` goes one step up the ladder. -/
  raise : ∀ k, ∀ x ∈ U (k + 1), E x ∈ U k
  /-- `E` kills the top of the ladder. -/
  raise_zero : ∀ x ∈ U 0, E x = 0
  /-- `T` acts on the step `k` by `v ^ (c - 2 k)`. -/
  torus : ∀ k, ∀ x ∈ U k, T x = ((v ^ (c - 2 * (k : ℤ)) : Kˣ) : K) • x

/-- The homogeneous strings of the step `k` of a ladder: the vectors `F^(j) u` with `u` in the
step `k - j` killed by `E`. -/
def ladderStrings (v : Kˣ) (E F : Module.End K V) (U : ℕ → Submodule K V) (k : ℕ) : Set V :=
  {x | ∃ (j : ℕ) (u : V), j ≤ k ∧ u ∈ U (k - j) ∧ E u = 0 ∧ x = dividedPowerInt v F j u}

namespace IsLadder

variable {U : ℕ → Submodule K V} {c : ℤ}

/-- The powers of `F` go down the ladder. -/
theorem lower_pow_mem (hU : IsLadder v E F T U c) (j : ℕ) {k : ℕ} {x : V} (hx : x ∈ U k) :
    (F ^ j) x ∈ U (k + j) := by
  induction j with
  | zero => rwa [pow_zero, Module.End.one_apply, add_zero]
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ← add_assoc]
    exact hU.lower _ _ ih

/-- The divided powers of `F` go down the ladder. -/
theorem dividedPowerInt_mem (hU : IsLadder v E F T U c) (j : ℕ) {k : ℕ} {x : V}
    (hx : x ∈ U k) : dividedPowerInt v F j x ∈ U (k + j) := by
  rw [dividedPowerInt_natCast, LinearMap.smul_apply]
  exact Submodule.smul_mem _ _ (hU.lower_pow_mem j hx)

/-- The homogeneous strings of the step `k` lie in the step `k`. -/
theorem span_ladderStrings_le (hU : IsLadder v E F T U c) (k : ℕ) :
    Submodule.span K (ladderStrings v E F U k) ≤ U k := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j, u, hj, hu, -, rfl⟩
  have h := hU.dividedPowerInt_mem j hu
  rwa [Nat.sub_add_cancel hj] at h

/-- Every combination `y` of homogeneous strings of the step `k` differs from `E z`, for a
combination `z` of homogeneous strings of the step `k + 1`, by a vector killed by `F`. -/
theorem exists_lower_sub_raise_eq_zero (h : IsSl2 v E F T) (hU : IsLadder v E F T U c) (k : ℕ)
    {y : V} (hy : y ∈ Submodule.span K (ladderStrings v E F U k)) :
    ∃ z ∈ Submodule.span K (ladderStrings v E F U (k + 1)), F (y - E z) = 0 := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, u, hj, hu, hEu, rfl⟩ := hy
    have hT := hU.torus _ u hu
    by_cases hl : c - 2 * ((k - j : ℕ) : ℤ) = j
    · refine ⟨0, zero_mem _, ?_⟩
      rw [hl] at hT
      have h0 := lower_pow_succ_eq_zero h.not_root h.weight_lower h.comm h.nilpotent_lower hT hEu
      rw [map_zero, sub_zero, dividedPowerInt_natCast, LinearMap.smul_apply, map_smul,
        ← Module.End.mul_apply, ← pow_succ', h0, smul_zero]
    · have hq : qInt v (c - 2 * ((k - j : ℕ) : ℤ) - j) ≠ 0 :=
        qInt_ne_zero_of_not_root h.not_root (sub_ne_zero.mpr hl)
      refine ⟨(qInt v (c - 2 * ((k - j : ℕ) : ℤ) - j))⁻¹ •
          dividedPowerInt v F ((j + 1 : ℕ) : ℤ) u,
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j + 1, u, by omega, ?_, hEu, rfl⟩), ?_⟩
      · rwa [Nat.add_sub_add_right]
      · rw [map_smul, h.raise_dividedPowerInt_succ hEu hT j, smul_smul, inv_mul_cancel₀ hq,
          one_smul, sub_self, map_zero]
  | zero => exact ⟨0, zero_mem _, by rw [map_zero, sub_zero, map_zero]⟩
  | add a b _ _ ha hb =>
    obtain ⟨za, hza, ha⟩ := ha
    obtain ⟨zb, hzb, hb⟩ := hb
    refine ⟨za + zb, add_mem hza hzb, ?_⟩
    rw [map_add, add_sub_add_comm, map_add, ha, hb, add_zero]
  | smul a b _ hb =>
    obtain ⟨zb, hzb, hb⟩ := hb
    refine ⟨a • zb, Submodule.smul_mem _ a hzb, ?_⟩
    rw [map_smul, ← smul_sub, map_smul, hb, smul_zero]

/-- The decomposition into strings is homogeneous along a ladder: every vector of the step `k`
is a combination of vectors `F^(j) u` with `u` in the step `k - j` killed by `E`. -/
theorem le_span_ladderStrings (h : IsSl2 v E F T) (hU : IsLadder v E F T U c) (k : ℕ) :
    U k ≤ Submodule.span K (ladderStrings v E F U k) := by
  induction k with
  | zero =>
    intro x hx
    refine Submodule.subset_span ⟨0, x, le_rfl, hx, hU.raise_zero x hx, ?_⟩
    rw [Nat.cast_zero, dividedPowerInt_zero, Module.End.one_apply]
  | succ k ih =>
    intro x hx
    obtain ⟨z, hz, hzy⟩ := hU.exists_lower_sub_raise_eq_zero h k (ih (hU.raise k x hx))
    have hxz : x - z ∈ U (k + 1) := sub_mem hx (hU.span_ladderStrings_le (k + 1) hz)
    have hE : E (x - z) = 0 :=
      raise_eq_zero_of_lower_raise_eq_zero h.not_root h.weight_raise h.weight_lower h.comm
        h.nilpotent_raise h.nilpotent_lower (hU.torus _ _ hxz) (by rw [map_sub]; exact hzy)
    have hxz' : x - z ∈ Submodule.span K (ladderStrings v E F U (k + 1)) := by
      refine Submodule.subset_span ⟨0, x - z, Nat.zero_le _, hxz, hE, ?_⟩
      rw [Nat.cast_zero, dividedPowerInt_zero, Module.End.one_apply]
    have := add_mem hxz' hz
    rwa [sub_add_cancel] at this

/-- A nonzero vector of a ladder killed by `E` has a natural number as weight. -/
theorem exists_torus_eq (h : IsSl2 v E F T) (hU : IsLadder v E F T U c) {k : ℕ} {u : V}
    (hu : u ∈ U k) (hEu : E u = 0) (hu0 : u ≠ 0) :
    ∃ l : ℕ, (l : ℤ) = c - 2 * (k : ℤ) ∧ T u = ((v ^ (l : ℤ) : Kˣ) : K) • u := by
  have hT := hU.torus k u hu
  have hL : 0 ≤ c - 2 * (k : ℤ) := by
    by_contra hneg
    exact hu0 (eq_zero_of_raise_eq_zero_of_neg h.not_root h.weight_lower h.comm h.nilpotent_lower
      (not_le.mp hneg) hT hEu)
  obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le hL
  exact ⟨l, hl.symm, by rw [← hl]; exact hT⟩

/-- Kashiwara's operator `f̃` goes one step down a ladder. -/
theorem lowerTilde_mem (h : IsSl2 v E F T) (hU : IsLadder v E F T U c) {k : ℕ} {x : V}
    (hx : x ∈ U k) : lowerTilde v E F T x ∈ U (k + 1) := by
  have hle : U k ≤ (U (k + 1)).comap (lowerTilde v E F T) := by
    refine (hU.le_span_ladderStrings h k).trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨j, u, hj, hu, hEu, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    by_cases hu0 : u = 0
    · rw [hu0, map_zero, map_zero]
      exact zero_mem _
    · obtain ⟨l, -, hT⟩ := hU.exists_torus_eq h hu hEu hu0
      rcases Nat.lt_or_ge l j with hlj | hlj
      · rw [h.dividedPowerInt_eq_zero_of_lt hEu hT hlj, map_zero]
        exact zero_mem _
      · rw [lowerTilde_dividedPower h hlj hEu hT]
        have h1 := hU.dividedPowerInt_mem (j + 1) hu
        rw [show k - j + (j + 1) = k + 1 by omega] at h1
        exact_mod_cast h1
  exact hle hx

/-- Kashiwara's operator `ẽ` maps the step `k` of a ladder to zero when `k = 0` and into the
step `k - 1` otherwise. -/
theorem raiseTilde_mem_comap (h : IsSl2 v E F T) (hU : IsLadder v E F T U c) (k : ℕ) :
    U k ≤ (if k = 0 then ⊥ else U (k - 1)).comap (raiseTilde v E F T) := by
  refine (hU.le_span_ladderStrings h k).trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨j, u, hj, hu, hEu, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap]
  by_cases hu0 : u = 0
  · rw [hu0, map_zero, map_zero]
    exact zero_mem _
  · obtain ⟨l, -, hT⟩ := hU.exists_torus_eq h hu hEu hu0
    rcases Nat.lt_or_ge l j with hlj | hlj
    · rw [h.dividedPowerInt_eq_zero_of_lt hEu hT hlj, map_zero]
      exact zero_mem _
    · rw [raiseTilde_dividedPower h hlj hEu hT]
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · have h0 : dividedPowerInt v F (((0 : ℕ) : ℤ) + -1) = 0 :=
          dividedPowerInt_of_neg v F (by norm_num)
        rw [h0, LinearMap.zero_apply]
        exact zero_mem _
      · have hk : k ≠ 0 := by omega
        rw [if_neg hk]
        have h1 := hU.dividedPowerInt_mem (j - 1) hu
        rw [show k - j + (j - 1) = k - 1 by omega] at h1
        rw [show ((j : ℕ) : ℤ) + -1 = ((j - 1 : ℕ) : ℤ) by omega]
        exact h1

/-- Kashiwara's operator `ẽ` goes one step up a ladder. -/
theorem raiseTilde_mem (h : IsSl2 v E F T) (hU : IsLadder v E F T U c) {k : ℕ} {x : V}
    (hx : x ∈ U (k + 1)) : raiseTilde v E F T x ∈ U k := by
  have h1 := hU.raiseTilde_mem_comap h (k + 1) hx
  rwa [Submodule.mem_comap, if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel] at h1

end IsLadder

end Crystal
