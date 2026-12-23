/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Cluster.Scattering.ClusterChamber
import Canon.Lemmas.Cluster.HomogeneousLaurent

/-!
# The cluster chamber of a seed with given g-vectors

The g-vectors of a seed are unique, so its chamber is the set of their combinations with
non-negative coefficients.

## Main statements

* `Cluster.mem_clusterChamber_iff`;
* `Cluster.isGVector_principalInitialSeed`;
* `Cluster.clusterChamber_principalInitialSeed`.
-/

noncomputable section

open MvPolynomial

namespace Cluster

variable {n : ℕ} {d : Fin n → ℕ+} {ε : Matrix (Fin n) (Fin n) ℤ}
  {hε : ∀ i j, ((d i : ℕ) : ℤ) * ε i j = -(((d j : ℕ) : ℤ) * ε j i)}
  {S : (Fin (n + n) → FractionRing (MvPolynomial (Fin n ⊕ Fin n) ℚ)) ×
    Matrix (Fin (n + n)) (Finset.univ.map (Fin.castAddEmb n) : Finset (Fin (n + n))) ℤ}
  {hS : SkewSymmetrizableSeed.LabelledReachable (principalInitialSeed ε) S}

/-- The chamber of a seed with known g-vectors. -/
theorem mem_clusterChamber_iff {g : Fin n → Fin n → ℤ}
    (hg : ∀ i, IsGVector ε (S.1 (Fin.castAdd n i)) (g i)) {x : Fin n → ℝ} :
    x ∈ clusterChamber d ε hε S hS ↔
      ∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧
        x = fun a => ∑ i, c i * (dualBasisPoint d (g i) a : ℝ) := by
  refine ⟨?_, fun hx => ⟨g, hg, hx⟩⟩
  rintro ⟨g', hg', hx⟩
  obtain rfl : g' = g := funext fun i => (hg' i).unique (hg i)
  exact hx

/-- The variables of the initial seed have the unit vectors as g-vectors. -/
theorem isGVector_principalInitialSeed (ε : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) :
    IsGVector ε ((principalInitialSeed ε).1 (Fin.castAdd n i)) (Pi.single i 1) := by
  simp only [principalInitialSeed, finSumFinEquiv_symm_apply_castAdd]
  exact ⟨(map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero _),
    X (Sum.inl i), 1, Pi.single i 1, 0, one_ne_zero, isWeightedHomogeneous_X ℚ _ _,
    isWeightedHomogeneous_one ℚ _, by rw [map_one, mul_one], (sub_zero _).symm⟩

/-- The chamber of the initial seed is the closed positive orthant. -/
theorem clusterChamber_principalInitialSeed
    (hr : SkewSymmetrizableSeed.LabelledReachable (principalInitialSeed ε)
      (principalInitialSeed ε)) :
    clusterChamber d ε hε (principalInitialSeed ε) hr = {x | ∀ a, 0 ≤ x a} := by
  have hL : ∀ a : Fin n, (0 : ℝ) < ((multiplierLcm d / d a : ℕ) : ℝ) := fun a => by
    have hd : (d a : ℕ) ∣ multiplierLcm d :=
      Finset.dvd_lcm (f := fun i => (d i : ℕ)) (Finset.mem_univ a)
    have h0 : multiplierLcm d ≠ 0 := fun h => by
      obtain ⟨i, -, hi⟩ := Finset.lcm_eq_zero_iff.1 h
      exact (d i).pos.ne' hi
    exact Nat.cast_pos.2 (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hd) (d a).pos)
  have hsum : ∀ (c : Fin n → ℝ) (a : Fin n),
      ∑ i, c i * (dualBasisPoint d (Pi.single i 1) a : ℝ) =
        c a * ((multiplierLcm d / d a : ℕ) : ℝ) := fun c a => by
    rw [Finset.sum_eq_single a (fun i _ hi => by simp [dualBasisPoint, Ne.symm hi]) (by simp)]
    rw [dualBasisPoint, Pi.single_eq_same, mul_one, Int.cast_natCast]
  ext x
  rw [mem_clusterChamber_iff (isGVector_principalInitialSeed ε)]
  refine ⟨?_, fun hx => ⟨fun a => x a / ((multiplierLcm d / d a : ℕ) : ℝ),
    fun a => div_nonneg (hx a) (hL a).le, funext fun a => ?_⟩⟩
  · rintro ⟨c, hc, rfl⟩ a
    simp only [hsum]
    exact mul_nonneg (hc a) (hL a).le
  · rw [hsum, div_mul_cancel₀ _ (hL a).ne']

end Cluster
