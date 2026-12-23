/-
Properties of the partial symmetrisation.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.Raising
import Canon.Lemmas.DAHA.TypeA.Stable.StableOperators

/-!
# The partial symmetrisation on vectors with a tail

If the `T_j` act by `v` on `g` for `j > p` then they act by `v` on `symmetrizeFrom v p n g` for
`j ≥ p`, and the evaluation, the twist and the symmetric functions of the `Y` see the
symmetrisation as a scalar.

## Main results

* `DAHA.TypeA.heckeUnit_symmetrizeFrom`: the invariance.
* `DAHA.TypeA.evalRho_symmetrizeFrom`: the evaluation.
* `DAHA.TypeA.symmetrizeFrom_eigen`: operators that commute with the `T`.
-/

noncomputable section

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n p : ℕ} {q e v c : Kˣ}

/-- The symmetrisation on an element. -/
theorem symmetrizeFrom_apply (v : Kˣ) (p n : ℕ) (g : Laurent K n) :
    symmetrizeFrom v p n g = (1 - (v : K) ^ 2) • ∑ k ∈ Finset.range (n - p + 1),
      ((v ^ k : Kˣ) : K) • (Words.down (fun j => heckeUnit (n := n) v (p + j)) k).val g := by
  simp [symmetrizeFrom]

/-- The symmetrisation makes the `T_j` act by `v` from `p` on. -/
theorem heckeUnit_symmetrizeFrom {g : Laurent K n}
    (hT : ∀ j, p < j → j < n → (heckeUnit (n := n) v j).val g = (v : K) • g) {j : ℕ} (hj : p ≤ j)
    (hjn : j < n) :
    (heckeUnit (n := n) v j).val (symmetrizeFrom v p n g) =
      (v : K) • symmetrizeFrom v p n g := by
  set D : ℕ → Laurent K n := fun k =>
    ((v ^ k : Kˣ) : K) • (Words.down (fun i => heckeUnit (n := n) v (p + i)) k).val g with hD
  have key : ∀ M, p + M ≤ n → ∀ i, p ≤ i → i < p + M →
      (heckeUnit (n := n) v i).val (∑ k ∈ Finset.range (M + 1), D k) =
        (v : K) • ∑ k ∈ Finset.range (M + 1), D k := by
    intro M
    induction M with
    | zero => intro _ i h1 h2; omega
    | succ M ih =>
      intro hM i h1 h2
      rcases (show i < p + M ∨ i = p + M by omega) with h | rfl
      · rw [Finset.sum_range_succ, map_add, ih (by omega) i h1 h, smul_add]
        congr 1
        have hd := congrArg Units.val ((operator_rels (n := n) (1 : Kˣ) 1 v).down_shift_from
          (k := M + 1) h1 (by omega) hM)
        rw [Units.val_mul, Units.val_mul] at hd
        simp only [hD, map_smul]
        rw [← Module.End.mul_apply, ← hd, Module.End.mul_apply, hT (i + 1) (by omega) (by omega),
          map_smul, smul_comm]
      · set T := heckeUnit (n := n) v (p + M)
        have hlow : T.val (∑ k ∈ Finset.range M, D k) = (v : K) • ∑ k ∈ Finset.range M, D k := by
          rw [map_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_range] at hk
          simp only [hD, map_smul, T]
          rw [((heckeUnit_chain hT k).1 (p + M) (by omega) (by omega)).1, smul_comm]
        have hsucc : D (M + 1) = (v : K) • T.val (D M) := by
          simp only [hD, T, map_smul, Words.down, Units.val_mul, Module.End.mul_apply, pow_succ',
            smul_smul]
        clear_value D
        rw [Finset.sum_range_succ, Finset.sum_range_succ, map_add, map_add, hlow, hsucc, map_smul]
        have hTT : T.val (T.val (D M)) = ((v : K) - ↑v⁻¹) • T.val (D M) + D M := by
          rw [heckeUnit_apply_eq_inv_add (show p + M < n by omega) (T.val (D M)),
            ← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply, add_comm]
        rw [hTT]
        simp only [Units.val_inv_eq_inv_val]
        match_scalars <;> field_simp
        ring
  rw [symmetrizeFrom_apply, map_smul, key (n - p) (by omega) j hj (by omega), smul_comm]

/-- The evaluation of the symmetrisation. -/
theorem evalRho_symmetrizeFrom (hv : (v : K) ^ 2 ≠ 1) (hp : p ≤ n) (g : Laurent K n) :
    evalRho v (symmetrizeFrom v p n g) = (1 - ((v : K) ^ 2) ^ (n - p + 1)) * evalRho v g := by
  rw [symmetrizeFrom_apply, map_smul, map_sum, smul_eq_mul,
    Finset.sum_congr rfl fun k hk => show evalRho v (((v ^ k : Kˣ) : K) •
        (Words.down (fun j => heckeUnit (n := n) v (p + j)) k).val g) =
      ((v : K) ^ 2) ^ k * evalRho v g by
      rw [map_smul, (evalRho_chain hv (by rw [Finset.mem_range] at hk; omega) g).1, smul_eq_mul,
        Units.val_pow_eq_pow_val]
      ring,
    ← Finset.sum_mul, ← mul_assoc, mul_neg_geom_sum]

/-- An operator that commutes with the `T` keeps its eigenvectors under the symmetrisation. -/
theorem symmetrizeFrom_eigen (L : Module.End K (Laurent K n))
    (hL : ∀ i, p ≤ i → i < n → ∀ x, L ((heckeUnit (n := n) v i).val x) =
      (heckeUnit (n := n) v i).val (L x))
    {g : Laurent K n} {κ : K} (hg : L g = κ • g) :
    L (symmetrizeFrom v p n g) = κ • symmetrizeFrom v p n g := by
  have hd : ∀ k, p + k ≤ n → L ((Words.down (fun j => heckeUnit (n := n) v (p + j)) k).val g) =
      κ • (Words.down (fun j => heckeUnit (n := n) v (p + j)) k).val g := fun k => by
    induction k with
    | zero => intro _; simpa [Words.down] using hg
    | succ k ih =>
      intro hk
      rw [Words.down, Units.val_mul, Module.End.mul_apply, hL _ (Nat.le_add_right p k) (by omega),
        ih (by omega), map_smul]
  rcases le_or_gt p n with hp | hp
  · rw [symmetrizeFrom_apply, map_smul, map_sum, smul_comm κ, Finset.smul_sum (r := κ)]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [map_smul, hd k (by omega), smul_comm]
  · rw [symmetrizeFrom_apply, show n - p + 1 = 1 by omega]
    simp [Words.down, hg, smul_comm κ]

/-- A symmetric function of the `Y` commutes with the `T`. -/
theorem polynomialRep_yLaurent_heckeUnit {b : Laurent K n} (hb : ∀ i, simpleSwap i b = b) {i : ℕ}
    (hi : i < n) (x : Laurent K n) :
    scaledRep n q e v (yLaurent b) ((heckeUnit v i).val x) =
      (heckeUnit v i).val (scaledRep n q e v (yLaurent b) x) := by
  simp only [← polynomialRep_tUnit_apply (q := q) (e := e), ← Module.End.mul_apply, ← map_mul]
  rw [(commute_tUnit_yLaurent_of_fixed hi (hb ⟨i, hi⟩)).eq]

end DAHA.TypeA
