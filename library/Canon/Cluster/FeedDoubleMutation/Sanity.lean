import Canon.Cluster.FeedAMutationParts
import Canon.Cluster.FeedAVariety
import Canon.Cluster.FeedDoubleMutation
import Canon.Cluster.FeedXVariety
import Canon.Cluster.SymplecticDouble
import Canon.Cluster.XMutation
import Canon.Lemmas.Cluster.ExchangeType
import Canon.Lemmas.Cluster.SymplecticDouble
import Canon.Skein.Cluster.Double.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for `Cluster.Feed.mutateDouble`

The coordinates of the mutated point are computed for the feeds of types `B₂` and `A₂`, for a
feed with zero matrix, and off the domain of the birational map.  In general: the coordinates
`B_i`, `i ≠ k`, do not change; the new coordinate `B_k'` satisfies
`B_k' * B_k * (1 + X_k) = B_k⁻ + X_k * B_k⁺`; the `X`-coordinates mutate like the coordinates
of the feed `X`-torus, `Cluster.RationalFeed.mutateX`; at a point with `B_i = A°_i / A_i` and
`X_i = ∏_j A_j ^ ε_ij`, made of two points `A`, `A°` of the feed `A`-torus, the new
`B`-coordinates are the quotients of the coordinates of the two mutated points
`Cluster.RationalFeed.mutateA`; positive points go to positive points; and the mutation for
the mutated feed in the same direction takes the mutated point back.  The map is
`Cluster.Feed.doubleMutation` for the matrix of the feed, and `ClusterAlgebra.Feed.mutateD`
for a feed of that kind with the same matrix; its `X`-coordinates are `Cluster.xMutationValue` for
the matrix of the feed, and its coordinate `B_k'` is made of the two monomials of
`Cluster.Feed.aMutationParts`.  A value for the feed of type `A₃` has both monomials different
from `1`.
-/

namespace Cluster.Feed

section General

variable {I : Type*} [Fintype I] [DecidableEq I] {K : Type*} [Field K]

/-- The coordinates `B_i` with `i ≠ k` do not change. -/
theorem mutateDouble_fst_apply_of_ne (f : Feed I) (k : I) (p : (I → K) × (I → K)) {i : I}
    (hi : i ≠ k) : (mutateDouble f k p).1 i = p.1 i := by
  simp [mutateDouble, hi]

/-- The new coordinate `X_k` is the inverse of the old one. -/
theorem mutateDouble_snd_apply_self (f : Feed I) (k : I) (p : (I → K) × (I → K)) :
    (mutateDouble f k p).2 k = (p.2 k)⁻¹ := by
  simp [mutateDouble]

/-- The relation satisfied by the new coordinate `B_k'`, where `B_k` and `1 + X_k` do not
vanish: `B_k' * B_k * (1 + X_k) = B_k⁻ + X_k * B_k⁺`. -/
theorem mutateDouble_fst_self_mul (f : Feed I) (k : I) (p : (I → K) × (I → K))
    (hB : p.1 k ≠ 0) (hX : 1 + p.2 k ≠ 0) :
    (mutateDouble f k p).1 k * p.1 k * (1 + p.2 k) =
      ∏ j, p.1 j ^ (-f.ε k j).toNat + p.2 k * ∏ j, p.1 j ^ (f.ε k j).toNat := by
  simp only [mutateDouble, if_true]
  field_simp

/-- Off the domain of the birational map, where `1 + X_k = 0`, the new coordinate `B_k'` has
the default value `0`. -/
theorem mutateDouble_fst_self_of_eq_neg_one (f : Feed I) (k : I) (p : (I → K) × (I → K))
    (hX : p.2 k = -1) : (mutateDouble f k p).1 k = 0 := by
  simp [mutateDouble, hX]

/-- The map is the mutation of the tori of the symplectic double for the matrix of the
feed. -/
theorem mutateDouble_eq_doubleMutation (f : Feed I) (k : I) (p : (I → K) × (I → K)) :
    mutateDouble f k p = doubleMutation f.ε k p := by
  refine Prod.ext (funext fun i => ?_) rfl
  by_cases hi : i = k
  · subst hi
    simp [mutateDouble, doubleMutation]
  · simp [mutateDouble, doubleMutation, hi]

/-- The `X`-coordinates mutate like the coordinates of the feed `X`-torus: the projection of
the symplectic double to the cluster `X`-variety commutes with mutations. -/
theorem mutateDouble_snd_eq_mutateX (f : Feed I) (g : RationalFeed I) (hg : g.ε = f.ε) (k : I)
    (p : (I → K) × (I → K)) : (mutateDouble f k p).2 = g.mutateX k p.2 := by
  funext i
  simp only [mutateDouble, RationalFeed.mutateX, hg]

/-- The `X`-coordinates of the mutated point are the cluster `X`-mutation of the
`X`-coordinates, for the matrix of the feed: the projection of the symplectic double to the
`X`-coordinates commutes with the mutations. -/
theorem mutateDouble_snd_eq_xMutation (f : Feed I) (k : I) (p : (I → K) × (I → K)) :
    (mutateDouble f k p).2 = Cluster.xMutationValue f.ε k p.2 :=
  rfl

/-- The new coordinate `B_k'` through the monomials `A_k⁺`, `A_k⁻` of the feed `A`-torus taken
at the `B`-coordinates: `B_k' = (B_k⁻ + X_k * B_k⁺) / (B_k * (1 + X_k))`. -/
theorem mutateDouble_fst_self_eq_aMutationParts (f : Feed I) (k : I) (p : (I → K) × (I → K)) :
    (mutateDouble f k p).1 k =
      ((aMutationParts f k p.1).1.2 + p.2 k * (aMutationParts f k p.1).1.1) /
        (p.1 k * (1 + p.2 k)) := by
  simp [mutateDouble, aMutationParts]

/-- For a feed with zero matrix the mutation in the direction `k` inverts the coordinates
`B_k` and `X_k` and keeps the others, where `1 + X_k` is not zero. -/
theorem mutateDouble_of_ε_eq_zero (f : Feed I) (hf : f.ε = 0) (k : I) (p : (I → K) × (I → K))
    (h1 : 1 + p.2 k ≠ 0) :
    mutateDouble f k p = (Function.update p.1 k (p.1 k)⁻¹, Function.update p.2 k (p.2 k)⁻¹) := by
  rw [mutateDouble_eq_doubleMutation, hf, doubleMutation_zero k p h1]

/-- The mutation is an involution.  Let `f'` be the feed obtained from `f` by the mutation in
the direction `k`, its index set being identified with `I`: its matrix has the entries
`-ε i j` if `i = k` or `j = k`, and otherwise `ε i j + |ε i k| * ε k j` if `ε i k * ε k j > 0`
and `ε i j` if not.  Then the mutation for `f'` in the direction `k` takes the mutated point
back, if the coordinates `B_k` and `X_k`, the number `1 + X_k` and the numerator of the new
coordinate `B_k'` are not zero. -/
theorem mutateDouble_mutateDouble (f f' : Feed I) (k : I)
    (hf' : ∀ i j, f'.ε i j =
      if i = k ∨ j = k then -f.ε i j
      else if 0 < f.ε i k * f.ε k j then f.ε i j + |f.ε i k| * f.ε k j else f.ε i j)
    (p : (I → K) × (I → K)) (hB : p.1 k ≠ 0) (hX : p.2 k ≠ 0) (hX1 : 1 + p.2 k ≠ 0)
    (hN : ∏ j, p.1 j ^ (-f.ε k j).toNat + p.2 k * ∏ j, p.1 j ^ (f.ε k j).toNat ≠ 0) :
    mutateDouble f' k (mutateDouble f k p) = p := by
  have hdiag : f.ε k k = 0 := by
    have h := f.skew k k
    have hd : (f.d k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (f.d_pos k).ne'
    have h2 : (f.ε k k : ℚ) / f.d k = 0 := by linarith
    rcases div_eq_zero_iff.mp h2 with h3 | h3
    · exact_mod_cast h3
    · exact absurd h3 hd
  have hε : f'.ε = matrixMutation id f.ε k := by
    ext i j
    rw [hf' i j]
    by_cases h : i = k ∨ j = k
    · rw [if_pos h, matrixMutation_of_eq id f.ε k i j h]
    · rw [if_neg h]
      rw [not_or] at h
      rw [matrixMutation_of_ne id f.ε k i j h.1 h.2, id]
      rcases le_total 0 (f.ε i k) with ha | ha <;> rcases le_total 0 (f.ε k j) with hb | hb
      · rw [max_eq_left ha, max_eq_right (neg_nonpos.mpr hb), abs_of_nonneg ha]
        split_ifs with h0
        · ring
        · have h1 : f.ε i k * f.ε k j = 0 := le_antisymm (not_lt.mp h0) (mul_nonneg ha hb)
          linarith
      · rw [max_eq_left ha, max_eq_left (neg_nonneg.mpr hb), abs_of_nonneg ha]
        have h0 : ¬ 0 < f.ε i k * f.ε k j :=
          not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos ha hb)
        rw [if_neg h0]
        ring
      · rw [max_eq_right ha, max_eq_right (neg_nonpos.mpr hb), abs_of_nonpos ha]
        have h0 : ¬ 0 < f.ε i k * f.ε k j :=
          not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg ha hb)
        rw [if_neg h0]
        ring
      · rw [max_eq_right ha, max_eq_left (neg_nonneg.mpr hb), abs_of_nonpos ha]
        split_ifs with h0
        · ring
        · have h1 : f.ε i k * f.ε k j = 0 :=
            le_antisymm (not_lt.mp h0) (mul_nonneg_of_nonpos_of_nonpos ha hb)
          linarith
  rw [mutateDouble_eq_doubleMutation, mutateDouble_eq_doubleMutation, hε]
  exact doubleMutation_doubleMutation f.ε k hdiag p hB hX hX1 hN

/-- Compatibility with the mutation of the feed `A`-torus.  Take two points `A` and `A°` of
the feed `A`-torus and the point of the torus of the symplectic double with the coordinates
`B_i = A°_i / A_i` and `X_i = ∏_j A_j ^ ε_ij`.  The `B`-coordinates of its image are the
quotients of the coordinates of the images of `A°` and `A` under the mutation of the feed
`A`-torus, where `A_k⁺ + A_k⁻` does not vanish. -/
theorem mutateDouble_fst_div (f : Feed I) (g : RationalFeed I) (hg : g.ε = f.ε) (k : I)
    (a a' : I → K) (ha : ∀ j, a j ≠ 0) (ha' : ∀ j, a' j ≠ 0)
    (h : ∏ j, a j ^ (f.ε k j).toNat + ∏ j, a j ^ (-f.ε k j).toNat ≠ 0) :
    (mutateDouble f k (fun i => a' i / a i, fun i => ∏ j, a j ^ f.ε i j)).1 =
      fun i => g.mutateA k a' i / g.mutateA k a i := by
  have hP : ∏ j, a j ^ (f.ε k j).toNat ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (ha j)
  have hM : ∏ j, a j ^ (-f.ε k j).toNat ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (ha j)
  have hX : ∏ j, a j ^ f.ε k j =
      (∏ j, a j ^ (f.ε k j).toNat) / ∏ j, a j ^ (-f.ε k j).toNat := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rcases le_total 0 (f.ε k j) with h0 | h0
    · have h1 : (-f.ε k j).toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
      rw [h1, pow_zero, div_one, ← zpow_natCast, Int.toNat_of_nonneg h0]
    · have h1 : (f.ε k j).toNat = 0 := Int.toNat_eq_zero.mpr h0
      rw [h1, pow_zero, one_div, ← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg,
        inv_inv]
  have hq : ∀ e : I → ℕ, ∏ j, (a' j / a j) ^ e j = (∏ j, a' j ^ e j) / ∏ j, a j ^ e j :=
    fun e => by
      rw [← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun j _ => div_pow _ _ _
  have key : ∀ P M P' M' x x' : K, P ≠ 0 → M ≠ 0 → x ≠ 0 → x' ≠ 0 → P + M ≠ 0 →
      (M' / M + P / M * (P' / P)) / (x' / x * (1 + P / M)) =
        x'⁻¹ * (P' + M') / (x⁻¹ * (P + M)) := by
    intro P M P' M' x x' hP hM hx hx' hPM
    have h1 : 1 + P / M = (P + M) / M := by
      field_simp
      ring
    rw [h1]
    field_simp
    ring
  funext i
  by_cases hi : i = k
  · subst hi
    simp only [mutateDouble, if_true, RationalFeed.mutateA, Function.update_self, hg,
      finprod_eq_prod_of_fintype]
    rw [hq, hq, hX]
    exact key _ _ _ _ _ _ hP hM (ha i) (ha' i) h
  · simp [mutateDouble, RationalFeed.mutateA, hi]

end General

section Positive

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The mutation is defined at every point with positive real coordinates and carries it to a
point with positive coordinates. -/
theorem mutateDouble_pos (f : Feed I) (k : I) {p : (I → ℝ) × (I → ℝ)} (hB : ∀ i, 0 < p.1 i)
    (hX : ∀ i, 0 < p.2 i) :
    (∀ i, 0 < (mutateDouble f k p).1 i) ∧ ∀ i, 0 < (mutateDouble f k p).2 i := by
  rw [mutateDouble_eq_doubleMutation]
  exact doubleMutation_pos f.ε k hB hX

end Positive

/-- The map is the mutation of the symplectic double in coordinates of a feed with integer
multipliers and the same matrix. -/
theorem mutateDouble_eq_mutateD {J : Type} [Fintype J] [DecidableEq J] {K : Type*} [Field K]
    (f : Feed J) (i : ClusterAlgebra.Feed J) (hi : i.ε = f.ε) (k : J) (p : (J → K) × (J → K)) :
    mutateDouble f k p = i.mutateD k p := by
  rw [mutateDouble_eq_doubleMutation, ← hi]
  rfl

/-- For the feed of type `B₂`, with the matrix of rows `0, 2` and `-1, 0`, in the direction `0`
at the point `B = (2, 3)`, `X = (5, 7)`: `B_0⁺ = 3² = 9` and `B_0⁻ = 1`, so that
`B_0' = (1 + 5 * 9) / (2 * 6) = 23 / 6`, and `X_1' = 7 * (1 + 5) = 42`. -/
theorem mutateDouble_b2_zero : ∀ f : Feed (Fin 2), f.ε = !![0, 2; -1, 0] →
    mutateDouble f 0 ((![2, 3], ![5, 7]) : (Fin 2 → ℚ) × (Fin 2 → ℚ)) =
      (![23 / 6, 3], ![1 / 5, 42]) := by
  intro f hf
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i <;> simp [mutateDouble, hf, Fin.prod_univ_two]
    norm_num
  · fin_cases i <;> simp [mutateDouble, hf]
    norm_num

/-- For the feed of type `B₂` in the direction `1` at the point `B = (2, 3)`, `X = (5, 7)`:
`B_1⁺ = 1` and `B_1⁻ = 2`, so that `B_1' = (2 + 7) / (3 * 8) = 3 / 8`, and
`X_0' = 5 * (1 + 1 / 7)⁻² = 245 / 64`. -/
theorem mutateDouble_b2_one : ∀ f : Feed (Fin 2), f.ε = !![0, 2; -1, 0] →
    mutateDouble f 1 ((![2, 3], ![5, 7]) : (Fin 2 → ℚ) × (Fin 2 → ℚ)) =
      (![2, 3 / 8], ![245 / 64, 1 / 7]) := by
  intro f hf
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i <;> simp [mutateDouble, hf, Fin.prod_univ_two]
    norm_num
  · fin_cases i <;> simp [mutateDouble, hf, show Int.sign 2 = 1 from rfl]
    norm_num

/-- For the feed of type `A₃`, with the matrix of rows `0, 1, 0`, `-1, 0, 1` and `0, -1, 0`, in
the direction `1` at the point `B = (2, 3, 5)`, `X = (7, 11, 13)`: `B_1⁺ = 5` and `B_1⁻ = 2`,
so that `B_1' = (2 + 11 * 5) / (3 * 12) = 19 / 12`, and `X_0' = 7 * (1 + 1 / 11)⁻¹ = 77 / 12`,
`X_2' = 13 * (1 + 11) = 156`. -/
theorem mutateDouble_a3_one : ∀ f : Feed (Fin 3), f.ε = !![0, 1, 0; -1, 0, 1; 0, -1, 0] →
    mutateDouble f 1 ((![2, 3, 5], ![7, 11, 13]) : (Fin 3 → ℚ) × (Fin 3 → ℚ)) =
      (![2, 19 / 12, 5], ![77 / 12, 1 / 11, 156]) := by
  intro f hf
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i <;> simp [mutateDouble, hf, Fin.prod_univ_three]
    norm_num
  · fin_cases i <;> simp [mutateDouble, hf]
    all_goals norm_num

/-- For the feed of type `A₂`, with the matrix of rows `0, 1` and `-1, 0`, in the direction
`0`: `B_0' = (1 + X_0 * B_1) / (B_0 * (1 + X_0))`, `B_1' = B_1`, `X_0' = X_0⁻¹` and
`X_1' = X_1 * (1 + X_0)`. -/
theorem mutateDouble_a2_zero {K : Type*} [Field K] : ∀ f : Feed (Fin 2),
    f.ε = !![0, 1; -1, 0] → ∀ p : (Fin 2 → K) × (Fin 2 → K),
      mutateDouble f 0 p =
        (![(1 + p.2 0 * p.1 1) / (p.1 0 * (1 + p.2 0)), p.1 1],
          ![(p.2 0)⁻¹, p.2 1 * (1 + p.2 0)]) := by
  intro f hf p
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i <;> simp [mutateDouble, hf, Fin.prod_univ_two]
  · fin_cases i <;> simp [mutateDouble, hf]

end Cluster.Feed
