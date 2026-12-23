import Canon.Lemmas.Cluster.SeedTorusPositive
import Canon.Lemmas.Cluster.CoordinateSeedFloor

/-!
# The mutation of seed `X`-tori is a positive birational isomorphism of the split torus

The formula of the mutation of seed `X`-tori in the direction `k` sends the coordinate `X_k` to
`X_k⁻¹` and, with `n_i` the integer part of `ε_ik`, the coordinate `X_i` for `i ≠ k` to
`X_i * (1 + X_k ^ (-sgn n_i)) ^ (-n_i) = X_i * X_k ^ max n_i 0 * (1 + X_k) ^ (-n_i)`.  So it is
the monomial isomorphism of the involution `v ↦ v + (-2 v_k + ∑ i, max n_i 0 * v_i) e_k` of the
lattice `ℤ^I`, followed by the multiplication of the character of `v` by the power of `1 + X_k`
with the exponent `-∑ i, n_i * v_i`.
-/

noncomputable section

open AlgebraicGeometry

namespace Cluster

namespace CoordinateSeed

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The formula of the mutation of seed `X`-tori in the direction `k` is the pullback of the
coordinates along a positive birational isomorphism of the split torus. -/
theorem exists_positiveBirationalIso_xMutation (s : CoordinateSeed I) (k : I) :
    ∃ E : PositiveBirationalIso (positiveTorus I) (positiveTorus I), ∀ i : I,
      E.pullback (rationalCoordinate i) =
        IsSeedTorusMap.xMutation s k rationalCoordinate i := by
  -- the positive parts of the integers `n_i = ⌊ε_ik⌋`
  set c : I → ℤ := fun i => max ⌊s.ε i k⌋ 0 with hc
  have hck : c k = 0 := by simp [hc, floor_ε_self]
  -- the involution of the lattice
  let f : (I → ℤ) → I → ℤ := fun v j => if j = k then -v k + ∑ i, c i * v i else v j
  have hsum : ∀ v : I → ℤ, ∑ i, c i * f v i = ∑ i, c i * v i := by
    intro v
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i = k
    · rw [hi, hck, zero_mul, zero_mul]
    · show c i * (if i = k then _ else v i) = _
      rw [if_neg hi]
  have hinv : ∀ v, f (f v) = v := by
    intro v
    funext j
    by_cases hj : j = k
    · show (if j = k then -f v k + ∑ i, c i * f v i else f v j) = v j
      rw [if_pos hj, hsum, hj]
      show -(if k = k then -v k + ∑ i, c i * v i else v k) + ∑ i, c i * v i = v k
      rw [if_pos rfl]
      ring
    · show (if j = k then _ else f v j) = v j
      rw [if_neg hj]
      show (if j = k then _ else v j) = v j
      rw [if_neg hj]
  let e : (I → ℤ) ≃+ (I → ℤ) :=
    { toFun := f
      invFun := f
      left_inv := hinv
      right_inv := hinv
      map_add' := fun v w => by
        funext j
        by_cases hj : j = k
        · show (if j = k then -(v + w) k + ∑ i, c i * (v + w) i else (v + w) j) =
            (if j = k then -v k + ∑ i, c i * v i else v j) +
              (if j = k then -w k + ∑ i, c i * w i else w j)
          rw [if_pos hj, if_pos hj, if_pos hj]
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          ring
        · show (if j = k then _ else (v + w) j) =
            (if j = k then _ else v j) + (if j = k then _ else w j)
          rw [if_neg hj, if_neg hj, if_neg hj]
          rfl }
  have he : ∀ v j, e v j = if j = k then -v k + ∑ i, c i * v i else v j := fun _ _ => rfl
  -- the exponent of the binomial
  let n : (I → ℤ) →+ ℤ :=
    { toFun := fun v => -∑ i, ⌊s.ε i k⌋ * v i
      map_zero' := by simp
      map_add' := fun v w => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        ring }
  have hn : ∀ v, n v = -∑ i, ⌊s.ε i k⌋ * v i := fun _ => rfl
  have hnm : n (Pi.single k 1) = 0 := by
    rw [hn]
    simp [Pi.single_apply, floor_ε_self]
  obtain ⟨E, hE⟩ := exists_positiveBirationalIso_monomial_mul e (Pi.single k 1) n hnm
  refine ⟨E, fun i => ?_⟩
  have hXk : rationalCoordinate k ≠ 0 := rationalMonomial_ne_zero (Pi.single k 1)
  show E.pullback (rationalMonomial (Pi.single i 1)) = _
  rw [hE]
  unfold IsSeedTorusMap.xMutation
  by_cases hi : i = k
  · -- the coordinate of the direction is inverted
    rw [if_pos hi, hi]
    have h1 : e (Pi.single k 1) = -Pi.single k 1 := by
      funext j
      rw [he]
      by_cases hj : j = k
      · rw [if_pos hj, hj]
        simp [Pi.single_apply, hck]
      · rw [if_neg hj]
        simp [hj]
    have h2 : n (-Pi.single k 1) = 0 := by rw [map_neg, hnm, neg_zero]
    rw [h1, h2, zpow_zero, mul_one, rationalMonomial_neg]
    rfl
  · -- the other coordinates
    rw [if_neg hi]
    have h1 : e (Pi.single i 1) = Pi.single i 1 + c i • Pi.single k 1 := by
      funext j
      rw [he]
      by_cases hj : j = k
      · rw [if_pos hj, hj]
        simp [Pi.single_apply, Ne.symm hi]
      · rw [if_neg hj]
        simp [Pi.single_apply, hj]
    have h2 : n (Pi.single i 1 + c i • Pi.single k 1) = -⌊s.ε i k⌋ := by
      rw [map_add, map_zsmul, hnm, smul_zero, add_zero, hn]
      simp [Pi.single_apply]
    rw [h1, h2, rationalMonomial_add, rationalMonomial_zsmul, mul_assoc]
    show rationalCoordinate i * (rationalCoordinate k ^ c i *
      (1 + rationalCoordinate k) ^ (-⌊s.ε i k⌋)) = _
    congr 1
    rcases lt_trichotomy ⌊s.ε i k⌋ 0 with hneg | hzero | hpos
    · have hci : c i = 0 := max_eq_right hneg.le
      rw [hci, zpow_zero, one_mul, Int.sign_eq_neg_one_of_neg hneg, neg_neg, zpow_one]
    · have hci : c i = 0 := by rw [hc]; simp [hzero]
      rw [hci, hzero, neg_zero, zpow_zero, zpow_zero, zpow_zero, mul_one]
    · have hci : c i = ⌊s.ε i k⌋ := max_eq_left hpos.le
      have h3 : 1 + rationalCoordinate k ^ (-(1 : ℤ)) =
          (1 + rationalCoordinate k) * (rationalCoordinate k)⁻¹ := by
        rw [zpow_neg, zpow_one, add_mul, one_mul, mul_inv_cancel₀ hXk, add_comm]
      rw [hci, Int.sign_eq_one_of_pos hpos, h3, mul_zpow, inv_zpow, zpow_neg, zpow_neg, inv_inv,
        mul_comm]

end CoordinateSeed

end Cluster
