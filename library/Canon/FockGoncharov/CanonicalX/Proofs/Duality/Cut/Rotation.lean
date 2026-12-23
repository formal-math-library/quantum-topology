import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Valuation.Face

/-!
# A positive rotation at a class of value zero

At a flip where the shear of `v` vanishes, an exponent of largest weight at `v` with a negative
entry at the flipped edge lies on a line of such exponents at least as long as this entry,
because its component is divisible by that power of the binomial of the flip. Hence, when a class
`d` has no positive value on the top face and a neighbouring class has a positive value or such
an entry exists, one of the two classes obtained from `d` by a rotation has a positive value.

## Main results

* `exists_mem_support_aFlip_span`: the line of an exponent with a negative entry.
* `exists_pos_rotation`: one of the two rotated classes has a positive value.
-/

namespace ConjectureProofs.FGDuality

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*} [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E)
  {K : Type*} [Field K] {x : E → K} {P Q : LPoly E}

/-- An exponent with a negative entry at the flipped edge lies on a line of exponents of the
support that is at least as long as this entry. -/
theorem exists_mem_support_aFlip_span (hx : AlgebraicIndependent ℤ x) {k : E}
    (hy : AlgebraicIndependent ℤ (aFlip Γ k x)) (h : evalLP (aFlip Γ k x) Q = evalLP x P)
    (hk : ¬ Γ.IsLoop k) (hd : afterEnds Γ k ≠ beforeEnds Γ k) {m : E → ℤ}
    (hm : m ∈ P.coeff.support) (hneg : m k < 0) :
    ∃ i j : ℕ, - m k ≤ i + j ∧ m + i • (afterEnds Γ k - beforeEnds Γ k) ∈ P.coeff.support ∧
      m - j • (afterEnds Γ k - beforeEnds Γ k) ∈ P.coeff.support := by
  classical
  set δ := afterEnds Γ k - beforeEnds Γ k with hδ
  have hne : δ ≠ 0 := sub_ne_zero.2 hd
  have hδk : δ k = 0 := by simp [hδ, afterEnds_self Γ k hk, beforeEnds_self Γ k hk]
  obtain ⟨i, hi, hmax⟩ := (Set.Finite.preimage (injective_nsmul m hne).injOn
    P.coeff.support.finite_toSet).exists_maximal ⟨0, by simpa using hm⟩
  have htop : ∀ j : ℕ, 0 < j → P.coeff (m + i • δ + j • δ) = 0 := fun j hj => by
    rw [add_assoc, ← add_nsmul]
    by_contra hc
    have := hmax (Finsupp.mem_support_iff.2 hc) (by omega)
    omega
  have hn := coeff_aFlip_of_above Γ k hx hy h hk htop
  obtain ⟨j, hj⟩ := exists_mem_support_aFlip_below Γ k hx h hk
    (Finsupp.mem_support_iff.2 (hn ▸ Finsupp.mem_support_iff.1 hi))
  have hk0 : (m + i • δ) k = m k := by simp [hδk]
  obtain ⟨c, hc⟩ : ∃ c : ℕ, m k = -(c : ℤ) := ⟨(-m k).toNat, by omega⟩
  have he : Function.update (Function.update (m + i • δ) k (-(m + i • δ) k) +
        (m + i • δ) k • afterEnds Γ k) k (-(Function.update (m + i • δ) k (-(m + i • δ) k) +
        (m + i • δ) k • afterEnds Γ k) k) +
      (Function.update (m + i • δ) k (-(m + i • δ) k) +
        (m + i • δ) k • afterEnds Γ k) k • beforeEnds Γ k = m + i • δ - c • δ := by
    funext e
    by_cases hek : e = k
    · subst hek
      simp [afterEnds_self Γ e hk, beforeEnds_self Γ e hk, hδk]
    · simp [hek, afterEnds_self Γ k hk, beforeEnds_self Γ k hk, hc, hδ]
      ring
  rw [he] at hj
  have hsub : m + i • δ - c • δ - j • δ = m + ((i : ℤ) - (c + j)) • δ := by
    rw [sub_smul, add_smul, natCast_zsmul, natCast_zsmul, natCast_zsmul]
    abel
  rw [hsub] at hj
  rcases le_total (c + j) i with hle | hle
  · refine ⟨i, 0, ?_, hi, by simpa using hm⟩
    omega
  · refine ⟨i, c + j - i, by omega, hi, ?_⟩
    rw [sub_eq_add_neg, ← natCast_zsmul, ← neg_smul]
    convert hj using 3
    omega

/-- The exponents of largest weight at a point with shear zero at the flipped edge: the line of
one with a negative entry stays among them. -/
theorem exists_topWeight_span (hx : AlgebraicIndependent ℤ x) {k : E}
    (hy : AlgebraicIndependent ℤ (aFlip Γ k x)) (h : evalLP (aFlip Γ k x) Q = evalLP x P)
    (hk : ¬ Γ.IsLoop k) (hd : afterEnds Γ k ≠ beforeEnds Γ k) {v m : E → ℤ} {t : ℤ}
    (hv : shear Γ v k = 0) (hm : m ∈ P.coeff.support) (hmt : pairing v m = t) (hneg : m k < 0) :
    ∃ i j : ℕ, - m k ≤ i + j ∧
      (m + i • (afterEnds Γ k - beforeEnds Γ k) ∈ P.coeff.support ∧
        pairing v (m + i • (afterEnds Γ k - beforeEnds Γ k)) = t) ∧
      (m - j • (afterEnds Γ k - beforeEnds Γ k) ∈ P.coeff.support ∧
        pairing v (m - j • (afterEnds Γ k - beforeEnds Γ k)) = t) := by
  obtain ⟨i, j, hij, hi, hj⟩ := exists_mem_support_aFlip_span Γ hx hy h hk hd hm hneg
  refine ⟨i, j, hij, ⟨hi, ?_⟩, hj, ?_⟩
  · rw [← natCast_zsmul, pairing_add_right, pairing_smul_right, pairing_sub_right,
      ← shear_eq_pairing, hv, hmt, mul_zero, add_zero]
  · rw [← natCast_zsmul, pairing_sub_right, pairing_smul_right, pairing_sub_right,
      ← shear_eq_pairing, hv, hmt, mul_zero, sub_zero]

/-- **A positive rotation.** Let `k` be a child edge of the class `d`, where the shear of `d` is
`2` or `-2`, let `b` be the class of that child, `p` the class of the parent and `r`, `s` the two
rotated classes. On the exponents of largest weight at `v`, where `b` and `p` take the values
`Bv` and `Pv` and `d` none above zero, one of `r`, `s` takes a positive value as soon as `Pv` or
`Bv` is positive or an entry at `k` is negative. -/
theorem exists_pos_rotation (hx : AlgebraicIndependent ℤ x) {k : E}
    (hy : AlgebraicIndependent ℤ (aFlip Γ k x)) (h : evalLP (aFlip Γ k x) Q = evalLP x P)
    (hk : ¬ Γ.IsLoop k) {v d b p r s : E → ℤ} {t Bv Pv : ℤ}
    (hv : shear Γ v k = 0) (hdd : shear Γ d k = 2 ∨ shear Γ d k = -2)
    (hr : r = 2 • Pi.single k 1 + b + p - d) (hrs : r + s = 2 • p - d)
    (hF : ∃ m ∈ P.coeff.support, pairing v m = t)
    (hd : ∀ m ∈ P.coeff.support, pairing v m = t → pairing d m ≤ 0)
    (hb : ∀ m ∈ P.coeff.support, pairing v m = t → pairing b m = Bv)
    (hp : ∀ m ∈ P.coeff.support, pairing v m = t → pairing p m = Pv)
    (hB : 0 ≤ Bv) (hP : 0 ≤ Pv)
    (hpos : 0 < Pv ∨ 0 < Bv ∨ ∃ m ∈ P.coeff.support, pairing v m = t ∧ m k < 0) :
    ∃ m ∈ P.coeff.support, pairing v m = t ∧ (0 < pairing r m ∨ 0 < pairing s m) := by
  have hrv : ∀ m, pairing r m = 2 * m k + pairing b m + pairing p m - pairing d m := fun m => by
    rw [hr, pairing_comm, pairing_sub_right, pairing_add_right, pairing_add_right, pairing_comm b,
      pairing_comm p, pairing_comm d, ← natCast_zsmul (Pi.single k 1 : E → ℤ),
      pairing_smul_right, pairing_single]
    ring
  have hsv : ∀ m, pairing r m + pairing s m = 2 * pairing p m - pairing d m := fun m => by
    rw [← pairing_add_left, hrs, pairing_comm, pairing_sub_right, ← natCast_zsmul,
      pairing_smul_right, pairing_comm p, pairing_comm d]
    ring
  by_cases hneg : ∃ m ∈ P.coeff.support, pairing v m = t ∧ m k < 0
  swap
  · push Not at hneg
    obtain ⟨m, hm, hmt⟩ := hF
    have h0 := hneg m hm hmt
    have h1 := hd m hm hmt
    refine ⟨m, hm, hmt, ?_⟩
    rcases hpos with hpos | hpos | ⟨m', hm', hmt', hlt⟩
    · have := hsv m
      rw [hp m hm hmt] at this
      omega
    · left
      rw [hrv, hb m hm hmt, hp m hm hmt]
      omega
    · exact absurd hlt (by have := hneg m' hm' hmt'; omega)
  obtain ⟨m, hm, hmt, hlt⟩ := hneg
  have hne : afterEnds Γ k ≠ beforeEnds Γ k := fun he => by
    rw [shear_eq_pairing, he, sub_self] at hdd
    omega
  obtain ⟨i, j, hij, ⟨hi, hit⟩, hj, hjt⟩ := exists_topWeight_span Γ hx hy h hk hne hv hm hmt hlt
  set δ := afterEnds Γ k - beforeEnds Γ k with hδ
  have hdδ : pairing d δ = shear Γ d k := by rw [hδ, pairing_sub_right, ← shear_eq_pairing]
  have hδk : δ k = 0 := by simp [hδ, afterEnds_self Γ k hk, beforeEnds_self Γ k hk]
  -- the ends of the line with the larger and with the smaller value of `d`
  obtain ⟨u, l, a, c, hac, ⟨hu, hut, huk, hud⟩, hl, hlt', hlk, hld⟩ :
      ∃ (u l : E → ℤ) (a c : ℕ), - m k ≤ a + c ∧
        (u ∈ P.coeff.support ∧ pairing v u = t ∧ u k = m k ∧
          pairing d u = pairing d m + 2 * a) ∧
        l ∈ P.coeff.support ∧ pairing v l = t ∧ l k = m k ∧
          pairing d l = pairing d m - 2 * c := by
    have hki : (m + i • δ) k = m k := by simp [hδk]
    have hkj : (m - j • δ) k = m k := by simp [hδk]
    have hi' : pairing d (m + i • δ) = pairing d m + i * shear Γ d k := by
      rw [← natCast_zsmul, pairing_add_right, pairing_smul_right, hdδ]
    have hj' : pairing d (m - j • δ) = pairing d m - j * shear Γ d k := by
      rw [← natCast_zsmul, pairing_sub_right, pairing_smul_right, hdδ]
    rcases hdd with hs | hs
    · exact ⟨_, _, i, j, hij, ⟨hi, hit, hki, by rw [hi', hs]; ring⟩, hj, hjt, hkj,
        by rw [hj', hs]; ring⟩
    · exact ⟨_, _, j, i, by omega, ⟨hj, hjt, hkj, by rw [hj', hs]; ring⟩, hi, hit, hki,
        by rw [hi', hs]; ring⟩
  have htop := hd u hu hut
  rcases hB.eq_or_lt with hB0 | hB0
  · refine ⟨u, hu, hut, Or.inr ?_⟩
    have e1 := hrv u
    have e2 := hsv u
    rw [hb _ hu hut, hp _ hu hut, huk] at e1
    rw [hp _ hu hut] at e2
    omega
  · refine ⟨l, hl, hlt', Or.inl ?_⟩
    rw [hrv, hb _ hl hlt', hp _ hl hlt', hlk, hld]
    omega

end ConjectureProofs.FGDuality
