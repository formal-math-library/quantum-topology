import Canon.CobordismSingularities.Structured.Proofs.Smoothing.StandardSequences
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Spare coordinates for the doubles of the strata of the fibres

Beyond a bound and off the slots of a bordism there is room for a second copy of every body
coordinate and for one more coordinate for every radial one, each in the coordinates of the same
strata.  In the latter goes a function of the radial coordinate which vanishes within a width and
outside it gives back the absolute value.  So a point of a double with the copy and these
functions, and with its radial coordinates known within the width and their signs known outside
it, is determined.

## Main definitions

* `CobordismSingularities.StrataSmoothing.spareSlot`: the spare coordinates.
* `CobordismSingularities.StrataSmoothing.spareSeq`: what goes there.
-/

open Set HigherBord
open scoped ContDiff

namespace CobordismSingularities.StrataSmoothing

variable {k N : ℕ}

/-- A smooth even function which is zero within the width `c` and increasing outside it. -/
noncomputable def beyond (c r : ℝ) : ℝ :=
  expNegInvGlue (r ^ 2 - c ^ 2)

/-- The function is smooth. -/
theorem contDiff_beyond (c : ℝ) : ContDiff ℝ ∞ (beyond c) :=
  expNegInvGlue.contDiff.comp ((contDiff_id.pow 2).sub contDiff_const)

/-- The function vanishes within the width. -/
theorem beyond_eq_zero {c r : ℝ} (h : |r| ≤ c) : beyond c r = 0 :=
  expNegInvGlue.zero_of_nonpos (sub_nonpos.2 (by nlinarith [sq_abs r, abs_nonneg r]))

/-- The function is even. -/
theorem beyond_neg (c r : ℝ) : beyond c (-r) = beyond c r := by
  simp [beyond]

/-- The values are between zero and one. -/
theorem abs_beyond_le (c r : ℝ) : |beyond c r| ≤ 1 := by
  rw [beyond, abs_of_nonneg (expNegInvGlue.nonneg _)]
  unfold expNegInvGlue
  split_ifs with h
  · exact zero_le_one
  · rw [Real.exp_le_one_iff, neg_nonpos, inv_nonneg]
    exact (not_le.1 h).le

/-- Outside the width the function determines the absolute value. -/
theorem abs_eq_of_beyond_eq {c r r' : ℝ} (hc : 0 ≤ c) (hr : c < |r|)
    (h : beyond c r = beyond c r') : |r| = |r'| := by
  have h1 : 0 < r ^ 2 - c ^ 2 := sub_pos.2 (by nlinarith [sq_abs r, abs_nonneg r])
  have h2 : 0 < beyond c r' := h ▸ expNegInvGlue.pos_of_pos h1
  have h2' : 0 < r' ^ 2 - c ^ 2 := by
    by_contra h3
    exact h2.ne' (expNegInvGlue.zero_of_nonpos (not_lt.1 h3))
  simp only [beyond, expNegInvGlue, h1.not_ge, h2'.not_ge, if_false, Real.exp_eq_exp, neg_inj,
    inv_inj] at h
  exact (sq_eq_sq_iff_abs_eq_abs r r').1 (by linarith)

/-- Outside the width the derivative of the function is not zero. -/
theorem fderiv_beyond_eq_zero {c r v : ℝ} (hc : 0 ≤ c) (hr : c < |r|)
    (h : fderiv ℝ (beyond c) r v = 0) : v = 0 := by
  have h1 : 0 < r ^ 2 - c ^ 2 := sub_pos.2 (by nlinarith [sq_abs r, abs_nonneg r])
  have hne : r ≠ 0 := fun h0 ↦ by
    rw [h0, abs_zero] at hr
    exact absurd hr hc.not_gt
  have hd : HasDerivAt (fun t ↦ Real.exp (-(t ^ 2 - c ^ 2)⁻¹))
      (Real.exp (-(r ^ 2 - c ^ 2)⁻¹) * -(-(2 * r ^ (2 - 1)) / (r ^ 2 - c ^ 2) ^ 2)) r :=
    ((((hasDerivAt_pow 2 r).sub_const (c ^ 2)).inv h1.ne').neg).exp
  have hev : (fun t ↦ Real.exp (-(t ^ 2 - c ^ 2)⁻¹)) =ᶠ[nhds r] beyond c := by
    filter_upwards [(isOpen_lt continuous_const
      (((continuous_pow 2).sub continuous_const) : Continuous fun t : ℝ ↦ t ^ 2 - c ^ 2)).mem_nhds
        h1] with t ht
    have ht' : 0 < t ^ 2 - c ^ 2 := ht
    simp [beyond, expNegInvGlue, ht'.not_ge]
  rw [((hd.congr_of_eventuallyEq hev.symm).hasFDerivAt).fderiv] at h
  refine (smul_eq_zero.1 h).resolve_right ?_
  simp only [Nat.add_one_sub_one, pow_one, neg_div, neg_neg]
  positivity

/-- The codimension up to which the body coordinate `q` is kept, if at most `k`. -/
def bodyLevel (k q : ℕ) : ℕ :=
  min k (padicValNat 2 (q + 1))

/-- The strata which use a body coordinate. -/
theorem add_mem_stratumCoords_iff {j q : ℕ} (hj : j ≤ k) :
    k + q ∈ stratumCoords k j ↔ j ≤ bodyLevel k q := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [bodyLevel, le_min_iff, and_iff_right hj]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inr ⟨Nat.le_add_right _ _, ?_⟩⟩
  · rcases h with h | ⟨-, h⟩
    · omega
    · rw [Nat.add_sub_cancel_left] at h
      exact (padicValNat_dvd_iff_le (Nat.succ_ne_zero q)).1 h
  · rw [Nat.add_sub_cancel_left]
    exact (padicValNat_dvd_iff_le (Nat.succ_ne_zero q)).2 h

/-- The body coordinate beyond `N` with `2`-adic level `v`, the `a`-th one. -/
def levelSlot (k N v a : ℕ) : ℕ :=
  k + (2 ^ v * (2 * (N + a) + 1) - 1)

/-- The body coordinate of a slot, plus one. -/
theorem levelSlot_sub_add_one (v a : ℕ) :
    levelSlot k N v a - k + 1 = 2 ^ v * (2 * (N + a) + 1) := by
  have : 0 < 2 ^ v * (2 * (N + a) + 1) := by positivity
  simp only [levelSlot]
  omega

/-- The level of a slot is its `2`-adic valuation. -/
theorem padicValNat_levelSlot (v a : ℕ) : padicValNat 2 (levelSlot k N v a - k + 1) = v := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [levelSlot_sub_add_one, padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by omega), add_zero]

/-- The spare coordinates: a copy of each body coordinate and one for each radial one. -/
def spareSlot (k N : ℕ) : ℕ ⊕ Fin k → ℕ
  | .inl q => levelSlot k N (bodyLevel k q) (2 * q)
  | .inr i => levelSlot k N i (2 * i + 1)

/-- The codimension up to which a spare coordinate is kept. -/
def spareLevel (k : ℕ) : ℕ ⊕ Fin k → ℕ
  | .inl q => bodyLevel k q
  | .inr i => i

/-- The spare coordinates are different. -/
theorem spareSlot_injective (k N : ℕ) : Function.Injective (spareSlot k N) := by
  have key : ∀ v w a b, levelSlot k N v a = levelSlot k N w b → a = b := fun v w a b h ↦ by
    have hv := padicValNat_levelSlot (k := k) (N := N) v a
    rw [h, padicValNat_levelSlot] at hv
    have he := levelSlot_sub_add_one (k := k) (N := N) v a
    rw [h, levelSlot_sub_add_one, ← hv] at he
    have := Nat.eq_of_mul_eq_mul_left (by positivity) he
    omega
  rintro (p | p) (q | q) h <;> have := key _ _ _ _ h
  · exact congrArg _ (by omega)
  · omega
  · omega
  · exact congrArg _ (Fin.ext (by omega))

/-- The strata which use a spare coordinate. -/
theorem spareSlot_mem_stratumCoords_iff {j : ℕ} (hj : j ≤ k) (t : ℕ ⊕ Fin k) :
    spareSlot k N t ∈ stratumCoords k j ↔ j ≤ spareLevel k t := by
  have hform : ∀ v a, v ≤ k → (levelSlot k N v a ∈ stratumCoords k j ↔ j ≤ v) := fun v a hv ↦ by
    rw [show levelSlot k N v a = k + (levelSlot k N v a - k) by unfold levelSlot; omega,
      add_mem_stratumCoords_iff hj, bodyLevel, padicValNat_levelSlot, min_eq_right hv]
  rcases t with q | i
  · exact hform _ _ (min_le_left _ _)
  · exact hform _ _ i.isLt.le

/-- The spare coordinates are beyond the bound. -/
theorem le_spareSlot (t : ℕ ⊕ Fin k) : N + k ≤ spareSlot k N t := by
  have key : ∀ v a, N + k ≤ levelSlot k N v a := fun v a ↦ by
    have : 2 * (N + a) + 1 ≤ 2 ^ v * (2 * (N + a) + 1) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    unfold levelSlot
    omega
  rcases t with q | i <;> exact key _ _

/-- The spare coordinates are off the slots of a bordism. -/
theorem spareSlot_notMem_freeSlots (t : ℕ ⊕ Fin k) : spareSlot k N t ∉ freeSlots k := by
  have key : ∀ v a, v ≤ k → levelSlot k N v a ∉ freeSlots k := by
    rintro v a hv ⟨p, hp⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h1 := padicValNat_levelSlot (k := k) (N := N) v a
    rw [← hp, bodySlot_sub_add_one, padicValNat.mul (by positivity) (by omega),
      padicValNat.prime_pow] at h1
    omega
  rcases t with q | i
  · exact key _ _ (min_le_left _ _)
  · exact key _ _ i.isLt.le

/-- What goes to the spare coordinates: the body coordinates, and for each radial coordinate its
function vanishing within the width. -/
noncomputable def spareValue (k : ℕ) (c : ℝ) (x : ℕ → ℝ) : ℕ ⊕ Fin k → ℝ
  | .inl q => x (k + q)
  | .inr i => beyond c (x (radialCoord k i))

/-- The sequence with these values at the spare coordinates. -/
noncomputable def spareSeq (k N : ℕ) (c : ℝ) (x : ℕ → ℝ) : ℕ → ℝ :=
  Function.extend (spareSlot k N) (spareValue k c x) 0

/-- The value at a spare coordinate. -/
theorem spareSeq_slot (c : ℝ) (x : ℕ → ℝ) (t : ℕ ⊕ Fin k) :
    spareSeq k N c x (spareSlot k N t) = spareValue k c x t :=
  (spareSlot_injective k N).extend_apply _ _ t

/-- The other coordinates are zero. -/
theorem spareSeq_of_ne {c : ℝ} {x : ℕ → ℝ} {p : ℕ} (h : ∀ t, spareSlot k N t ≠ p) :
    spareSeq k N c x p = 0 :=
  Function.extend_apply' _ _ _ fun ⟨t, ht⟩ ↦ h t ht

/-- The values vanish below the bound. -/
theorem spareSeq_eq_zero_of_lt {c : ℝ} {x : ℕ → ℝ} {p : ℕ} (h : p < N + k) :
    spareSeq k N c x p = 0 :=
  spareSeq_of_ne fun t ht ↦ (ht ▸ le_spareSlot t).not_gt h

open scoped Classical in
/-- Taking the coordinates of a stratum commutes with the spare coordinates. -/
theorem spareSeq_indicator {c : ℝ} (hc : 0 ≤ c) {j : ℕ} (hj : j ≤ k) (x : ℕ → ℝ) :
    spareSeq k N c ((stratumCoords k j).indicator x) =
      (stratumCoords k j).indicator (spareSeq k N c x) := by
  funext p
  by_cases h : ∃ t, spareSlot k N t = p
  · obtain ⟨t, rfl⟩ := h
    rw [spareSeq_slot, indicator_apply, spareSeq_slot]
    rcases t with q | i
    · simp [spareValue, indicator_apply, spareSlot_mem_stratumCoords_iff hj,
        add_mem_stratumCoords_iff hj, spareLevel]
    · simp only [spareValue, indicator_apply, spareSlot_mem_stratumCoords_iff hj,
        radialCoord_mem_stratumCoords_iff i.isLt hj, spareLevel]
      split_ifs <;> first | rfl | exact beyond_eq_zero (by simpa using hc)
  · push Not at h
    rw [spareSeq_of_ne h, indicator_apply, spareSeq_of_ne h, ite_self]

/-- The values do not see a radial coordinate within the width. -/
theorem spareSeq_update {c a : ℝ} {x : ℕ → ℝ} {i : Fin k} (ha : |a| ≤ c)
    (hx : |x (radialCoord k i)| ≤ c) :
    spareSeq k N c (Function.update x (radialCoord k i) a) = spareSeq k N c x := by
  refine congrArg (fun f ↦ Function.extend _ f (0 : ℕ → ℝ)) (funext fun t ↦ ?_)
  rcases t with q | i'
  · refine Function.update_of_ne ?_ _ _
    unfold radialCoord
    omega
  · show beyond c (Function.update x _ a _) = beyond c (x _)
    rw [Function.update_apply]
    split_ifs with h
    · rw [h, beyond_eq_zero ha, beyond_eq_zero hx]
    · rfl

/-- The values do not see the sign of a radial coordinate. -/
theorem spareSeq_update_neg (c : ℝ) (x : ℕ → ℝ) {p : ℕ} (hp : p < k) :
    spareSeq k N c (Function.update x p (-(x p))) = spareSeq k N c x := by
  refine congrArg (fun f ↦ Function.extend _ f (0 : ℕ → ℝ)) (funext fun t ↦ ?_)
  rcases t with q | i'
  · exact Function.update_of_ne (by omega) _ _
  · show beyond c (Function.update x p _ _) = beyond c (x _)
    rw [Function.update_apply]
    split_ifs with h
    · rw [h, beyond_neg]
    · rfl

/-- The values vanish off the coordinates of a stratum when the point does. -/
theorem spareSeq_eq_zero {c : ℝ} (hc : 0 ≤ c) {j : ℕ} (hj : j ≤ k) {x : ℕ → ℝ}
    (hx : ∀ p, p ∉ stratumCoords k j → x p = 0) {p : ℕ}
    (hp : p ∉ stratumCoords k j \ freeSlots k) : spareSeq k N c x p = 0 := by
  by_cases h : ∃ t, spareSlot k N t = p
  · obtain ⟨t, rfl⟩ := h
    have hn : spareSlot k N t ∉ stratumCoords k j := fun h ↦
      hp ⟨h, spareSlot_notMem_freeSlots t⟩
    rw [spareSlot_mem_stratumCoords_iff hj] at hn
    rw [spareSeq_slot]
    rcases t with q | i
    · exact hx _ (by rwa [add_mem_stratumCoords_iff hj])
    · show beyond c _ = 0
      rw [hx _ (by rwa [radialCoord_mem_stratumCoords_iff i.isLt hj]), beyond_eq_zero]
      simpa using hc
  · exact spareSeq_of_ne fun t ht ↦ h ⟨t, ht⟩

/-- A bound of the spare coordinates of the points of `ℝ^M`. -/
def spareBound (k N M : ℕ) : ℕ :=
  N + k + ((Finset.range M).sum fun q ↦ spareSlot k N (.inl q) + 1) +
    ∑ i : Fin k, (spareSlot k N (.inr i) + 1)

/-- The coordinates for a point of `ℝ^M` are below the bound. -/
theorem spareSlot_lt_spareBound {M : ℕ} {t : ℕ ⊕ Fin k} (ht : ∀ q, t = .inl q → q < M) :
    spareSlot k N t < spareBound k N M := by
  unfold spareBound
  rcases t with q | i
  · have := Finset.single_le_sum (f := fun q ↦ spareSlot k N (.inl q) + 1)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.2 (ht q rfl))
    omega
  · have := Finset.single_le_sum (f := fun i : Fin k ↦ spareSlot k N (.inr i) + 1)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega

/-- Beyond the bound nothing of a point of `ℝ^M` is put. -/
theorem spareSeq_eq_zero_of_le {c : ℝ} {M : ℕ} (e : Fin M → ℝ) {p : ℕ}
    (hp : spareBound k N M ≤ p) : spareSeq k N c (extendZero M e) p = 0 := by
  by_cases h : ∃ t, spareSlot k N t = p
  · obtain ⟨q | i, rfl⟩ := h
    · rw [spareSeq_slot]
      exact dif_neg fun hq ↦ (spareSlot_lt_spareBound (t := .inl q)
        fun q' hq' ↦ by cases hq'; omega).not_ge hp
    · exact absurd hp (spareSlot_lt_spareBound fun q hq ↦ by simp at hq).not_ge
  · exact spareSeq_of_ne fun t ht ↦ h ⟨t, ht⟩

/-- The values are smooth. -/
theorem contDiff_spareSeq (c : ℝ) (M p : ℕ) :
    ContDiff ℝ ∞ fun e : Fin M → ℝ ↦ spareSeq k N c (extendZero M e) p := by
  have hcoord : ∀ q, ContDiff ℝ ∞ fun e : Fin M → ℝ ↦ extendZero M e q := fun q ↦ by
    unfold extendZero
    split_ifs with h
    · exact contDiff_apply ℝ ℝ _
    · exact contDiff_const
  by_cases h : ∃ t, spareSlot k N t = p
  · obtain ⟨t, rfl⟩ := h
    simp only [spareSeq_slot]
    rcases t with q | i
    · exact hcoord _
    · exact (contDiff_beyond c).comp (hcoord _)
  · push Not at h
    simp only [spareSeq_of_ne h]
    exact contDiff_const

/-- The values of a point with bounded coordinates are bounded. -/
theorem abs_spareSeq_le {c B : ℝ} {x : ℕ → ℝ} (hB : 1 ≤ B) (hx : ∀ p, |x p| ≤ B) (p : ℕ) :
    |spareSeq k N c x p| ≤ B := by
  by_cases h : ∃ t, spareSlot k N t = p
  · obtain ⟨t, rfl⟩ := h
    rw [spareSeq_slot]
    rcases t with q | i
    · exact hx _
    · exact (abs_beyond_le _ _).trans hB
  · push Not at h
    rw [spareSeq_of_ne h, abs_zero]
    exact zero_le_one.trans hB

end CobordismSingularities.StrataSmoothing
