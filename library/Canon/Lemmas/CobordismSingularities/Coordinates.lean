import Canon.CobordismSingularities.Bord
import Canon.Lemmas.Bordism.Higher.StrShift

/-!
# The coordinates of links and strata

The map of coordinates `linkCoord k i` is injective, respects the coordinates allowed to the
strata, composes as the corners need it, and commutes with putting a new radial coordinate in
front.  The induced map `linkEmb k i` of sequences is linear and injective.

## Main results

* `CobordismSingularities.linkCoord_injective`: the map of coordinates is injective.
* `CobordismSingularities.linkEmb_succ`: it commutes with a new coordinate in front.
* `CobordismSingularities.linkEmb_linkEmb_self`: moving a link of lower codimension again for a
  link of higher codimension changes nothing.
* `CobordismSingularities.linkEmb_mem_stratumCoords`: moved vectors of a stratum lie in it.
-/

open HigherBord

namespace CobordismSingularities

variable {k i : ℕ}

/-- A body coordinate that `2 ^ i` does not divide after adding one is not moved. -/
theorem linkBody_of_not_dvd {q : ℕ} (h : ¬2 ^ i ∣ q + 1) : linkBody i q = q := if_neg h

/-- A body coordinate with `q + 1 = 2 ^ i * a` goes to `2 ^ i * (2 a - 1) - 1`. -/
theorem linkBody_of_eq {q a : ℕ} (h : q + 1 = 2 ^ i * a) :
    linkBody i q + 1 = 2 ^ i * (2 * a - 1) := by
  have ha : 0 < a := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h
  have hdiv : (q + 1) / 2 ^ i = a := by rw [h, Nat.mul_div_cancel_left _ (by positivity)]
  have hpos : 0 < 2 ^ i * (2 * a - 1) := Nat.mul_pos (by positivity) (by omega)
  rw [linkBody, if_pos ⟨a, h⟩, hdiv]
  omega

/-- A link of codimension `i + 1` does not use the body coordinates of its stratum. -/
theorem not_dvd_linkBody (i q : ℕ) : ¬2 ^ (i + 1) ∣ linkBody i q + 1 := by
  by_cases h : 2 ^ i ∣ q + 1
  · obtain ⟨a, ha⟩ := h
    have ha' : 0 < a := Nat.pos_of_ne_zero fun h0 => by simp [h0] at ha
    rw [linkBody_of_eq ha, pow_succ, Nat.mul_dvd_mul_iff_left (by positivity)]
    omega
  · rw [linkBody_of_not_dvd h]
    exact fun h' => h ((pow_dvd_pow 2 (Nat.le_succ i)).trans h')

/-- The map of body coordinates is injective. -/
theorem linkBody_injective (i : ℕ) : Function.Injective (linkBody i) := by
  intro p q h
  by_cases hp : 2 ^ i ∣ p + 1 <;> by_cases hq : 2 ^ i ∣ q + 1
  · obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    have h' : 2 ^ i * (2 * a - 1) = 2 ^ i * (2 * b - 1) := by
      rw [← linkBody_of_eq ha, ← linkBody_of_eq hb, h]
    have h'' := Nat.eq_of_mul_eq_mul_left (by positivity) h'
    have ha' : 0 < a := Nat.pos_of_ne_zero fun h0 => by simp [h0] at ha
    have hb' : 0 < b := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hb
    have hab : a = b := by omega
    rw [hab] at ha
    omega
  · obtain ⟨a, ha⟩ := hp
    refine absurd ?_ hq
    rw [← linkBody_of_not_dvd hq, ← h, linkBody_of_eq ha]
    exact Dvd.intro _ rfl
  · obtain ⟨b, hb⟩ := hq
    refine absurd ?_ hp
    rw [← linkBody_of_not_dvd hp, h, linkBody_of_eq hb]
    exact Dvd.intro _ rfl
  · rwa [linkBody_of_not_dvd hp, linkBody_of_not_dvd hq] at h

/-- A radial coordinate of a link keeps its codimension. -/
theorem linkCoord_of_lt {p : ℕ} (h : p < i) : linkCoord k i p = p + (k - i) := if_pos h

/-- A body coordinate of a link goes to a body coordinate. -/
theorem linkCoord_of_le {p : ℕ} (h : i ≤ p) : linkCoord k i p = k + linkBody i (p - i) :=
  if_neg h.not_gt

/-- For `i ≤ k` the map of coordinates of a link is injective. -/
theorem linkCoord_injective (h : i ≤ k) : Function.Injective (linkCoord k i) := by
  intro p q hpq
  by_cases hp : p < i <;> by_cases hq : q < i
  · rw [linkCoord_of_lt hp, linkCoord_of_lt hq] at hpq
    omega
  · rw [linkCoord_of_lt hp, linkCoord_of_le (not_lt.1 hq)] at hpq
    omega
  · rw [linkCoord_of_le (not_lt.1 hp), linkCoord_of_lt hq] at hpq
    omega
  · rw [linkCoord_of_le (not_lt.1 hp), linkCoord_of_le (not_lt.1 hq)] at hpq
    have := linkBody_injective i (Nat.add_left_cancel hpq)
    omega

/-- A new radial coordinate in front moves the coordinates of a link by one. -/
theorem linkCoord_succ (h : i ≤ k) (p : ℕ) : linkCoord (k + 1) i p = linkCoord k i p + 1 := by
  by_cases hp : p < i
  · rw [linkCoord_of_lt hp, linkCoord_of_lt hp]
    omega
  · rw [linkCoord_of_le (not_lt.1 hp), linkCoord_of_le (not_lt.1 hp)]
    omega

/-- A link of codimension at most `k` does not use the radial coordinate of that codimension. -/
theorem linkCoord_ne_radialCoord (h : i < k) (p : ℕ) : linkCoord k i p ≠ radialCoord k i := by
  unfold radialCoord
  by_cases hp : p < i
  · rw [linkCoord_of_lt hp]
    omega
  · rw [linkCoord_of_le (not_lt.1 hp)]
    omega

/-- In length `k` the radial coordinates are kept by the map of coordinates for a link of
codimension `k + 1`. -/
theorem linkCoord_self_of_lt {p : ℕ} (h : p < k) : linkCoord k k p = p := by
  rw [linkCoord_of_lt h]
  omega

/-- The coordinates of a link of codimension `i + 1` are fixed by the map of coordinates of a
link of higher codimension. -/
theorem linkCoord_self_linkCoord (h : i < k) (p : ℕ) :
    linkCoord k k (linkCoord k i p) = linkCoord k i p := by
  by_cases hp : p < i
  · rw [linkCoord_of_lt hp, linkCoord_self_of_lt (by omega)]
  · rw [linkCoord_of_le (not_lt.1 hp), linkCoord_of_le (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, linkBody_of_not_dvd fun h' =>
        not_dvd_linkBody i (p - i) ((pow_dvd_pow 2 (by omega)).trans h')]

/-- The map of coordinates of a link of codimension `i + 1` respects the coordinates of the
strata. -/
theorem linkCoord_mem_stratumCoords {j p : ℕ} (hj : j ≤ i) (hi : i ≤ k)
    (hp : p ∈ stratumCoords i j) : linkCoord k i p ∈ stratumCoords k j := by
  rcases hp with hp | ⟨hp, hdvd⟩
  · rw [linkCoord_of_lt (by omega)]
    left
    omega
  · rw [linkCoord_of_le hp]
    right
    refine ⟨Nat.le_add_right _ _, ?_⟩
    rw [Nat.add_sub_cancel_left]
    by_cases h : 2 ^ i ∣ p - i + 1
    · obtain ⟨a, ha⟩ := h
      rw [linkBody_of_eq ha]
      exact (pow_dvd_pow 2 hj).trans (Dvd.intro _ rfl)
    · rwa [linkBody_of_not_dvd h]

/-- A link does not use the coordinates of its stratum. -/
theorem linkCoord_notMem_stratumCoords (h : i < k) {j : ℕ} (hj : i < j) (p : ℕ) :
    linkCoord k i p ∉ stratumCoords k j := by
  by_cases hp : p < i
  · rw [linkCoord_of_lt hp]
    rintro (h' | ⟨h', -⟩) <;> omega
  · rw [linkCoord_of_le (not_lt.1 hp)]
    rintro (h' | ⟨-, h'⟩)
    · omega
    · rw [Nat.add_sub_cancel_left] at h'
      exact not_dvd_linkBody i _ ((pow_dvd_pow 2 hj).trans h')

/-- In length `k + 1` the coordinates of a stratum of codimension at most `k` are the new one and
those of length `k` moved by one. -/
theorem succ_mem_stratumCoords_iff {j p : ℕ} (hj : j ≤ k) :
    p + 1 ∈ stratumCoords (k + 1) j ↔ p ∈ stratumCoords k j := by
  simp only [stratumCoords, Set.mem_ofPred_eq, Nat.add_le_add_iff_right, Nat.add_sub_add_right]
  exact or_congr_left (by omega)

/-- The new radial coordinate belongs to every stratum of codimension at most `k`. -/
theorem zero_mem_stratumCoords {j : ℕ} (hj : j ≤ k) : 0 ∈ stratumCoords (k + 1) j :=
  Or.inl (by omega)

/-- A sequence moved among the coordinates of length `k`, at the image of a coordinate. -/
theorem linkEmb_apply_linkCoord (h : i ≤ k) (v : ℕ → ℝ) (p : ℕ) :
    linkEmb k i v (linkCoord k i p) = v p :=
  (linkCoord_injective h).extend_apply v (0 : ℕ → ℝ) p

/-- A sequence moved among the coordinates of length `k` vanishes away from their images. -/
theorem linkEmb_eq_zero {p : ℕ} (hp : ∀ q, linkCoord k i q ≠ p) (v : ℕ → ℝ) :
    linkEmb k i v p = 0 :=
  Function.extend_apply' v (0 : ℕ → ℝ) p fun ⟨q, hq⟩ => hp q hq

/-- Moving sequences is additive. -/
theorem linkEmb_add (h : i ≤ k) (v w : ℕ → ℝ) :
    linkEmb k i (v + w) = linkEmb k i v + linkEmb k i w := by
  funext p
  by_cases hp : ∃ q, linkCoord k i q = p
  · obtain ⟨q, rfl⟩ := hp
    simp only [Pi.add_apply, linkEmb_apply_linkCoord h]
  · simp only [Pi.add_apply, linkEmb_eq_zero fun q hq => hp ⟨q, hq⟩, add_zero]

/-- Moving sequences is injective. -/
theorem linkEmb_injective (h : i ≤ k) : Function.Injective (linkEmb k i) := fun v w hvw =>
  funext fun p => by rw [← linkEmb_apply_linkCoord h v, hvw, linkEmb_apply_linkCoord h]

/-- Moving commutes with putting a new coordinate in front. -/
theorem linkEmb_succ (h : i ≤ k) (v : ℕ → ℝ) :
    linkEmb (k + 1) i v = shiftInf 0 (linkEmb k i v) := by
  funext p
  cases p with
  | zero =>
    exact linkEmb_eq_zero (fun q => by rw [linkCoord_succ h]; exact Nat.succ_ne_zero _) v
  | succ p =>
    show linkEmb (k + 1) i v (p + 1) = linkEmb k i v p
    by_cases hp : ∃ q, linkCoord k i q = p
    · obtain ⟨q, rfl⟩ := hp
      rw [← linkCoord_succ h, linkEmb_apply_linkCoord (h.trans (Nat.le_succ k)),
        linkEmb_apply_linkCoord h]
    · rw [linkEmb_eq_zero (fun q hq => hp ⟨q, hq⟩),
        linkEmb_eq_zero fun q hq => hp ⟨q, by rw [linkCoord_succ h] at hq; omega⟩]

/-- A vector supported at a radial coordinate of length `k` is not moved. -/
theorem linkEmb_self_single {p : ℕ} (hp : p < k) (a : ℝ) :
    linkEmb k k (Pi.single p a) = Pi.single p a := by
  funext q
  by_cases hq : ∃ q', linkCoord k k q' = q
  · obtain ⟨q', rfl⟩ := hq
    rw [linkEmb_apply_linkCoord le_rfl]
    by_cases hqp : q' = p
    · subst hqp
      rw [linkCoord_self_of_lt hp]
    · rw [Pi.single_eq_of_ne hqp, Pi.single_eq_of_ne]
      rw [← linkCoord_self_of_lt hp]
      exact (linkCoord_injective le_rfl).ne hqp
  · rw [linkEmb_eq_zero fun q' hq' => hq ⟨q', hq'⟩, Pi.single_eq_of_ne]
    rintro rfl
    exact hq ⟨q, linkCoord_self_of_lt hp⟩

/-- A link of lower codimension, moved again for a link of higher codimension, stays in place. -/
theorem linkEmb_linkEmb_self (h : i < k) (v : ℕ → ℝ) :
    linkEmb k k (linkEmb k i v) = linkEmb k i v := by
  funext p
  by_cases hp : ∃ q, linkCoord k k q = p
  · obtain ⟨q, rfl⟩ := hp
    rw [linkEmb_apply_linkCoord le_rfl]
    by_cases hq : ∃ q', linkCoord k i q' = q
    · obtain ⟨q', rfl⟩ := hq
      rw [linkCoord_self_linkCoord h]
    · rw [linkEmb_eq_zero (fun q' hq' => hq ⟨q', hq'⟩),
        linkEmb_eq_zero fun q' hq' => hq ⟨q', linkCoord_injective le_rfl
          ((linkCoord_self_linkCoord h q').trans hq')⟩]
  · rw [linkEmb_eq_zero (fun q hq => hp ⟨q, hq⟩),
      linkEmb_eq_zero fun q hq => hp ⟨_, (linkCoord_self_linkCoord h q).trans hq⟩]

/-- Moved vectors of a stratum of a link vanish outside the coordinates of that stratum. -/
theorem linkEmb_mem_stratumCoords {j p : ℕ} (hj : j ≤ i) (hi : i ≤ k) (v : ℕ → ℝ)
    (hv : ∀ q ∉ stratumCoords i j, v q = 0) (hp : p ∉ stratumCoords k j) :
    linkEmb k i v p = 0 := by
  by_cases hq : ∃ q, linkCoord k i q = p
  · obtain ⟨q, rfl⟩ := hq
    rw [linkEmb_apply_linkCoord hi]
    exact hv q fun h => hp (linkCoord_mem_stratumCoords hj hi h)
  · exact linkEmb_eq_zero (fun q hq' => hq ⟨q, hq'⟩) v

end CobordismSingularities
