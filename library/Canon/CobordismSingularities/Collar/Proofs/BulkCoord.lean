import Canon.Lemmas.CobordismSingularities.Coordinates

/-!
# The coordinates of the stratum next to the greatest codimension

In length `k + 1` the stratum of codimension `k` may use the radial coordinate `0` and the body
coordinates `q` with `2 ^ k ∣ q + 1`.  They are enumerated as the coordinates of a bordism with
free boundary, the radial one first; the boundary is a stratum of codimension `k + 1` when it has
no coordinates at odd positions.  In length `k` the same body coordinates are all the coordinates
of the stratum of codimension `k`.

## Main definitions

* `CobordismSingularities.Collar.bulkBody k`, `bulkCoord k`: the enumerations.

## Main results

* `CobordismSingularities.Collar.range_bulkBody`, `range_bulkCoord`: what they enumerate.
* `CobordismSingularities.Collar.bulkCoord_mem_stratumCoords_iff`: the even positions.
-/

namespace CobordismSingularities.Collar

/-- The body coordinates that the stratum of codimension `k` may use in length `k`, in
increasing order. -/
def bulkBody (k p : ℕ) : ℕ := k + (2 ^ k * (p + 1) - 1)

/-- The coordinates that the stratum of codimension `k` may use in length `k + 1`, the radial one
first. -/
def bulkCoord (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | p + 1 => bulkBody k p + 1

/-- The radial coordinate comes first. -/
theorem bulkCoord_zero (k : ℕ) : bulkCoord k 0 = 0 := rfl

/-- The other coordinates are those of length `k`, moved by one. -/
theorem bulkCoord_succ (k p : ℕ) : bulkCoord k (p + 1) = bulkBody k p + 1 := rfl

/-- A body coordinate, plus one, is a multiple of `2 ^ k`. -/
theorem bulkBody_sub_add_one (k p : ℕ) : bulkBody k p - k + 1 = 2 ^ k * (p + 1) := by
  have h : 0 < 2 ^ k * (p + 1) := by positivity
  unfold bulkBody
  omega

/-- The enumeration of the body coordinates is injective. -/
theorem bulkBody_injective (k : ℕ) : Function.Injective (bulkBody k) := fun p q h => by
  have e := bulkBody_sub_add_one k p
  rw [h, bulkBody_sub_add_one] at e
  have := Nat.eq_of_mul_eq_mul_left (by positivity) e
  omega

/-- The enumeration is injective. -/
theorem bulkCoord_injective (k : ℕ) : Function.Injective (bulkCoord k)
  | 0, 0, _ => rfl
  | 0, _ + 1, h => absurd h (Nat.succ_ne_zero _).symm
  | _ + 1, 0, h => absurd h (Nat.succ_ne_zero _)
  | _ + 1, _ + 1, h => congrArg (· + 1) (bulkBody_injective k (Nat.succ_injective h))

/-- The enumeration does not go backwards. -/
theorem le_bulkBody (k p : ℕ) : p ≤ bulkBody k p := by
  have h : p + 1 ≤ 2 ^ k * (p + 1) := Nat.le_mul_of_pos_left _ (by positivity)
  unfold bulkBody
  omega

/-- The enumeration with the radial coordinate does not go backwards. -/
theorem le_bulkCoord (k : ℕ) : ∀ p, p ≤ bulkCoord k p
  | 0 => le_rfl
  | p + 1 => Nat.succ_le_succ (le_bulkBody k p)

/-- The body coordinates enumerated are those of the stratum of codimension `k` in length `k`. -/
theorem range_bulkBody (k : ℕ) : Set.range (bulkBody k) = stratumCoords k k := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    exact Or.inr ⟨Nat.le_add_right _ _, bulkBody_sub_add_one k p ▸ dvd_mul_right _ _⟩
  · rintro (h | ⟨hq, a, ha⟩)
    · omega
    · have : 0 < a := Nat.pos_of_ne_zero fun h0 => by simp [h0] at ha
      refine ⟨a - 1, ?_⟩
      rw [bulkBody, Nat.sub_add_cancel this, ← ha]
      omega

/-- The coordinates enumerated are those of the stratum of codimension `k` in length `k + 1`. -/
theorem range_bulkCoord (k : ℕ) : Set.range (bulkCoord k) = stratumCoords (k + 1) k := by
  ext q
  cases q with
  | zero => exact iff_of_true ⟨0, rfl⟩ (zero_mem_stratumCoords le_rfl)
  | succ q =>
    rw [succ_mem_stratumCoords_iff le_rfl, ← range_bulkBody]
    constructor
    · rintro ⟨_ | p, hp⟩
      · exact absurd hp (Nat.succ_ne_zero q).symm
      · exact ⟨p, Nat.succ_injective hp⟩
    · rintro ⟨p, rfl⟩
      exact ⟨p + 1, rfl⟩

/-- The coordinates of the stratum of codimension `k + 1` are the positive even positions. -/
theorem bulkCoord_mem_stratumCoords_iff (k p : ℕ) :
    bulkCoord k p ∈ stratumCoords (k + 1) (k + 1) ↔ p ≠ 0 ∧ p % 2 = 0 := by
  cases p with
  | zero =>
    simp only [bulkCoord_zero, stratumCoords, Set.mem_ofPred_eq, ne_eq, not_true, false_and,
      iff_false]
    omega
  | succ p =>
    have e : bulkCoord k (p + 1) - (k + 1) + 1 = 2 ^ k * (p + 1) := by
      rw [bulkCoord_succ, Nat.add_sub_add_right, bulkBody_sub_add_one]
    have hle : k + 1 ≤ bulkCoord k (p + 1) := Nat.succ_le_succ (Nat.le_add_right k _)
    simp only [stratumCoords, Set.mem_ofPred_eq, Nat.sub_self, Nat.not_lt_zero, false_or, hle,
      true_and, e, pow_succ, Nat.mul_dvd_mul_iff_left (show 0 < 2 ^ k by positivity)]
    omega

end CobordismSingularities.Collar
