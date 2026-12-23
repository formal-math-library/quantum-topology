import Canon.Lemmas.CobordismSingularities.Coordinates

/-!
# The coordinates of a bordism in a product with a link

A framed bordism `N` times a link of codimension `k + 1` is a bordism with singularities of
length `k`, and `N` with free boundary times the same link, the cones filled in along the free
boundary, is one of length `k + 1`.  In both the body coordinates of `N` are put at the body
coordinates that a stratum of codimension `k + 1` may use, which the link leaves free, and the
coordinate across the free boundary becomes the radial coordinate of codimension `k + 1`.

## Main definitions

* `CobordismSingularities.bodySlot k`: the coordinates for a bordism without boundary.
* `CobordismSingularities.wallSlot k`: the coordinates for a bordism with free boundary.
* `CobordismSingularities.bodySlotEmb k`, `CobordismSingularities.wallSlotEmb k`: the induced
  maps of sequences.
-/

open HigherBord

namespace CobordismSingularities

/-- In length `k`, the position of the body coordinate `p` of a bordism that is multiplied by a
link of codimension `k + 1`: the body coordinate `q` with `q + 1 = 2 ^ (k + 1) * (p + 1)`. -/
def bodySlot (k p : ℕ) : ℕ := k + (2 ^ (k + 1) * (p + 1) - 1)

/-- In length `k + 1`, the position of the coordinate `p` of a bordism with free boundary that is
multiplied by the cones on a link of codimension `k + 1`: the coordinate `0`, across the free
boundary, is the radial one, and the others are body coordinates. -/
def wallSlot (k : ℕ) : ℕ → ℕ
  | 0 => radialCoord (k + 1) k
  | p + 1 => bodySlot k p + 1

/-- A sequence put at the body coordinates for a bordism, zero elsewhere. -/
noncomputable def bodySlotEmb (k : ℕ) (v : ℕ → ℝ) : ℕ → ℝ :=
  Function.extend (bodySlot k) v 0

/-- A sequence put at the coordinates for a bordism with free boundary, zero elsewhere. -/
noncomputable def wallSlotEmb (k : ℕ) (v : ℕ → ℝ) : ℕ → ℝ :=
  Function.extend (wallSlot k) v 0

/-- The radial coordinate of the greatest codimension is the first one. -/
theorem wallSlot_zero (k : ℕ) : wallSlot k 0 = 0 := by
  simp [wallSlot, radialCoord]

/-- A body coordinate of the slots, plus one, is a multiple of `2 ^ (k + 1)`. -/
theorem bodySlot_sub_add_one (k p : ℕ) : bodySlot k p - k + 1 = 2 ^ (k + 1) * (p + 1) := by
  have : 0 < 2 ^ (k + 1) * (p + 1) := by positivity
  simp only [bodySlot]
  omega

/-- The slots of different body coordinates are different. -/
theorem bodySlot_injective (k : ℕ) : Function.Injective (bodySlot k) := fun p q h => by
  have e := bodySlot_sub_add_one k p
  rw [h, bodySlot_sub_add_one k q] at e
  have := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ (k + 1)) e
  omega

/-- The slots of a bordism with free boundary are different. -/
theorem wallSlot_injective (k : ℕ) : Function.Injective (wallSlot k) := by
  intro p q h
  cases p <;> cases q
  · rfl
  · rw [wallSlot_zero] at h
    exact absurd h.symm (Nat.succ_ne_zero _)
  · rw [wallSlot_zero] at h
    exact absurd h (Nat.succ_ne_zero _)
  · exact congrArg (· + 1) (bodySlot_injective k (Nat.succ_injective h))

/-- A link leaves the slots free. -/
theorem bodySlot_ne_linkCoord (k p q : ℕ) : bodySlot k p ≠ linkCoord k k q := by
  intro h
  rcases lt_or_ge q k with hq | hq
  · rw [linkCoord_self_of_lt hq] at h
    have : k ≤ bodySlot k p := Nat.le_add_right _ _
    omega
  · rw [linkCoord_of_le hq] at h
    refine not_dvd_linkBody k (q - k) ?_
    have e := bodySlot_sub_add_one k p
    rw [h, Nat.add_sub_cancel_left] at e
    exact e ▸ dvd_mul_right _ _

/-- The slots are coordinates of every stratum. -/
theorem bodySlot_mem_stratumCoords {k j : ℕ} (hj : j ≤ k + 1) (p : ℕ) :
    bodySlot k p ∈ stratumCoords k j :=
  Or.inr ⟨Nat.le_add_right _ _,
    (bodySlot_sub_add_one k p).symm ▸ (pow_dvd_pow 2 hj).trans (dvd_mul_right _ _)⟩

/-- The value of a moved sequence at a slot. -/
theorem bodySlotEmb_apply (k : ℕ) (v : ℕ → ℝ) (p : ℕ) :
    bodySlotEmb k v (bodySlot k p) = v p :=
  (bodySlot_injective k).extend_apply v (0 : ℕ → ℝ) p

/-- A moved sequence vanishes away from the slots. -/
theorem bodySlotEmb_eq_zero {k p : ℕ} (h : ∀ q, bodySlot k q ≠ p) (v : ℕ → ℝ) :
    bodySlotEmb k v p = 0 :=
  Function.extend_apply' v (0 : ℕ → ℝ) p fun ⟨q, hq⟩ => h q hq

/-- The value of a moved sequence at a slot, with free boundary. -/
theorem wallSlotEmb_apply (k : ℕ) (v : ℕ → ℝ) (p : ℕ) :
    wallSlotEmb k v (wallSlot k p) = v p :=
  (wallSlot_injective k).extend_apply v (0 : ℕ → ℝ) p

/-- A sequence moved to the height `c` over the free boundary is the moved sequence at radial
coordinate `c`: the two products agree on bordisms without boundary. -/
theorem wallSlotEmb_shiftInf (k : ℕ) (c : ℝ) (v : ℕ → ℝ) :
    wallSlotEmb k (shiftInf c v) = shiftInf c (bodySlotEmb k v) := by
  funext p
  cases p with
  | zero =>
    rw [← wallSlot_zero k, wallSlotEmb_apply, wallSlot_zero]
    rfl
  | succ p =>
    show wallSlotEmb k (shiftInf c v) (p + 1) = bodySlotEmb k v p
    by_cases h : ∃ q, bodySlot k q = p
    · obtain ⟨q, rfl⟩ := h
      rw [bodySlotEmb_apply, show bodySlot k q + 1 = wallSlot k (q + 1) from rfl,
        wallSlotEmb_apply]
      rfl
    · rw [bodySlotEmb_eq_zero (fun q hq => h ⟨q, hq⟩)]
      refine Function.extend_apply' _ (0 : ℕ → ℝ) _ ?_
      rintro ⟨q, hq⟩
      cases q with
      | zero =>
        rw [wallSlot_zero] at hq
        exact absurd hq.symm (Nat.succ_ne_zero _)
      | succ q => exact h ⟨q, Nat.succ_injective hq⟩

end CobordismSingularities
