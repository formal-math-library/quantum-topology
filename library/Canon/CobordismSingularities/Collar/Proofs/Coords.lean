import Canon.Lemmas.CobordismSingularities.Coordinates

/-!
# The coordinates of products with links of the greatest codimension

Near a stratum of codimension `k + 1` of length `k + 1` the coordinates of `ℝ^∞` are split: the
radial one and the body coordinates of the stratum belong to the bordism, all others to the link.

## Main definitions

* `CobordismSingularities.Collar.bodyCoord`, `wallCoord`: the coordinates of the bordism.

## Main results

* `CobordismSingularities.Collar.disjoint_range_bodyCoord`, `disjoint_range_wallCoord`: the link
  misses them.
* `CobordismSingularities.Collar.linkCoord_linkCoord`, `linkCoord_radialCoord`: the coordinates
  of a link of a link are those of the link of the lower codimension.
-/

namespace CobordismSingularities.Collar

/-- Where the coordinates of a framed bordism go in a product with a link of codimension `k + 1`
in length `k`: to the body coordinates of a stratum of this codimension. -/
def bodyCoord (k p : ℕ) : ℕ := k + (2 ^ (k + 1) * (p + 1) - 1)

/-- Where the coordinates of a bordism with free boundary go in length `k + 1`: the first one to
the radial coordinate of codimension `k + 1`, the others to body coordinates of its stratum. -/
def wallCoord (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | p + 1 => bodyCoord k p + 1

/-- Different body coordinates stay different. -/
theorem bodyCoord_injective (k : ℕ) : Function.Injective (bodyCoord k) := fun p q h => by
  unfold bodyCoord at h
  have hpos : 0 < 2 ^ (k + 1) := by positivity
  have hp : 0 < 2 ^ (k + 1) * (p + 1) := by positivity
  have hq : 0 < 2 ^ (k + 1) * (q + 1) := by positivity
  have := Nat.eq_of_mul_eq_mul_left hpos (by omega : 2 ^ (k + 1) * (p + 1) = 2 ^ (k + 1) * (q + 1))
  omega

/-- Different coordinates at the top stay different. -/
theorem wallCoord_injective (k : ℕ) : Function.Injective (wallCoord k)
  | 0, 0, _ => rfl
  | 0, _ + 1, h => absurd h (Nat.succ_ne_zero _).symm
  | _ + 1, 0, h => absurd h (Nat.succ_ne_zero _)
  | _ + 1, _ + 1, h => congrArg (· + 1) (bodyCoord_injective k (Nat.succ_injective h))

/-- A body coordinate of the stratum, plus one, is a multiple of `2 ^ (k + 1)`. -/
theorem bodyCoord_sub_add_one (k p : ℕ) : bodyCoord k p - k + 1 = 2 ^ (k + 1) * (p + 1) := by
  have h : 0 < 2 ^ (k + 1) * (p + 1) := by positivity
  unfold bodyCoord
  omega

/-- The body coordinates of the stratum are missed by the link. -/
theorem disjoint_range_bodyCoord (k : ℕ) :
    Disjoint (Set.range (bodyCoord k)) (Set.range (linkCoord k k)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  rcases lt_or_ge q k with hqk | hqk
  · rw [linkCoord_self_of_lt hqk] at hq
    have : k ≤ bodyCoord k p := Nat.le_add_right _ _
    omega
  · refine not_dvd_linkBody k (q - k) ?_
    rw [linkCoord_of_le hqk] at hq
    have e := bodyCoord_sub_add_one k p
    rw [← hq, Nat.add_sub_cancel_left] at e
    exact e ▸ dvd_mul_right _ _

/-- The coordinates of a bordism with free boundary are missed by the link. -/
theorem disjoint_range_wallCoord (k : ℕ) :
    Disjoint (Set.range (wallCoord k)) (Set.range (linkCoord (k + 1) k)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  rw [linkCoord_succ le_rfl] at hq
  cases p with
  | zero => exact Nat.succ_ne_zero _ hq
  | succ p =>
    exact Set.disjoint_left.1 (disjoint_range_bodyCoord k) ⟨p, rfl⟩
      ⟨q, Nat.succ_injective hq⟩

/-- The body coordinates of the top stratum are those of every stratum. -/
theorem bodyCoord_mem_stratumCoords {k j : ℕ} (hj : j ≤ k + 1) (p : ℕ) :
    bodyCoord k p ∈ stratumCoords k j := by
  refine Or.inr ⟨Nat.le_add_right _ _, ?_⟩
  rw [bodyCoord_sub_add_one]
  exact (pow_dvd_pow 2 hj).trans (dvd_mul_right _ _)

/-- The same in length `k + 1`. -/
theorem wallCoord_succ_mem_stratumCoords {k j : ℕ} (hj : j ≤ k + 1) (p : ℕ) :
    wallCoord k (p + 1) ∈ stratumCoords (k + 1) j := by
  refine Or.inr ⟨Nat.succ_le_succ (Nat.le_add_right _ _), ?_⟩
  rw [show wallCoord k (p + 1) = bodyCoord k p + 1 from rfl, Nat.add_sub_add_right,
    bodyCoord_sub_add_one]
  exact (pow_dvd_pow 2 hj).trans (dvd_mul_right _ _)

/-- The coordinates at the top may be used by every stratum below the top one. -/
theorem wallCoord_mem_stratumCoords {k j : ℕ} (hj : j ≤ k) (p : ℕ) :
    wallCoord k p ∈ stratumCoords (k + 1) j := by
  rcases p with - | p
  · exact zero_mem_stratumCoords hj
  · exact wallCoord_succ_mem_stratumCoords (hj.trans k.le_succ) p

/-- The link of a link of lower codimension uses that lower codimension's coordinates. -/
theorem linkCoord_linkCoord {k c i : ℕ} (hic : i < c) (hck : c ≤ k) (p : ℕ) :
    linkCoord k c (linkCoord c i p) = linkCoord k i p := by
  rcases lt_or_ge p i with hp | hp
  · rw [linkCoord_of_lt hp, linkCoord_of_lt hp, linkCoord_of_lt (by omega)]
    omega
  · rw [linkCoord_of_le hp, linkCoord_of_le hp, linkCoord_of_le (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, linkBody_of_not_dvd fun h =>
        not_dvd_linkBody i (p - i) ((pow_dvd_pow 2 hic).trans h)]

/-- The radial coordinates of a link are those of the same codimension. -/
theorem linkCoord_radialCoord {k c i : ℕ} (hic : i < c) (hck : c ≤ k) :
    linkCoord k c (radialCoord c i) = radialCoord k i := by
  simp only [radialCoord]
  rw [linkCoord_of_lt (by omega)]
  omega

end CobordismSingularities.Collar
