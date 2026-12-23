import Canon.CobordismSingularities.Collar.Proofs.ConfigProduct.Injective
import Canon.CobordismSingularities.Collar.Proofs.ConfigProduct.SumFamily
import Canon.CobordismSingularities.Proofs.Excision.CollarFactor

/-!
# Reading back the wall of a collar part

A family in the coordinates of the stratum of greatest codimension which avoids the odd ones
among them is a moved family in the coordinates of the wall of the point datum, and its tangent
vectors are moved tangent vectors.

## Main definitions

* `CobordismSingularities.Excision.wallBack k D`: the points of the wall whose moves lie in `D`.

## Main results

* `CobordismSingularities.Excision.collarBack_eq_zero_of_compressed`: reading back stays in the
  coordinates of the wall.
* `CobordismSingularities.Excision.isBordismFamilyOfDim_wallBack`: it is a family.
* `CobordismSingularities.Excision.mem_verticalTangent_wallBack`: its tangent vectors.
-/

open Set Function Canon.Bordism
open CobordismSingularities.Collar (collarBack collarMove wallCoord wallCoord_injective bulkCoord
  bulkCoord_injective range_bulkCoord push push_apply push_apply_of_notMem push_comp
  collarBack_collarMove bulkCoord_mem_stratumCoords_iff)

noncomputable section

namespace CobordismSingularities.Excision

variable {n k l : ℕ}

/-- The points in the coordinates of the wall of the point datum whose moves lie in a set. -/
def wallBack (k : ℕ) (D : Set (Point n l)) : Set (Point n l) :=
  {u | (∀ q ∉ stratumCoords (k + 1) (k + 1), u.1.1 q = 0) ∧
    ((collarMove k u.1.1, u.1.2), u.2) ∈ D}

/-- The coordinates of the top stratum that are not odd are the even positions of those of a
collar. -/
theorem exists_eq_wallCoord_of_compressed {p : ℕ} (hp : p ∈ stratumCoords (k + 1) (k + 1))
    (ho : p ∉ oddCollarCoords k) : ∃ q, wallCoord k (2 * (q + 1)) = p := by
  obtain ⟨c, rfl⟩ : p ∈ range (wallCoord k) :=
    Collar.range_wallCoord k ▸ mem_insert_of_mem 0 hp
  rcases c with - | c
  · rcases hp with h | ⟨h, -⟩
    · omega
    · simp [wallCoord] at h
  · have he : wallCoord k (c + 1) - (k + 1) + 1 = 2 ^ (k + 1) * (c + 1) := by
      show Collar.bodyCoord k c + 1 - (k + 1) + 1 = _
      rw [Nat.add_sub_add_right, Collar.bodyCoord_sub_add_one]
    have hd : 2 ^ (k + 2) ∣ 2 ^ (k + 1) * (c + 1) :=
      he ▸ not_not.1 fun h ↦ ho ⟨hp, h⟩
    rw [pow_succ, Nat.mul_dvd_mul_iff_left (by positivity)] at hd
    obtain ⟨q, hq⟩ := hd
    exact ⟨q - 1, congrArg _ (by omega)⟩

/-- The coordinates of the wall are those at the even positions. -/
theorem range_evenBulkCoord (k : ℕ) :
    range (fun q ↦ bulkCoord k (2 * (q + 1))) = stratumCoords (k + 1) (k + 1) := by
  refine subset_antisymm (range_subset_iff.2 fun q ↦
    (bulkCoord_mem_stratumCoords_iff k _).2 ⟨by omega, by omega⟩) fun p hp ↦ ?_
  obtain ⟨c, rfl⟩ : p ∈ range (bulkCoord k) := by
    rw [range_bulkCoord]
    by_contra h
    exact Collar.notMem_stratumCoords_top h hp
  obtain ⟨hc, hc'⟩ := (bulkCoord_mem_stratumCoords_iff k c).1 hp
  exact ⟨c / 2 - 1, congrArg _ (by omega)⟩

/-- A compressed sequence in the coordinates of the top stratum is read back by the even
positions. -/
theorem collarBack_eq_push {v : ℕ → ℝ}
    (hv : ∀ p, (p ∉ stratumCoords (k + 1) (k + 1) ∨ p ∈ oddCollarCoords k) → v p = 0) :
    collarBack k v = push (fun q ↦ bulkCoord k (2 * (q + 1)))
      (v ∘ fun q ↦ wallCoord k (2 * (q + 1))) := by
  have hι : Injective fun q ↦ bulkCoord k (2 * (q + 1)) := fun q q' h ↦ by
    simpa using bulkCoord_injective k h
  funext p
  by_cases hp : p ∈ range (fun q ↦ bulkCoord k (2 * (q + 1)))
  · obtain ⟨q, rfl⟩ := hp
    rw [push_apply hι]
    exact push_apply (bulkCoord_injective k) (v ∘ wallCoord k) _
  · rw [push_apply_of_notMem hp]
    by_cases hb : p ∈ range (bulkCoord k)
    · obtain ⟨c, rfl⟩ := hb
      refine (push_apply (bulkCoord_injective k) (v ∘ wallCoord k) c).trans (hv _ ?_)
      by_contra hc
      rw [not_or, not_not] at hc
      obtain ⟨q, hq⟩ := exists_eq_wallCoord_of_compressed hc.1 hc.2
      exact hp ⟨q, congrArg _ (wallCoord_injective k hq)⟩
    · exact push_apply_of_notMem hb _

/-- Reading back a compressed sequence of the top stratum gives one of the wall. -/
theorem collarBack_eq_zero_of_compressed {v : ℕ → ℝ}
    (hv : ∀ p, (p ∉ stratumCoords (k + 1) (k + 1) ∨ p ∈ oddCollarCoords k) → v p = 0) {q : ℕ}
    (hq : q ∉ stratumCoords (k + 1) (k + 1)) : collarBack k v q = 0 := by
  rw [collarBack_eq_push hv]
  exact push_apply_of_notMem (range_evenBulkCoord k ▸ hq) _

section Family

variable {d : ℕ} {K : Fin n → ℕ} {I : IntervalGrid K l} {D : Set (Point n l)}
  (hsupp : ∀ p ∈ D, ∀ q, (q ∉ stratumCoords (k + 1) (k + 1) ∨ q ∈ oddCollarCoords k) →
    p.1.1 q = 0)

include hsupp

/-- The points read back are the moved points. -/
theorem wallBack_eq_image :
    wallBack k D = (fun p : Point n l ↦ ((push (fun q ↦ bulkCoord k (2 * (q + 1)))
      (p.1.1 ∘ fun q ↦ wallCoord k (2 * (q + 1))), p.1.2), p.2)) '' D := by
  ext u
  constructor
  · rintro ⟨hu, hm⟩
    refine ⟨_, hm, Prod.ext (Prod.ext ?_ rfl) rfl⟩
    refine (collarBack_eq_push (hsupp _ hm)).symm.trans ?_
    exact collarBack_collarMove fun p hp ↦ hu p (Collar.notMem_stratumCoords_top hp)
  · rintro ⟨p, hp, rfl⟩
    refine ⟨fun q hq ↦ push_apply_of_notMem (range_evenBulkCoord k ▸ hq) _, ?_⟩
    simp only [← collarBack_eq_push (hsupp p hp)]
    rwa [collarMove_collarBack_of_support fun q hq ↦
      hsupp p hp q (Or.inl fun h ↦ hq (mem_insert_of_mem 0 h))]

/-- **The wall read back is a family.** -/
theorem isBordismFamilyOfDim_wallBack (hD : IsBordismFamilyOfDim d I D) :
    IsBordismFamilyOfDim d I (wallBack k D) := by
  rw [wallBack_eq_image hsupp]
  refine Collar.isBordismFamilyOfDim_image_push (L := fun q ↦ bulkCoord k (2 * q + 1))
    (fun q q' h ↦ by simpa using bulkCoord_injective k h)
    (fun q q' h ↦ by simpa using bulkCoord_injective k h) hD
    (fun q q' h ↦ by simpa using wallCoord_injective k h) ?_ fun p hp q hq ↦ ?_
  · refine disjoint_left.2 ?_
    rintro _ ⟨q, rfl⟩ ⟨q', h⟩
    have := bulkCoord_injective k h
    omega
  · refine hsupp p hp q ?_
    by_contra hc
    rw [not_or, not_not] at hc
    exact hq (exists_eq_wallCoord_of_compressed hc.1 hc.2)

/-- A vector of the wall whose move is tangent is tangent. -/
theorem mem_verticalTangent_wallBack {u : Point n l} (hu : u ∈ wallBack k D) {e : Ambient n}
    (he : ∀ q ∉ stratumCoords (k + 1) (k + 1), e.1 q = 0)
    (ht : (collarMove k e.1, e.2) ∈ verticalTangent D ((collarMove k u.1.1, u.1.2), u.2)) :
    e ∈ verticalTangent (wallBack k D) u := by
  have hι : Injective fun q ↦ bulkCoord k (2 * (q + 1)) := fun q q' h ↦ by
    simpa using bulkCoord_injective k h
  have hback : ∀ v : ℕ → ℝ, (∀ q ∉ stratumCoords (k + 1) (k + 1), v q = 0) →
      push (fun q ↦ bulkCoord k (2 * (q + 1)))
        (collarMove k v ∘ fun q ↦ wallCoord k (2 * (q + 1))) = v := fun v hv ↦ by
    rw [show (collarMove k v ∘ fun q ↦ wallCoord k (2 * (q + 1))) =
        v ∘ fun q ↦ bulkCoord k (2 * (q + 1)) from funext fun q ↦
      push_apply (wallCoord_injective k) (v ∘ bulkCoord k) _]
    exact push_comp hι (range_evenBulkCoord k ▸ hv)
  have h := Collar.mem_verticalTangent_image_push
    (κ := fun q ↦ wallCoord k (2 * (q + 1))) (L := fun q ↦ bulkCoord k (2 * q + 1)) hι
    (fun q q' h ↦ by simpa using bulkCoord_injective k h) ht
  rw [wallBack_eq_image hsupp]
  simpa only [hback _ he, hback _ hu.1] using h

end Family

end CobordismSingularities.Excision
