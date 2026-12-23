import Canon.CobordismSingularities.Structured.Smoothing
import Canon.Lemmas.Bordism.Higher.PBordSimplex
import Canon.Lemmas.Bordism.Higher.TangentSpace
import Canon.Lemmas.CobordismSingularities.Coordinates

/-!
# Putting bordisms and moved fibres in place

A bordism in the coordinates `slot` and moved fibres in the coordinates `lift` add up in
`ℝ^∞` without losing anything when the moved fibres vanish at the body slots.  The moved fibres of
a smoothing are in this position, do not depend on the times of the last directions, and take all
vectors in these directions.

## Main definitions

* `CobordismSingularities.IsProductPlacing k K slot lift`: the coordinates of a product in
  length `K` with moved fibres of length `k`.

## Main results

* `CobordismSingularities.IsProductPlacing.eq_of_sum_eq`: the two summands are unique.
* `CobordismSingularities.StructuredSingularityDatum.IsSmoothing.exists_mem_time_vector`: the
  vectors of a moved fibre take every component in the last directions.
-/

open CategoryTheory Bundle HigherBord Function Filter
open scoped Topology

namespace CobordismSingularities

variable {n k K l : ℕ} {slot lift : ℕ → ℕ}

/-- The coordinates `slot` of a bordism and `lift` of moved fibres of length `k` place a product
in length `K`: they meet only over the body slots, the radial coordinates keep their codimension,
the coordinates of the strata correspond and the slots are coordinates of every stratum. -/
structure IsProductPlacing (k K : ℕ) (slot lift : ℕ → ℕ) : Prop where
  le : k ≤ K
  slot_injective : Injective slot
  lift_injective : Injective lift
  eq_bodySlot : ∀ ⦃p q⦄, lift p = slot q → ∃ q', p = bodySlot k q'
  slot_mem : ∀ q ⦃j⦄, j ≤ k → slot q ∈ stratumCoords K j
  lift_mem_iff : ∀ ⦃j p⦄, j ≤ k → (lift p ∈ stratumCoords K j ↔ p ∈ stratumCoords k j)
  lift_of_lt : ∀ ⦃p⦄, p < k → lift p = p + (K - k)

/-- The body slots and all coordinates place a product in the same length. -/
theorem isProductPlacing_body (k : ℕ) : IsProductPlacing k k (bodySlot k) id where
  le := le_rfl
  slot_injective := bodySlot_injective k
  lift_injective := injective_id
  eq_bodySlot p q h := ⟨q, h⟩
  slot_mem q j hj := bodySlot_mem_stratumCoords (Nat.le_succ_of_le hj) q
  lift_mem_iff _ _ _ := Iff.rfl
  lift_of_lt p _ := by simp

/-- The slots with free boundary and the coordinates moved up by one place a product in the next
length. -/
theorem isProductPlacing_wall (k : ℕ) :
    IsProductPlacing k (k + 1) (wallSlot k) Nat.succ where
  le := Nat.le_succ k
  slot_injective := wallSlot_injective k
  lift_injective := Nat.succ_injective
  eq_bodySlot p q h := by
    cases q with
    | zero =>
      rw [wallSlot_zero] at h
      exact absurd h (Nat.succ_ne_zero p)
    | succ q => exact ⟨q, Nat.succ_injective h⟩
  slot_mem q j hj := by
    cases q with
    | zero => exact Or.inl (by rw [wallSlot_zero]; omega)
    | succ q =>
      rcases bodySlot_mem_stratumCoords (k := k) (Nat.le_succ_of_le hj) q with h | ⟨h, h'⟩
      · exact Or.inl (by simp only [wallSlot]; omega)
      · exact Or.inr ⟨by simp only [wallSlot]; omega,
          by simpa only [wallSlot, Nat.add_sub_add_right] using h'⟩
  lift_mem_iff j p hj := by
    simp only [stratumCoords, Set.mem_ofPred_eq, Nat.succ_eq_add_one, Nat.add_sub_add_right]
    constructor <;> rintro (h | ⟨h, h'⟩)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, h'⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, h'⟩
  lift_of_lt p _ := by omega

/-- Putting a sequence at the slots of a bordism is extending it by zero. -/
theorem bodySlotEmb_eq_extend (k : ℕ) : bodySlotEmb k = fun v ↦ extend (bodySlot k) v 0 := rfl

/-- Putting a sequence at the slots with free boundary is extending it by zero. -/
theorem wallSlotEmb_eq_extend (k : ℕ) : wallSlotEmb k = fun v ↦ extend (wallSlot k) v 0 := rfl

/-- Keeping a sequence is extending it by zero along the identity. -/
theorem id_eq_extend : (id : (ℕ → ℝ) → ℕ → ℝ) = fun v ↦ extend (id : ℕ → ℕ) v 0 :=
  funext fun v ↦ funext fun p ↦ (injective_id.extend_apply v (0 : ℕ → ℝ) p).symm

/-- Putting `0` in front is extending by zero along the successor. -/
theorem shiftInf_zero_eq_extend : shiftInf 0 = fun v ↦ extend Nat.succ v 0 := by
  funext v p
  cases p with
  | zero => exact (extend_apply' _ (0 : ℕ → ℝ) 0 fun ⟨q, hq⟩ ↦ Nat.succ_ne_zero q hq).symm
  | succ p => exact (Nat.succ_injective.extend_apply v (0 : ℕ → ℝ) p).symm

/-- A radial coordinate of a moved fibre is not a body slot. -/
theorem bodySlot_ne_radialCoord {i : ℕ} (hi : i < k) (c : ℕ) :
    bodySlot k c ≠ radialCoord k i := by
  simp only [bodySlot, radialCoord]
  omega

namespace IsProductPlacing

variable (h : IsProductPlacing k K slot lift) {q q' p p' : ℕ → ℝ}
include h

/-- A coordinate of a moved fibre off the body slots is not a slot. -/
theorem lift_ne_slot {b : ℕ} (hb : ∀ c, bodySlot k c ≠ b) (a : ℕ) : lift b ≠ slot a := fun e ↦ by
  obtain ⟨c, hc⟩ := h.eq_bodySlot e
  exact hb c hc.symm

/-- At a slot a sum has the value of the first summand. -/
theorem apply_slot (q : ℕ → ℝ) (hp : ∀ c, p (bodySlot k c) = 0) (a : ℕ) :
    (extend slot q 0 + extend lift p 0) (slot a) = q a := by
  rw [Pi.add_apply, h.slot_injective.extend_apply]
  by_cases hb : ∃ b, lift b = slot a
  · obtain ⟨b, hb⟩ := hb
    obtain ⟨c, rfl⟩ := h.eq_bodySlot hb
    rw [← hb, h.lift_injective.extend_apply, hp, add_zero]
  · rw [extend_apply' _ _ _ hb, Pi.zero_apply, add_zero]

/-- Off the body slots a sum has the value of the second summand. -/
theorem apply_lift (q p : ℕ → ℝ) {b : ℕ} (hb : ∀ c, bodySlot k c ≠ b) :
    (extend slot q 0 + extend lift p 0) (lift b) = p b := by
  rw [Pi.add_apply, h.lift_injective.extend_apply,
    extend_apply' _ _ _ fun ⟨a, ha⟩ ↦ h.lift_ne_slot hb a ha.symm, Pi.zero_apply, zero_add]

/-- The summands of a sum are unique. -/
theorem eq_of_sum_eq (hp : ∀ c, p (bodySlot k c) = 0) (hp' : ∀ c, p' (bodySlot k c) = 0)
    (he : extend slot q 0 + extend lift p 0 = extend slot q' 0 + extend lift p' 0) :
    q = q' ∧ p = p' := by
  refine ⟨funext fun a ↦ ?_, funext fun b ↦ ?_⟩
  · rw [← h.apply_slot q hp a, he, h.apply_slot q' hp' a]
  · by_cases hb : ∀ c, bodySlot k c ≠ b
    · rw [← h.apply_lift q p hb, he, h.apply_lift q' p' hb]
    · obtain ⟨c, rfl⟩ : ∃ c, bodySlot k c = b := by simpa using hb
      rw [hp, hp']

/-- A moved radial coordinate is the radial one of the same codimension. -/
theorem lift_radialCoord {i : ℕ} (hi : i < k) : lift (radialCoord k i) = radialCoord K i := by
  have := h.le
  rw [h.lift_of_lt (by simp only [radialCoord]; omega)]
  simp only [radialCoord]
  omega

/-- At a radial coordinate a sum has the value of the second summand. -/
theorem apply_radialCoord (q p : ℕ → ℝ) {i : ℕ} (hi : i < k) :
    (extend slot q 0 + extend lift p 0) (radialCoord K i) = p (radialCoord k i) := by
  rw [← h.lift_radialCoord hi, h.apply_lift q p fun c ↦ bodySlot_ne_radialCoord hi c]

/-- A radial move of the moved fibre moves the sum. -/
theorem extend_single_add (p : ℕ → ℝ) {i : ℕ} (hi : i < k) (a : ℝ) :
    extend lift (Pi.single (radialCoord k i) a + p) 0 =
      Pi.single (radialCoord K i) a + extend lift p 0 := by
  funext x
  rw [← h.lift_radialCoord hi]
  by_cases hx : ∃ b, lift b = x
  · obtain ⟨b, rfl⟩ := hx
    simp [h.lift_injective.extend_apply, Pi.single_apply, h.lift_injective.eq_iff]
  · simp [extend_apply' _ _ _ hx,
      Pi.single_eq_of_ne (fun e : x = lift (radialCoord k i) ↦ hx ⟨_, e.symm⟩)]

/-- The coordinates of a sum outside a stratum vanish when those of the moved fibre do. -/
theorem apply_eq_zero (q : ℕ → ℝ) {j : ℕ} (hj : j ≤ k)
    (hp : ∀ b ∉ stratumCoords k j, p b = 0) {x : ℕ} (hx : x ∉ stratumCoords K j) :
    (extend slot q 0 + extend lift p 0) x = 0 := by
  rw [Pi.add_apply, extend_apply' _ _ _ fun ⟨a, ha⟩ ↦ hx (ha ▸ h.slot_mem a hj), Pi.zero_apply,
    zero_add]
  by_cases hb : ∃ b, lift b = x
  · obtain ⟨b, rfl⟩ := hb
    rw [h.lift_injective.extend_apply]
    exact hp b fun hb' ↦ hx ((h.lift_mem_iff hj).2 hb')
  · exact extend_apply' _ _ _ hb

/-- Cutting a sum down to the coordinates of a stratum cuts down the moved fibre. -/
theorem indicator_sum (q p : ℕ → ℝ) {j : ℕ} (hj : j ≤ k) :
    (stratumCoords K j).indicator (extend slot q 0 + extend lift p 0) =
      extend slot q 0 + extend lift ((stratumCoords k j).indicator p) 0 := by
  funext x
  by_cases hx : x ∈ stratumCoords K j
  · rw [Set.indicator_of_mem hx, Pi.add_apply, Pi.add_apply]
    congr 1
    by_cases hb : ∃ b, lift b = x
    · obtain ⟨b, rfl⟩ := hb
      rw [h.lift_injective.extend_apply, h.lift_injective.extend_apply,
        Set.indicator_of_mem ((h.lift_mem_iff hj).1 hx)]
    · rw [extend_apply' _ _ _ hb, extend_apply' _ _ _ hb]
  · rw [Set.indicator_of_notMem hx,
      h.apply_eq_zero q hj (fun b hb ↦ Set.indicator_of_notMem hb p) hx]

end IsProductPlacing

/-- A move leaves the body slots free. -/
theorem IsSmoothingMap.apply_bodySlot {D : Set (ExtSimplex l × PointVector)}
    {S : Set ((ExtSimplex l × PointVector) × PointVector)} (h : IsSmoothingMap k D S)
    {w : (ExtSimplex l × PointVector) × PointVector} (hw : w ∈ S) (c : ℕ) :
    w.2.1 (bodySlot k c) = 0 ∧ w.2.2 (bodySlot k c) = 0 := by
  obtain ⟨σ, rfl, -, -, hfree, -⟩ := h
  obtain ⟨p, hp, rfl⟩ := hw
  exact hfree p hp c

namespace StructuredSingularityDatum

variable (X : StructuredSingularityDatum n (k + 1)) {β : C(ExtSimplex l, X.TopFrame)}
  {S : SmoothingGraph k l}

/-- Along every map of extended simplices and through every rotation of the frames the moved
fibres are a simplex of closed bordisms. -/
theorem IsSmoothing.isTuple {l' : ℕ} (h : X.IsSmoothing β S) (f : Fin (l' + 1) → Fin (l + 1))
    (γ : C(ExtSimplex l', Matrix.orthogonalGroup (Fin (n - (k + 1))) ℝ)) :
    X.below.toStructuredShape.IsTuple (K := fun d => (morphismIndex n k d).len) (m := 1)
      (linkIntervalsOver n k l')
      (fun j _ => X.smoothedCylinder (fun s => γ s • β (ExtSimplex.map f s)) (S.spatial f) j)
      fun i j _ => X.smoothedWalls (fun s => γ s • β (ExtSimplex.map f s)) (S.spatial f) i j :=
  isTuple_smoothedCylinder_smul (α := β.comp ⟨ExtSimplex.map f, ExtSimplex.continuous_map f⟩) γ
    (isTuple_smoothedCylinder_spatial f h.2)

/-- The moved fibres along the frames themselves are a closed bordism of the shorter datum. -/
theorem IsSmoothing.isTuple_cylinder (hS : X.IsSmoothing β S) :
    X.below.toStructuredShape.IsTuple (K := fun d => (morphismIndex n k d).len) (m := 1)
      (linkIntervalsOver n k l) (fun j _ => X.smoothedCylinder β S j)
      fun i j _ => X.smoothedWalls β S i j :=
  hS.2

variable {X}

/-- The vectors of the moved fibres vanish at the body slots. -/
theorem IsSmoothing.cylinder_apply_bodySlot (hS : X.IsSmoothing β S) {j : Fin (k + 1)}
    {z : X.below.toStructuredShape.Graph j l} (hz : z ∈ X.smoothedCylinder β S j) (c : ℕ) :
    z.1.1.1 (bodySlot k c) = 0 ∧ z.1.2.1 (bodySlot k c) = 0 := by
  obtain ⟨-, -, e, he, -⟩ := hz
  exact (hS.1 j).apply_bodySlot he c

/-- At a point of a moved fibre every component in the last directions completes a vector of it,
with an image over the same label. -/
theorem IsSmoothing.exists_mem_time_vector (hS : X.IsSmoothing β S) {j : Fin (k + 1)}
    {z : X.below.toStructuredShape.Graph j l} (hz : z ∈ X.smoothedCylinder β S j)
    {u : Fin n → ℝ} (hu : ∀ d : Fin n, (d : ℕ) < k → u d = 0) :
    ∃ y : (X.below.bundle j).Total, y.proj = z.2.proj ∧
      (((z.1.1, z.1.2.1, u), y) : X.below.toStructuredShape.Graph j l) ∈
        X.smoothedCylinder β S j :=
  exists_mem_time_vector_of_isBundleStratum ((hS.isTuple_cylinder).1 j) hz hu

end StructuredSingularityDatum

end CobordismSingularities
