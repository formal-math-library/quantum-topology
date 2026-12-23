/-
The generators of a crossing and the leftmost minimum away from it.
-/
import Canon.Lemmas.BorderedKnot.Invariance.FarMaximum.CrossingStates
import Canon.Lemmas.BorderedKnot.MinimumFirstBimodule

/-!
# A crossing and the leftmost minimum away from it

A crossing of the points `d + 2`, `d + 3` above a minimum at `1` and the crossing of the points
`d`, `d + 1` below the minimum have the same generators: the corners agree, and the minimum reads
the state above the first crossing instead of the one below it.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.minimumBelowCrossing`, `BorderedKnot.crossingBelowMinimum`: the two products.
* `BorderedKnot.MinPast`: corresponding pairs of generators.
* `BorderedKnot.minPastEquiv`: the correspondence.
-/

namespace BorderedKnot

open SliceState SliceAlgebra DAOperations MinimumQuotient

variable {m k d : ℕ}

/-- The product of a positive crossing at `d + 2` with a minimum at `1` below it, the upward
points below written as those below the crossing moved. -/
noncomputable abbrev minimumBelowCrossing (m k : ℕ) (S : Finset ℕ) (d : ℕ) :
    DAOperations (m - 2) (k - 1) ((minimumPoints 1 S).image (Equiv.swap d (d + 1))) m k S :=
  (firstMinimum m k ((minimumPoints 1 S).image (Equiv.swap d (d + 1)))
      (S.image (Equiv.swap (d + 2) (d + 2 + 1)))).box (positiveCrossing m k S (d + 2))

/-- The product of a minimum at `1` with a positive crossing at `d` below it. -/
noncomputable abbrev crossingBelowMinimum (m k : ℕ) (S : Finset ℕ) (d : ℕ) :
    DAOperations (m - 2) (k - 1) ((minimumPoints 1 S).image (Equiv.swap d (d + 1))) m k S :=
  (positiveCrossing (m - 2) (k - 1) (minimumPoints 1 S) d).box
    (firstMinimum m k (minimumPoints 1 S) S)

/-- The upward points below a crossing and the leftmost minimum do not depend on their order. -/
theorem minimumPoints_one_image_swap (hd : 1 ≤ d) (S : Finset ℕ) :
    minimumPoints 1 (S.image (Equiv.swap (d + 2) (d + 2 + 1))) =
      (minimumPoints 1 S).image (Equiv.swap d (d + 1)) := by
  have hmem : ∀ (U : Finset ℕ) (i t : ℕ),
      t ∈ U.image (Equiv.swap i (i + 1)) ↔ Equiv.swap i (i + 1) t ∈ U := fun U i t => by
    conv_lhs => rw [← Equiv.swap_apply_self i (i + 1) t]
    exact (Equiv.injective _).mem_finset_image
  ext t
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [hmem, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    have h0 : ∀ U : Finset ℕ, 0 ∈ minimumPoints 1 U ↔ 0 ∈ U := fun U => by
      simp only [minimumPoints_eq_image, Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨a, ⟨h2, h1, ha⟩, e⟩
        split_ifs at e with h
        · exact e ▸ ha
        · omega
      · exact fun h => ⟨0, ⟨by omega, by omega, h⟩, by simp⟩
    rw [h0, h0, hmem, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  · rw [mem_minimumPoints_one ht, hmem, hmem]
    have : 1 ≤ Equiv.swap d (d + 1) t := by
      rw [Equiv.swap_apply_def]; split_ifs <;> omega
    rw [mem_minimumPoints_one this]
    rw [show Equiv.swap (d + 2) (d + 2 + 1) (t + 2) = Equiv.swap d (d + 1) t + 2 by
      simp only [Equiv.swap_apply_def]; split_ifs <;> omega]

/-- The crossing `Y` below the generator `w` of the minimum corresponds to the generator `z` of
the minimum below the crossing `X`. -/
structure MinPast (Y : CrossingState (m - 2) (k - 1) d) (w : MinGen m k)
    (X : CrossingState m k (d + 2)) (z : MinGen m k) : Prop where
  corner : Y.corner = X.corner
  upper : Y.upper = belowMinimum w.1 w.2
  above : X.upper = w.1
  below : X.lower = z.1

/-- The intervals below a leftmost minimum, away from it. -/
theorem mem_belowMinimum_succ (z : MinGen m k) {t : ℕ} (ht : 1 ≤ t) :
    t ∈ (belowMinimum z.1 z.2).1 ↔ t + 2 ∈ z.1.1 := by
  have e : ∀ a, mergeInterval 1 a = if a ≤ 2 then 0 else a - 2 := fun a => by
    unfold mergeInterval; split_ifs <;> omega
  simp only [belowMinimum, Finset.mem_image, Finset.mem_erase, e]
  constructor
  · rintro ⟨a, ⟨-, ha⟩, h⟩
    split_ifs at h
    · omega
    · rwa [show t + 2 = a by omega]
  · exact fun h => ⟨t + 2, ⟨by split_ifs <;> omega, h⟩, by simp; omega⟩

/-- The first interval below a leftmost minimum. -/
theorem zero_mem_belowMinimum (z : MinGen m k) :
    0 ∈ (belowMinimum z.1 z.2).1 ↔ 0 ∈ z.1.1 ∧ 2 ∈ z.1.1 := by
  have e : ∀ a, mergeInterval 1 a = if a ≤ 2 then 0 else a - 2 := fun a => by
    unfold mergeInterval; split_ifs <;> omega
  obtain ⟨-, h1, h02⟩ := z.2
  simp only [belowMinimum, Finset.mem_image, Finset.mem_erase, e]
  constructor
  · rintro ⟨a, ⟨hne, ha⟩, h⟩
    split_ifs at h with ha2
    · have : a ≠ 1 := fun e => h1 (e ▸ ha)
      split_ifs at hne with h2
      · exact ⟨(show a = 0 by omega) ▸ ha, h2⟩
      · rcases (show a = 0 ∨ a = 2 by omega) with rfl | rfl
        · exact absurd rfl hne
        · exact absurd ha h2
    · omega
  · exact fun ⟨h0, h2⟩ => ⟨0, ⟨by simp [h2], h0⟩, by simp⟩

/-- A generator of the minimum below the crossing has one above it. -/
theorem isPreferred_upper (hd : 1 ≤ d) (X : CrossingState m k (d + 2))
    (h : IsPreferred m 1 X.lower.1) : IsPreferred m 1 X.upper.1 := by
  obtain ⟨h0, h1, h02⟩ := h
  have hX : X.corner.Fits (d + 2) X.upper.1 := X.2.2
  change 1 ∉ X.corner.lowerState (d + 2) X.upper.1 at h1
  change 1 - 1 ∈ X.corner.lowerState (d + 2) X.upper.1 ∨
    1 + 1 ∈ X.corner.lowerState (d + 2) X.upper.1 at h02
  refine ⟨h0, ?_⟩
  generalize X.corner = q at hX h1 h02
  cases q <;> simp only [Corner.Fits, Corner.lowerState, Finset.mem_insert,
    Finset.mem_erase] at hX h1 h02 ⊢ <;> grind

/-- A corner fits below the minimum exactly when it fits above and keeps a generator. -/
theorem fits_below_iff (hd : 1 ≤ d) (w : MinGen m k) (q : Corner) :
    q.Fits d (belowMinimum w.1 w.2).1 ↔
      q.Fits (d + 2) w.1.1 ∧ IsPreferred m 1 (q.lowerState (d + 2) w.1.1) := by
  obtain ⟨h0, h1, h02⟩ := w.2
  have hs : ∀ t, 1 ≤ t → (t ∈ (belowMinimum w.1 w.2).1 ↔ t + 2 ∈ w.1.1) :=
    fun t ht => mem_belowMinimum_succ w ht
  have hz := zero_mem_belowMinimum w
  cases q <;>
    simp only [Corner.Fits, Corner.lowerState, IsPreferred, Finset.mem_insert, Finset.mem_erase,
      hs d hd, hs (d + 1) (by omega)] at h02 ⊢
  · exact ⟨fun h => ⟨h, h0, h1, h02⟩, fun h => h.1⟩
  · exact ⟨fun h => ⟨h, h0, h1, h02⟩, fun h => h.1⟩
  · rcases Nat.eq_or_lt_of_le hd with rfl | hd2
    · rw [hz]
      grind
    · rw [hs (d - 1) (by omega)]
      grind
  · grind

/-- The states below corresponding crossings correspond. -/
theorem MinPast.lower {Y : CrossingState (m - 2) (k - 1) d} {w : MinGen m k}
    {X : CrossingState m k (d + 2)} {z : MinGen m k} (h : MinPast Y w X z) (hd : 1 ≤ d) :
    Y.lower = belowMinimum z.1 z.2 := by
  refine Subtype.ext (Finset.ext fun t => ?_)
  have hY : t ∈ Y.lower.1 ↔ t ∈ X.corner.lowerState d (belowMinimum w.1 w.2).1 := by
    rw [← h.upper, ← h.corner]; exact Iff.rfl
  have hzm : ∀ a, a ∈ z.1.1 ↔ a ∈ X.corner.lowerState (d + 2) w.1.1 := fun a => by
    rw [← h.below, ← h.above]; exact Iff.rfl
  have hX : X.corner.Fits (d + 2) w.1.1 := h.above ▸ X.2.2
  rw [hY]
  obtain ⟨-, h1, h02⟩ := w.2
  obtain ⟨-, z1, z02⟩ := z.2
  have hsw : ∀ a, 1 ≤ a → (a ∈ (belowMinimum w.1 w.2).1 ↔ a + 2 ∈ w.1.1) :=
    fun a ha => mem_belowMinimum_succ w ha
  have hw0 := zero_mem_belowMinimum w
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [zero_mem_belowMinimum z]
    simp only [hzm] at z1 z02 ⊢
    generalize X.corner = q at *
    cases q <;>
      simp only [Corner.Fits, Corner.lowerState, Finset.mem_insert, Finset.mem_erase,
        hw0] at * <;> grind
  · rw [mem_belowMinimum_succ z ht, hzm]
    generalize X.corner = q at *
    cases q <;>
      simp only [Corner.Fits, Corner.lowerState, Finset.mem_insert, Finset.mem_erase,
        hsw t ht] at * <;> grind

variable {S : Finset ℕ}

/-- Every generator with the crossing above corresponds to one with the crossing below. -/
theorem exists_minPast_above (hd : 1 ≤ d) (hdm : d + 3 ≤ m)
    (p : (minimumBelowCrossing m k S d).Gen) :
    ∃ q : (crossingBelowMinimum m k S d).Gen, MinPast q.1.1 q.1.2 p.1.2 p.1.1 := by
  have hl : p.1.1.1 = p.1.2.lower := p.2
  let w : MinGen m k := ⟨p.1.2.upper, isPreferred_upper hd p.1.2 (hl ▸ p.1.1.2)⟩
  have hfit : p.1.2.corner.Fits d (belowMinimum w.1 w.2).1 :=
    (fits_below_iff hd w _).2 ⟨p.1.2.2.2, by
      have := p.1.1.2
      rwa [hl] at this⟩
  exact ⟨⟨(⟨(p.1.2.corner, belowMinimum w.1 w.2), ⟨hd, by omega⟩, hfit⟩, w), rfl⟩,
    rfl, rfl, rfl, hl.symm⟩

/-- Every generator with the crossing below corresponds to one with the crossing above. -/
theorem exists_minPast_below (hd : 1 ≤ d) (hdm : d + 3 ≤ m)
    (q : (crossingBelowMinimum m k S d).Gen) :
    ∃ p : (minimumBelowCrossing m k S d).Gen, MinPast q.1.1 q.1.2 p.1.2 p.1.1 := by
  have hu : q.1.1.upper = belowMinimum q.1.2.1 q.1.2.2 := q.2
  have hY : q.1.1.corner.Fits d (belowMinimum q.1.2.1 q.1.2.2).1 := hu ▸ q.1.1.2.2
  obtain ⟨hfit, hpref⟩ := (fits_below_iff hd q.1.2 _).1 hY
  let X : CrossingState m k (d + 2) :=
    ⟨(q.1.1.corner, q.1.2.1), ⟨by omega, by omega⟩, hfit⟩
  exact ⟨⟨(⟨X.lower, hpref⟩, X), rfl⟩, rfl, hu, rfl, rfl⟩

/-- The correspondence of the generators. -/
noncomputable def minPastEquiv (hd : 1 ≤ d) (hdm : d + 3 ≤ m) :
    (minimumBelowCrossing m k S d).Gen ≃ (crossingBelowMinimum m k S d).Gen :=
  Equiv.ofBijective (fun p => (exists_minPast_above hd hdm p).choose) <| by
    refine ⟨fun p p' e => ?_, fun q => ?_⟩
    · have h := (exists_minPast_above hd hdm p).choose_spec
      have h' := (exists_minPast_above hd hdm p').choose_spec
      simp only at e
      rw [← e] at h'
      refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
      · rw [← h.below, ← h'.below]
        exact congrArg CrossingState.lower
          (CrossingState.eq_of_corner (h.corner.symm.trans h'.corner) (h.above.trans h'.above.symm))
      · exact CrossingState.eq_of_corner (h.corner.symm.trans h'.corner)
          (h.above.trans h'.above.symm)
    · obtain ⟨p, h⟩ := exists_minPast_below hd hdm q
      have h' := (exists_minPast_above hd hdm p).choose_spec
      have e : (exists_minPast_above hd hdm p).choose.1.2 = q.1.2 :=
        Subtype.ext (h'.above.symm.trans h.above)
      exact ⟨p, Subtype.ext (Prod.ext (CrossingState.eq_of_corner (h'.corner.trans h.corner.symm)
        (by rw [h'.upper, h.upper, e])) e)⟩

/-- Corresponding generators correspond. -/
theorem minPast_minPastEquiv (hd : 1 ≤ d) (hdm : d + 3 ≤ m)
    (p : (minimumBelowCrossing m k S d).Gen) :
    MinPast (minPastEquiv hd hdm p).1.1 (minPastEquiv hd hdm p).1.2 p.1.2 p.1.1 :=
  (exists_minPast_above hd hdm p).choose_spec

end BorderedKnot
