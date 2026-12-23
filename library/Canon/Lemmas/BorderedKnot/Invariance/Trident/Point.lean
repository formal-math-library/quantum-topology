/-
A letter at another point through a trident.
-/
import Canon.Lemmas.BorderedKnot.Invariance.Trident.Strand

/-!
# A trident on a letter elsewhere

A letter at a point other than the strand of a trident is carried to the same letter at the moved
point, between equal corners and to no other.

## Main results

* `BorderedKnot.TridentWindow.extend_maximum_place`: a letter pushed through a maximum.
* `BorderedKnot.TridentWindow.sideMap_point`: a letter through a trident.
-/

namespace BorderedKnot.TridentWindow

open DDWindow SliceState SliceAlgebra Duality DAOperations Coefficients

attribute [local instance] Classical.propDecidable

variable {m k o c t : ℕ} {S T : Finset ℕ} {p low u : Bool}

/-- The weights of a letter at a point. -/
theorem spreadWt_letter (ht : 1 ≤ t) (v a : ℕ) :
    spreadWt (t - 1) 1 [v] a = if a = t then v else 0 := by
  unfold spreadWt
  split_ifs with e1 e2 e2 <;> try omega
  rw [show a - (t - 1) = 1 by omega]
  rfl

/-- The exterior generator of a letter at a point. -/
theorem mem_spreadGens_letter (ht : 1 ≤ t) (b : Bool) (a : ℕ) :
    a ∈ spreadGens (t - 1) 1 [b] ↔ b = true ∧ a = t := by
  rw [mem_spreadGens]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [show a - (t - 1) = 1 by omega] at h3
    exact ⟨by simpa [genAt] using h3, by omega⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨by omega, by omega, by simp [genAt, show a - (a - 1) = 1 by omega]⟩

/-- A letter pushed through a maximum. -/
theorem extend_maximum_place (ht : 1 ≤ t) (y z : MaxGen m k c) (x x' : IdemState m k) {v : ℕ}
    {b : Bool} :
    extend (fun a => (maximum m k S c u).op y [a] z)
        (place (t - 1) 1 x x' [v] [b] : SliceAlgebra m k S) =
      if aboveMaximum y.1 y.2 = x ∧ aboveMaximum z.1 z.2 = x' then
        place (shiftUp c t - 1) 1 y.1 z.1 [v] [b] else 0 := by
  have hc : 1 ≤ c := y.2.1.1
  have ht' : 1 ≤ shiftUp c t := by unfold shiftUp; split_ifs <;> omega
  have hJ : (spreadGens (t - 1) 1 [b]).image (shiftUp c) = spreadGens (shiftUp c t - 1) 1 [b] := by
    ext a
    simp only [Finset.mem_image, mem_spreadGens_letter ht, mem_spreadGens_letter ht']
    exact ⟨fun ⟨s, ⟨h1, h2⟩, h⟩ => ⟨h1, h ▸ h2 ▸ rfl⟩, fun h => ⟨t, ⟨h.1, rfl⟩, h.2.symm⟩⟩
  rw [place, elemOf, extend_maximum_ofData, hJ]
  refine ite_congr rfl (fun _ => ?_) fun _ => rfl
  rw [place, elemOf]
  congr 2
  funext a
  rw [spreadWt_letter ht', if_congr (mem_spreadGens_letter ht' b a) rfl rfl]
  simp only [spreadAt, spreadWt_letter ht, mem_spreadGens_letter ht, shiftUp]
  cases b <;> simp <;> split_ifs <;> omega

/-- Two extensions may be taken in either order. -/
theorem extend_apply {n l n' l' : ℕ} {R R' : Finset ℕ} {M : Type*} [AddCommGroup M]
    [Module (ZMod 2) M] (f : PureElement n l R → SliceAlgebra n' l' R' →ₗ[ZMod 2] M)
    (v : SliceAlgebra n l R) (s : SliceAlgebra n' l' R') :
    extend (fun a => f a s) v = extend f v s := by
  induction v using SliceAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single a r => simp

variable (hT : (maximumPoints (o + maxPos low) u S).image
  (Equiv.swap (o + crossPos low) (o + crossPos low + 1)) = T)

/-- A letter elsewhere through a trident. -/
theorem sideMap_point (hom : o + 3 ≤ m + 2) (g g' : TridentGen m k o low) (x y : IdemState m k)
    {v : ℕ} {b : Bool} (hv : v = 1 ∧ b = false ∨ v = 2) (ht : 1 ≤ t) (htm : t ≤ m)
    (hto : t ≠ o + 1) :
    sideMap hT p g g' (place (t - 1) 1 x y [v] [b]) =
      if g.above = x ∧ g'.above = y ∧ g.1.1.corner = g'.1.1.corner then
        place ((if t ≤ o then t else t + 2) - 1) 1 g.below g'.below [v] [b] else 0 := by
  obtain ⟨h1, h2⟩ := TridentGen.crossPos_bounds (low := low)
  have hb := TridentGen.maxPos_bounds (low := low)
  have hs : shiftUp (o + maxPos low) t = if t ≤ o then t else t + 2 := by
    cases low <;> simp only [shiftUp, maxPos] <;> split_ifs <;> simp_all <;> omega
  set t' := if t ≤ o then t else t + 2 with ht'
  have ht1 : 1 ≤ t' := by rw [ht']; split_ifs <;> omega
  have htm' : t' ≤ m + 2 := by rw [ht']; split_ifs <;> omega
  have htc : t' ≠ o + crossPos low ∧ t' ≠ o + crossPos low + 1 := by
    rw [ht']
    cases low <;> simp only [crossPos] <;> split_ifs <;> simp_all <;> omega
  have hpush : ∀ y' z' : MaxGen m k (o + maxPos low),
      pushMap low u y' z' (place (t - 1) 1 x y [v] [b] : SliceAlgebra m k S) =
        if aboveMaximum y'.1 y'.2 = x ∧ aboveMaximum z'.1 z'.2 = y then
          place (t' - 1) 1 y'.1 z'.1 [v] [b] else 0 := fun y' z' => by
    rw [pushMap, extend_maximum_place ht, hs]
  rw [place, elemOf, sideMap_ofOption, ← elemOf, ← place, map_add, map_add,
    map_sum, map_sum, Finset.sum_eq_zero fun z _ => ?_, zero_add,
    Finset.sum_eq_zero fun z _ => ?_, add_zero, hpush]
  · by_cases he : g.above = x ∧ g'.above = y
    · rw [if_pos he]
      have := extend_crossingOf_point (S := maximumPoints (o + maxPos low) u S) p
        (by omega : 1 ≤ o + crossPos low) (by omega : o + crossPos low + 1 ≤ m + 2) ht1 htm' htc
        g.1.1 g'.1.1 hv
      rw [g.2, g'.2] at this
      refine (congrArg (castAlgebra hT) this).trans ?_
      split_ifs with hq h h
      · rw [place, elemOf, castAlgebra_ofData hT]
        rfl
      · exact absurd ⟨he.1, he.2, hq⟩ h
      · exact absurd h.2.2 hq
      · exact map_zero (castAlgebra hT)
    · rw [if_neg he, map_zero, map_zero, if_neg fun h => he ⟨h.1, h.2.1⟩]
  · rw [hpush]
    split_ifs with hz
    · rw [extend_apply, (extend_crossingOf_pair_eq_zero p ht1 htc _ _ _ _ v b _).1, map_zero]
    · rw [map_zero, map_zero]
  · rw [hpush]
    split_ifs with hz
    · rw [extend_apply, (extend_crossingOf_pair_eq_zero p ht1 htc _ _ _ _ v b _).2, map_zero]
    · simp [extend_zero_fun]

end BorderedKnot.TridentWindow
