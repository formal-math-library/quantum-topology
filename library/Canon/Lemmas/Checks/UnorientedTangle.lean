/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Checks.TangleEmbedding
import Canon.Lemmas.Tangle.CarrierReparam
import Canon.Lemmas.Tangle.EndInvariants

/-!
# Unoriented tangles are the images of parametrised tangles

The page calls the image of a parametrised tangle an unoriented tangle; a parametrised tangle is
there a smooth embedding of a compact oriented one-manifold in a box.  We show that the sets
`T.carrier` are these images, and that the image forgets the parametrisation, the directions and
the order of the curves, and nothing else.

## Main results

* `Checks.UnorientedTangle.exists_carrier_eq_iff`: a set is the carrier of a tangle of width `w`
  and height `h` exactly when it is the image of a parametrised tangle in the box
  `[0, w] × [-1, 1] × [0, h]`.
* `Checks.UnorientedTangle.card_eq_of_carrier_eq`: tangles in one box with the same carrier have
  equally many arcs, and equally many closed curves.
* `Checks.UnorientedTangle.carrier_eq_iff`: two tangles in one box have the same carrier exactly
  when a change of parametrisation, of any direction, takes the one to the other.

## See more

* S. Chmutov, S. Duzhin, J. Mostovoy, *Introduction to Vassiliev knot invariants*, §1.7.1
-/

open Set Function
open scoped Manifold ContDiff

namespace Checks.UnorientedTangle

open CompactOrientedCurve OneManifold TangleEmbedding

variable {a c : ℕ}

/-- The image of a parametrised tangle is the carrier of the tangle formed by its curves, moved to
the box of the parametrised tangle. -/
theorem range_eq_image_carrier {T : TangleB a c} {X : CompactOrientedCurve}
    {φ : X.carrier → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {α : Fin a → interval.carrier → X.carrier}
    {β : Fin c → circle.carrier → X.carrier} (h : IsListing T X φ v α β) :
    range φ = (fun p => p + v) '' T.carrier := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨⟨i, t⟩ | ⟨j, y⟩, rfl⟩ := h.bijective.surjective x
    · exact ⟨_, .inl (mem_iUnion.2 ⟨i, _, t.2, rfl⟩), (h.arc_eq i t).symm⟩
    · obtain ⟨t, -, rfl⟩ := exists_circlePoint y
      exact ⟨_, .inr (mem_iUnion.2 ⟨j, t, rfl⟩), (h.circle_eq j t).symm⟩
  · rintro ⟨q, hq | hq, rfl⟩
    · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hq
      exact ⟨_, h.arc_eq i ⟨t, ht⟩⟩
    · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hq
      exact ⟨_, h.circle_eq j t⟩

/-- **Agreement.**  The carriers of the tangles of width `w` and height `h` are the images of the
parametrised tangles in the box `[0, w] × [-1, 1] × [0, h]`. -/
theorem exists_carrier_eq_iff {A : Set (ℝ × ℝ × ℝ)} {w h : ℝ} (hw : 0 < w) (hh : 0 < h) :
    (∃ (a c : ℕ) (T : TangleB a c), T.width = w ∧ T.height = h ∧ T.carrier = A) ↔
      ∃ (X : CompactOrientedCurve) (φ : X.carrier → ℝ × ℝ × ℝ),
        IsParametrisedTangle X φ 0 w 0 h ∧ range φ = A := by
  constructor
  · rintro ⟨a, c, T, rfl, rfl, rfl⟩
    obtain ⟨X, φ, α, β, hL⟩ := exists_isListing_of_tangle T
    refine ⟨X, φ, ?_, ?_⟩
    · simpa using hL.isParametrisedTangle
    · rw [range_eq_image_carrier hL]
      exact (image_congr fun p _ => add_zero p).trans (image_id _)
  · rintro ⟨X, φ, hφ, rfl⟩
    obtain ⟨a, c, T, α, β, hTw, hTh, hL⟩ := (isParametrisedTangle_iff hw hh).1 hφ
    refine ⟨a, c, T, by rw [hTw, sub_zero], by rw [hTh, sub_zero], ?_⟩
    rw [range_eq_image_carrier hL]
    exact ((image_congr fun p _ => add_zero p).trans (image_id _)).symm

/-- A tangle with the image of another tangle in the same box has at least as many arcs and at
least as many closed curves. -/
theorem card_le_of_carrier_eq {a' c' : ℕ} {T : TangleB a c} {T' : TangleB a' c'}
    (hw : T.width = T'.width) (hh : T.height = T'.height) (hc : T.carrier = T'.carrier) :
    a ≤ a' ∧ c ≤ c' := by
  have hm : ∀ {m n}, T'.component n = T.component m → ∀ {m'}, T'.component n = T.component m' →
      m = m' := fun {m n} h {m'} h' => by
    obtain ⟨x, hx⟩ := T'.component_nonempty n
    exact T.eq_of_component_inter_nonempty ⟨x, h ▸ hx, h' ▸ hx⟩
  have hend : ∀ {b d b' d' : ℕ} {S : TangleB b d} {S' : TangleB b' d'}, S.width = S'.width →
      S.height = S'.height → ∀ i j, S.component (.inl i) ≠ S'.component (.inr j) :=
    fun {b d b' d' S S'} h1 h2 i j h => by
      obtain ⟨t, ht⟩ : S.arc i 0 ∈ S'.component (.inr j) := h ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
      have h3 := S'.circle_mem_openBox j t
      rw [ht, ← h1, ← h2] at h3
      exact TangleB.notMem_endLines_of_mem_openBox h3 (S.arc_zero_mem i)
  have ha : ∀ i, ∃ i', T'.component (.inl i') = T.component (.inl i) := fun i => by
    obtain ⟨i' | j', h⟩ := TangleB.exists_component_eq hc (.inl i)
    · exact ⟨i', h⟩
    · exact absurd h.symm (hend hw hh i j')
  have hb : ∀ j, ∃ j', T'.component (.inr j') = T.component (.inr j) := fun j => by
    obtain ⟨i' | j', h⟩ := TangleB.exists_component_eq hc (.inr j)
    · exact absurd h (hend hw.symm hh.symm i' j)
    · exact ⟨j', h⟩
  choose f hf using ha
  choose g hg using hb
  constructor
  · simpa using Fintype.card_le_of_injective f fun i j hij =>
      Sum.inl_injective (hm (hf i) (hij ▸ hf j))
  · simpa using Fintype.card_le_of_injective g fun i j hij =>
      Sum.inr_injective (hm (hg i) (hij ▸ hg j))

/-- The image of a tangle determines how many arcs and how many closed curves it has. -/
theorem card_eq_of_carrier_eq {a' c' : ℕ} {T : TangleB a c} {T' : TangleB a' c'}
    (hw : T.width = T'.width) (hh : T.height = T'.height) (hc : T.carrier = T'.carrier) :
    a = a' ∧ c = c' :=
  have h := card_le_of_carrier_eq hw hh hc
  have h' := card_le_of_carrier_eq hw.symm hh.symm hc.symm
  ⟨h.1.antisymm h'.1, h.2.antisymm h'.2⟩

/-- Two tangles in one box have the same image exactly when, after the directions of some curves
are reversed, they differ by an orientation-preserving change of parametrisation. -/
theorem carrier_eq_iff {T T' : TangleB a c} (hw : T.width = T'.width)
    (hh : T.height = T'.height) :
    T.carrier = T'.carrier ↔
      ∃ (s : Fin a → Bool) (r : Fin c → Bool), (T.reverse s r).IsReparam T' :=
  ⟨TangleB.exists_isReparam_reverse_of_carrier_eq hw hh, fun ⟨s, r, h⟩ => by
    rw [← TangleB.carrier_reverse T s r]
    exact TangleB.IsReparam.carrier_eq h⟩

end Checks.UnorientedTangle
