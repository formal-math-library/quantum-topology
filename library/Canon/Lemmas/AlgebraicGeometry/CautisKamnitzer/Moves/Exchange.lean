/-
Exchanges of the heights of distant caps, cups and crossings, on chains.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Moves.Relations

/-!
# Exchanges of heights on chains

Composing the correspondences of two distant elementary tangles in either order gives the same
relation between the outer chains, and in each order the middle chain is unique.  In the language
of the invariance proof: the projections of `W = π₁₂⁻¹ ∩ π₂₃⁻¹` to the outer factors are injective
on points over any algebra and have the same image for both orders.

## Main results

* `CautisKamnitzer.Chain.exists_crossRel_crossRel_iff`: two distant crossings commute.
* `CautisKamnitzer.Chain.exists_capRel_capRel_iff`: two caps.
* `CautisKamnitzer.Chain.exists_cupRel_capRel_iff`: a cup and a cap.
* `CautisKamnitzer.Chain.exists_crossRel_capRel_above_iff`,
  `CautisKamnitzer.Chain.exists_crossRel_capRel_below_iff`: a cap and a crossing.
-/

noncomputable section

namespace CautisKamnitzer

open Submodule

variable {A : Type} [CommRing A] {N n j l a b : ℕ}

namespace Chain

/-- Chains related by two distant crossings in succession are those agreeing off the two changed
members, and then the middle chain is unique. -/
theorem existsUnique_crossRel_crossRel_iff {L L'' : Chain A N n} (ha : a + 2 ≤ n)
    (hab : a + 2 ≤ b ∨ b + 2 ≤ a) :
    (∃! L' : Chain A N n, CrossRel a L L' ∧ CrossRel b L' L'') ↔
      ∀ k ≤ n, k ≠ a + 1 → k ≠ b + 1 → L.member k = L''.member k := by
  refine ⟨fun ⟨L', ⟨h₁, h₂⟩, _⟩ k hk e e' => (h₁ k hk e).trans (h₂ k hk e'), fun h => ?_⟩
  have e₀ := h a (by omega) (by omega) (by omega)
  have e₂ := h (a + 2) ha (by omega) (by omega)
  obtain ⟨L', hP, hL'⟩ := L.exists_update ha
    (L''.isMemberOfIndex_member (k := a + 1) (by omega))
    (e₀ ▸ L''.member_mono a.le_succ) (e₂ ▸ L''.member_mono (a + 1).le_succ)
    (e₀ ▸ L''.map_shift_member (by omega)) (e₂ ▸ L''.map_shift_member (by omega))
  refine ⟨L', ⟨fun k hk e => (hL' k hk e).symm, fun k hk e' => ?_⟩, fun K ⟨h₁, h₂⟩ => ?_⟩
  · rcases eq_or_ne k (a + 1) with rfl | e
    · exact hP
    · rw [hL' k hk e, h k hk e e']
  · refine CrossRel.eq_of_member_eq (a := a) (fun k hk e => ?_) ?_
    · rw [← h₁ k hk e, hL' k hk e]
    · rw [h₂ (a + 1) (by omega) (by omega), hP]

/-- Two distant crossings may be taken in either order. -/
theorem exists_crossRel_crossRel_iff {L L'' : Chain A N n} (ha : a + 2 ≤ n) (hb : b + 2 ≤ n)
    (hab : a + 2 ≤ b ∨ b + 2 ≤ a) :
    (∃ L' : Chain A N n, CrossRel a L L' ∧ CrossRel b L' L'') ↔
      ∃ L' : Chain A N n, CrossRel b L L' ∧ CrossRel a L' L'' := by
  constructor <;> rintro ⟨L', h₁, h₂⟩
  · exact ((existsUnique_crossRel_crossRel_iff hb hab.symm).2 fun k hk e e' =>
      (h₁ k hk e').trans (h₂ k hk e)).exists
  · exact ((existsUnique_crossRel_crossRel_iff ha hab).2 fun k hk e e' =>
      (h₁ k hk e').trans (h₂ k hk e)).exists

/-- Two distant caps may be taken in either order; the middle chains are unique by
`CapRel.left_unique`. -/
theorem exists_capRel_capRel_iff {M : Chain A N n} {K : Chain A N (n + 2 + 2)} (hjl : j + l ≤ n)
    (hN : n + 4 ≤ N) :
    (∃ L : Chain A N (n + 2), CapRel j M L ∧ CapRel (j + l + 2) L K) ↔
      ∃ L : Chain A N (n + 2), CapRel (j + l) M L ∧ CapRel j L K := by
  constructor
  · rintro ⟨L, h₁, h₂⟩
    obtain ⟨L', hL'⟩ := CapRel.exists_left (j := j) (L := K) (by omega) (by omega) (by
      rw [h₂.1 (j + 2) (by omega), h₁.mem (by omega), h₂.1 j (by omega)])
    refine ⟨L', ⟨fun k hk => ?_, fun k hk hkn => ?_⟩, hL'⟩
    · rcases le_total k j with hkj | hkj
      · rw [← hL'.1 k hkj, h₂.1 k (by omega), h₁.1 k hkj]
      · refine member_eq_of_comap_eq L' M (by omega) (by omega) (by omega) (by omega) ?_
        rw [← hL'.2 k hkj (by omega), h₂.1 (k + 2) (by omega), h₁.2 k hkj (by omega)]
    · rw [← h₁.2 k (by omega) hkn]
      refine member_eq_of_comap_eq L' L (by omega) (by omega) (by omega) (by omega) ?_
      rw [← hL'.2 (k + 2) (by omega) (by omega), h₂.2 (k + 2) (by omega) (by omega)]
  · rintro ⟨L, h₁, h₂⟩
    obtain ⟨L', hL'⟩ := CapRel.exists_left (j := j + l + 2) (L := K) (by omega) (by omega) (by
      rw [h₂.2 (j + l + 2) (by omega) (by omega), h₁.mem hjl,
        h₂.2 (j + l) (by omega) (by omega)])
    refine ⟨L', ⟨fun k hk => ?_, fun k hk hkn => ?_⟩, hL'⟩
    · rw [← hL'.1 k (by omega), h₂.1 k hk, h₁.1 k (by omega)]
    · rcases le_total k (j + l) with hkl | hkl
      · rw [← hL'.1 (k + 2) (by omega), h₂.2 k hk (by omega), h₁.1 k hkl]
      · rw [← h₁.2 k hkl hkn]
        refine member_eq_of_comap_eq L' L (by omega) (by omega) (by omega) (by omega) ?_
        rw [← hL'.2 (k + 2) (by omega) (by omega), h₂.2 (k + 2) (by omega) (by omega)]

/-- A cup above a distant cap may be moved below it. -/
theorem exists_cupRel_capRel_iff {M M' : Chain A N (n + 2)} (hjl : j + l ≤ n) (hN : n + 4 ≤ N) :
    (∃ L : Chain A N n, CapRel j L M ∧ CapRel (j + l) L M') ↔
      ∃ K : Chain A N (n + 2 + 2), CapRel (j + l + 2) M K ∧ CapRel j M' K := by
  constructor
  · rintro ⟨L, h₁, h₂⟩
    have e (k : ℕ) (hk : j + l ≤ k) (hkn : k ≤ n) : M.member (k + 2) = M'.member (k + 2) := by
      rw [h₁.2 k (by omega) hkn, h₂.2 k hk hkn]
    obtain ⟨K, hK, hP⟩ := CapRel.exists_right (j := j + l + 2) M (by omega) (by omega)
      (M'.isMemberOfIndex_comap (k := j + l + 1) (by omega) (by omega))
      (by
        rw [h₁.2 (j + l) (by omega) hjl, ← h₂.1 (j + l) le_rfl]
        exact comap_mono (M'.member_mono (j + l).le_succ))
      (by
        rw [M'.map_comap_member (by omega) (by omega), e (j + l) le_rfl hjl]
        exact M'.member_mono (j + l + 1).le_succ)
    refine ⟨K, hK, fun k hk => ?_, fun k hk hkn => ?_⟩
    · rw [hK.1 k (by omega), h₁.1 k hk, h₂.1 k (by omega)]
    · rcases lt_trichotomy k (j + l + 1) with hkl | rfl | hkl
      · rw [hK.1 (k + 2) (by omega), h₁.2 k hk (by omega), h₂.1 k (by omega)]
      · exact hP
      · obtain ⟨i, rfl⟩ : ∃ i, k = i + 2 := ⟨k - 2, by omega⟩
        rw [hK.2 (i + 2) (by omega) hkn, e i (by omega) (by omega)]
  · rintro ⟨K, h₁, h₂⟩
    obtain ⟨L, hL⟩ := CapRel.exists_left (j := j) (L := M) (by omega) (by omega) (by
      rw [← h₁.1 (j + 2) (by omega), h₂.mem (by omega), h₁.1 j (by omega)])
    refine ⟨L, hL, fun k hk => ?_, fun k hk hkn => ?_⟩
    · rcases le_total k j with hkj | hkj
      · rw [← h₂.1 k hkj, h₁.1 k (by omega), hL.1 k hkj]
      · refine member_eq_of_comap_eq M' L (by omega) (by omega) (by omega) (by omega) ?_
        rw [← hL.2 k hkj (by omega), ← h₂.2 k hkj (by omega), h₁.1 (k + 2) (by omega)]
    · rw [← hL.2 k (by omega) hkn]
      refine member_eq_of_comap_eq M' M (by omega) (by omega) (by omega) (by omega) ?_
      rw [← h₂.2 (k + 2) (by omega) (by omega), h₁.2 (k + 2) (by omega) (by omega)]

/-- The longer middle chain of a cup and a distant cap is unique. -/
theorem cupRel_capRel_unique {M M' : Chain A N (n + 2)} {K K' : Chain A N (n + 2 + 2)}
    (hjl : j + l ≤ n) (h₁ : CapRel (j + l + 2) M K) (h₂ : CapRel j M' K)
    (h₁' : CapRel (j + l + 2) M K') (h₂' : CapRel j M' K') : K = K' :=
  h₁.right_unique h₁' <| by
    rw [h₂.2 (j + l + 1) (by omega) (by omega), h₂'.2 (j + l + 1) (by omega) (by omega)]

/-- A cap and a crossing to the right of it may be taken in either order. -/
theorem exists_crossRel_capRel_above_iff {M : Chain A N n} {L : Chain A N (n + 2)}
    (hjl : j + l + 2 ≤ n) (hN : n + 2 ≤ N) :
    (∃ M' : Chain A N n, CrossRel (j + l) M M' ∧ CapRel j M' L) ↔
      ∃ L' : Chain A N (n + 2), CapRel j M L' ∧ CrossRel (j + l + 2) L' L := by
  constructor
  · rintro ⟨M', h₁, h₂⟩
    have e (k : ℕ) (hk : j ≤ k) (hkn : k ≤ n) (hne : k ≠ j + l + 1) :
        L.member (k + 2) = (M.member k).comap (shift A N) := by
      rw [h₂.2 k hk hkn, h₁ k hkn hne]
    obtain ⟨L', hP, hL'⟩ := L.exists_update (a := j + l + 2) (by omega)
      (M.isMemberOfIndex_comap (k := j + l + 1) (by omega) (by omega))
      (by
        rw [e (j + l) (by omega) (by omega) (by omega)]
        exact comap_mono (M.member_mono (j + l).le_succ))
      (by
        rw [e (j + l + 2) (by omega) hjl (by omega)]
        exact comap_mono (M.member_mono (j + l + 1).le_succ))
      (by
        rw [M.map_comap_member (by omega) (by omega), e (j + l) (by omega) (by omega) (by omega)]
        exact map_le_iff_le_comap.1 (M.map_shift_member (by omega)))
      (by
        rw [e (j + l + 2) (by omega) hjl (by omega), M.map_comap_member hjl (by omega)]
        exact map_le_iff_le_comap.1 (M.map_shift_member (by omega)))
    refine ⟨L', ⟨fun k hk => ?_, fun k hk hkn => ?_⟩, fun k hk hne => hL' k hk hne⟩
    · rw [hL' k (by omega) (by omega), h₂.1 k hk, h₁ k (by omega) (by omega)]
    · rcases eq_or_ne k (j + l + 1) with rfl | hne
      · exact hP
      · rw [hL' (k + 2) (by omega) (by omega), e k hk hkn hne]
  · rintro ⟨L', h₁, h₂⟩
    obtain ⟨M', hM'⟩ := CapRel.exists_left (j := j) (L := L) (by omega) hN (by
      rw [← h₂ (j + 2) (by omega) (by omega), h₁.mem (by omega), h₂ j (by omega) (by omega)])
    refine ⟨M', fun k hk hne => ?_, hM'⟩
    rcases le_total k j with hkj | hkj
    · rw [← h₁.1 k hkj, h₂ k (by omega) (by omega), hM'.1 k hkj]
    · refine member_eq_of_comap_eq M M' hk hk (by omega) (by omega) ?_
      rw [← h₁.2 k hkj hk, ← hM'.2 k hkj hk, h₂ (k + 2) (by omega) (by omega)]

/-- The longer middle chain of a cap and a crossing to the right of it is unique. -/
theorem capRel_crossRel_above_unique {M : Chain A N n} {L L' K : Chain A N (n + 2)}
    (hjl : j + l + 2 ≤ n) (h₁ : CapRel j M L') (h₂ : CrossRel (j + l + 2) L' L)
    (h₁' : CapRel j M K) (h₂' : CrossRel (j + l + 2) K L) : L' = K :=
  CrossRel.eq_of_member_eq (a := j + l + 2)
    (fun k hk hne => (h₂ k hk hne).trans (h₂' k hk hne).symm) <| by
    rw [h₁.2 (j + l + 1) (by omega) (by omega), h₁'.2 (j + l + 1) (by omega) (by omega)]

/-- A cap and a crossing to the left of it may be taken in either order. -/
theorem exists_crossRel_capRel_below_iff {M : Chain A N n} {L : Chain A N (n + 2)}
    (hab : a + 2 ≤ b) (hb : b ≤ n) (hN : n + 2 ≤ N) :
    (∃ M' : Chain A N n, CrossRel a M M' ∧ CapRel b M' L) ↔
      ∃ L' : Chain A N (n + 2), CapRel b M L' ∧ CrossRel a L' L := by
  constructor
  · rintro ⟨M', h₁, h₂⟩
    have e (k : ℕ) (hk : k ≤ b) (hne : k ≠ a + 1) : L.member k = M.member k := by
      rw [h₂.1 k hk, h₁ k (by omega) hne]
    obtain ⟨L', hP, hL'⟩ := L.exists_update (a := a) (by omega)
      (M.isMemberOfIndex_member (k := a + 1) (by omega))
      (e a (by omega) (by omega) ▸ M.member_mono a.le_succ)
      (e (a + 2) hab (by omega) ▸ M.member_mono (a + 1).le_succ)
      (e a (by omega) (by omega) ▸ M.map_shift_member (by omega))
      (e (a + 2) hab (by omega) ▸ M.map_shift_member (by omega))
    refine ⟨L', ⟨fun k hk => ?_, fun k hk hkn => ?_⟩, fun k hk hne => hL' k hk hne⟩
    · rcases eq_or_ne k (a + 1) with rfl | hne
      · exact hP
      · rw [hL' k (by omega) hne, e k hk hne]
    · rw [hL' (k + 2) (by omega) (by omega), h₂.2 k hk hkn, h₁ k hkn (by omega)]
  · rintro ⟨L', h₁, h₂⟩
    obtain ⟨M', hM'⟩ := CapRel.exists_left (j := b) (L := L) hb hN (by
      rw [← h₂ (b + 2) (by omega) (by omega), h₁.mem hb, h₂ b (by omega) (by omega)])
    refine ⟨M', fun k hk hne => ?_, hM'⟩
    rcases le_total k b with hkb | hkb
    · rw [← h₁.1 k hkb, h₂ k (by omega) hne, hM'.1 k hkb]
    · refine member_eq_of_comap_eq M M' hk hk (by omega) (by omega) ?_
      rw [← h₁.2 k hkb hk, ← hM'.2 k hkb hk, h₂ (k + 2) (by omega) (by omega)]

/-- The longer middle chain of a cap and a crossing to the left of it is unique. -/
theorem capRel_crossRel_below_unique {M : Chain A N n} {L L' K : Chain A N (n + 2)}
    (hab : a + 2 ≤ b) (h₁ : CapRel b M L') (h₂ : CrossRel a L' L)
    (h₁' : CapRel b M K) (h₂' : CrossRel a K L) : L' = K :=
  CrossRel.eq_of_member_eq (a := a) (fun k hk hne => (h₂ k hk hne).trans (h₂' k hk hne).symm) <| by
    rw [h₁.1 (a + 1) (by omega), h₁'.1 (a + 1) (by omega)]

end Chain

end CautisKamnitzer
