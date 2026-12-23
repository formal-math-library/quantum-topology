/-
Ladders in a strip and the regions between their rungs.
-/
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic.Linarith

/-!
# Ladders

A ladder in the strip `ℝ × [0, 1]` has straight rungs from the bottom to the top whose two ends
never move back and never both stay.  Between consecutive rungs lie zones: triangles if one end
stays, quadrilaterals otherwise.  Their interiors are connected and disjoint from the other closed
zones, so a map of the strip makes each of them a region of what its sides cut.

## Main definitions and results

* `FinePattern.Ladder`, `FinePattern.Ladder.rung`, `FinePattern.Ladder.zone`.
* `FinePattern.Ladder.closure_zone`: the closed zone is the closure of the zone.
* `FinePattern.Ladder.exists_mem_closedZone`: the closed zones cover.
* `FinePattern.Ladder.notMem_closedZone`: a zone meets no other closed zone.
* `FinePattern.Ladder.closure_image_zone`, `FinePattern.Ladder.isPreconnected_image_zone`.
-/

noncomputable section

open Set

namespace FinePattern

/-- Rungs across a strip that move forward. -/
structure Ladder where
  /-- The lower ends. -/
  lo : ℤ → ℝ
  /-- The upper ends. -/
  hi : ℤ → ℝ
  /-- The lower ends never move back. -/
  lo_mono : Monotone lo
  /-- The upper ends never move back. -/
  hi_mono : Monotone hi
  /-- One of the ends moves at each step. -/
  lt_succ : ∀ k, lo k + hi k < lo (k + 1) + hi (k + 1)

namespace Ladder

variable (L : Ladder) (k : ℤ)

/-- The point of a rung at a height. -/
def rung (s : ℝ) : ℝ := (1 - s) * L.lo k + s * L.hi k

/-- The open zone after a rung. -/
def zone : Set (ℝ × ℝ) :=
  {z | z.2 ∈ Ioo (0 : ℝ) 1 ∧ L.rung k z.2 < z.1 ∧ z.1 < L.rung (k + 1) z.2}

/-- The closed zone after a rung. -/
def closedZone : Set (ℝ × ℝ) :=
  {z | z.2 ∈ Icc (0 : ℝ) 1 ∧ L.rung k z.2 ≤ z.1 ∧ z.1 ≤ L.rung (k + 1) z.2}

@[simp] theorem rung_zero : L.rung k 0 = L.lo k := by simp [rung]

@[simp] theorem rung_one : L.rung k 1 = L.hi k := by simp [rung]

theorem continuous_rung : Continuous (L.rung k) := by
  unfold rung
  fun_prop

theorem rung_mono {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : Monotone fun j => L.rung j s :=
  fun i j hij => by
    show L.rung i s ≤ L.rung j s
    unfold rung
    exact add_le_add (mul_le_mul_of_nonneg_left (L.lo_mono hij) (sub_nonneg.2 hs.2))
      (mul_le_mul_of_nonneg_left (L.hi_mono hij) hs.1)

/-- Strictly inside the strip the rungs are apart. -/
theorem rung_lt {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : L.rung k s < L.rung (k + 1) s := by
  have h₁ := L.lo_mono (show k ≤ k + 1 by omega)
  have h₂ := L.hi_mono (show k ≤ k + 1 by omega)
  have h₃ := L.lt_succ k
  unfold rung
  rcases h₁.eq_or_lt with e | h
  · rw [e]
    linarith [mul_lt_mul_of_pos_left (show L.hi k < L.hi (k + 1) by linarith) hs.1]
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h (sub_pos.2 hs.2))
      (mul_le_mul_of_nonneg_left h₂ hs.1.le)

theorem zone_subset_closedZone : L.zone k ⊆ L.closedZone k :=
  fun _ ⟨h, h₁, h₂⟩ => ⟨Ioo_subset_Icc_self h, h₁.le, h₂.le⟩

theorem zone_nonempty : (L.zone k).Nonempty := by
  obtain ⟨r, hr⟩ := nonempty_Ioo.2 (L.rung_lt k (s := 1 / 2) ⟨by norm_num, by norm_num⟩)
  exact ⟨(r, 1 / 2), ⟨by norm_num, by norm_num⟩, hr⟩

theorem isClosed_closedZone : IsClosed (L.closedZone k) := by
  simp only [closedZone, ofPred_and]
  exact (isClosed_Icc.preimage continuous_snd).inter
    ((isClosed_le ((L.continuous_rung k).comp continuous_snd) continuous_fst).inter
      (isClosed_le continuous_fst ((L.continuous_rung (k + 1)).comp continuous_snd)))

/-- A zone is open in the plane. -/
theorem isOpen_zone : IsOpen (L.zone k) := by
  simp only [zone, ofPred_and]
  exact (isOpen_Ioo.preimage continuous_snd).inter
    ((isOpen_lt ((L.continuous_rung k).comp continuous_snd) continuous_fst).inter
      (isOpen_lt continuous_fst ((L.continuous_rung (k + 1)).comp continuous_snd)))

theorem isCompact_closedZone : IsCompact (L.closedZone k) := by
  refine (show IsCompact (Icc (min (L.lo k) (L.hi k)) (max (L.lo (k + 1)) (L.hi (k + 1))) ×ˢ
    Icc (0 : ℝ) 1) from isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    (L.isClosed_closedZone k) ?_
  rintro ⟨r, s⟩ ⟨hs, h₁, h₂⟩
  refine ⟨⟨le_trans ?_ h₁, le_trans h₂ ?_⟩, hs⟩
  · calc min (L.lo k) (L.hi k) = (1 - s) * min (L.lo k) (L.hi k) + s * min (L.lo k) (L.hi k) := by
          ring
      _ ≤ L.rung k s := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.2 hs.2))
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hs.1)
  · calc L.rung (k + 1) s ≤ (1 - s) * max (L.lo (k + 1)) (L.hi (k + 1)) +
          s * max (L.lo (k + 1)) (L.hi (k + 1)) := add_le_add
            (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.2 hs.2))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hs.1)
      _ = _ := by ring

theorem convex_zone : Convex ℝ (L.zone k) := by
  rintro ⟨r, s⟩ ⟨hs, h₁, h₂⟩ ⟨r', s'⟩ ⟨hs', h₁', h₂'⟩ a b ha hb hab
  have hlin : ∀ j, L.rung j (a * s + b * s') = a * L.rung j s + b * L.rung j s' := fun j => by
    obtain rfl : b = 1 - a := by linarith
    unfold rung
    ring
  refine ⟨convex_Ioo 0 1 hs hs' ha hb hab, ?_, ?_⟩ <;>
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul, hlin]
  · rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_add] at hab
      simpa [hab] using h₁'
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h₁ ha')
        (mul_le_mul_of_nonneg_left h₁'.le hb)
  · rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_add] at hab
      simpa [hab] using h₂'
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h₂ ha')
        (mul_le_mul_of_nonneg_left h₂'.le hb)

/-- **The closed zone is the closure of the zone.** -/
theorem closure_zone : closure (L.zone k) = L.closedZone k := by
  refine (closure_minimal (L.zone_subset_closedZone k) (L.isClosed_closedZone k)).antisymm ?_
  rintro ⟨r, s⟩ ⟨hs, h₁, h₂⟩
  obtain ⟨⟨r₀, s₀⟩, hs₀, h₁₀, h₂₀⟩ := L.zone_nonempty k
  have hsub : (fun t : ℝ => ((1 - t) * r + t * r₀, (1 - t) * s + t * s₀)) '' Ioo 0 1 ⊆
      L.zone k := by
    rintro _ ⟨t, ⟨ht₀, ht₁⟩, rfl⟩
    have hlin : ∀ j, L.rung j ((1 - t) * s + t * s₀) =
        (1 - t) * L.rung j s + t * L.rung j s₀ := fun j => by unfold rung; ring
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [hlin]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hs.1) (mul_pos ht₀ hs₀.1)
    · linarith [mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.2 ht₁.le),
        mul_lt_mul_of_pos_left hs₀.2 ht₀]
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h₁ (by linarith))
        (mul_lt_mul_of_pos_left h₁₀ ht₀)
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h₂ (by linarith))
        (mul_lt_mul_of_pos_left h₂₀ ht₀)
  refine closure_mono hsub ?_
  have h := mem_closure_image (f := fun t : ℝ => ((1 - t) * r + t * r₀, (1 - t) * s + t * s₀))
    (s := Ioo (0 : ℝ) 1) (x := 0)
    (Continuous.continuousAt (by fun_prop)) (by rw [closure_Ioo zero_ne_one]; simp)
  simpa using h

/-- **A zone meets no other closed zone.** -/
theorem notMem_closedZone {j : ℤ} (hjk : j ≠ k) {z : ℝ × ℝ} (hz : z ∈ L.zone k) :
    z ∉ L.closedZone j := by
  rintro ⟨hs, h₁, h₂⟩
  obtain ⟨-, h₁', h₂'⟩ := hz
  rcases lt_or_gt_of_ne hjk with h | h
  · exact (h₁'.trans_le h₂).not_ge (L.rung_mono hs (show j + 1 ≤ k by omega))
  · exact (h₁.trans_lt h₂').not_ge (L.rung_mono hs (show k + 1 ≤ j by omega))

/-- **The closed zones cover between any two rungs.** -/
theorem exists_mem_closedZone {j m : ℤ} (hjm : j < m) {z : ℝ × ℝ} (hs : z.2 ∈ Icc (0 : ℝ) 1)
    (h₁ : L.rung j z.2 ≤ z.1) (h₂ : z.1 ≤ L.rung m z.2) :
    ∃ i, j ≤ i ∧ i < m ∧ z ∈ L.closedZone i := by
  have aux : ∀ m, j + 1 ≤ m → z.1 ≤ L.rung m z.2 → ∃ i, j ≤ i ∧ i < m ∧ z ∈ L.closedZone i := by
    intro m hm
    induction m, hm using Int.leInduction with
    | base => exact fun h => ⟨j, le_rfl, by omega, hs, h₁, h⟩
    | succ n hn ih =>
      intro h
      rcases le_total z.1 (L.rung n z.2) with hle | hle
      · obtain ⟨i, hi, hi', hi''⟩ := ih hle
        exact ⟨i, hi, by omega, hi''⟩
      · exact ⟨n, by omega, by omega, hs, hle, h⟩
  exact aux m hjm h₂

/-- What a closed zone has more than the zone: its rungs, its bottom and its top. -/
theorem closedZone_diff_zone :
    L.closedZone k \ L.zone k ⊆ {z | z.2 ∈ Icc (0 : ℝ) 1 ∧
      (z.1 = L.rung k z.2 ∨ z.1 = L.rung (k + 1) z.2 ∨
        (z.2 = 0 ∧ z.1 ∈ Icc (L.lo k) (L.lo (k + 1))) ∨
        (z.2 = 1 ∧ z.1 ∈ Icc (L.hi k) (L.hi (k + 1))))} := by
  rintro ⟨r, s⟩ ⟨⟨hs, h₁, h₂⟩, hn⟩
  refine ⟨hs, ?_⟩
  rcases hs.1.eq_or_lt with rfl | hs₀
  · exact .inr (.inr (.inl ⟨rfl, by simpa using h₁, by simpa using h₂⟩))
  rcases hs.2.eq_or_lt with rfl | hs₁
  · exact .inr (.inr (.inr ⟨rfl, by simpa using h₁, by simpa using h₂⟩))
  rcases h₁.eq_or_lt with e | h₁'
  · exact .inl e.symm
  rcases h₂.eq_or_lt with e | h₂'
  · exact .inr (.inl e)
  · exact absurd ⟨⟨hs₀, hs₁⟩, h₁', h₂'⟩ hn

variable {W : Type*} [TopologicalSpace W] {Φ : ℝ × ℝ → W} (hΦ : ContinuousOn Φ (L.closedZone k))
include hΦ

/-- The image of a zone is connected. -/
theorem isPreconnected_image_zone : IsPreconnected (Φ '' L.zone k) :=
  (L.convex_zone k).isPreconnected.image Φ (hΦ.mono (L.zone_subset_closedZone k))

/-- The closure of the image of a zone is the image of the closed zone. -/
theorem closure_image_zone [T2Space W] : closure (Φ '' L.zone k) = Φ '' L.closedZone k := by
  refine (closure_minimal (image_mono (L.zone_subset_closedZone k))
    ((L.isCompact_closedZone k).image_of_continuousOn hΦ).isClosed).antisymm ?_
  rw [← L.closure_zone k]
  exact (hΦ.mono (L.closure_zone k).subset).image_closure

end Ladder

end FinePattern

end
