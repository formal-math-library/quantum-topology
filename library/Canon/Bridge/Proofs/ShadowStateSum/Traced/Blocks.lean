import Canon.Bridge.Proofs.ShadowStateSum.Picture.BlockRow
import Canon.Bridge.Proofs.ShadowStateSum.Picture.UsedLink
import Canon.Bridge.Proofs.ShadowStateSum.Traced.BlockMeets
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.Picture.BlocksTraced

/-!
# A link along the used arcs of a row below the sorting

Below the height `25` a link of the used pieces of a row of pattern blocks has only the points of
the used arcs continued up to that height, and it runs along each of them. So a point there is
simple unless the shadow of another used arc of its block is on it.

## Main definitions

* `Canon.ShadowRow.blockArc`: an arc in its place; `Canon.ShadowRow.IsUsedArc`: it is used;
* `Canon.ShadowRow.topPoint`: its ends at the height `25`.

## Main results

* `Canon.ShadowRow.IsBlockRow.exists_eq_usedArc`, `Canon.ShadowRow.IsBlockRow.follows_usedArc`,
  `Canon.ShadowRow.IsBlockRow.isSimplePoint_blockArc`.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Canon.ShadowRow

open ChainMail CraneYetter Link
open Geometry.SimplicialComplex.ShadowPicture (BlockPattern)

attribute [local instance high] instBEqOfDecidableEq

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {σ : Type} [DecidableEq σ] {ν : Type*}

/-- An arc of a block in its place. -/
def blockArc (place : ν → ℕ) (P : ν → BlockPattern) (z : ν × Fin 10) (s : ℝ) : E :=
  blockShift (place z.1) + (P z.1).arcs.arc z.2 s

/-- The time at which an end of an arc is at the height `25`. -/
def topTime (e : Bool) : ℝ := if e then 7 / 2 else -5 / 2

/-- An end of an arc at the height `25`. -/
def topPoint (place : ν → ℕ) (P : ν → BlockPattern) (ξ : ν) (q : Fin 10 × Bool) : E :=
  blockArc place P (ξ, q.1) (topTime q.2)

/-- The arc is used: its first end is on a used strand. -/
def IsUsedArc (P : ν → BlockPattern) (side : ν → Fin 5 → σ × Bool) (used : σ → Finset (Fin 4))
    (z : ν × Fin 10) : Prop :=
  ((P z.1).endAt z.2 false).2 ∈ sideUsed used (side z.1 ((P z.1).endAt z.2 false).1)

theorem topTime_mem (e : Bool) : topTime e ∈ Icc (-5 / 2 : ℝ) (7 / 2) := by
  cases e <;> norm_num [topTime]

theorem topTime_notMem_Ioo (e : Bool) : topTime e ∉ Ioo (0 : ℝ) 1 := by
  cases e <;> norm_num [topTime]

theorem blockArc_injective (place : ν → ℕ) (P : ν → BlockPattern) (ξ : ν) (j : Fin 10) :
    Function.Injective (blockArc place P (ξ, j)) := fun s t e => by
  refine congrArg Prod.fst (((P ξ).arcs.ribbonTube_inj j j (s, 0) (t, 0) (by norm_num) (by norm_num)
    ?_).2)
  rw [ribbonTube_zero, ribbonTube_zero]
  exact add_left_cancel e

theorem contDiff_blockArc (place : ν → ℕ) (P : ν → BlockPattern) (z : ν × Fin 10) :
    ContDiff ℝ ∞ (blockArc place P z) :=
  contDiff_const.add ((P z.1).arcs.contDiff_arc z.2)

theorem hasDerivAt_groundPoint_blockArc (place : ν → ℕ) (P : ν → BlockPattern) (z : ν × Fin 10)
    (s : ℝ) : HasDerivAt (fun v => groundPoint (blockArc place P z v))
      (deriv (fun v => groundPoint ((P z.1).arcs.arc z.2 v)) s) s := by
  have hd := hasDerivAt_groundPoint
    (((P z.1).arcs.contDiff_arc z.2).differentiable (by simp) s).hasDerivAt
  rw [hd.deriv]
  refine (hd.const_add ((80 * (place z.1 : ℝ)), (0 : ℝ))).congr_of_eventuallyEq
    (.of_forall fun v => ?_)
  simp only [blockArc, groundPoint_blockShift_add]
  simp [groundPoint]

variable {L L' : List (σ × Bool)} {dir : σ → Fin 4 → Bool} {place : ν → ℕ}
  {P : ν → BlockPattern} {side : ν → Fin 5 → σ × Bool} {used : σ → Finset (Fin 4)}

namespace IsBlockRow

variable (R : IsBlockRow L L' dir place (fun ξ => (P ξ).arcs) side)
include R

/-- Out of its block an arc is upright over a strand of a side. -/
theorem blockArc_eq_rowStrand (ξ : ν) (a : Fin 10) (s : ℝ) :
    (s ≤ 0 → 45 / 2 - s ≤ 25 → blockArc place P (ξ, a) s =
        rowStrand L L' (side ξ ((P ξ).endAt a false).1) ((P ξ).endAt a false).2 (45 / 2 - s)) ∧
      (1 ≤ s → 43 / 2 + s ≤ 25 → blockArc place P (ξ, a) s =
        rowStrand L L' (side ξ ((P ξ).endAt a true).1) ((P ξ).endAt a true).2 (43 / 2 + s)) := by
  have key : ∀ (c : Bool) (h : ℝ), h ≤ 25 →
      blockShift (place ξ) + !₂[16 * (((P ξ).endAt a c).1 : ℕ) +
          (strandPlace ((P ξ).endAt a c).2).1, h, (strandPlace ((P ξ).endAt a c).2).2] =
        rowStrand L L' (side ξ ((P ξ).endAt a c).1) ((P ξ).endAt a c).2 h := fun c h hh => by
    rw [rowStrand, rowLeg_of_le _ hh]
    simp only [R.idxOf_side]
    ext i
    fin_cases i <;> simp [blockShift]
    ring
  constructor <;> intro h0 h1
  · rw [blockArc, (P ξ).arcs.arc_before a s h0, ← key false _ h1]
    rfl
  · rw [blockArc, (P ξ).arcs.arc_after a s h0, ← key true _ h1]
    simp only [BlockPattern.arcs_endAt]
    congr 2
    ring_nf

/-- The ends of an arc at the height `25` are on the strands of its sides. -/
theorem topPoint_eq_rowStrand (ξ : ν) (q : Fin 10 × Bool) :
    topPoint place P ξ q =
      rowStrand L L' (side ξ ((P ξ).endAt q.1 q.2).1) ((P ξ).endAt q.1 q.2).2 25 := by
  obtain ⟨j, e⟩ := q
  cases e
  · rw [topPoint, topTime, if_neg Bool.false_ne_true,
      (R.blockArc_eq_rowStrand ξ j _).1 (by norm_num) (by norm_num)]
    norm_num
  · rw [topPoint, topTime, if_pos rfl,
      (R.blockArc_eq_rowStrand ξ j _).2 (by norm_num) (by norm_num)]
    norm_num

/-- Arcs of different blocks lie apart in the plane. -/
theorem eq_of_groundPoint {ξ η : ν} {a c : Fin 10} {s t : ℝ}
    (hs : s ∈ Icc (-5 / 2 : ℝ) (7 / 2)) (ht : t ∈ Icc (-5 / 2 : ℝ) (7 / 2))
    (e : groundPoint (blockArc place P (ξ, a) s) = groundPoint (blockArc place P (η, c) t)) :
    ξ = η ∧ groundPoint ((P ξ).arcs.arc a s) = groundPoint ((P η).arcs.arc c t) := by
  rw [blockArc, blockArc, groundPoint_blockShift_add, groundPoint_blockShift_add,
    Prod.mk.injEq] at e
  obtain ⟨x0, x1⟩ := (CraneYetter.IsBlockRow.arc_low (B := fun ξ => (P ξ).arcs) ξ a hs).1
  obtain ⟨y0, y1⟩ := (CraneYetter.IsBlockRow.arc_low (B := fun ξ => (P ξ).arcs) η c ht).1
  obtain rfl : ξ = η := R.injective_place (by
    rcases lt_trichotomy (place ξ) (place η) with h | h | h
    · have : (place ξ : ℝ) + 1 ≤ place η := by exact_mod_cast h
      linarith [e.1]
    · exact h
    · have : (place η : ℝ) + 1 ≤ place ξ := by exact_mod_cast h
      linarith [e.1])
  exact ⟨rfl, Prod.ext (by simp [groundPoint]; linarith [e.1]) (by simpa [groundPoint] using e.2)⟩

variable {K : Link} (hK : R.rowArcs.IsUsedLink used K)
include hK

/-- A used arc has both its ends on used strands. -/
theorem mem_sideUsed_endAt {ξ : ν} {j : Fin 10} (hj : IsUsedArc P side used (ξ, j)) (e : Bool) :
    ((P ξ).endAt j e).2 ∈ sideUsed used (side ξ ((P ξ).endAt j e).1) := by
  cases e
  · exact hj
  · exact (hK.used_left_iff (ξ, j)).1 hj

/-- An arc with an end on a used strand is used. -/
theorem isUsedArc_of_endAt {ξ : ν} {j : Fin 10} {e : Bool}
    (h : ((P ξ).endAt j e).2 ∈ sideUsed used (side ξ ((P ξ).endAt j e).1)) :
    IsUsedArc P side used (ξ, j) := by
  cases e
  · exact h
  · exact (hK.used_left_iff (ξ, j)).2 h

/-- The link runs forwards along a used arc up to the height `25` on both sides. -/
theorem follows_usedArc {ξ : ν} {j : Fin 10} (hj : IsUsedArc P side used (ξ, j)) :
    K.Follows true (blockArc place P (ξ, j)) (Icc (-5 / 2) (7 / 2)) := by
  have hp : Differentiable ℝ (blockArc place P (ξ, j)) :=
    (contDiff_blockArc place P (ξ, j)).differentiable (by simp)
  have h25 := twentyFive_le_stepStart L'.length
  have mem : ∀ (x : σ × Bool) (m : Fin 4) (u : ℝ), 45 / 2 < u → u ≤ 25 →
      u ∈ rowInterval L' x m := fun x m u h₀ h₁ => ⟨h₀, by
    have := (rowRadius_mem (L' := L') x m).2
    simp only [archHeight]
    linarith⟩
  intro s hs
  rcases le_or_gt s (-1) with h | h
  · have hl := follows_of_eqOn (e := false) (a := 45 / 2)
      (hK.follows_leg (R.mem_sideUsed_endAt hK hj false)) hp
      (J := Icc (-5 / 2) (-1 / 2)) (uniqueDiffOn_Icc (by norm_num))
      (fun u hu => mem _ _ _ (by simp [dirSign]; linarith [hu.2])
        (by simp [dirSign]; linarith [hu.1]))
      fun u hu => by
        rw [(R.blockArc_eq_rowStrand ξ j u).1 (by linarith [hu.2]) (by linarith [hu.1])]
        simp [dirSign, sub_eq_add_neg]
    rw [show pairDir dir (side ξ ((P ξ).endAt j false).1) ((P ξ).endAt j false).2 = false from
      R.pairDir_endAt ξ j false] at hl
    exact hl s ⟨hs.1, by linarith⟩
  rcases lt_or_ge s 2 with h' | h'
  · exact hK.follows_arc (a := (ξ, j)) hj s ⟨h, h'⟩
  · have hl := follows_of_eqOn (e := true) (a := 43 / 2)
      (hK.follows_leg (R.mem_sideUsed_endAt hK hj true)) hp
      (J := Icc (3 / 2) (7 / 2)) (uniqueDiffOn_Icc (by norm_num))
      (fun u hu => mem _ _ _ (by simp [dirSign]; linarith [hu.1])
        (by simp [dirSign]; linarith [hu.2]))
      fun u hu => by
        rw [(R.blockArc_eq_rowStrand ξ j u).2 (by linarith [hu.1]) (by linarith [hu.2])]
        simp [dirSign]
    rw [show pairDir dir (side ξ ((P ξ).endAt j true).1) ((P ξ).endAt j true).2 = true from
      R.pairDir_endAt ξ j true] at hl
    exact hl s ⟨by linarith, hs.2⟩

/-- **Below the height `25` the link has only the points of used arcs.** -/
theorem exists_eq_usedArc {q : E} (hq : q ∈ K.image) (h25 : q 1 ≤ 25) :
    ∃ z, IsUsedArc P side used z ∧ ∃ s ∈ Icc (-5 / 2 : ℝ) (7 / 2), q = blockArc place P z s := by
  have hst := twentyFive_le_stepStart L'.length
  rcases lt_or_ge (45 / 2) (q 1) with h | h
  · obtain ⟨x, m, hm, e⟩ := hK.exists_eq_rowStrand_of_mid hq h (h25.trans hst)
    obtain ⟨ξ, k, rfl⟩ := R.exists_side x
    obtain ⟨⟨a, c⟩, hac⟩ := (P ξ).bijective_endAt.2 (k, m)
    simp only at hac
    have hk : ((P ξ).endAt a c).1 = k ∧ ((P ξ).endAt a c).2 = m := by simp [hac]
    have hu : IsUsedArc P side used (ξ, a) :=
      R.isUsedArc_of_endAt hK (e := c) (by rw [hk.1, hk.2]; exact hm)
    cases c
    · refine ⟨(ξ, a), hu, 45 / 2 - q 1, ⟨by linarith, by linarith⟩, e.trans ?_⟩
      rw [(R.blockArc_eq_rowStrand ξ a _).1 (by linarith) (by linarith), hk.1, hk.2,
        sub_sub_cancel]
    · refine ⟨(ξ, a), hu, q 1 - 43 / 2, ⟨by linarith, by linarith⟩, e.trans ?_⟩
      rw [(R.blockArc_eq_rowStrand ξ a _).2 (by linarith) (by linarith), hk.1, hk.2,
        add_sub_cancel]
  · rcases hK.pieces hq with
      ⟨x, m, -, u, hu, rfl⟩ | ⟨c, m, -, t, ht, rfl⟩ | ⟨c, θ, -, rfl⟩ | ⟨z, hz, t, ht, rfl⟩
    · rw [rowStrand_apply_one] at h
      linarith [hu.1]
    · rw [rowArch_apply_one] at h
      obtain ⟨r0, r1⟩ := rowRadius_mem (L' := L') ((c, true) : σ × Bool) m
      have := neg_three_halves_le_archRise (t := t) (abs_le.2 ⟨ht.1.le, ht.2.le⟩)
      simp only [archHeight] at h
      nlinarith
    · simp [pairMeridian, joinHeight] at h
      linarith [Real.neg_one_le_sin θ]
    · exact ⟨z, hz, t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩

/-- A point of a used arc is simple unless another used point of its block is over its place. -/
theorem isSimplePoint_blockArc {ξ : ν} {j : Fin 10} {s : ℝ}
    (hs : s ∈ Icc (-5 / 2 : ℝ) (7 / 2))
    (hmeet : ∀ i, IsUsedArc P side used (ξ, i) → ∀ t,
      groundPoint ((P ξ).arcs.arc i t) = groundPoint ((P ξ).arcs.arc j s) → i = j ∧ t = s) :
    K.IsSimplePoint (blockArc place P (ξ, j) s) := by
  refine Link.isSimplePoint_of_forall fun q hq e => ?_
  have h25 : q 1 ≤ 25 := by
    have e1 := congrArg Prod.snd e
    rw [blockArc, groundPoint_blockShift_add] at e1
    simp [groundPoint] at e1
    linarith [(CraneYetter.IsBlockRow.arc_low (B := fun ξ => (P ξ).arcs) ξ j hs).2]
  obtain ⟨⟨η, i⟩, hi, t, ht, rfl⟩ := R.exists_eq_usedArc hK hq h25
  obtain ⟨rfl, eg⟩ := R.eq_of_groundPoint ht hs e
  obtain ⟨rfl, rfl⟩ := hmeet i hi t eg
  rfl

/-- Between two times with only simple points between them the link runs along a used arc. -/
theorem leads_blockArc {ξ : ν} {j : Fin 10} (hj : IsUsedArc P side used (ξ, j)) {a b : ℝ}
    (ha : -5 / 2 ≤ a) (hab : a < b) (hb : b ≤ 7 / 2)
    (hfree : ∀ s ∈ Ioo a b, K.IsSimplePoint (blockArc place P (ξ, j) s)) :
    K.Leads (blockArc place P (ξ, j) a) (blockArc place P (ξ, j) b) :=
  (R.follows_usedArc hK hj).leads hab (fun _ hs => ⟨ha.trans hs.1, hs.2.trans hb⟩) hfree

end IsBlockRow

end Canon.ShadowRow

end
