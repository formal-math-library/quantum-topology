/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.HalfLine
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Maps.Basic

/-!
# A space moved into itself along a collar

For an open collar `c : [0, ∞) × S → W` over a compact `S` and a continuous depth `δ` below one,
the points of height `s` over `p` rise to `s + δ p * (1 - s)` up to height one.  The space moves
injectively into itself, onto the complement of the part of the collar below the depth, along
paths that are constant where nothing moves.

## Main definitions

* `FieldTheoryResults.CollarShrink.track`: the motion.
* `FieldTheoryResults.CollarShrink.shrink`: its end.
* `FieldTheoryResults.CollarShrink.trackPath`: the path of a point.

## Main results

* `FieldTheoryResults.CollarShrink.injective_shrink`: the end is injective.
* `FieldTheoryResults.CollarShrink.mem_range_shrink`, `mem_range_shrink_of_notMem`: its range.
-/

open Set Function Topology Manifold
open scoped unitInterval

noncomputable section

namespace FieldTheoryResults.CollarShrink

variable {W S : Type*} [TopologicalSpace W] [TopologicalSpace S]

/-- A height raised by `a` at the bottom and by nothing from height one on. -/
def raise (a s : ℝ) : ℝ := s + a * max 0 (1 - s)

theorem raise_nonneg {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) : 0 ≤ raise a s :=
  add_nonneg hs (mul_nonneg ha (le_max_left _ _))

theorem raise_of_one_le {a s : ℝ} (hs : 1 ≤ s) : raise a s = s := by
  rw [raise, max_eq_left (by linarith), mul_zero, add_zero]

theorem raise_strictMono {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1) : StrictMono (raise a) := by
  intro s s' h
  simp only [raise]
  rcases le_total s' 1 with h1 | h1
  · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    nlinarith
  · rw [max_eq_left (show 1 - s' ≤ 0 by linarith)]
    rcases le_total s 1 with h2 | h2
    · rw [max_eq_right (by linarith)]
      nlinarith
    · rw [max_eq_left (by linarith)]
      linarith

variable {c : EuclideanHalfSpace 1 × S → W} (hc : IsOpenEmbedding c) (δ : C(S, ℝ))

/-- A point of the collar raised by the part `l` of the depth. -/
def raisePoint (l : I) (p : EuclideanHalfSpace 1 × S) : EuclideanHalfSpace 1 × S :=
  (halfLineMk (raise ((l : ℝ) * δ p.2) (halfLineCoord p.1)), p.2)

theorem raisePoint_eq_self {l : I} {p : EuclideanHalfSpace 1 × S}
    (h : (l : ℝ) * δ p.2 = 0 ∨ 1 ≤ halfLineCoord p.1) : raisePoint δ l p = p := by
  rcases h with h | h
  · simp [raisePoint, raise, h]
  · simp [raisePoint, raise_of_one_le h]

theorem continuous_raisePoint :
    Continuous fun z : I × EuclideanHalfSpace 1 × S => raisePoint δ z.1 z.2 := by
  refine ((continuous_halfLineMk.comp ?_).prodMk (continuous_snd.comp continuous_snd))
  have hs : Continuous fun z : I × EuclideanHalfSpace 1 × S => halfLineCoord z.2.1 :=
    continuous_halfLineCoord.comp (continuous_fst.comp continuous_snd)
  exact hs.add (((continuous_subtype_val.comp continuous_fst).mul
    (δ.continuous.comp (continuous_snd.comp continuous_snd))).mul
      (continuous_const.max (continuous_const.sub hs)))

variable (c) in
/-- The motion as a function. -/
def trackFun (z : I × W) : W :=
  extend c (fun p => c (raisePoint δ z.1 p)) id z.2

include hc in
theorem trackFun_apply (l : I) (p : EuclideanHalfSpace 1 × S) :
    trackFun c δ (l, c p) = c (raisePoint δ l p) :=
  hc.injective.extend_apply _ _ p

omit [TopologicalSpace W] in
theorem trackFun_of_notMem {w : W} (hw : w ∉ range c) (l : I) : trackFun c δ (l, w) = w :=
  extend_apply' _ _ _ hw

include hc in
theorem trackFun_eq_self {w : W} (hw : w ∉ c '' {p | halfLineCoord p.1 < 1}) (l : I) :
    trackFun c δ (l, w) = w := by
  by_cases h : w ∈ range c
  · obtain ⟨p, rfl⟩ := h
    rw [trackFun_apply hc, raisePoint_eq_self δ (.inr (le_of_not_gt fun h => hw ⟨p, h, rfl⟩))]
  · exact trackFun_of_notMem δ h l

variable [CompactSpace S] [T2Space W]

include hc in
/-- The collar up to height one is closed. -/
theorem isClosed_image_le_one : IsClosed (c '' {p | halfLineCoord p.1 ≤ 1}) := by
  have e : {p : EuclideanHalfSpace 1 × S | halfLineCoord p.1 ≤ 1} =
      (halfLineMk '' Icc (0 : ℝ) 1) ×ˢ (univ : Set S) := by
    ext p
    refine ⟨fun h => ⟨⟨_, ⟨halfLineCoord_nonneg _, h⟩, halfLineMk_coord _⟩, trivial⟩, ?_⟩
    rintro ⟨⟨t, ht, e⟩, -⟩
    show halfLineCoord p.1 ≤ 1
    rw [← e, halfLineCoord_mk_of_nonneg ht.1]
    exact ht.2
  rw [e]
  exact (((isCompact_Icc.image continuous_halfLineMk).prod isCompact_univ).image
    hc.continuous).isClosed

/-- **The motion along the collar.** -/
def track : C(I × W, W) where
  toFun := trackFun c δ
  continuous_toFun := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    obtain ⟨l, w⟩ := z
    by_cases hz : w ∈ range c
    · obtain ⟨p, rfl⟩ := hz
      rw [show (l, c p) = Prod.map id c (l, p) from rfl,
        ← (IsOpenEmbedding.id.prodMap hc).continuousAt_iff]
      exact ((hc.continuous.comp (continuous_raisePoint δ)).congr fun q =>
        (trackFun_apply hc δ q.1 q.2).symm).continuousAt
    · refine continuousAt_snd.congr (Filter.eventuallyEq_iff_exists_mem.2
        ⟨_, ((isClosed_image_le_one hc).isOpen_compl.preimage continuous_snd).mem_nhds
          fun ⟨p, _, e⟩ => hz ⟨p, e⟩, fun q hq => ?_⟩)
      exact (trackFun_eq_self hc δ (fun ⟨p, hp, e⟩ =>
        hq ⟨p, show halfLineCoord p.1 ≤ 1 from le_of_lt hp, e⟩) q.1).symm

/-- The end of the motion. -/
def shrink : C(W, W) :=
  (track hc δ).comp ((ContinuousMap.const W (1 : I)).prodMk (ContinuousMap.id W))

theorem shrink_apply (p : EuclideanHalfSpace 1 × S) :
    shrink hc δ (c p) = c (halfLineMk (raise (δ p.2) (halfLineCoord p.1)), p.2) :=
  (trackFun_apply hc δ 1 p).trans (by simp [raisePoint])

/-- Points above height one do not move. -/
theorem shrink_eq_self {w : W} (hw : w ∉ c '' {p | halfLineCoord p.1 < 1}) :
    shrink hc δ w = w :=
  trackFun_eq_self hc δ hw 1

/-- The path of a point under the motion. -/
def trackPath (w : W) : Path w (shrink hc δ w) where
  toFun l := track hc δ (l, w)
  continuous_toFun := (track hc δ).continuous.comp (Continuous.prodMk_left w)
  source' := by
    show trackFun c δ (0, w) = w
    by_cases h : w ∈ range c
    · obtain ⟨p, rfl⟩ := h
      rw [trackFun_apply hc, raisePoint_eq_self δ (.inl (by simp))]
    · exact trackFun_of_notMem δ h 0
  target' := rfl

theorem trackPath_apply_of_eq_zero {p : EuclideanHalfSpace 1 × S} (hp : δ p.2 = 0) (l : I) :
    trackPath hc δ (c p) l = c p := by
  show trackFun c δ (l, c p) = c p
  rw [trackFun_apply hc, raisePoint_eq_self δ (.inl (by rw [hp, mul_zero]))]

variable (h0 : ∀ p, 0 ≤ δ p) (h1 : ∀ p, δ p < 1)

include h0 in
omit [CompactSpace S] in
theorem halfLineCoord_shrink (p : EuclideanHalfSpace 1 × S) :
    halfLineCoord (halfLineMk (raise (δ p.2) (halfLineCoord p.1))) =
      raise (δ p.2) (halfLineCoord p.1) :=
  halfLineCoord_mk_of_nonneg (raise_nonneg (h0 _) (halfLineCoord_nonneg _))

include h0 h1 in
/-- **The end of the motion is injective.** -/
theorem injective_shrink : Injective (shrink hc δ) := by
  have hout : ∀ {w}, w ∉ range c → shrink hc δ w = w := fun h =>
    trackFun_of_notMem δ h 1
  intro w w' e
  by_cases h : w ∈ range c <;> by_cases h' : w' ∈ range c
  · obtain ⟨p, rfl⟩ := h
    obtain ⟨p', rfl⟩ := h'
    rw [shrink_apply, shrink_apply] at e
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj (hc.injective e)
    refine congrArg c (Prod.ext (halfLine_ext
      ((raise_strictMono (h0 _) (h1 p.2)).injective ?_)) e₂)
    have := congrArg halfLineCoord e₁
    rwa [halfLineCoord_shrink δ h0, halfLineCoord_shrink δ h0, ← e₂] at this
  · obtain ⟨p, rfl⟩ := h
    rw [shrink_apply, hout h'] at e
    exact absurd ⟨_, e⟩ h'
  · obtain ⟨p', rfl⟩ := h'
    rw [shrink_apply, hout h] at e
    exact absurd ⟨_, e.symm⟩ h
  · rwa [hout h, hout h'] at e

include h0 h1 in
/-- **The range in the collar**: the points at or above the depth. -/
theorem mem_range_shrink (p : EuclideanHalfSpace 1 × S) :
    c p ∈ range (shrink hc δ) ↔ δ p.2 ≤ halfLineCoord p.1 := by
  constructor
  · rintro ⟨w, hw⟩
    by_cases h : w ∈ range c
    · obtain ⟨q, rfl⟩ := h
      rw [shrink_apply] at hw
      rw [← hc.injective hw, halfLineCoord_shrink δ h0]
      simp only [raise]
      have := halfLineCoord_nonneg q.1
      rcases le_total (halfLineCoord q.1) 1 with hq | hq
      · rw [max_eq_right (by linarith)]
        nlinarith [h1 q.2]
      · rw [max_eq_left (by linarith)]
        linarith [h1 q.2]
    · have e : shrink hc δ w = w := trackFun_of_notMem δ h 1
      exact absurd ⟨p, (e.symm.trans hw).symm⟩ h
  · intro hp
    rcases le_total (halfLineCoord p.1) 1 with hle | hle
    · have hd : 0 < 1 - δ p.2 := sub_pos.2 (h1 _)
      set s := (halfLineCoord p.1 - δ p.2) / (1 - δ p.2)
      have hs : 0 ≤ s := div_nonneg (sub_nonneg.2 hp) hd.le
      have hs' : s ≤ 1 := (div_le_one hd).2 (by linarith)
      refine ⟨c (halfLineMk s, p.2), (shrink_apply hc δ _).trans ?_⟩
      refine congrArg c (Prod.ext ?_ rfl)
      refine (congrArg halfLineMk ?_).trans (halfLineMk_coord p.1)
      simp only [halfLineCoord_mk_of_nonneg hs, raise, max_eq_right (sub_nonneg.2 hs'), s]
      field_simp
      ring
    · exact ⟨c p, shrink_eq_self hc δ fun ⟨q, hq, e⟩ => by
        rw [hc.injective e] at hq
        exact absurd hq (not_lt.2 hle)⟩

/-- Points off the collar are in the range. -/
theorem mem_range_shrink_of_notMem {w : W} (hw : w ∉ range c) : w ∈ range (shrink hc δ) :=
  ⟨w, shrink_eq_self hc δ fun ⟨p, _, e⟩ => hw ⟨p, e⟩⟩

end FieldTheoryResults.CollarShrink

end
