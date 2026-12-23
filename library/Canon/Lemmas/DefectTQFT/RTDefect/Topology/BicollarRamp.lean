import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.ContinuousOn

/-!
# Squeezing the band of a bicollar onto its wall

A bicollar is an open embedding `c` of `W × ℝ`.  The band of half-width `u w` over each point is
squeezed onto the wall by a ramp on the segments of `c`; off the wall this has an inverse, which
reopens the band.

## Main definitions

* `DefectTQFT.RTDefect.Bicollar.collapse c u`, `DefectTQFT.RTDefect.Bicollar.reopen c u`.

## Main results

* `DefectTQFT.RTDefect.Bicollar.reopen_collapse`, `DefectTQFT.RTDefect.Bicollar.collapse_reopen`.
* `DefectTQFT.RTDefect.Bicollar.continuous_collapse`,
  `DefectTQFT.RTDefect.Bicollar.continuousAt_reopen`: continuity in families.
-/

open Set Filter Function Topology

noncomputable section

namespace DefectTQFT.RTDefect.Bicollar

/-- The ramp on the positive half-line that sends `[0, u]` to `0` and is the identity from `1`
on. -/
def rampPos (u r : ℝ) : ℝ :=
  max 0 (min r ((r - u) / (1 - u)))

/-- The odd ramp that sends `[-u, u]` to `0` and is the identity outside `(-1, 1)`. -/
def ramp (u r : ℝ) : ℝ :=
  rampPos u r - rampPos u (-r)

/-- The inverse of the ramp on the positive half-line, extended by `u` at `0`. -/
def unrampPos (u x : ℝ) : ℝ :=
  max x (x * (1 - u) + u)

/-- The inverse of the ramp off `0`. -/
def unramp (u x : ℝ) : ℝ :=
  if 0 ≤ x then unrampPos u x else -unrampPos u (-x)

theorem rampPos_of_le {u r : ℝ} (h1 : u < 1) (h : r ≤ u) : rampPos u r = 0 :=
  max_eq_left ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (sub_nonneg.2 h1.le)))

theorem rampPos_pos {u r : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) (h : u < r) : 0 < rampPos u r :=
  lt_max_of_lt_right (lt_min (h0.trans_lt h) (div_pos (sub_pos.2 h) (sub_pos.2 h1)))

theorem rampPos_of_one_le {u r : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) (h : 1 ≤ r) : rampPos u r = r := by
  have h' : r ≤ (r - u) / (1 - u) := by
    rw [le_div_iff₀ (sub_pos.2 h1)]
    nlinarith
  rw [rampPos, min_eq_left h', max_eq_right (zero_le_one.trans h)]

theorem ramp_neg (u r : ℝ) : ramp u (-r) = -ramp u r := by
  rw [ramp, ramp, neg_neg, neg_sub]

theorem ramp_of_lt {u r : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) (h : u < r) : ramp u r = rampPos u r := by
  rw [ramp, rampPos_of_le h1 (by linarith : -r ≤ u), sub_zero]

theorem ramp_eq_zero_iff {u r : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) : ramp u r = 0 ↔ |r| ≤ u := by
  constructor
  · intro h
    rcases abs_cases r with ⟨ha, -⟩ | ⟨ha, -⟩ <;> rw [ha] <;> by_contra hr <;>
      rw [not_le] at hr
    · rw [ramp_of_lt h0 h1 hr] at h
      exact (rampPos_pos h0 h1 hr).ne' h
    · have := ramp_of_lt h0 h1 hr
      rw [ramp_neg, h, neg_zero] at this
      exact (rampPos_pos h0 h1 hr).ne this
  · intro h
    rw [abs_le] at h
    rw [ramp, rampPos_of_le h1 h.2, rampPos_of_le h1 (by linarith [h.1]), sub_zero]

theorem ramp_zero_left (r : ℝ) : ramp 0 r = r := by
  rcases le_total 0 r with h | h <;> simp [ramp, rampPos, h]

theorem ramp_of_one_le {u r : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) (h : 1 ≤ |r|) : ramp u r = r := by
  rcases le_abs'.1 h with h' | h'
  · rw [← neg_neg (ramp u r), ← ramp_neg, ramp_of_lt h0 h1 (by linarith : u < -r),
      rampPos_of_one_le h0 h1 (by linarith), neg_neg]
  · rw [ramp_of_lt h0 h1 (by linarith), rampPos_of_one_le h0 h1 h']

theorem unrampPos_rampPos {u r : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) (h : u < r) :
    unrampPos u (rampPos u r) = r := by
  have hp : 0 < 1 - u := sub_pos.2 h1
  have hd : 0 < (r - u) / (1 - u) := div_pos (sub_pos.2 h) hp
  rw [rampPos, max_eq_right (le_min (h0.trans h.le) hd.le)]
  rcases le_total r ((r - u) / (1 - u)) with hr | hr
  · rw [le_div_iff₀ hp] at hr
    rw [min_eq_left (by rwa [le_div_iff₀ hp]), unrampPos, max_eq_left (by linarith)]
  · rw [min_eq_right hr, unrampPos, div_mul_cancel₀ _ hp.ne', sub_add_cancel, max_eq_right hr]

theorem lt_unrampPos {u x : ℝ} (h1 : u < 1) (hx : 0 < x) : u < unrampPos u x :=
  lt_max_of_lt_right (lt_add_of_pos_left u (mul_pos hx (sub_pos.2 h1)))

theorem rampPos_unrampPos {u x : ℝ} (h1 : u < 1) (hx : 0 < x) :
    rampPos u (unrampPos u x) = x := by
  have hp : 0 < 1 - u := sub_pos.2 h1
  rw [rampPos, unrampPos]
  rcases le_total (x * (1 - u) + u) x with h | h
  · rw [max_eq_left h, min_eq_left ((le_div_iff₀ hp).2 (by linarith)), max_eq_right hx.le]
  · rw [max_eq_right h, add_sub_cancel_right, mul_div_cancel_right₀ _ hp.ne', min_eq_right h,
      max_eq_right hx.le]

theorem unramp_neg {u x : ℝ} (hx : x ≠ 0) : unramp u (-x) = -unramp u x := by
  rcases lt_or_gt_of_ne hx with h | h
  · simp [unramp, h.not_ge, h.le]
  · simp [unramp, h.le, h]

theorem unramp_ramp {u r : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) (h : u < |r|) :
    unramp u (ramp u r) = r := by
  rcases lt_abs.1 h with h' | h'
  · rw [ramp_of_lt h0 h1 h', unramp, if_pos (rampPos_pos h0 h1 h').le,
      unrampPos_rampPos h0 h1 h']
  · rw [← neg_neg r, ramp_neg, ramp_of_lt h0 h1 h', unramp_neg (rampPos_pos h0 h1 h').ne',
      unramp, if_pos (rampPos_pos h0 h1 h').le, unrampPos_rampPos h0 h1 h']

theorem ramp_unramp {u x : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) (hx : x ≠ 0) :
    ramp u (unramp u x) = x ∧ u < |unramp u x| := by
  rcases lt_or_gt_of_ne hx with h | h
  · have h' : 0 < -x := neg_pos.2 h
    rw [unramp, if_neg h.not_ge, ramp_neg, ramp_of_lt h0 h1 (lt_unrampPos h1 h'),
      rampPos_unrampPos h1 h', neg_neg, abs_neg]
    exact ⟨rfl, (lt_unrampPos h1 h').trans_le (le_abs_self _)⟩
  · rw [unramp, if_pos h.le, ramp_of_lt h0 h1 (lt_unrampPos h1 h), rampPos_unrampPos h1 h]
    exact ⟨rfl, (lt_unrampPos h1 h).trans_le (le_abs_self _)⟩

theorem unramp_zero_left (x : ℝ) : unramp 0 x = x := by
  simp [unramp, unrampPos]

theorem unramp_of_one_le {u x : ℝ} (h0 : 0 ≤ u) (h1 : u < 1) (h : 1 ≤ |x|) : unramp u x = x := by
  have hu : u < |x| := h1.trans_le h
  conv_lhs => rw [← ramp_of_one_le h0 h1 h]
  exact unramp_ramp h0 h1 hu

theorem continuousAt_ramp {u r : ℝ} (h : u < 1) :
    ContinuousAt (fun p : ℝ × ℝ => ramp p.1 p.2) (u, r) := by
  unfold ramp rampPos
  have hne : (1 : ℝ) - u ≠ 0 := (sub_pos.2 h).ne'
  fun_prop (disch := exact hne)

theorem continuous_unrampPos : Continuous fun p : ℝ × ℝ => unrampPos p.1 p.2 := by
  unfold unrampPos
  fun_prop

theorem continuousAt_unramp {u x : ℝ} (hx : x ≠ 0) :
    ContinuousAt (fun p : ℝ × ℝ => unramp p.1 p.2) (u, x) := by
  have hc := continuous_unrampPos
  rcases lt_or_gt_of_ne hx with h | h
  · refine ((hc.comp (continuous_fst.prodMk continuous_snd.neg)).neg.continuousAt).congr ?_
    filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds
      (show (u, x).2 < 0 from h)] with p (hp : p.2 < 0)
    simp [unramp, hp.not_ge]
  · refine hc.continuousAt.congr ?_
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
      (show 0 < (u, x).2 from h)] with p (hp : 0 < p.2)
    simp [unramp, hp.le]

variable {W M : Type*}

/-- The band of half-width `u` squeezed onto the wall, along the segments of `c`. -/
def collapse (c : W × ℝ → M) (u : W → ℝ) : M → M :=
  Function.extend c (fun p => c (p.1, ramp (u p.1) p.2)) id

/-- The band of half-width `u` reopened, along the segments of `c`. -/
def reopen (c : W × ℝ → M) (u : W → ℝ) : M → M :=
  Function.extend c (fun p => c (p.1, unramp (u p.1) p.2)) id

variable {c : W × ℝ → M} {u : W → ℝ}

theorem collapse_apply (hc : Injective c) (p : W × ℝ) :
    collapse c u (c p) = c (p.1, ramp (u p.1) p.2) :=
  hc.extend_apply _ _ p

theorem reopen_apply (hc : Injective c) (p : W × ℝ) :
    reopen c u (c p) = c (p.1, unramp (u p.1) p.2) :=
  hc.extend_apply _ _ p

theorem collapse_of_forall (hc : Injective c) (hu : ∀ w, u w ∈ Icc 0 (1 / 2)) {y : M}
    (hy : ∀ p : W × ℝ, c p = y → 1 ≤ |p.2| ∨ u p.1 = 0) : collapse c u y = y := by
  by_cases h : ∃ p, c p = y
  · obtain ⟨p, rfl⟩ := h
    rw [collapse_apply hc]
    rcases hy p rfl with hp | hp
    · rw [ramp_of_one_le (hu p.1).1 (by linarith [(hu p.1).2]) hp]
    · rw [hp, ramp_zero_left]
  · exact extend_apply' _ _ _ h

theorem reopen_of_forall (hc : Injective c) (hu : ∀ w, u w ∈ Icc 0 (1 / 2)) {y : M}
    (hy : ∀ p : W × ℝ, c p = y → 1 ≤ |p.2| ∨ u p.1 = 0) : reopen c u y = y := by
  by_cases h : ∃ p, c p = y
  · obtain ⟨p, rfl⟩ := h
    rw [reopen_apply hc]
    rcases hy p rfl with hp | hp
    · rw [unramp_of_one_le (hu p.1).1 (by linarith [(hu p.1).2]) hp]
    · rw [hp, unramp_zero_left]
  · exact extend_apply' _ _ _ h

/-- Off the band, reopening undoes squeezing, and the squeezed point is off the wall. -/
theorem reopen_collapse (hc : Injective c) (hu : ∀ w, u w ∈ Icc 0 (1 / 2)) {y : M}
    (hy : ∀ p : W × ℝ, c p = y → u p.1 < |p.2|) :
    (∀ w, collapse c u y ≠ c (w, 0)) ∧ reopen c u (collapse c u y) = y := by
  by_cases h : ∃ p, c p = y
  · obtain ⟨p, rfl⟩ := h
    have h1 : u p.1 < 1 := by linarith [(hu p.1).2]
    rw [collapse_apply hc, reopen_apply hc, unramp_ramp (hu p.1).1 h1 (hy p rfl)]
    exact ⟨fun w hw => ((hy p rfl).not_ge
      ((ramp_eq_zero_iff (hu p.1).1 h1).1 (congrArg Prod.snd (hc hw)))), rfl⟩
  · rw [show collapse c u y = y from extend_apply' _ _ _ h]
    exact ⟨fun w hw => h ⟨_, hw.symm⟩, extend_apply' _ _ _ h⟩

/-- Off the wall, squeezing undoes reopening, and the reopened point is off the band. -/
theorem collapse_reopen (hc : Injective c) (hu : ∀ w, u w ∈ Icc 0 (1 / 2)) {y : M}
    (hy : ∀ w, y ≠ c (w, 0)) :
    (∀ p : W × ℝ, c p = reopen c u y → u p.1 < |p.2|) ∧ collapse c u (reopen c u y) = y := by
  by_cases h : ∃ p, c p = y
  · obtain ⟨⟨w, x⟩, rfl⟩ := h
    have hx : x ≠ 0 := fun hx => hy w (by rw [hx])
    obtain ⟨he, hlt⟩ := ramp_unramp (hu w).1 (by linarith [(hu w).2]) hx
    rw [reopen_apply hc, collapse_apply hc, he]
    exact ⟨fun p hp => by rw [hc hp]; exact hlt, rfl⟩
  · rw [show reopen c u y = y from extend_apply' _ _ _ h]
    exact ⟨fun p hp => (h ⟨p, hp⟩).elim, extend_apply' _ _ _ h⟩

variable [TopologicalSpace W] [TopologicalSpace M] [T2Space M] {S : Type*} [TopologicalSpace S]
  {v : S → W → ℝ} {L : Set W}

/-- Away from the bands over a compact set with the widths zero outside it, nothing moves. -/
theorem eventually_band_eq_zero (hc : IsOpenEmbedding c) (hL : IsCompact L)
    (hL0 : ∀ s, ∀ w ∉ L, v s w = 0) {y₀ : M} (hy : y₀ ∉ range c) (s₀ : S) :
    ∀ᶠ z : S × M in 𝓝 (s₀, y₀), ∀ p : W × ℝ, c p = z.2 → 1 ≤ |p.2| ∨ v z.1 p.1 = 0 := by
  have hK : IsClosed (c '' (L ×ˢ Icc (-1 : ℝ) 1)) :=
    ((hL.prod isCompact_Icc).image hc.continuous).isClosed
  filter_upwards [(hK.isOpen_compl.preimage continuous_snd).mem_nhds
    (show y₀ ∈ (c '' (L ×ˢ Icc (-1 : ℝ) 1))ᶜ from
      fun h => hy (image_subset_range _ _ h))] with z hz p hp
  by_cases hw : p.1 ∈ L
  · exact Or.inl (le_of_lt (not_le.1 fun hle => hz ⟨p, ⟨hw, abs_le.1 hle⟩, hp⟩))
  · exact Or.inr (hL0 z.1 p.1 hw)

/-- Squeezing is continuous, also in families. -/
theorem continuous_collapse (hc : IsOpenEmbedding c) (hv : ∀ s w, v s w ∈ Icc 0 (1 / 2))
    (hL : IsCompact L) (hL0 : ∀ s, ∀ w ∉ L, v s w = 0)
    (hvc : Continuous fun q : S × W => v q.1 q.2) :
    Continuous fun z : S × M => collapse c (v z.1) z.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨s₀, y₀⟩ => ?_
  by_cases hy : y₀ ∈ range c
  · obtain ⟨⟨w₀, r₀⟩, rfl⟩ := hy
    refine ((IsOpenEmbedding.id.prodMap hc).continuousAt_iff (x := (s₀, w₀, r₀))).1 ?_
    have hF : ContinuousAt
        (fun q : S × W × ℝ => c (q.2.1, ramp (v q.1 q.2.1) q.2.2)) (s₀, w₀, r₀) := by
      have h1 : ContinuousAt (fun q : S × W × ℝ => (v q.1 q.2.1, q.2.2)) (s₀, w₀, r₀) :=
        ((hvc.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd)).continuousAt
      have h2 : ContinuousAt (fun q : S × W × ℝ => ramp (v q.1 q.2.1) q.2.2) (s₀, w₀, r₀) :=
        ContinuousAt.comp_of_eq (g := fun p : ℝ × ℝ => ramp p.1 p.2)
          (continuousAt_ramp (by linarith [(hv s₀ w₀).2]))
          h1 rfl
      exact ContinuousAt.comp' (g := c) hc.continuous.continuousAt
        ((continuous_fst.comp continuous_snd).continuousAt.prodMk h2)
    exact hF.congr (Eventually.of_forall fun q => (collapse_apply hc.injective q.2).symm)
  · exact continuousAt_snd.congr
      ((eventually_band_eq_zero hc hL hL0 hy s₀).mono fun z hz =>
        (collapse_of_forall hc.injective (hv z.1) hz).symm)

/-- Reopening is continuous off the wall, also in families. -/
theorem continuousAt_reopen (hc : IsOpenEmbedding c) (hv : ∀ s w, v s w ∈ Icc 0 (1 / 2))
    (hL : IsCompact L) (hL0 : ∀ s, ∀ w ∉ L, v s w = 0)
    (hvc : Continuous fun q : S × W => v q.1 q.2) {s₀ : S} {y₀ : M}
    (hy₀ : ∀ w, y₀ ≠ c (w, 0)) :
    ContinuousAt (fun z : S × M => reopen c (v z.1) z.2) (s₀, y₀) := by
  by_cases hy : y₀ ∈ range c
  · obtain ⟨⟨w₀, r₀⟩, rfl⟩ := hy
    refine ((IsOpenEmbedding.id.prodMap hc).continuousAt_iff (x := (s₀, w₀, r₀))).1 ?_
    have hF : ContinuousAt
        (fun q : S × W × ℝ => c (q.2.1, unramp (v q.1 q.2.1) q.2.2)) (s₀, w₀, r₀) := by
      have h1 : ContinuousAt (fun q : S × W × ℝ => (v q.1 q.2.1, q.2.2)) (s₀, w₀, r₀) :=
        ((hvc.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd)).continuousAt
      have h2 : ContinuousAt (fun q : S × W × ℝ => unramp (v q.1 q.2.1) q.2.2) (s₀, w₀, r₀) :=
        ContinuousAt.comp_of_eq (g := fun p : ℝ × ℝ => unramp p.1 p.2)
          (continuousAt_unramp fun h => hy₀ w₀ (congrArg (fun r => c (w₀, r)) h))
          h1 rfl
      exact ContinuousAt.comp' (g := c) hc.continuous.continuousAt
        ((continuous_fst.comp continuous_snd).continuousAt.prodMk h2)
    exact hF.congr (Eventually.of_forall fun q => (reopen_apply hc.injective q.2).symm)
  · exact continuousAt_snd.congr
      ((eventually_band_eq_zero hc hL hL0 hy s₀).mono fun z hz =>
        (reopen_of_forall hc.injective (hv z.1) hz).symm)

end DefectTQFT.RTDefect.Bicollar

end
