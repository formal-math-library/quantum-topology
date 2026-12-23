/-
Flat pictures along tracks: ribbons cut at the edges of the strip and widened there.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.Pictures
import Canon.Bridge.Proofs.GilmerMasbaum.PointNets.Ribbons
import Canon.Lemmas.Skein.Relative.Subbands
import Canon.Lemmas.Skein.Relative.Push
import Canon.Lemmas.Skein.PieceReparam
import Canon.Lemmas.Manifold.TangentBundleModelSpaceMk
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Flat pictures along tracks

The ribbons along the curves of a picture track, with the normal to the left of the velocity, are
cut at the two edges of the strip.  Near the edges they are straight and thin, so a map of the
plane which keeps the levels and the middle lines widens them to the strands of the cables there.
The rectangles are then run through at unit speed near their ends.

## Main results

* `GilmerMasbaum.IsPictureTrack.isPieceFamily`: the framed pieces of a track.
* `GilmerMasbaum.IsPictureTrack.exists_isFlatPicture`: the flat picture along a track.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace GilmerMasbaum

open Canon (ribbonPoint)

variable {m n : ℕ}

/-! ### The strands at the edges -/

/-- The half width over the interval of a strand of a cable of `n`. -/
def strandWidth (n : ℕ) : ℝ := 3 / (4 * n)

/-- A strand is the interval of the strand's half width about its middle. -/
theorem strandPlace_eq_add (r : Fin n) (t : ℝ) :
    strandPlace n r t = strandPlace n r 0 + strandWidth n * t := by
  have hn : (n : ℝ) ≠ 0 := by
    have := r.pos
    exact_mod_cast this.ne'
  simp only [strandPlace, strandWidth, Skein.cableStrand, zero_div, add_zero]
  field_simp
  ring

/-- The middles of two strands are a share of the interval apart. -/
theorem three_div_le_abs_strandPlace_sub {r r' : Fin n} (h : r ≠ r') :
    3 / (n : ℝ) ≤ |strandPlace n r 0 - strandPlace n r' 0| := by
  have hn : (0 : ℝ) < n := by exact_mod_cast r.pos
  have e : strandPlace n r 0 - strandPlace n r' 0 = 3 / (n : ℝ) * ((r : ℝ) - r') := by
    simp only [strandPlace, Skein.cableStrand, Skein.cableCentre]
    field_simp
    ring
  have h1 : (1 : ℝ) ≤ |(r : ℝ) - r'| := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with h' | h'
    · have : ((r : ℕ) : ℝ) + 1 ≤ (r' : ℕ) := by exact_mod_cast h'
      rw [abs_of_neg (by linarith)]
      linarith
    · have : ((r' : ℕ) : ℝ) + 1 ≤ (r : ℕ) := by exact_mod_cast h'
      rw [abs_of_pos (by linarith)]
      linarith
  rw [e, abs_mul, abs_of_pos (div_pos three_pos hn)]
  exact le_mul_of_one_le_right (div_pos three_pos hn).le h1

/-- The strands lie over the interval. -/
theorem abs_strandPlace_sub_three_add_lt (r : Fin n) :
    |strandPlace n r 0 - 3| + strandWidth n < 3 / 2 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast r.pos
  have hr : ((r : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast r.isLt
  have hr0 : (0 : ℝ) ≤ ((r : ℕ) : ℝ) := Nat.cast_nonneg _
  have e : strandPlace n r 0 - 3 = 3 / (2 * n) * (2 * (r : ℝ) + 1 - n) := by
    simp only [strandPlace, Skein.cableStrand, Skein.cableCentre]
    field_simp
    ring
  have h1 : |2 * ((r : ℕ) : ℝ) + 1 - n| ≤ n - 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have h2 : 3 / (2 * (n : ℝ)) * (n - 1) + strandWidth n = 3 / 2 - 3 / (4 * n) := by
    rw [strandWidth]
    field_simp
    ring
  have h3 : 0 < 3 / (4 * (n : ℝ)) := by positivity
  rw [e, abs_mul, abs_of_pos (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 3 / (2 * (n : ℝ)) by positivity)]

/-- A strand is at least as wide as a small number. -/
theorem le_strandWidth {ε : ℝ} (r : Fin n) (h : ε * (4 * ((n : ℝ) + 1)) ≤ 3) (h0 : 0 ≤ ε) :
    ε ≤ strandWidth n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast r.pos
  rw [strandWidth, le_div_iff₀ (by positivity)]
  nlinarith

/-- The change of the first coordinate which widens the thin bands round the middles of a cable
of `n` strands from the half width `ε` to that of the strands. -/
def strandWiden (n : ℕ) (ε u : ℝ) : ℝ :=
  ∑ r, (strandWidth n / ε - 1) * (u - strandPlace n r 0) *
    Real.smoothTransition (2 - ((n + 1 : ℝ) * (u - strandPlace n r 0)) ^ 2)

/-- Near the middle of a strand the widening is linear. -/
theorem strandWiden_eq {ε u : ℝ} (r : Fin n) (h : |u - strandPlace n r 0| ≤ 1 / ((n : ℝ) + 1)) :
    strandWiden n ε u = (strandWidth n / ε - 1) * (u - strandPlace n r 0) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [strandWiden, Finset.sum_eq_single r]
  · rw [Real.smoothTransition.one_of_one_le, mul_one]
    have h1 : |((n : ℝ) + 1) * (u - strandPlace n r 0)| ≤ 1 := by
      rw [abs_mul, abs_of_pos hn]
      rwa [le_div_iff₀' hn] at h
    have := (sq_le_one_iff_abs_le_one _).2 h1
    linarith
  · intro r' _ hr'
    rw [Real.smoothTransition.zero_of_nonpos, mul_zero]
    have h1 := three_div_le_abs_strandPlace_sub hr'
    have h2 : 3 / ((n : ℝ) + 1) ≤ 3 / n :=
      div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast r.pos) (by linarith)
    have h3 := abs_sub_le (strandPlace n r' 0) u (strandPlace n r 0)
    rw [abs_sub_comm (strandPlace n r' 0) u] at h3
    have h4 : 2 / ((n : ℝ) + 1) ≤ |u - strandPlace n r' 0| := by
      have : 3 / ((n : ℝ) + 1) = 2 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by ring
      linarith
    rw [div_le_iff₀' hn] at h4
    have h5 : (2 : ℝ) ^ 2 ≤ (((n : ℝ) + 1) * (u - strandPlace n r' 0)) ^ 2 := by
      rw [← sq_abs (((n : ℝ) + 1) * _), abs_mul, abs_of_pos hn]
      exact pow_le_pow_left₀ (by norm_num) h4 2
    linarith
  · simp

/-- The map of the plane which widens the thin bands at the two edges of the strip. -/
def widenEdges (m n : ℕ) (ε : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + Real.smoothTransition (-22 - p.2) * strandWiden m ε p.1 +
    Real.smoothTransition (p.2 - 22) * strandWiden n ε p.1, p.2)

/-- The points in the middle of the strip and near the middles of the strands at its edges. -/
def thinRegion (m n : ℕ) (ε : ℝ) : Set (ℝ × ℝ) :=
  {z | |z.2| < 22} ∪ {z | z.2 ≤ -22 ∧ ∃ r, |z.1 - strandPlace m r 0| ≤ ε} ∪
    {z | 22 ≤ z.2 ∧ ∃ r, |z.1 - strandPlace n r 0| ≤ ε}

/-- The widening is smooth. -/
theorem contDiff_widenEdges (m n : ℕ) (ε : ℝ) : ContDiff ℝ ∞ (widenEdges m n ε) := by
  have hs := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
  have hw : ∀ k, ContDiff ℝ ∞ (strandWiden k ε) := fun k => ContDiff.sum fun r _ =>
    (contDiff_const.mul (contDiff_id.sub contDiff_const)).mul (hs.comp (by fun_prop))
  exact ((contDiff_fst.add ((hs.comp (by fun_prop)).mul ((hw m).comp contDiff_fst))).add
    ((hs.comp (by fun_prop)).mul ((hw n).comp contDiff_fst))).prodMk contDiff_snd

/-- The widening keeps the middle of the strip. -/
theorem widenEdges_of_abs_le {ε : ℝ} {p : ℝ × ℝ} (h : |p.2| ≤ 22) :
    widenEdges m n ε p = p := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  simp [widenEdges, Real.smoothTransition.zero_of_nonpos (show -22 - p.2 ≤ 0 by linarith),
    Real.smoothTransition.zero_of_nonpos (show p.2 - 22 ≤ 0 by linarith)]

/-- The widening near a strand at the lower edge. -/
theorem widenEdges_lower {ε : ℝ} {p : ℝ × ℝ} (r : Fin m) (hv : p.2 ≤ 22)
    (h : |p.1 - strandPlace m r 0| ≤ 1 / ((m : ℝ) + 1)) :
    widenEdges m n ε p = (strandPlace m r 0 +
      (1 + Real.smoothTransition (-22 - p.2) * (strandWidth m / ε - 1)) *
        (p.1 - strandPlace m r 0), p.2) := by
  refine Prod.ext ?_ rfl
  simp only [widenEdges, strandWiden_eq r h,
    Real.smoothTransition.zero_of_nonpos (show p.2 - 22 ≤ 0 by linarith)]
  ring

/-- The widening near a strand at the upper edge. -/
theorem widenEdges_upper {ε : ℝ} {p : ℝ × ℝ} (r : Fin n) (hv : -22 ≤ p.2)
    (h : |p.1 - strandPlace n r 0| ≤ 1 / ((n : ℝ) + 1)) :
    widenEdges m n ε p = (strandPlace n r 0 +
      (1 + Real.smoothTransition (p.2 - 22) * (strandWidth n / ε - 1)) *
        (p.1 - strandPlace n r 0), p.2) := by
  refine Prod.ext ?_ rfl
  simp only [widenEdges, strandWiden_eq r h,
    Real.smoothTransition.zero_of_nonpos (show -22 - p.2 ≤ 0 by linarith)]
  ring

/-- A point near the middle of a strand is moved within the strand. -/
theorem abs_widened_le {ε x : ℝ} (r : Fin n) (hε : 0 < ε) (hεn : ε * (4 * ((n : ℝ) + 1)) ≤ 3)
    (hx : |x| ≤ ε) (v : ℝ) :
    0 < 1 + Real.smoothTransition v * (strandWidth n / ε - 1) ∧
      |(1 + Real.smoothTransition v * (strandWidth n / ε - 1)) * x| ≤ strandWidth n := by
  have hk : 1 ≤ strandWidth n / ε := (one_le_div hε).2 (le_strandWidth r hεn hε.le)
  have h0 := Real.smoothTransition.nonneg v
  have h1 := Real.smoothTransition.le_one v
  refine ⟨by nlinarith, ?_⟩
  rw [abs_mul, abs_of_pos (by nlinarith)]
  calc _ ≤ strandWidth n / ε * ε :=
        mul_le_mul (by nlinarith) hx (abs_nonneg _) (by linarith)
    _ = _ := div_mul_cancel₀ _ hε.ne'

/-- A thin band is within the range of the linear widening. -/
theorem le_one_div_succ {ε : ℝ} (h : ε * (4 * ((n : ℝ) + 1)) ≤ 3) :
    ε ≤ 1 / ((n : ℝ) + 1) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith

variable {ε : ℝ} (hε : 0 < ε) (hεm : ε * (4 * ((m : ℝ) + 1)) ≤ 3)
  (hεn : ε * (4 * ((n : ℝ) + 1)) ≤ 3)
include hε hεm hεn

/-- The widening separates the points of the thin region. -/
theorem injOn_widenEdges : InjOn (widenEdges m n ε) (thinRegion m n ε) := by
  intro z hz z' hz' e
  have hv : z.2 = z'.2 := by simpa [widenEdges] using congrArg Prod.snd e
  rcases hz with (h | ⟨h, r, hr⟩) | ⟨h, r, hr⟩
  · simp only [mem_ofPred_eq] at h
    rwa [widenEdges_of_abs_le h.le, widenEdges_of_abs_le (hv ▸ h.le)] at e
  · rcases hz' with (h' | ⟨h', r', hr'⟩) | ⟨h', r', hr'⟩
    · simp only [mem_ofPred_eq, abs_lt] at h'
      linarith [h'.1]
    · obtain ⟨hs, hw⟩ := abs_widened_le r hε hεm hr (-22 - z.2)
      obtain ⟨-, hw'⟩ := abs_widened_le r' hε hεm hr' (-22 - z'.2)
      rw [widenEdges_lower r (by linarith) (hr.trans (le_one_div_succ hεm)),
        widenEdges_lower r' (by linarith) (hr'.trans (le_one_div_succ hεm))] at e
      have e1 := (Prod.mk.inj e).1
      obtain rfl : r = r' := by
        by_contra hne
        have h3 := three_div_le_abs_strandPlace_sub hne
        have h4 : strandWidth m + strandWidth m < 3 / (m : ℝ) := by
          have hm : (0 : ℝ) < m := by exact_mod_cast r.pos
          rw [strandWidth, ← add_div, div_lt_div_iff₀ (by positivity) hm]
          linarith
        set A := (1 + Real.smoothTransition (-22 - z.2) * (strandWidth m / ε - 1)) *
          (z.1 - strandPlace m r 0)
        set A' := (1 + Real.smoothTransition (-22 - z'.2) * (strandWidth m / ε - 1)) *
          (z'.1 - strandPlace m r' 0)
        have h5 : |strandPlace m r 0 - strandPlace m r' 0| ≤ |A'| + |A| := by
          rw [show strandPlace m r 0 - strandPlace m r' 0 = A' - A by linarith]
          exact abs_sub _ _
        linarith
      rw [← hv] at e1
      exact Prod.ext (by linarith [mul_left_cancel₀ hs.ne' (add_left_cancel e1)]) hv
    · linarith
  · rcases hz' with (h' | ⟨h', r', hr'⟩) | ⟨h', r', hr'⟩
    · simp only [mem_ofPred_eq, abs_lt] at h'
      linarith [h'.2]
    · linarith
    · obtain ⟨hs, hw⟩ := abs_widened_le r hε hεn hr (z.2 - 22)
      obtain ⟨-, hw'⟩ := abs_widened_le r' hε hεn hr' (z'.2 - 22)
      rw [widenEdges_upper r (by linarith) (hr.trans (le_one_div_succ hεn)),
        widenEdges_upper r' (by linarith) (hr'.trans (le_one_div_succ hεn))] at e
      have e1 := (Prod.mk.inj e).1
      obtain rfl : r = r' := by
        by_contra hne
        have h3 := three_div_le_abs_strandPlace_sub hne
        have h4 : strandWidth n + strandWidth n < 3 / (n : ℝ) := by
          have hn : (0 : ℝ) < n := by exact_mod_cast r.pos
          rw [strandWidth, ← add_div, div_lt_div_iff₀ (by positivity) hn]
          linarith
        set A := (1 + Real.smoothTransition (z.2 - 22) * (strandWidth n / ε - 1)) *
          (z.1 - strandPlace n r 0)
        set A' := (1 + Real.smoothTransition (z'.2 - 22) * (strandWidth n / ε - 1)) *
          (z'.1 - strandPlace n r' 0)
        have h5 : |strandPlace n r 0 - strandPlace n r' 0| ≤ |A'| + |A| := by
          rw [show strandPlace n r 0 - strandPlace n r' 0 = A' - A by linarith]
          exact abs_sub _ _
        linarith
      rw [← hv] at e1
      exact Prod.ext (by linarith [mul_left_cancel₀ hs.ne' (add_left_cancel e1)]) hv

/-- The widening is immersive on the thin region. -/
theorem injective_fderiv_widenEdges {z : ℝ × ℝ} (hz : z ∈ thinRegion m n ε) :
    Injective (fderiv ℝ (widenEdges m n ε) z) := by
  have key : ∀ (f : ℝ → ℝ) (c : ℝ), DifferentiableAt ℝ f z.2 → f z.2 ≠ 0 →
      widenEdges m n ε =ᶠ[𝓝 z] (fun p => (c + f p.2 * (p.1 - c), p.2)) →
      Injective (fderiv ℝ (widenEdges m n ε) z) := by
    intro f c hf hne he
    rw [he.fderiv_eq]
    have hd := (((hf.hasDerivAt.comp_hasFDerivAt z (hasFDerivAt_snd (𝕜 := ℝ))).mul
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).sub_const c)).const_add c).prodMk
      (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
    rw [(show HasFDerivAt (fun p : ℝ × ℝ => (c + f p.2 * (p.1 - c), p.2)) _ z from hd).fderiv,
      injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ hab
    have hb : b = 0 := congrArg Prod.snd hab
    subst hb
    have ha : f z.2 * a = 0 := by simpa using congrArg Prod.fst hab
    exact Prod.ext ((mul_eq_zero.1 ha).resolve_left hne) rfl
  have hst : ∀ x, DifferentiableAt ℝ Real.smoothTransition x := fun x =>
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) x
  rcases hz with (h | ⟨h, r, hr⟩) | ⟨h, r, hr⟩
  · refine key (fun _ => 1) 0 (differentiableAt_const _) one_ne_zero ?_
    filter_upwards [(isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds h]
      with p hp
    simp [widenEdges_of_abs_le (hp : |p.2| < 22).le]
  · refine key (fun v => 1 + Real.smoothTransition (-22 - v) * (strandWidth m / ε - 1))
      (strandPlace m r 0) ((((hst _).comp z.2 (by fun_prop)).mul_const _).const_add _)
      (abs_widened_le r hε hεm hr _).1.ne' ?_
    have h1 : |z.1 - strandPlace m r 0| < 1 / ((m : ℝ) + 1) :=
      hr.trans_lt ((lt_div_iff₀ (by positivity)).2 (by nlinarith))
    filter_upwards [(isOpen_lt (show Continuous fun p : ℝ × ℝ => |p.1 - strandPlace m r 0| by
      fun_prop) continuous_const).mem_nhds h1, (isOpen_lt continuous_snd continuous_const).mem_nhds
      (show z.2 < 22 by linarith)] with p hp hp'
    exact widenEdges_lower r (le_of_lt hp') (le_of_lt hp)
  · refine key (fun v => 1 + Real.smoothTransition (v - 22) * (strandWidth n / ε - 1))
      (strandPlace n r 0) ((((hst _).comp z.2 (by fun_prop)).mul_const _).const_add _)
      (abs_widened_le r hε hεn hr _).1.ne' ?_
    have h1 : |z.1 - strandPlace n r 0| < 1 / ((n : ℝ) + 1) :=
      hr.trans_lt ((lt_div_iff₀ (by positivity)).2 (by nlinarith))
    filter_upwards [(isOpen_lt (show Continuous fun p : ℝ × ℝ => |p.1 - strandPlace n r 0| by
      fun_prop) continuous_const).mem_nhds h1, (isOpen_lt continuous_const continuous_snd).mem_nhds
      (show -22 < z.2 by linarith)] with p hp hp'
    exact widenEdges_upper r (le_of_lt hp') (le_of_lt hp)

/-- The widened points stay in the strands at the edges. -/
theorem widenEdges_cases {z : ℝ × ℝ} (hz : z ∈ thinRegion m n ε) :
    |z.2| < 22 ∧ widenEdges m n ε z = z ∨
      (z.2 ≤ -22 ∧ ∃ r, ∃ t ∈ Icc (-1 : ℝ) 1,
        widenEdges m n ε z = (strandPlace m r t, z.2)) ∨
      (22 ≤ z.2 ∧ ∃ r, ∃ t ∈ Icc (-1 : ℝ) 1,
        widenEdges m n ε z = (strandPlace n r t, z.2)) := by
  rcases hz with (h | ⟨h, r, hr⟩) | ⟨h, r, hr⟩
  · exact Or.inl ⟨h, widenEdges_of_abs_le (h : |z.2| < 22).le⟩
  · obtain ⟨-, hw⟩ := abs_widened_le r hε hεm hr (-22 - z.2)
    have h0 : 0 < strandWidth m := hε.trans_le (le_strandWidth r hεm hε.le)
    refine Or.inr (Or.inl ⟨h, r, (1 + Real.smoothTransition (-22 - z.2) *
      (strandWidth m / ε - 1)) * (z.1 - strandPlace m r 0) / strandWidth m, abs_le.1 ?_, ?_⟩)
    · rw [abs_div, abs_of_pos h0, div_le_one h0]
      exact hw
    · rw [widenEdges_lower r (by linarith) (hr.trans (le_one_div_succ hεm)),
        strandPlace_eq_add r (_ / _), mul_div_cancel₀ _ h0.ne']
  · obtain ⟨-, hw⟩ := abs_widened_le r hε hεn hr (z.2 - 22)
    have h0 : 0 < strandWidth n := hε.trans_le (le_strandWidth r hεn hε.le)
    refine Or.inr (Or.inr ⟨h, r, (1 + Real.smoothTransition (z.2 - 22) *
      (strandWidth n / ε - 1)) * (z.1 - strandPlace n r 0) / strandWidth n, abs_le.1 ?_, ?_⟩)
    · rw [abs_div, abs_of_pos h0, div_le_one h0]
      exact hw
    · rw [widenEdges_upper r (by linarith) (hr.trans (le_one_div_succ hεn)),
        strandPlace_eq_add r (_ / _), mul_div_cancel₀ _ h0.ne']

/-- At the edges the thin bands go to the strands. -/
theorem widenEdges_pictureEnd (x : Fin (m + n)) {t e : ℝ} (ht : |t| ≤ 1) (he : |e| ≤ 1) :
    widenEdges m n ε ((pictureEnd m n x 0).1 - (pictureEnd m n x 0).2 / 24 * (ε * t),
        (pictureEnd m n x 0).2 + e) = pictureEnd m n x t + (0, e) := by
  obtain ⟨he1, he2⟩ := abs_le.1 he
  induction x using Fin.addCases with
  | left r =>
    simp only [pictureEnd, Fin.append_left, neg_div, div_self (by norm_num : (24 : ℝ) ≠ 0),
      neg_mul, one_mul, sub_neg_eq_add, Prod.mk_add_mk, add_zero]
    have hεt : |ε * t| ≤ ε := by rw [abs_mul, abs_of_pos hε]; exact mul_le_of_le_one_right hε.le ht
    rw [widenEdges_lower r (by simp; linarith)
      (by simpa using hεt.trans (le_one_div_succ hεm))]
    rw [Real.smoothTransition.one_of_one_le (by simp; linarith), strandPlace_eq_add r t]
    refine Prod.ext ?_ rfl
    simp only [one_mul, add_sub_cancel, add_sub_cancel_left]
    field_simp
  | right r =>
    simp only [pictureEnd, Fin.append_right, neg_zero, div_self (by norm_num : (24 : ℝ) ≠ 0),
      one_mul, Prod.mk_add_mk, add_zero]
    have hεt : |-(ε * t)| ≤ ε := by
      rw [abs_neg, abs_mul, abs_of_pos hε]; exact mul_le_of_le_one_right hε.le ht
    rw [widenEdges_upper r (by simp; linarith)
      (by simpa using hεt.trans (le_one_div_succ hεn))]
    rw [Real.smoothTransition.one_of_one_le (by simp; linarith), strandPlace_eq_add r (-t)]
    refine Prod.ext ?_ rfl
    simp only [one_mul, add_sub_cancel, sub_sub_cancel_left]
    field_simp

omit hε hεm hεn

/-! ### The edges of the strip -/

/-- A point is on the edges of the strip when its level is `24` or `-24`. -/
theorem mem_frontier_pictureRegion_iff {z : ℝ × ℝ} :
    z ∈ frontier pictureRegion ↔ |z.2| = 24 := by
  rw [show pictureRegion = (univ : Set ℝ) ×ˢ Icc (-24 : ℝ) 24 by ext; simp [pictureRegion],
    frontier_univ_prod_eq, frontier_Icc (by norm_num), abs_eq (by norm_num)]
  simp only [mem_prod, mem_univ, true_and, mem_insert_iff, mem_singleton_iff]
  exact or_comm

/-- The boundary of the strip is the frontier. -/
theorem regionBoundary_pictureRegion :
    Skein.regionBoundary 𝓘(ℝ, ℝ × ℝ) pictureRegion = frontier pictureRegion := by
  simp [Skein.regionBoundary, ModelWithCorners.Boundaryless.boundary_eq_empty]

/-- A point is in the strip when its level is at most `24` in size. -/
theorem mem_pictureRegion_iff {z : ℝ × ℝ} : z ∈ pictureRegion ↔ |z.2| ≤ 24 := abs_le.symm

/-- The framed points have distinct centres. -/
theorem pictureEnd_zero_injective : Injective fun x => pictureEnd m n x 0 := by
  have key : ∀ {k : ℕ} (r r' : Fin k), strandPlace k r 0 = strandPlace k r' 0 → r = r' := by
    intro k r r' e
    by_contra hne
    have h1 := three_div_le_abs_strandPlace_sub hne
    rw [e, sub_self, abs_zero] at h1
    have : (0 : ℝ) < k := by exact_mod_cast r.pos
    linarith [div_pos three_pos this]
  intro x y e
  induction x using Fin.addCases with
  | left r => induction y using Fin.addCases with
    | left r' => simp [pictureEnd] at e; rw [key r r' e]
    | right r' => simp [pictureEnd] at e; exact absurd e.2 (by norm_num)
  | right r => induction y using Fin.addCases with
    | left r' => simp [pictureEnd] at e; exact absurd e.2 (by norm_num)
    | right r' => simp [pictureEnd] at e; rw [key r r' e]

/-- The framed points are on the edges. -/
theorem abs_snd_pictureEnd (x : Fin (m + n)) (t : ℝ) : |(pictureEnd m n x t).2| = 24 := by
  induction x using Fin.addCases with
  | left r => simp [pictureEnd]
  | right r => simp [pictureEnd]

/-! ### The normal to the left -/

/-- The unit normal to the left of a velocity. -/
def leftNormal (w : ℝ × ℝ) : ℝ × ℝ := (√(w.1 ^ 2 + w.2 ^ 2))⁻¹ • (-w.2, w.1)

/-- The normal to the left has length at most one. -/
theorem norm_leftNormal_le (w : ℝ × ℝ) : ‖leftNormal w‖ ≤ 1 := by
  rw [leftNormal, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    inv_mul_eq_div]
  refine div_le_one_of_le₀ ?_ (Real.sqrt_nonneg _)
  simp only [Prod.norm_def, Real.norm_eq_abs, abs_neg, max_le_iff]
  exact ⟨Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)),
    Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))⟩

/-- The normal to the left of a vertical velocity is horizontal. -/
theorem leftNormal_vertical (k : ℝ) : leftNormal (0, k) = (-(k / |k|), 0) := by
  simp [leftNormal, Real.sqrt_sq_eq_abs, inv_mul_eq_div]

/-- The framed pieces along curves, with the normals to the left. -/
def trackPiece {ι : Type} (γ : ι → ℝ → ℝ × ℝ) (q : ι) (x : ℝ × ℝ) :
    TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) :=
  ⟨γ q x.2, leftNormal (deriv (γ q) x.2)⟩

/-- The points of the ribbons along curves. -/
theorem ribbonPoint_trackPiece {ι : Type} (γ : ι → ℝ → ℝ × ℝ) (q : ι) (ε u t : ℝ) :
    ribbonPoint ε (trackPiece γ q (0, u)) t = γ q u + (ε * t) • leftNormal (deriv (γ q) u) :=
  rfl

namespace IsPictureTrack

variable {S : Set (ℝ × ℝ)} {ι : Type} {succ : Equiv.Perm ι} {γ : ι → ℝ → ℝ × ℝ}
  (h : IsPictureTrack m n S succ γ)
include h

/-- The velocities of a piece at the end are those of its successor. -/
theorem deriv_next (q : ι) {τ : ℝ} (hτ : |τ| < 1 / 3) :
    deriv (γ q) (1 + τ) = deriv (γ (succ q)) τ := by
  have he : (fun τ => γ q (1 + τ)) =ᶠ[𝓝 τ] γ (succ q) := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hτ] with τ' hτ'
    exact h.next q τ' hτ'
  rw [← he.deriv_eq, deriv_comp_const_add]

/-- A time a little beyond the ends is one of a piece. -/
theorem exists_mem_Ico (q : ι) {τ : ℝ} (hτ : τ ∈ Ioo (-(1 / 3) : ℝ) (4 / 3)) :
    ∃ q', ∃ τ' ∈ Ico (0 : ℝ) 1, γ q τ = γ q' τ' ∧ deriv (γ q) τ = deriv (γ q') τ' := by
  rcases lt_or_ge τ 0 with h0 | h0
  · have hl : |τ| < 1 / 3 := abs_lt.2 ⟨hτ.1, by linarith⟩
    refine ⟨succ.symm q, 1 + τ, ⟨by linarith [hτ.1], by linarith⟩, ?_, ?_⟩
    · rw [h.next _ _ hl, succ.apply_symm_apply]
    · rw [h.deriv_next _ hl, succ.apply_symm_apply]
  rcases lt_or_ge τ 1 with h1 | h1
  · exact ⟨q, τ, ⟨h0, h1⟩, rfl, rfl⟩
  · have hl : |τ - 1| < 1 / 3 := abs_lt.2 ⟨by linarith, by linarith [hτ.2]⟩
    refine ⟨succ q, τ - 1, ⟨by linarith, by linarith [hτ.2]⟩, ?_, ?_⟩
    · rw [← h.next _ _ hl, add_sub_cancel]
    · rw [← h.deriv_next _ hl, add_sub_cancel]

/-- The velocities do not vanish. -/
theorem deriv_ne_zero (q : ι) {τ : ℝ} (hτ : τ ∈ Ioo (-(1 / 3) : ℝ) (4 / 3)) :
    deriv (γ q) τ ≠ 0 := by
  obtain ⟨q', τ', hτ', -, e⟩ := h.exists_mem_Ico q hτ
  exact e ▸ h.immersed q' τ' hτ'

/-- The framed pieces along a track. -/
theorem isPieceFamily : Canon.IsPieceFamily succ (trackPiece γ) where
  smooth q := by
    have hc : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => γ q x.2) (univ ×ˢ Ioo (-(1 / 3)) (4 / 3)) :=
      (h.smooth q).comp contDiff_snd.contDiffOn fun x hx => hx.2
    have hw : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => deriv (γ q) x.2)
        (univ ×ˢ Ioo (-(1 / 3)) (4 / 3)) :=
      ((h.smooth q).deriv_of_isOpen isOpen_Ioo (by simp)).comp contDiff_snd.contDiffOn
        fun x hx => hx.2
    refine Manifold.contMDiffOn_tangentBundle_modelSpace_mk_iff.2
      ⟨hc.contMDiffOn, ContDiffOn.contMDiffOn ?_⟩
    have hpos : ∀ x ∈ (univ : Set ℝ) ×ˢ Ioo (-(1 / 3) : ℝ) (4 / 3),
        0 < (deriv (γ q) x.2).1 ^ 2 + (deriv (γ q) x.2).2 ^ 2 := by
      intro x hx
      rcases (add_nonneg (sq_nonneg (deriv (γ q) x.2).1)
        (sq_nonneg (deriv (γ q) x.2).2)).eq_or_lt with e | e
      · obtain ⟨e1, e2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 e.symm
        exact absurd (Prod.ext (sq_eq_zero_iff.1 e1) (sq_eq_zero_iff.1 e2))
          (h.deriv_ne_zero q hx.2)
      · exact e
    exact ((((hw.fst.pow 2).add (hw.snd.pow 2)).sqrt fun x hx => (hpos x hx).ne').inv
      fun x hx => (Real.sqrt_pos.2 (hpos x hx)).ne').smul (hw.snd.neg.prodMk hw.fst)
  next q s τ hτ := by
    show (⟨γ q (1 + τ), leftNormal (deriv (γ q) (1 + τ))⟩ :
      TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) = _
    rw [h.next q τ hτ, h.deriv_next q hτ]
    rfl
  independent q s τ hτ := by
    have hvel : (Canon.curveVelocity 𝓘(ℝ, ℝ × ℝ) (fun u => (trackPiece γ q (s, u)).proj) τ : ℝ × ℝ) =
        deriv (γ q) τ := by
      show (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) (γ q) τ : ℝ →L[ℝ] ℝ × ℝ) 1 = _
      rw [mfderiv_eq_fderiv]
      rfl
    have hne := h.immersed q τ hτ
    suffices hli : LinearIndependent ℝ ![deriv (γ q) τ, leftNormal (deriv (γ q) τ)] by
      show LinearIndependent ℝ
        ![(Canon.curveVelocity 𝓘(ℝ, ℝ × ℝ) (fun u => (trackPiece γ q (s, u)).proj) τ : ℝ × ℝ),
          leftNormal (deriv (γ q) τ)]
      exact (congrArg (fun w : ℝ × ℝ => LinearIndependent ℝ ![w, leftNormal (deriv (γ q) τ)])
        hvel).mpr hli
    rw [LinearIndependent.pair_iff]
    intro a b hab
    set w := deriv (γ q) τ
    have hpos : 0 < w.1 ^ 2 + w.2 ^ 2 := by
      rcases (add_nonneg (sq_nonneg w.1) (sq_nonneg w.2)).eq_or_lt with e | e
      · obtain ⟨e1, e2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 e.symm
        exact absurd (Prod.ext (sq_eq_zero_iff.1 e1) (sq_eq_zero_iff.1 e2)) hne
      · exact e
    set r := (√(w.1 ^ 2 + w.2 ^ 2))⁻¹ with hr
    have hr0 : r ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hpos).ne'
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hab
    simp only [leftNormal, ← hr, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, Prod.fst_zero, Prod.snd_zero] at e1 e2
    have ha : a * (w.1 ^ 2 + w.2 ^ 2) = 0 := by linear_combination w.1 * e1 + w.2 * e2
    have hb : b * r * (w.1 ^ 2 + w.2 ^ 2) = 0 := by linear_combination -w.2 * e1 + w.1 * e2
    exact ⟨(mul_eq_zero.1 ha).resolve_right hpos.ne',
      (mul_eq_zero.1 ((mul_eq_zero.1 hb).resolve_right hpos.ne')).resolve_right hr0⟩
  injective _ q q' σ hσ τ hτ e := h.injective q q' σ hσ τ hτ e

/-- A piece is in the set where it is in the strip. -/
theorem mem_of_mem_region (q : ι) {τ : ℝ} (hτ : τ ∈ Ioo (-(1 / 3) : ℝ) (4 / 3))
    (hv : γ q τ ∈ pictureRegion) : γ q τ ∈ S := by
  obtain ⟨q', τ', hτ', e, -⟩ := h.exists_mem_Ico q hτ
  exact h.inter_eq ▸ ⟨mem_iUnion.2 ⟨q', τ', Ico_subset_Icc_self hτ', e.symm⟩, hv⟩

/-- A point of the set near an edge is on a middle line of the strands there. -/
theorem cases_of_mem {z : ℝ × ℝ} (hz : z ∈ S) (hv : 21 ≤ |z.2|) :
    z.2 ∈ Icc (-24 : ℝ) (-21) ∧ (∃ r, z.1 = strandPlace m r 0) ∨
      z.2 ∈ Icc (21 : ℝ) 24 ∧ ∃ r, z.1 = strandPlace n r 0 := by
  rcases le_abs.1 hv with h' | h'
  · exact Or.inr (h.above.le ⟨hz, h'⟩)
  · exact Or.inl (h.below.le ⟨hz, show z.2 ≤ -21 by linarith⟩)

/-- Near the edges the pieces run straight across. -/
theorem deriv_fst_eq_zero (q : ι) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hv : |(γ q τ).2| ≤ 24) (hv' : 21 < |(γ q τ).2|) : (deriv (γ q) τ).1 = 0 := by
  rcases hv.eq_or_lt with he | hlt
  · obtain ⟨-, k, -, hk⟩ := h.crossing q τ hτ he
    have hd : HasDerivAt (fun τ' => γ q τ + ((0 : ℝ), k * (τ' - τ))) (0, k * 1) τ :=
      ((hasDerivAt_const τ (0 : ℝ)).prodMk
        (((hasDerivAt_id' τ).sub_const τ).const_mul k)).const_add _
    rw [EventuallyEq.deriv_eq hk, hd.deriv]
  · have hτ' : τ ∈ Ioo (-(1 / 3) : ℝ) (4 / 3) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hopen : IsOpen (Ioo (-(1 / 3) : ℝ) (4 / 3)) := isOpen_Ioo
    have hcont : ContinuousAt (γ q) τ :=
      ((h.smooth q).continuousOn.continuousAt (hopen.mem_nhds hτ'))
    set F : Set ℝ := range (fun r => strandPlace m r 0) ∪ range fun r => strandPlace n r 0
    have hF : IsClosed (F \ {(γ q τ).1}) :=
      (((finite_range _).union (finite_range _)).sdiff).isClosed
    have hconst : (fun τ' => (γ q τ').1) =ᶠ[𝓝 τ] fun _ => (γ q τ).1 := by
      filter_upwards [hopen.mem_nhds hτ',
        (continuousAt_snd.comp hcont).abs.eventually_lt continuousAt_const hlt,
        continuousAt_const.eventually_lt (continuousAt_snd.comp hcont).abs hv',
        (continuousAt_fst.comp hcont).eventually (hF.isOpen_compl.mem_nhds fun hx => hx.2 rfl)]
        with τ' h1 h2 h3 h4
      by_contra hne
      have hm := h.mem_of_mem_region q h1 (mem_pictureRegion_iff.2 (le_of_lt h2))
      refine h4 ⟨?_, hne⟩
      rcases h.cases_of_mem hm (le_of_lt h3) with ⟨-, r, hr⟩ | ⟨-, r, hr⟩
      · exact Or.inl ⟨r, hr.symm⟩
      · exact Or.inr ⟨r, hr.symm⟩
    have hd := ((h.smooth q).differentiableOn (by simp) τ hτ').differentiableAt
      (hopen.mem_nhds hτ')
    have hfst : HasDerivAt (fun τ' => (γ q τ').1) (deriv (γ q) τ).1 τ := hd.hasDerivAt.fst
    rw [← hfst.deriv, hconst.deriv_eq, deriv_const]

/-- The crossings with the edges, the pieces and speeds there, with a window round them. -/
theorem exists_crossings :
    ∃ (p : Fin (m + n) → ι) (τ k : Fin (m + n) → ℝ) (δ : ℝ), Injective p ∧ 0 < δ ∧
      (∀ q, ∀ u ∈ Icc (0 : ℝ) 1, |(γ q u).2| = 24 ↔ ∃ x, p x = q ∧ u = τ x) ∧
      ∀ x, δ ≤ τ x ∧ τ x + δ < 1 ∧ k x ≠ 0 ∧ |k x| * δ < 1 ∧
        ∀ u, |u - τ x| ≤ δ → γ (p x) u = pictureEnd m n x 0 + (0, k x * (u - τ x)) ∧
          deriv (γ (p x)) u = (0, k x) := by
  have hmem : ∀ x, pictureEnd m n x 0 ∈ S := fun x => by
    induction x using Fin.addCases with
    | left r =>
      exact (h.below.ge (show pictureEnd m n (Fin.castAdd n r) 0 ∈
        strandLines m (Icc (-24) (-21)) from
          ⟨by simp [pictureEnd]; norm_num, r, by simp [pictureEnd]⟩)).1
    | right r =>
      exact (h.above.ge (show pictureEnd m n (Fin.natAdd m r) 0 ∈ strandLines n (Icc 21 24) from
          ⟨by simp [pictureEnd]; norm_num, r, by simp [pictureEnd]⟩)).1
  have hcross : ∀ x, ∃ q τ k, τ ∈ Ioo (0 : ℝ) 1 ∧ γ q τ = pictureEnd m n x 0 ∧ k ≠ (0 : ℝ) ∧
      ∀ᶠ τ' in 𝓝 τ, γ q τ' = γ q τ + (0, k * (τ' - τ)) := fun x => by
    obtain ⟨hu, -⟩ := h.inter_eq.ge (hmem x)
    obtain ⟨q, τ, hτ, e⟩ := mem_iUnion.1 hu
    obtain ⟨hτ', k, hk, hev⟩ := h.crossing q τ hτ (by rw [e, abs_snd_pictureEnd])
    exact ⟨q, τ, k, hτ', e, hk, hev⟩
  choose p τ k hτ hp hk hev using hcross
  have hiff : ∀ q, ∀ u ∈ Icc (0 : ℝ) 1, |(γ q u).2| = 24 ↔ ∃ x, p x = q ∧ u = τ x := by
    intro q u hu
    refine ⟨fun hv => ?_, ?_⟩
    · obtain ⟨hu', -⟩ := h.crossing q u hu hv
      have hS := h.mem_of_mem_region q (τ := u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
        (mem_pictureRegion_iff.2 hv.le)
      obtain ⟨x, hx⟩ : ∃ x, γ q u = pictureEnd m n x 0 := by
        rcases h.cases_of_mem hS (by linarith) with ⟨hI, r, hr⟩ | ⟨hI, r, hr⟩
        · have : (γ q u).2 = -24 := by
            rw [abs_of_nonpos (by linarith [hI.2])] at hv
            linarith
          exact ⟨Fin.castAdd n r, by rw [Prod.ext_iff]; simp [pictureEnd, hr, this]⟩
        · have : (γ q u).2 = 24 := by rwa [abs_of_nonneg (by linarith [hI.1])] at hv
          exact ⟨Fin.natAdd m r, by rw [Prod.ext_iff]; simp [pictureEnd, hr, this]⟩
      obtain ⟨e1, e2⟩ := h.injective q (p x) u (Ioo_subset_Ico_self hu') (τ x)
        (Ioo_subset_Ico_self (hτ x)) (hx.trans (hp x).symm)
      exact ⟨x, e1.symm, e2⟩
    · rintro ⟨x, rfl, rfl⟩
      rw [hp, abs_snd_pictureEnd]
  have hinj : Injective p := fun x y e => by
    have e' := h.once (p x) (τ x) (Ioo_subset_Icc_self (hτ x)) (τ y) (Ioo_subset_Icc_self (hτ y))
      (by rw [hp, abs_snd_pictureEnd]) (by rw [e, hp, abs_snd_pictureEnd])
    exact pictureEnd_zero_injective ((hp x).symm.trans ((congrArg₂ γ e e').trans (hp y)))
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x, δ < τ x ∧ δ < 1 - τ x ∧ δ < 1 / |k x| ∧
      ∀ u, |u - τ x| ≤ δ → γ (p x) u = pictureEnd m n x 0 + (0, k x * (u - τ x)) ∧
        deriv (γ (p x)) u = (0, k x) := by
    refine eventually_all.2 fun x => ?_
    obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1 (hev x).eventually_nhds
    filter_upwards [Ioo_mem_nhdsGT (hτ x).1, Ioo_mem_nhdsGT (sub_pos.2 (hτ x).2),
      Ioo_mem_nhdsGT (one_div_pos.2 (abs_pos.2 (hk x))), Ioo_mem_nhdsGT hη] with δ h1 h2 h3 h4
    refine ⟨h1.2, h2.2, h3.2, fun u hu => ?_⟩
    have hu' := hη' (y := u) (by rw [Real.dist_eq]; linarith [h4.2])
    refine ⟨hp x ▸ hu'.self_of_nhds, ?_⟩
    rw [EventuallyEq.deriv_eq hu']
    have hd : HasDerivAt (fun τ' => γ (p x) (τ x) + ((0 : ℝ), k x * (τ' - τ x)))
        (0, k x * 1) u :=
      ((hasDerivAt_const u (0 : ℝ)).prodMk
        (((hasDerivAt_id' u).sub_const (τ x)).const_mul (k x))).const_add _
    rw [hd.deriv, mul_one]
  obtain ⟨δ, hδ, hδpos⟩ := (hsmall.and self_mem_nhdsWithin).exists
  exact ⟨p, τ, k, δ, hinj, hδpos, hiff, fun x => ⟨(hδ x).1.le, by linarith [(hδ x).2.1], hk x,
    by rw [mul_comm]; exact (lt_div_iff₀ (abs_pos.2 (hk x))).1 (hδ x).2.2.1, (hδ x).2.2.2⟩⟩

/-- Away from the windows round the crossings the levels stay away from the edges. -/
theorem exists_gap [Finite ι] {p : Fin (m + n) → ι} {τ : Fin (m + n) → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hiff : ∀ q, ∀ u ∈ Icc (0 : ℝ) 1, |(γ q u).2| = 24 ↔ ∃ x, p x = q ∧ u = τ x) :
    ∃ c > 0, ∀ q, ∀ u ∈ Icc (0 : ℝ) 1,
      (∃ x, p x = q ∧ |u - τ x| < δ) ∨ c ≤ abs (|(γ q u).2| - 24) := by
  have h1 : ∀ q, ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1,
      (∃ x, p x = q ∧ |u - τ x| < δ) ∨ c ≤ abs (|(γ q u).2| - 24) := by
    intro q
    set R := Icc (0 : ℝ) 1 ∩ (⋃ x ∈ {x | p x = q}, Metric.ball (τ x) δ)ᶜ
    have hR : IsCompact R :=
      isCompact_Icc.inter_right (isOpen_biUnion fun _ _ => Metric.isOpen_ball).isClosed_compl
    have hc : ContinuousOn (fun u => abs (|(γ q u).2| - 24)) R :=
      ((((continuous_snd.comp_continuousOn ((h.smooth q).continuousOn.mono fun u hu =>
        ⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩)).abs).sub continuousOn_const).abs)
    obtain ⟨c, hc0, hcle⟩ := hR.exists_forall_le' hc (a := (0 : ℝ)) fun u hu => by
      refine abs_pos.2 (sub_ne_zero.2 fun e => hu.2 ?_)
      obtain ⟨x, hx, rfl⟩ := (hiff q u hu.1).1 e
      exact mem_biUnion (show x ∈ {x | p x = q} from hx) (Metric.mem_ball_self hδ)
    filter_upwards [Ioo_mem_nhdsGT hc0] with c' hc' u hu
    by_cases hx : ∃ x, p x = q ∧ |u - τ x| < δ
    · exact Or.inl hx
    · refine Or.inr (hc'.2.le.trans (hcle u ⟨hu, fun hm => hx ?_⟩))
      simpa [Real.dist_eq] using hm
  obtain ⟨c, hc, hc0⟩ := ((eventually_all.2 h1).and self_mem_nhdsWithin).exists
  exact ⟨c, hc0, hc⟩

/-- **Flat pictures along tracks.**  Near every track there is a flat picture whose middle lines
are the set of the track. -/
theorem exists_isFlatPicture [Finite ι] {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hS : S ⊆ U) :
    ∃ (N M : ℕ) (b : Fin N → ℝ × ℝ → ℝ × ℝ) (a : Fin M → ℝ × ℝ → ℝ × ℝ),
      IsFlatPicture m n S b a ∧ Skein.bandSet b ∪ Skein.arcSet a ⊆
        U ∪ strandBands m (Icc (-24) (-22)) ∪ strandBands n (Icc 22 24) := by
  classical
  obtain ⟨p, τ, k, δ, hpinj, hδ, hiff, hwin⟩ := h.exists_crossings
  obtain ⟨c, hc, hgap⟩ := h.exists_gap hδ hiff
  obtain ⟨ε₀, hε₀, hfam⟩ := h.isPieceFamily.exists_pos_forall_isFamilyCrossing 0
  -- the width
  have hScompact : IsCompact S := by
    rw [← h.inter_eq]
    exact (isCompact_iUnion fun q => isCompact_Icc.image_of_continuousOn
      ((h.smooth q).continuousOn.mono fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩)
        ).inter_right (isClosed_Icc.preimage continuous_snd)
  obtain ⟨r₀, hr₀, hthick⟩ := hScompact.exists_cthickening_subset_open
    (hU.inter (isOpen_lt (show Continuous fun z : ℝ × ℝ => |z.1 - 3| by fun_prop)
      continuous_const)) (subset_inter hS h.over_interval)
  obtain ⟨ε, hε, hεr, hεc, hεb, hε1, hεm, hεn⟩ : ∃ ε, 0 < ε ∧ ε < r₀ ∧ ε < c ∧ ε < ε₀ ∧
      ε < 1 / 4 ∧ ε * (4 * ((m : ℝ) + 1)) ≤ 3 ∧ ε * (4 * ((n : ℝ) + 1)) ≤ 3 := by
    have hlim : ∀ a : ℝ, 0 < a → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * a ≤ 3 := fun a ha => by
      filter_upwards [Ioo_mem_nhdsGT (div_pos three_pos ha)] with ε hε
      exact ((lt_div_iff₀ ha).1 hε.2).le
    have hI : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 (min (min r₀ c) (min ε₀ (1 / 4))) :=
      Ioo_mem_nhdsGT (lt_min (lt_min hr₀ hc) (lt_min hε₀ (by norm_num)))
    obtain ⟨ε, h1, h2⟩ := (hI.and
      ((hlim (4 * ((m : ℝ) + 1)) (by positivity)).and
        (hlim (4 * ((n : ℝ) + 1)) (by positivity)))).exists
    simp only [mem_Ioo, lt_min_iff] at h1
    exact ⟨ε, h1.1, h1.2.1.1, h1.2.1.2, h1.2.2.1, h1.2.2.2, h2⟩
  obtain ⟨nb, b, hb, -, hline, hline', hcut⟩ := hfam ε hε hεb.le
  set Φ := widenEdges m n ε
  set P := trackPiece γ
  -- the levels along the ribbons
  have hlevel : ∀ q, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, |t| ≤ 1 →
      (|(ribbonPoint ε (P q (0, u)) t).2| ≤ 24 ↔ |(γ q u).2| ≤ 24) ∧
      (|(ribbonPoint ε (P q (0, u)) t).2| = 24 ↔ |(γ q u).2| = 24) ∧
      dist (ribbonPoint ε (P q (0, u)) t) (γ q u) ≤ ε := by
    intro q u hu t ht
    rw [ribbonPoint_trackPiece]
    have hd : dist (γ q u + (ε * t) • leftNormal (deriv (γ q) u)) (γ q u) ≤ ε := by
      rw [dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hε]
      exact (mul_le_of_le_one_right (mul_nonneg hε.le (abs_nonneg t)) (norm_leftNormal_le _)).trans
        (mul_le_of_le_one_right hε.le ht)
    rcases hgap q u hu with ⟨x, rfl, hx⟩ | hgap'
    · rw [((hwin x).2.2.2.2 u hx.le).2, leftNormal_vertical] at hd ⊢
      have e : (γ (p x) u + (ε * t) • (-(k x / |k x|), (0 : ℝ))).2 = (γ (p x) u).2 := by simp
      exact ⟨by rw [e], by rw [e], hd⟩
    · have h2 : |(γ q u + (ε * t) • leftNormal (deriv (γ q) u)).2 - (γ q u).2| ≤ ε := by
        have hn := hd
        rw [dist_eq_norm] at hn
        simpa using (norm_snd_le _).trans hn
      have h3 := abs_le.1 ((abs_abs_sub_abs_le_abs_sub _ _).trans h2)
      refine ⟨⟨fun hle => ?_, fun hle => ?_⟩, ⟨fun he => ?_, fun he => ?_⟩, hd⟩
      all_goals rcases le_abs.1 hgap' with h' | h' <;> linarith [h3.1, h3.2]
  -- the points of the ribbons in the strip
  have hnear : ∀ z ∈ Skein.bandSet b, z ∈ pictureRegion → z ∈ thinRegion m n ε ∧
      (z ∈ U ∧ |z.1 - 3| < 3 / 2) := by
    rintro _ ⟨i, s, t, ht, rfl⟩ hz
    obtain ⟨q, u, hu, e⟩ := hline i s
    rw [e t] at hz ⊢
    have hu' := Ico_subset_Icc_self hu
    obtain ⟨h1, -, hd⟩ := hlevel q u hu' t ht
    have hv := h1.1 (mem_pictureRegion_iff.1 hz)
    have hSm := h.mem_of_mem_region q (τ := u) ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
      (mem_pictureRegion_iff.2 hv)
    refine ⟨?_, hthick (Metric.mem_cthickening_of_dist_le _ _ _ _ hSm (hd.trans hεr.le))⟩
    rcases lt_or_ge 21 |(γ q u).2| with hv' | hv'
    · have h0 := h.deriv_fst_eq_zero q hu' hv hv'
      have hN : leftNormal (deriv (γ q) u) = (-((deriv (γ q) u).2 / |(deriv (γ q) u).2|), 0) := by
        rw [← leftNormal_vertical, ← h0]
      have hz2 : (ribbonPoint ε (P q (0, u)) t).2 = (γ q u).2 := by
        rw [ribbonPoint_trackPiece, hN]; simp
      have hz1 : |(ribbonPoint ε (P q (0, u)) t).1 - (γ q u).1| ≤ ε := by
        have hn := hd
        rw [dist_eq_norm] at hn
        simpa using (norm_fst_le _).trans hn
      by_cases hmid : |(γ q u).2| < 22
      · exact Or.inl (Or.inl (show abs (ribbonPoint ε (P q (0, u)) t).2 < 22 by rwa [hz2]))
      rcases h.cases_of_mem hSm hv'.le with ⟨hI, r, hr⟩ | ⟨hI, r, hr⟩
      · refine Or.inl (Or.inr ⟨?_, r, hr ▸ hz1⟩)
        rw [hz2]
        rw [abs_of_nonpos (by linarith [hI.2])] at hmid
        linarith
      · refine Or.inr ⟨?_, r, hr ▸ hz1⟩
        rw [hz2]
        rw [abs_of_nonneg (by linarith [hI.1])] at hmid
        linarith
    · refine Or.inl (Or.inl ?_)
      rw [dist_eq_norm] at hd
      have := (norm_snd_le _).trans hd
      rw [Prod.snd_sub, Real.norm_eq_abs] at this
      exact (abs_sub_abs_le_abs_sub _ _ |>.trans this |> fun h' =>
        (show |_| < (22 : ℝ) by linarith))
  -- the crossings
  set v₀ : Fin (m + n) → ℝ := fun x => (pictureEnd m n x 0).2
  set σ : Fin (m + n) → ℝ := fun x => if 0 < v₀ x * k x then 1 else -1
  have hσ : ∀ x, σ x = 1 ∨ σ x = -1 := fun x => by simp only [σ]; split_ifs <;> simp
  have hv₀ : ∀ x, v₀ x = 24 ∨ v₀ x = -24 := fun x =>
    (abs_eq (by norm_num)).1 (abs_snd_pictureEnd x 0)
  have hsgn : ∀ x, k x / |k x| = σ x * (v₀ x / 24) := fun x => by
    rcases lt_or_gt_of_ne (hwin x).2.2.1 with hk | hk <;>
      rcases hv₀ x with e | e <;> simp only [σ, e] <;> split_ifs with hp <;>
      first
        | (exfalso; linarith)
        | (rw [abs_of_neg hk, div_neg, div_self hk.ne]; norm_num)
        | (rw [abs_of_pos hk, div_self hk.ne']; norm_num)
  have hτ' : ∀ x, τ x ∈ Ioo (0 : ℝ) 1 := fun x =>
    ⟨lt_of_lt_of_le hδ (hwin x).1, by linarith [(hwin x).2.1]⟩
  have hfr : ∀ q, ∀ u ∈ Ico (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
      (ribbonPoint ε (P q (0, u)) t ∈ frontier pictureRegion ↔ ∃ x, p x = q ∧ u = τ x) := by
    intro q u hu t ht
    rw [mem_frontier_pictureRegion_iff, (hlevel q u (Ico_subset_Icc_self hu) t (abs_le.2 ht)).2.1]
    exact hiff q u (Ico_subset_Icc_self hu)
  have hclosed : IsClosed pictureRegion := isClosed_Icc.preimage continuous_snd
  have hside : ∀ x, ((P (p x) (0, 0)).proj ∈ pictureRegion ↔ σ x = 1) ∧
      ((P (p x) (0, 1)).proj ∈ pictureRegion ↔ σ x = -1) := by
    intro x
    obtain ⟨hτ0, hτ1, hk, hkδ, hform⟩ := hwin x
    have hcont : ContinuousOn (γ (p x)) (Icc 0 1) :=
      (h.smooth (p x)).continuousOn.mono fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have havoid : ∀ u ∈ Icc (0 : ℝ) 1, u ≠ τ x → γ (p x) u ∈ (frontier pictureRegion)ᶜ := by
      intro u hu hne he
      obtain ⟨y, hy, rfl⟩ := (hiff _ u hu).1 (mem_frontier_pictureRegion_iff.1 he)
      exact hne (by rw [hpinj hy])
    have hval : ∀ e, |e| = δ → (γ (p x) (τ x + e) ∈ pictureRegion ↔ v₀ x * (k x * e) < 0) := by
      intro e he
      rw [(hform _ (by rw [add_sub_cancel_left, he])).1, mem_pictureRegion_iff]
      simp only [Prod.snd_add, add_sub_cancel_left]
      have hb : |k x * e| < 1 := by rwa [abs_mul, he]
      have hne : k x * e ≠ 0 := mul_ne_zero hk fun e0 => by
        rw [e0, abs_zero] at he
        linarith
      rcases lt_or_gt_of_ne hne with hs | hs <;> rcases hv₀ x with e' | e' <;>
        simp only [v₀] at e' ⊢ <;> rw [e', abs_le] <;> constructor <;>
        intro hh <;> (try constructor) <;> linarith [abs_lt.1 hb]
    constructor
    · refine (Canon.IsPieceFamily.mem_iff_mem_of_mapsTo_compl_frontier hclosed isPreconnected_Ico
        (hcont.mono fun u hu => ⟨hu.1, hu.2.le.trans (hτ' x).2.le⟩)
        (fun u hu => havoid u ⟨hu.1, hu.2.le.trans (hτ' x).2.le⟩ hu.2.ne)
        (left_mem_Ico.2 (hτ' x).1) (show τ x + -δ ∈ Ico 0 (τ x) from
          ⟨by linarith, by linarith⟩)).trans ?_
      rw [hval _ (by rw [abs_neg, abs_of_pos hδ])]
      simp only [σ]
      split_ifs with hp
      · simp only [iff_true]; nlinarith
      · simp only [show ¬(-1 : ℝ) = 1 by norm_num, iff_false]; nlinarith
    · refine (Canon.IsPieceFamily.mem_iff_mem_of_mapsTo_compl_frontier hclosed isPreconnected_Ioc
        (hcont.mono fun u hu => ⟨(hτ' x).1.le.trans hu.1.le, hu.2⟩)
        (fun u hu => havoid u ⟨(hτ' x).1.le.trans hu.1.le, hu.2⟩ hu.1.ne')
        (right_mem_Ioc.2 (hτ' x).2) (show τ x + δ ∈ Ioc (τ x) 1 from
          ⟨by linarith, by linarith⟩)).trans ?_
      rw [hval _ (abs_of_pos hδ)]
      simp only [σ]
      split_ifs with hp
      · simp only [show ¬(1 : ℝ) = -1 by norm_num, iff_false]; nlinarith
      · simp only [iff_true]
        have : v₀ x * k x ≠ 0 := mul_ne_zero (by rcases hv₀ x with e | e <;> rw [e] <;> norm_num) hk
        nlinarith [lt_of_le_of_ne (not_lt.1 hp) this]
  obtain ⟨comp, jx, K, hK, hcross, hrib⟩ := hcut pictureRegion hclosed (m + n) p (fun x _ => τ x) σ
    hpinj hσ (fun x => ⟨contDiffOn_const, fun _ _ => hτ' x⟩) hfr hside
  set κ : Fin (m + n) → ℝ → ℝ := fun x _ => (jx x + τ x) / K (comp x)
  obtain ⟨N, M, b', a, hpar, hset, hbsub, ha⟩ := hcross.exists_isRelLinkParam_inter hb
    (ξ := fun x t => b (comp x) (κ x (σ x * t), σ x * t)) fun _ _ _ => rfl
  have hL : ∀ z ∈ Skein.bandSet b' ∪ Skein.arcSet a,
      z ∈ thinRegion m n ε ∧ (z ∈ U ∧ |z.1 - 3| < 3 / 2) := fun z hz =>
    hnear z (hset.ge hz).1 (hset.ge hz).2
  -- a point of a band at a crossing time
  have hpoint : ∀ x (e : ℝ) (l : ℤ) t, |e| ≤ δ →
      b (comp x) ((jx x + (τ x + e)) / K (comp x) + l, t) =
        ((pictureEnd m n x 0).1 - σ x * (v₀ x / 24) * (ε * t), v₀ x + k x * e) := by
    intro x e l t he
    obtain ⟨hτ0, hτ1, -, -, hform⟩ := hwin x
    obtain ⟨he1, he2⟩ := abs_le.1 he
    rw [hrib x _ ⟨by linarith, by linarith⟩, ribbonPoint_trackPiece,
      (hform _ (by simpa using he)).1, (hform _ (by simpa using he)).2, leftNormal_vertical,
      hsgn]
    refine Prod.ext ?_ ?_ <;> simp [v₀]
    ring
  have hwide : ∀ x t, |t| ≤ 1 → ∀ e, |e| ≤ 1 →
      Φ ((pictureEnd m n x 0).1 - v₀ x / 24 * (ε * t), v₀ x + e) = pictureEnd m n x t + (0, e) :=
    fun x t ht e he => widenEdges_pictureEnd hε hεm hεn x ht he
  -- the widened link
  have hsnd : ∀ z, (Φ z).2 = z.2 := fun z => rfl
  have hpar' : Skein.IsRelLinkParam 𝓘(ℝ, ℝ × ℝ) pictureRegion (pictureEnd m n)
      (fun i q => Φ (b' i q)) (fun j q => Φ (a j q)) := by
    refine hpar.comp_left (contDiff_widenEdges m n ε).contMDiff
      ((injOn_widenEdges hε hεm hεn).mono fun z hz => (hL z hz).1)
      (fun z hz => ?_) (fun z hz hzb => ?_) (fun z hz hzb => ?_) fun x t ht _ _ => ?_
    · rw [mfderiv_eq_fderiv]
      exact injective_fderiv_widenEdges hε hεm hεn (hL z hz).1
    · rw [regionBoundary_pictureRegion, mem_frontier_pictureRegion_iff] at hzb
      refine ⟨?_, ?_⟩
      · rw [mem_pictureRegion_iff, hsnd]
        exact mem_pictureRegion_iff.1 (hpar.subset hz)
      · rw [regionBoundary_pictureRegion, mem_frontier_pictureRegion_iff, hsnd]
        exact hzb
    · rw [regionBoundary_pictureRegion, mem_frontier_pictureRegion_iff] at hzb
      refine ⟨?_, ?_⟩
      · rw [mem_pictureRegion_iff, hsnd]
        exact hzb.le
      · rw [regionBoundary_pictureRegion, mem_frontier_pictureRegion_iff, hsnd]
        exact hzb
    · have hss : σ x * σ x = 1 := by rcases hσ x with e | e <;> rw [e] <;> norm_num
      have := hpoint x 0 0 (σ x * t) (by simpa using hδ.le)
      rw [add_zero, Int.cast_zero, add_zero, mul_zero] at this
      simp only [κ]
      rw [this, show σ x * (v₀ x / 24) * (ε * (σ x * t)) = v₀ x / 24 * (ε * t) by
        linear_combination (v₀ x / 24 * (ε * t)) * hss, hwide x t (abs_le.2 ht) 0 (by simp)]
      simp
  -- the speeds at the ends
  have hgap0 : ∀ q : Fin M, ∃ x y l L α β, σ x = -1 ∧ σ y = 1 ∧ comp y = comp x ∧
      L = κ y 0 + (l : ℤ) - κ x 0 ∧ 0 < α ∧ 0 < β ∧ α * L * K (comp x) * |k x| = 1 ∧
      β * L * K (comp x) * |k y| = 1 ∧
      a q = fun z => b (comp x) (κ x 0 + z.1 * L, z.2) := by
    intro q
    obtain ⟨x, y, l, hx, hn, e⟩ := ha q
    have hL : 0 < κ y 0 + l - κ x 0 := sub_pos.2 hn.2.1
    have hy : σ y = 1 := by
      rw [(hcross.sign_eq_neg_and_side_of_isNext hb hn).1, hx, neg_neg]
    have hne : ∀ z, 0 < (κ y 0 + (l : ℝ) - κ x 0) * K (comp x) * |k z| := fun z =>
      mul_pos (mul_pos hL (hK _)) (abs_pos.2 (hwin z).2.2.1)
    refine ⟨x, y, l, _, _, _, hx, hy, hn.1, rfl, inv_pos.2 (hne x), inv_pos.2 (hne y),
      ?_, ?_, e⟩
    · rw [mul_assoc, mul_assoc, ← mul_assoc _ (K _), inv_mul_cancel₀ (hne x).ne']
    · rw [mul_assoc, mul_assoc, ← mul_assoc _ (K _), inv_mul_cancel₀ (hne y).ne']
  choose gx gy gl gL gα gβ hgx hgy hgc hgL hgα hgβ hgαe hgβe hga using hgap0
  choose η φ hη hη2 hφ hφd hφ0 hφ1 _ using fun q =>
    Skein.PieceLink.exists_reparam (hgα q) (hgβ q)
  have hφmono : ∀ q, StrictMono (φ q) := fun q => strictMono_of_deriv_pos (hφd q)
  have hφat0 : ∀ q, φ q 0 = 0 := fun q => by rw [hφ0 q 0 (hη q).le, mul_zero]
  have hφat1 : ∀ q, φ q 1 = 1 := fun q => by
    rw [hφ1 q 1 (by linarith [hη q]), sub_self, mul_zero, sub_zero]
  have hφmem : ∀ q, ∀ s ∈ Icc (0 : ℝ) 1, φ q s ∈ Icc (0 : ℝ) 1 := fun q s hs =>
    ⟨hφat0 q ▸ (hφmono q).monotone hs.1, hφat1 q ▸ (hφmono q).monotone hs.2⟩
  have hφsurj : ∀ q, ∀ s ∈ Icc (0 : ℝ) 1, ∃ s' ∈ Icc (0 : ℝ) 1, φ q s' = s := fun q s hs => by
    have := intermediate_value_Icc zero_le_one (hφ q).continuous.continuousOn
    rw [hφat0, hφat1] at this
    exact this hs
  set a' : Fin M → ℝ × ℝ → ℝ × ℝ := fun q z => Φ (a q (φ q z.1, z.2))
  have hpar'' : Skein.IsRelLinkParam 𝓘(ℝ, ℝ × ℝ) pictureRegion (pictureEnd m n)
      (fun i q => Φ (b' i q)) a' := by
    refine Skein.ArcUnit.isRelLinkParam_of_rectMaps hpar' (ρ := fun q z => (φ q z.1, z.2))
      (fun q => ((hφ q).comp contDiff_fst).prodMk contDiff_snd)
      (fun q z hz => ⟨hφmem q _ hz.1, hz.2⟩) (fun q z _ z' _ e => ?_) (fun q z _ => ?_)
      (fun q z _ hz => ?_) fun _ _ _ => rfl
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      exact Prod.ext ((hφmono q).injective e1) e2
    · have hd : HasFDerivAt (fun z : ℝ × ℝ => ((φ q z.1, z.2) : ℝ × ℝ))
          ((deriv (φ q) z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
            (ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
        ((((hφ q).differentiable (by simp) z.1).hasDerivAt).comp_hasFDerivAt z
          hasFDerivAt_fst).prodMk hasFDerivAt_snd
      rw [hd.fderiv]
      intro v v' hv
      have h1 := congrArg Prod.fst hv
      have h2 := congrArg Prod.snd hv
      simp only [ContinuousLinearMap.prod_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] at h1 h2
      exact Prod.ext (mul_left_cancel₀ (hφd q z.1).ne' h1) h2
    · rcases hz with h0 | h1
      · exact Prod.ext (by simp [h0, hφat0]) rfl
      · exact Prod.ext (by simp [h1, hφat1]) rfl
  have himage : Skein.bandSet (fun i q => Φ (b' i q)) ∪ Skein.arcSet a' =
      Φ '' (Skein.bandSet b ∩ pictureRegion) := by
    rw [hset, image_union]
    refine congrArg₂ _ ?_ ?_ <;> ext z
    · constructor
      · rintro ⟨i, s, t, ht, rfl⟩
        exact ⟨_, ⟨i, s, t, ht, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨i, s, t, ht, rfl⟩, rfl⟩
        exact ⟨i, s, t, ht, rfl⟩
    · constructor
      · rintro ⟨q, s, t, h0, h1, ht, rfl⟩
        exact ⟨_, ⟨q, φ q s, t, (hφmem q s ⟨h0, h1⟩).1, (hφmem q s ⟨h0, h1⟩).2, ht, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨q, s, t, h0, h1, ht, rfl⟩, rfl⟩
        obtain ⟨s', hs', rfl⟩ := hφsurj q s ⟨h0, h1⟩
        exact ⟨q, s', t, hs'.1, hs'.2, ht, rfl⟩
  have hcases : ∀ z ∈ Φ '' (Skein.bandSet b ∩ pictureRegion),
      (|z.2| < 22 ∧ z ∈ U ∧ |z.1 - 3| < 3 / 2) ∨
      (z.2 ∈ Icc (-24 : ℝ) (-22) ∧ ∃ r, ∃ t ∈ Icc (-1 : ℝ) 1, z.1 = strandPlace m r t) ∨
      (z.2 ∈ Icc (22 : ℝ) 24 ∧ ∃ r, ∃ t ∈ Icc (-1 : ℝ) 1, z.1 = strandPlace n r t) := by
    rintro _ ⟨z, ⟨hz, hzR⟩, rfl⟩
    obtain ⟨ht, hz'⟩ := hnear z hz hzR
    rcases widenEdges_cases hε hεm hεn ht with ⟨h1, e⟩ | ⟨h1, r, t, hrt, e⟩ | ⟨h1, r, t, hrt, e⟩
      <;> simp only [Φ, e]
    · exact Or.inl ⟨h1, hz'⟩
    · exact Or.inr (Or.inl ⟨⟨hzR.1, h1⟩, r, t, hrt, rfl⟩)
    · exact Or.inr (Or.inr ⟨⟨h1, hzR.2⟩, r, t, hrt, rfl⟩)
  have hfix : ∀ z ∈ S, Φ z = z := by
    intro z hz
    by_cases hmid : |z.2| ≤ 22
    · exact widenEdges_of_abs_le hmid
    rcases h.cases_of_mem hz (by linarith [not_le.1 hmid]) with ⟨hI, r, hr⟩ | ⟨hI, r, hr⟩
    · rw [show Φ z = _ from widenEdges_lower r (by linarith [hI.2])
        (by rw [hr, sub_self, abs_zero]; positivity), hr, sub_self, mul_zero, add_zero]
      exact Prod.ext hr.symm rfl
    · rw [show Φ z = _ from widenEdges_upper r (by linarith [hI.1])
        (by rw [hr, sub_self, abs_zero]; positivity), hr, sub_self, mul_zero, add_zero]
      exact Prod.ext hr.symm rfl
  have hedge : ∀ z ∈ S, 21 < |z.2| → ∀ t ∈ Icc (-1 : ℝ) 1,
      (z.1 + ε * t, z.2) ∈ Skein.bandSet b ∩ pictureRegion := by
    intro z hz hv t ht
    obtain ⟨hu₀, hzR⟩ := h.inter_eq.ge hz
    obtain ⟨q, u, hu, rfl⟩ := mem_iUnion.1 hu₀
    obtain ⟨i, s, e⟩ := hline' q u hu
    set k' := (deriv (γ q) u).2
    have h0 := h.deriv_fst_eq_zero q hu (mem_pictureRegion_iff.1 hzR) hv
    have hk' : k' ≠ 0 := fun e' =>
      h.deriv_ne_zero q ⟨by linarith [hu.1], by linarith [hu.2]⟩ (Prod.ext h0 e')
    have hN : leftNormal (deriv (γ q) u) = (-(k' / |k'|), 0) := by
      rw [← leftNormal_vertical, ← h0]
    have hkk : k' / |k'| * (k' / |k'|) = 1 := by
      rw [div_mul_div_comm, abs_mul_abs_self, div_self (mul_ne_zero hk' hk')]
    refine ⟨⟨i, s, -(k' / |k'|) * t, ?_, ?_⟩, hzR⟩
    · rw [abs_mul, abs_neg, abs_div, abs_abs, div_self (abs_ne_zero.2 hk'), one_mul]
      exact abs_le.2 ht
    · rw [e, ribbonPoint_trackPiece, hN]
      refine Prod.ext ?_ ?_ <;> simp
      linear_combination (ε * t) * hkk
  refine ⟨N, M, _, a', ⟨hpar'', subset_antisymm ?_ fun z hz => ?_, fun z hz => ?_,
    subset_antisymm ?_ ?_, subset_antisymm ?_ ?_, fun q e => ?_⟩, fun z hz => ?_⟩
  · rintro z (⟨i, s, rfl⟩ | ⟨q, s, hs, rfl⟩)
    · obtain ⟨j, hj⟩ := hbsub i
      obtain ⟨q, u, hu, e⟩ := hline j s
      have hm : b' i (s, 0) ∈ S := by
        have hR := interior_subset (hpar.2.1 i s 0 (by simp))
        rw [hj, e 0, Canon.ribbonPoint_zero] at hR ⊢
        exact h.mem_of_mem_region q ⟨by linarith [hu.1], by linarith [hu.2]⟩ hR
      show Φ (b' i (s, 0)) ∈ S
      rwa [hfix _ hm]
    · obtain ⟨x, y, l, -, -, hj⟩ := ha q
      have hR := hpar.subset (Or.inr ⟨q, φ q s, 0, (hφmem q s hs).1, (hφmem q s hs).2, by simp,
        rfl⟩ : a q (φ q s, 0) ∈ _)
      obtain ⟨q', u, hu, e⟩ := hline (comp x) (Skein.IsFamilyCrossing.gapMap κ x y l (φ q s, 0)).1
      have hm : a q (φ q s, 0) ∈ S := by
        have e' : a q (φ q s, 0) = γ q' u := by
          rw [hj]
          exact (e 0).trans (Canon.ribbonPoint_zero _ _)
        rw [e'] at hR ⊢
        exact h.mem_of_mem_region q' ⟨by linarith [hu.1], by linarith [hu.2]⟩ hR
      show Φ (a q (φ q s, 0)) ∈ S
      rwa [hfix _ hm]
  · obtain ⟨hu₀, hzR⟩ := h.inter_eq.ge hz
    obtain ⟨q, u, hu, rfl⟩ := mem_iUnion.1 hu₀
    obtain ⟨i, s, e⟩ := hline' q u hu
    have e0 : b i (s, 0) = γ q u := (e 0).trans (Canon.ribbonPoint_zero _ _)
    rcases hset.le (⟨⟨i, s, 0, by simp, e0⟩, hzR⟩ : γ q u ∈ Skein.bandSet b ∩ pictureRegion)
      with ⟨i', s', t, ht, e'⟩ | ⟨q', s', t, h0, h1, ht, e'⟩
    · obtain ⟨j, hj⟩ := hbsub i'
      obtain rfl : t = 0 := (hb.2.2.2.1 j i s' t s 0 ht (by simp) (by rw [← hj, e', e0])).2.1
      exact Or.inl ⟨i', s', show Φ (b' i' (s', 0)) = _ by rw [e', hfix _ hz]⟩
    · obtain ⟨x, y, l, -, -, hj⟩ := ha q'
      obtain rfl : t = 0 := (hb.2.2.2.1 (comp x) i _ t s 0 ht (by simp)
        (show b (comp x) ((Skein.IsFamilyCrossing.gapMap κ x y l (s', t)).1, t) = _ from
          (congrFun hj (s', t)).symm.trans (e'.trans e0.symm))).2.1
      obtain ⟨s'', hs'', rfl⟩ := hφsurj q' s' ⟨h0, h1⟩
      exact Or.inr ⟨q', s'', hs'', show Φ _ = _ by rw [e', hfix _ hz]⟩
  · rw [himage] at hz
    rcases hcases z hz with ⟨-, -, hz'⟩ | ⟨-, r, t, ht, e⟩ | ⟨-, r, t, ht, e⟩
    · exact hz'
    all_goals
      rw [e, strandPlace_eq_add r t, add_sub_right_comm]
      refine lt_of_le_of_lt ((abs_add_le _ _).trans (add_le_add_right ?_ _))
        (abs_strandPlace_sub_three_add_lt r)
      rw [abs_mul, abs_of_nonneg (show 0 ≤ strandWidth _ by rw [strandWidth]; positivity)]
      exact mul_le_of_le_one_right (by rw [strandWidth]; positivity) (abs_le.2 ht)
  · rw [himage]
    rintro z ⟨hz, hz' : z.2 ≤ -23⟩
    rcases hcases z hz with ⟨h1, -, -⟩ | ⟨h1, h2⟩ | ⟨h1, -⟩
    · linarith [(abs_lt.1 h1).1]
    · exact ⟨⟨h1.1, hz'⟩, h2⟩
    · linarith [h1.1]
  · rintro ⟨z₁, z₂⟩ ⟨hv, r, t, ht, hr⟩
    obtain ⟨hz, -⟩ := h.below.ge (show (strandPlace m r 0, z₂) ∈
      strandLines m (Icc (-24) (-21)) from ⟨⟨hv.1, by linarith [hv.2]⟩, r, rfl⟩)
    refine ⟨himage.ge ⟨_, hedge _ hz (lt_abs.2 (Or.inr (by linarith [hv.2]))) t ht, ?_⟩, hv.2⟩
    rw [show Φ _ = _ from widenEdges_lower (p := (strandPlace m r 0 + ε * t, z₂)) r
      (by show z₂ ≤ 22; linarith [hv.2]) (by
        rw [add_sub_cancel_left, abs_mul, abs_of_pos hε]
        exact (mul_le_of_le_one_right hε.le (abs_le.2 ht)).trans (le_one_div_succ hεm))]
    simp only [Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ -22 - z₂ by linarith [hv.2])]
    refine Prod.ext ?_ rfl
    simp only at hr
    simp only [hr, strandPlace_eq_add r t]
    field_simp
    ring
  · rw [himage]
    rintro z ⟨hz, hz' : 23 ≤ z.2⟩
    rcases hcases z hz with ⟨h1, -, -⟩ | ⟨h1, -⟩ | ⟨h1, h2⟩
    · linarith [(abs_lt.1 h1).2]
    · linarith [h1.2]
    · exact ⟨⟨hz', h1.2⟩, h2⟩
  · rintro ⟨z₁, z₂⟩ ⟨hv, r, t, ht, hr⟩
    obtain ⟨hz, -⟩ := h.above.ge (show (strandPlace n r 0, z₂) ∈ strandLines n (Icc 21 24) from
      ⟨⟨by linarith [hv.1], hv.2⟩, r, rfl⟩)
    refine ⟨himage.ge ⟨_, hedge _ hz (lt_abs.2 (Or.inl (by linarith [hv.1]))) t ht, ?_⟩, hv.1⟩
    rw [show Φ _ = _ from widenEdges_upper (p := (strandPlace n r 0 + ε * t, z₂)) r
      (by show -22 ≤ z₂; linarith [hv.1]) (by
        rw [add_sub_cancel_left, abs_mul, abs_of_pos hε]
        exact (mul_le_of_le_one_right hε.le (abs_le.2 ht)).trans (le_one_div_succ hεn))]
    simp only [Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ z₂ - 22 by linarith [hv.1])]
    refine Prod.ext ?_ rfl
    simp only at hr
    simp only [hr, strandPlace_eq_add r t]
    field_simp
    ring
  · have key : ∀ x, ∀ d : ℝ, |d| = 1 → ∀ s ∈ Icc (0 : ℝ) (min 1 (|k x| * δ)), ∀ t,
        |t| ≤ 1 → Φ ((pictureEnd m n x 0).1 - v₀ x / 24 * (ε * t),
          v₀ x + k x * (d * (s / |k x|))) = pictureEnd m n x t + (0, d * (k x / |k x|) * s) := by
      intro x d hd s hs t ht
      have hk := abs_ne_zero.2 (hwin x).2.2.1
      rw [show k x * (d * (s / |k x|)) = d * (k x / |k x|) * s by ring]
      refine hwide x t ht _ ?_
      rw [abs_mul, abs_mul, hd, abs_div, abs_abs, div_self hk, mul_one, one_mul,
        abs_of_nonneg hs.1]
      exact hs.2.trans (min_le_left _ _)
    have hsmall : ∀ x s, s ∈ Icc (0 : ℝ) (min 1 (|k x| * δ)) → abs (s / |k x|) ≤ δ := by
      intro x s hs
      rw [abs_div, abs_abs, abs_of_nonneg hs.1, div_le_iff₀ (abs_pos.2 (hwin x).2.2.1), mul_comm]
      exact hs.2.trans (min_le_right _ _)
    cases e with
    | false =>
      refine ⟨k (gx q) / |k (gx q)|, min (η q) (min 1 (|k (gx q)| * δ)), ?_,
        lt_min (hη q) (lt_min one_pos (mul_pos (abs_pos.2 (hwin _).2.2.1) hδ)), ?_⟩
      · rw [abs_div, abs_abs, div_self (abs_ne_zero.2 (hwin _).2.2.1)]
      have hval : ∀ s, 0 ≤ s → s ≤ min (η q) (min 1 (|k (gx q)| * δ)) → ∀ t, |t| ≤ 1 →
          Skein.endGerm (a' q) false (s, t) =
            pictureEnd m n (gx q) t + (0, k (gx q) / |k (gx q)| * s) := by
        intro s hs0 hs t ht
        have hs' : s ∈ Icc (0 : ℝ) (min 1 (|k (gx q)| * δ)) :=
          ⟨hs0, hs.trans (min_le_right _ _)⟩
        rw [Skein.endGerm_false]
        simp only [a', hga q, hφ0 q s (hs.trans (min_le_left _ _))]
        have e1 : κ (gx q) 0 + gα q * s * gL q =
            (jx (gx q) + (τ (gx q) + s / |k (gx q)|)) / K (comp (gx q)) + ((0 : ℤ) : ℝ) := by
          have := (hK (comp (gx q))).ne'
          have := abs_ne_zero.2 (hwin (gx q)).2.2.1
          simp only [κ, Int.cast_zero, add_zero]
          field_simp
          linear_combination s * hgαe q
        rw [e1, hpoint _ _ _ _ (hsmall _ s hs'), hgx q,
          show (-1 : ℝ) * (v₀ (gx q) / 24) * (ε * -t) = v₀ (gx q) / 24 * (ε * t) by ring]
        have := key (gx q) 1 abs_one s hs' t ht
        rwa [one_mul, one_mul] at this
      intro s hs t ht
      rw [hval s hs.1 hs.2 t (abs_le.2 ht), hval 0 le_rfl (hs.1.trans hs.2) t (abs_le.2 ht),
        mul_zero, Prod.mk_zero_zero, add_zero]
    | true =>
      refine ⟨-(k (gy q) / |k (gy q)|), min (η q) (min 1 (|k (gy q)| * δ)), ?_,
        lt_min (hη q) (lt_min one_pos (mul_pos (abs_pos.2 (hwin _).2.2.1) hδ)), ?_⟩
      · rw [abs_neg, abs_div, abs_abs, div_self (abs_ne_zero.2 (hwin _).2.2.1)]
      have hval : ∀ s, 0 ≤ s → s ≤ min (η q) (min 1 (|k (gy q)| * δ)) → ∀ t, |t| ≤ 1 →
          Skein.endGerm (a' q) true (s, t) =
            pictureEnd m n (gy q) t + (0, -(k (gy q) / |k (gy q)|) * s) := by
        intro s hs0 hs t ht
        have hs' : s ∈ Icc (0 : ℝ) (min 1 (|k (gy q)| * δ)) :=
          ⟨hs0, hs.trans (min_le_right _ _)⟩
        rw [Skein.endGerm_true]
        simp only [a', hga q, hφ1 q (1 - s) (by linarith [hs.trans (min_le_left _ _)]),
          sub_sub_cancel]
        have e1 : κ (gx q) 0 + (1 - gβ q * s) * gL q =
            (jx (gy q) + (τ (gy q) + -(s / |k (gy q)|))) / K (comp (gy q)) + (gl q : ℝ) := by
          have hK' := (hK (comp (gx q))).ne'
          have hk' := abs_ne_zero.2 (hwin (gy q)).2.2.1
          have eβ : gβ q * s * gL q = s / |k (gy q)| / K (comp (gx q)) := by
            field_simp
            linear_combination s * hgβe q
          have e0 := hgL q
          simp only [κ] at e0 ⊢
          rw [hgc q] at e0 ⊢
          rw [sub_mul, one_mul, eβ, e0]
          ring
        rw [e1, ← hgc q, hpoint _ _ _ _ (by rw [abs_neg]; exact hsmall _ s hs'), hgy q, one_mul]
        have := key (gy q) (-1) (by simp) s hs' t ht
        rwa [neg_one_mul, neg_one_mul] at this
      intro s hs t ht
      rw [hval s hs.1 hs.2 t (abs_le.2 ht), hval 0 le_rfl (hs.1.trans hs.2) t (abs_le.2 ht),
        mul_zero, Prod.mk_zero_zero, add_zero]
  · rw [himage] at hz
    rcases hcases z hz with ⟨-, hz', -⟩ | hz' | hz'
    · exact Or.inl (Or.inl hz')
    · exact Or.inl (Or.inr hz')
    · exact Or.inr hz'

end IsPictureTrack

end GilmerMasbaum

end
