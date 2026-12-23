/-
Drawings with upright boxes are piled up.
-/
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Turns
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Upright
import Canon.Lemmas.Checks.PlanarAlgebra.LabelledTangle

/-!
# Drawings with upright boxes are piled up

A drawing with upright boxes is made of storeys with one cup, one cap or one box each, which are put
on top of each other.

## Main definitions

* `Checks.BoxTangle.IsStorey`: drawings whose events lie between two heights.
* `Checks.BoxTangle.ribs`: the picture of a box.

## Main results

* `Checks.BoxTangle.IsStorey.stack`: one storey on top of another one.
* `Checks.BoxTangle.exists_isStorey_single`: a storey with a single slice and given ends.
* `Checks.BoxTangle.IsStorey.eventually_isUprightBoxDrawing`: storeys are drawings in the standard
  box.
-/

open Set Metric Filter Topology PlanarAlgebra FurtherNotions.PlanarIsotopy
open ShadedPlanar (Slice discs discs_cons)
open Checks.LabelledTangle (colour label labelSlice)
open scoped ContDiff

universe u

noncomputable section

namespace Checks.BoxTangle

variable {ι : Type} {m : ι → ℕ} {v v' : ι → ℂ} {s t r : ℝ} {A B C : Set ℝ} {x y : List (Slice ι)}
  {S S' : Set ℂ}

/-! ### Storeys -/

/-- An upright drawing whose events lie strictly between its two heights. -/
structure IsStorey (m : ι → ℕ) (v : ι → ℂ) (s t r : ℝ) (A : Set ℝ) (x : List (Slice ι)) (B : Set ℝ)
    (S : Set ℂ) : Prop where
  isClosed : IsClosed S
  abs_re_lt : ∀ z ∈ S, |z.re| < r
  below : ∀ z : ℂ, z.im ≤ s → (z ∈ S ↔ z.re ∈ A)
  above : ∀ z : ℂ, t ≤ z.im → (z ∈ S ↔ z.re ∈ B)
  events : ∃ e : List ℂ, e.Pairwise (fun a b => b.im < a.im) ∧
    List.Forall₂ (IsUprightEvent m v S) x e ∧ (∀ z ∈ S, z ∈ e ∨ IsRegularAt S z) ∧
      ∀ z ∈ e, s < z.im ∧ z.im < t

/-- Cups and caps are events of upright drawings. -/
theorem isUprightEvent_iff {X : ι → ShadedPlanar.Colour} {g : Slice ι} (hg : g.name? = none)
    {z : ℂ} : IsUprightEvent m v S g z ↔ IsEvent X v S g z := by
  cases g with
  | min p => exact Iff.rfl
  | max p => exact Iff.rfl
  | disc p i => simp [ShadedPlanar.Slice.name?] at hg

/-- A drawing without events is a storey. -/
theorem IsStorey.of_nil {X : ι → ShadedPlanar.Colour} (h : IsDrawing X v s t r A [] B S) :
    IsStorey m v s t r A [] B S := by
  obtain ⟨e, h1, h2, h3⟩ := h.events
  cases h2
  exact ⟨h.isClosed, h.abs_re_lt, h.below, h.above, [], .nil, .nil, h3, nofun⟩

/-- A drawing of a cup or a cap is a storey. -/
theorem IsStorey.of_singleton {X : ι → ShadedPlanar.Colour} {g : Slice ι} (hg : g.name? = none)
    (h : IsDrawing X v s t r A [g] B S) : IsStorey m v s t r A [g] B S := by
  obtain ⟨e, h1, h2, h3, h4⟩ := h.exists_events
  obtain ⟨z, e, h5, h6, rfl⟩ := List.forall₂_cons_left_iff.1 h2
  cases h6
  exact ⟨h.isClosed, h.abs_re_lt, h.below, h.above, [z], List.pairwise_singleton _ _,
    .cons ((isUprightEvent_iff hg).2 h5) .nil, h3, h4⟩

/-- Events are seen in any set and with any points that agree with the given ones near the event, if
the points on its left are counted. -/
theorem IsUprightEvent.congr_setPos {g : Slice ι} {z : ℂ} (h : IsUprightEvent m v S g z)
    (hS : ∀ᶠ w in 𝓝 z, w ∈ S' ↔ w ∈ S) (hv : ∀ i ∈ g.name?, v' i = v i) :
    IsUprightEvent m v' S' (g.setPos (leftCount S' z)) z := by
  obtain ⟨h1, -, h2⟩ := h
  refine ⟨hS.self_of_nhds.2 h1, by cases g <;> rfl, ?_⟩
  cases g with
  | min p =>
    obtain ⟨f, hf, h3, h4, h5⟩ := h2
    exact ⟨f, hf, h3, h4, by filter_upwards [h5, hS] with w h₁ h₂ using h₂.trans h₁⟩
  | max p =>
    obtain ⟨f, hf, h3, h4, h5⟩ := h2
    exact ⟨f, hf, h3, h4, by filter_upwards [h5, hS] with w h₁ h₂ using h₂.trans h₁⟩
  | disc p i =>
    refine ⟨(hv i rfl).trans h2.1, ?_⟩
    filter_upwards [h2.2, hS] with w h₁ h₂ using h₂.trans h₁

/-- Events are seen in any set and with any points that agree with the given ones near the height of
the event. -/
theorem IsUprightEvent.congr {g : Slice ι} {z : ℂ} (h : IsUprightEvent m v S g z)
    (hS : ∀ᶠ y in 𝓝 z.im, ∀ w : ℂ, w.im = y → (w ∈ S' ↔ w ∈ S)) (hv : ∀ i ∈ g.name?, v' i = v i) :
    IsUprightEvent m v' S' g z := by
  have h1 : leftCount S' z = g.pos := by
    rw [← h.2.1]
    unfold leftCount
    congr 1
    ext w
    exact and_congr_left fun hw => hS.self_of_nhds w hw.1
  have h2 := h.congr_setPos
    (((Complex.continuous_im.tendsto z).eventually hS).mono fun w hw => hw w rfl) hv
  rwa [h1, setPos_pos] at h2

/-- A storey sees only the points of its own boxes. -/
theorem IsStorey.congr_vertex (h : IsStorey m v s t r A x B S) (hv : ∀ i ∈ discs x, v' i = v i) :
    IsStorey m v' s t r A x B S := by
  obtain ⟨e, h1, h2, h3⟩ := h.events
  refine ⟨h.isClosed, h.abs_re_lt, h.below, h.above, e, h1, ?_, h3⟩
  refine List.forall₂_iff_get.2 ⟨h2.length_eq, fun k hk hk' => ?_⟩
  exact ((List.forall₂_iff_get.1 h2).2 k hk hk').congr (.of_forall fun _ _ _ => Iff.rfl)
    fun i hi => hv i (List.mem_filterMap.2 ⟨_, List.get_mem x ⟨k, hk⟩, hi⟩)

/-- **One storey on top of another one.** -/
theorem IsStorey.stack {u : ℝ} (h : IsStorey m v s t r A x B S) (h' : IsStorey m v t u r B y C S')
    (hst : s ≤ t) (htu : t ≤ u) : IsStorey m v s u r A (y ++ x) C (stack t S S') := by
  have hlt {z : ℂ} (hz : z.im < t) : ∀ᶠ y in 𝓝 z.im, ∀ w : ℂ, w.im = y →
      (w ∈ FurtherNotions.PlanarIsotopy.stack t S S' ↔ w ∈ S) := by
    filter_upwards [eventually_lt_nhds hz] with y hy w hw using mem_stack_of_lt (hw.trans_lt hy)
  have hgt {z : ℂ} (hz : t < z.im) : ∀ᶠ y in 𝓝 z.im, ∀ w : ℂ, w.im = y →
      (w ∈ FurtherNotions.PlanarIsotopy.stack t S S' ↔ w ∈ S') := by
    filter_upwards [eventually_gt_nhds hz] with y hy w hw
    exact mem_stack_of_gt (hy.trans_eq hw.symm)
  obtain ⟨e, h1, h2, h3, h4⟩ := h.events
  obtain ⟨e', h1', h2', h3', h4'⟩ := h'.events
  refine ⟨isClosed_stack h.isClosed h'.isClosed, ?_,
    fun z hz => (mem_stack_of_le h.above h'.below (hz.trans hst)).trans (h.below z hz),
    fun z hz => (mem_stack_of_ge h.above h'.below (htu.trans hz)).trans (h'.above z hz), e' ++ e,
    List.pairwise_append.2 ⟨h1', h1, fun a ha b hb => (h4 b hb).2.trans (h4' a ha).1⟩,
    List.rel_append ?_ ?_, fun z hz => ?_, fun z hz => ?_⟩
  · rintro z (hz | hz)
    exacts [h.abs_re_lt z hz.2, h'.abs_re_lt z hz.2]
  · refine List.forall₂_iff_get.2 ⟨h2'.length_eq, fun k hk hk' => ?_⟩
    exact ((List.forall₂_iff_get.1 h2').2 k hk hk').congr (hgt (h4' _ (List.get_mem _ _)).1)
      fun _ _ => rfl
  · refine List.forall₂_iff_get.2 ⟨h2.length_eq, fun k hk hk' => ?_⟩
    exact ((List.forall₂_iff_get.1 h2).2 k hk hk').congr (hlt (h4 _ (List.get_mem _ _)).2)
      fun _ _ => rfl
  · rw [List.mem_append]
    rcases lt_trichotomy z.im t with hzt | hzt | hzt
    · refine (h3 z ((mem_stack_of_lt hzt).1 hz)).imp Or.inr fun h => h.congr ?_
      exact ((Complex.continuous_im.tendsto z).eventually (hlt hzt)).mono fun w hw => hw w rfl
    · have hzS := (mem_stack_of_le h.above h'.below hzt.le).1 hz
      have hzS' := (mem_stack_of_ge h.above h'.below hzt.ge).1 hz
      exact Or.inr (isRegularAt_stack h.above h'.below hzt hzS
        ((h3 z hzS).resolve_left fun h => hzt.not_lt (h4 z h).2)
        ((h3' z hzS').resolve_left fun h => hzt.not_gt (h4' z h).1))
    · refine (h3' z ((mem_stack_of_gt hzt).1 hz)).imp Or.inl fun h => h.congr ?_
      exact ((Complex.continuous_im.tendsto z).eventually (hgt hzt)).mono fun w hw => hw w rfl
  · rcases List.mem_append.1 hz with hz | hz
    · exact ⟨hst.trans_lt (h4' z hz).1, (h4' z hz).2⟩
    · exact ⟨(h4 z hz).1, (h4 z hz).2.trans_le htu⟩

/-! ### Storeys with a box -/

/-- The strings of an upright box, which is shrunk to a point, as graphs over the height. -/
theorem mem_cross_iff {m : ℕ} {w : ℂ} :
    w ∈ cross m ↔ w = 0 ∨ w.im ≠ 0 ∧ ∃ j < m, w.re = (2 * j + 1 - m) * |w.im| := by
  refine or_congr_right' fun hw => ?_
  rw [spokes, mem_iUnion]
  constructor
  · rintro ⟨j, t, ht, h⟩
    rw [add_right_inj, standardBoxMark_sub_centre] at h
    split_ifs at h with hj
    · have him : w.im = t / 2 := by rw [h]; simp; ring
      refine ⟨by rw [him]; positivity, j, hj, ?_⟩
      rw [him, abs_of_pos (by positivity), h]
      simp
      ring
    · have him : w.im = -(t / 2) := by rw [h]; simp; ring
      refine ⟨by rw [him]; exact neg_ne_zero.2 (by positivity), 2 * m - 1 - j, by omega, ?_⟩
      have h1 : ((2 * m - 1 - j : ℕ) : ℝ) = 2 * m - 1 - (j : ℕ) := by
        rw [Nat.sub_sub, Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [him, abs_neg, abs_of_pos (by positivity), h1, h]
      simp
      ring
  · rintro ⟨him, j, hj, h⟩
    rcases lt_or_gt_of_ne him with h0 | h0
    · refine ⟨⟨2 * m - 1 - j, by omega⟩, -(2 * w.im), by linarith, ?_⟩
      have h1 : ((2 * m - 1 - j : ℕ) : ℝ) = 2 * m - 1 - j := by
        rw [Nat.sub_sub, Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [standardBoxMark_sub_centre, if_neg (by simp only; omega), h1, add_right_inj]
      rw [abs_of_neg h0] at h
      apply Complex.ext
      · rw [h]; simp; ring
      · simp; ring
    · refine ⟨⟨j, by omega⟩, 2 * w.im, by linarith, ?_⟩
      rw [standardBoxMark_sub_centre, if_pos hj, add_right_inj]
      rw [abs_of_pos h0] at h
      apply Complex.ext
      · rw [h]; simp; ring
      · simp; ring

/-- The strings at a box of size `n`, which is shrunk to a point at the height `0`, where they
meet. -/
def rib (n j : ℕ) (u : ℝ) : ℝ :=
  (2 * j + 1 - n) * profile |u|

/-- Away from the box its strings are different. -/
theorem rib_lt_rib {n i j : ℕ} {u : ℝ} (hu : u ≠ 0) (hij : i < j) : rib n i u < rib n j u := by
  have h : (i : ℝ) < j := by exact_mod_cast hij
  exact mul_lt_mul_of_pos_right (by linarith) (profile_pos (abs_pos.2 hu))

/-- The strings are continuous. -/
theorem continuous_rib (n j : ℕ) : Continuous (rib n j) :=
  continuous_const.mul (contDiff_profile.continuous.comp continuous_abs)

/-- Below `-1 / 2` and above `1 / 2` the strings are vertical. -/
theorem rib_of_le_abs {n j : ℕ} {u : ℝ} (h : 1 / 2 ≤ |u|) : rib n j u = rib n j 1 := by
  unfold rib
  rw [profile_of_ge h, profile_of_ge (by norm_num)]

/-- The strings lie in a strip. -/
theorem abs_rib_le {n j : ℕ} (hj : j < n) (u : ℝ) : |rib n j u| ≤ n := by
  have h1 : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have h2 : |2 * (j : ℝ) + 1 - n| ≤ n :=
    abs_le.2 ⟨by linarith [j.cast_nonneg (α := ℝ)], by linarith⟩
  have h3 : |profile (|u|)| ≤ 1 := by
    rcases (abs_nonneg u).eq_or_lt with h | h
    · rw [← h, profile_of_le (by norm_num), abs_zero]
      exact zero_le_one
    · exact (abs_of_pos (profile_pos h)).trans_le (profile_lt _).le
  rw [rib, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) h3).trans h2

/-- The picture of a box of size `n`, shrunk to a point at the height `y`. -/
def ribs (n : ℕ) (c y : ℝ) : Set ℂ :=
  {⟨0, y⟩} ∪ {w | ∃ j ∈ Iio n, w.re = c * rib n j ((w.im - y) / c)}

section Ribs

variable {n : ℕ} {c y : ℝ} {z : ℂ}

/-- At the height of the box there is no other point. -/
theorem eq_of_mem_ribs (hz : z ∈ ribs n c y) (h : z.im = y) : z = ⟨0, y⟩ := by
  rcases hz with hz | ⟨j, -, hz⟩
  · exact hz
  · refine Complex.ext ?_ h
    rw [hz, h, sub_self, zero_div, rib, abs_zero, profile_of_le (by norm_num), mul_zero, mul_zero]

/-- Near the box there are only its strings. -/
theorem eventually_mem_ribs_iff (hc : 0 < c) :
    ∀ᶠ w in 𝓝 (⟨0, y⟩ : ℂ), w ∈ ribs n c y ↔ w - ⟨0, y⟩ ∈ cross n := by
  have h1 : ∀ᶠ w in 𝓝 (⟨0, y⟩ : ℂ), |(w.im - y) / c| < 1 / 4 := by
    have : Continuous fun w : ℂ => |(w.im - y) / c| := by fun_prop
    exact this.continuousAt.eventually_lt_const (by simp)
  filter_upwards [h1] with w h1
  have h2 (j : ℕ) : c * rib n j ((w.im - y) / c) = (2 * j + 1 - n) * |w.im - y| := by
    rw [rib, profile_of_le h1.le, abs_div, abs_of_pos hc]
    field_simp
  simp only [ribs, mem_union, mem_singleton_iff, mem_ofPred_eq, mem_Iio, h2, mem_cross_iff,
    sub_eq_zero, Complex.sub_re, Complex.sub_im, sub_zero]
  refine or_congr_right' fun hw => ⟨fun ⟨j, hj, h⟩ =>
    ⟨fun h3 => hw (Complex.ext ?_ (sub_eq_zero.1 h3)), j, hj, h⟩, And.right⟩
  rw [h, h3, abs_zero, mul_zero]

/-- The other points of the picture are regular. -/
theorem isRegularAt_ribs (hc : 0 < c) (hz : z ∈ ribs n c y) (h : z ≠ ⟨0, y⟩) :
    IsRegularAt (ribs n c y) z := by
  have hy : z.im ≠ y := fun hy => h (eq_of_mem_ribs hz hy)
  have hy' : (z.im - y) / c ≠ 0 := div_ne_zero (sub_ne_zero.2 hy) hc.ne'
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, ∀ᶠ u in 𝓝 ((z.im - y) / c), |u| = σ * u := by
    rcases hy'.lt_or_gt with h0 | h0
    · exact ⟨-1, (eventually_lt_nhds h0).mono fun u hu => by rw [abs_of_neg hu, neg_one_mul]⟩
    · exact ⟨1, (eventually_gt_nhds h0).mono fun u hu => by rw [abs_of_pos hu, one_mul]⟩
  have h0 : Tendsto (fun w : ℂ => (w.im - y) / c) (𝓝 z) (𝓝 ((z.im - y) / c)) := by
    have : Continuous fun w : ℂ => (w.im - y) / c := by fun_prop
    exact this.tendsto z
  set f : ℕ → ℝ → ℝ := fun j h => c * ((2 * j + 1 - n) * profile (σ * ((h - y) / c))) with hf
  have h1 (j : ℕ) : ContDiff ℝ ∞ (f j) := by
    have := contDiff_profile
    simp only [hf]
    fun_prop
  have h2 : ∀ᶠ w in 𝓝 z, ∀ j, c * rib n j ((w.im - y) / c) = f j w.im := by
    filter_upwards [h0.eventually hσ] with w hw j
    rw [hf, rib, hw]
  obtain ⟨j, hj, h3⟩ := hz.resolve_left h
  refine isRegularAt_of_graphs (finite_Iio n) (fun j _ => h1 j) ?_ hj
    (h3.trans (h2.self_of_nhds j)) fun i _ hi => ?_
  · filter_upwards [h2, Complex.continuous_im.continuousAt.eventually_ne hy] with w hw hw'
    have h4 : w ≠ ⟨0, y⟩ := fun h => hw' (by rw [h])
    simp only [ribs, mem_union, mem_singleton_iff, h4, false_or, mem_ofPred_eq, hw]
  · rw [← h2.self_of_nhds i, ← h2.self_of_nhds j] at hi
    exact (StrictMono.injective fun _ _ => rib_lt_rib hy') (mul_left_cancel₀ hc.ne' hi)

end Ribs

/-- A box has a drawing. -/
theorem exists_isStorey_disc (m : ι → ℕ) (i : ι) (hst : s < t) (hr : 0 < r) :
    ∃ A : Set ℝ, A.Finite ∧ (∀ x ∈ A, |x| < r) ∧ A.ncard = m i ∧
      ∃ v S, IsStorey m v s t r A [.disc 0 i] A S := by
  set n := m i with hn
  set y := (s + t) / 2 with hy
  obtain ⟨c, hc, hct, hcr⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ t - s ∧ ∀ j < n, ∀ u, |c * rib n j u| < r := by
    have h0 : 0 < (n : ℝ) + 1 := by positivity
    have h2 : 0 < min (t - s) (r / (n + 1)) := lt_min (sub_pos.2 hst) (div_pos hr h0)
    refine ⟨min (t - s) (r / (n + 1)), h2, min_le_left _ _, fun j hj u => ?_⟩
    rw [abs_mul, abs_of_pos h2]
    calc _ ≤ r / (n + 1) * |rib n j u| := by gcongr; exact min_le_right _ _
      _ < r / (n + 1) * (n + 1) :=
        mul_lt_mul_of_pos_left (by linarith [abs_rib_le hj u]) (div_pos hr h0)
      _ = r := div_mul_cancel₀ r h0.ne'
  have hout {z : ℂ} (hz : z.im ≤ s ∨ t ≤ z.im) : 1 / 2 ≤ |(z.im - y) / c| := by
    rw [abs_div, abs_of_pos hc, le_div_iff₀ hc]
    rcases hz with hz | hz
    · rw [abs_of_nonpos (by linarith)]
      linarith
    · rw [abs_of_nonneg (by linarith)]
      linarith
  have hend {z : ℂ} (hz : z.im ≤ s ∨ t ≤ z.im) :
      z ∈ ribs n c y ↔ z.re ∈ (fun j => c * rib n j 1) '' Iio n := by
    have h0 : z ≠ ⟨0, y⟩ := by
      rintro rfl
      rcases hz with hz | hz <;> simp only at hz <;> linarith
    simp only [ribs, mem_union, mem_singleton_iff, h0, false_or, mem_ofPred_eq, mem_image,
      rib_of_le_abs (hout hz), eq_comm]
  have hleft : leftCount (ribs n c y) ⟨0, y⟩ = 0 := by
    have h : {w ∈ ribs n c y | w.im = y ∧ w.re < 0} = ∅ := eq_empty_of_forall_notMem
      fun w ⟨h0, h1, h2⟩ => h2.ne (congrArg Complex.re (eq_of_mem_ribs h0 h1))
    rw [leftCount, h, ncard_empty]
  refine ⟨(fun j => c * rib n j 1) '' Iio n, (finite_Iio _).image _, ?_, ?_, fun _ => ⟨0, y⟩,
    ribs n c y, ?_, ?_, fun z hz => hend (.inl hz), fun z hz => hend (.inr hz), [⟨0, y⟩],
    List.pairwise_singleton _ _, .cons ⟨Or.inl rfl, hleft, rfl, eventually_mem_ribs_iff hc⟩ .nil,
    fun z hz => ?_, ?_⟩
  · rintro _ ⟨j, hj, rfl⟩
    exact hcr j hj 1
  · rw [ncard_image_of_injective, ← Finset.coe_Iio, ncard_coe_finset, Nat.card_Iio]
    exact StrictMono.injective fun i j hij => mul_lt_mul_of_pos_left (rib_lt_rib one_ne_zero hij) hc
  · have h0 (j : ℕ) : Continuous fun h : ℝ => c * rib n j ((h - y) / c) := by
      have := continuous_rib n j
      fun_prop
    exact isClosed_singleton.union (isClosed_graphs (finite_Iio _) fun j _ => h0 j)
  · rintro z (rfl | ⟨j, hj, hz⟩)
    · simpa using hr
    · exact hz ▸ hcr j hj _
  · exact (eq_or_ne z ⟨0, y⟩).imp List.mem_singleton.2 (isRegularAt_ribs hc hz)
  · simp only [List.mem_singleton, forall_eq]
    constructor <;> linarith

/-- A single slice without further strings has a drawing with any given ends. -/
theorem exists_isStorey_single {L : ℕ → Type u} (f : ι → Sigma L) {g : Slice ι} (hg : g.pos = 0)
    (hst : s < t) (hr : 0 < r) (hA : A.Finite) (hAr : ∀ a ∈ A, |a| < r)
    (hAn : A.ncard = (labelSlice f g).bot) (hB : B.Finite) (hBr : ∀ b ∈ B, |b| < r)
    (hBn : B.ncard = (labelSlice f g).top) :
    ∃ v S, IsStorey (fun i => (f i).1) v s t r A [g] B S := by
  have key (h0 : g.name? = none) (h1 : g.inp = (labelSlice f g).bot)
      (h2 : g.out (colour f) = (labelSlice f g).top) :
      ∃ v S, IsStorey (fun i => (f i).1) v s t r A [g] B S := by
    obtain ⟨v, S, h⟩ := exists_isDrawing_single (colour f) g (q := 0) hst hr hA hAr
      (by omega) hB hBr (by omega)
    exact ⟨v, S, .of_singleton h0 h⟩
  cases g with
  | min p => exact key rfl rfl rfl
  | max p => exact key rfl rfl rfl
  | disc p i =>
    obtain rfl : p = 0 := hg
    obtain ⟨s', h1, h2⟩ := exists_between hst
    obtain ⟨t', h3, h4⟩ := exists_between h2
    obtain ⟨C, hC, hCr, hCn, v, S, h⟩ := exists_isStorey_disc (fun i => (f i).1) i h3 hr
    obtain ⟨U, hU⟩ := exists_isDrawing_nil (colour f) v h1 hA hC (hAn.trans hCn.symm) hAr hCr
    obtain ⟨W, hW⟩ := exists_isDrawing_nil (colour f) v h4 hC hB (hCn.trans hBn.symm) hCr hBr
    exact ⟨v, _, ((IsStorey.of_nil hU).stack h h1.le h3.le).stack (.of_nil hW) (h1.trans h3).le
      h4.le⟩

/-! ### Drawings in the standard box -/

/-- The boxes of a drawing are different points, and about each of them there are its strings. -/
theorem IsStorey.vertex (h : IsStorey m v s t r A x B S) (hx : ∀ i, i ∈ discs x) :
    v.Injective ∧ ∀ i, v i ∈ S ∧ s < (v i).im ∧ (v i).im < t ∧
      ∀ᶠ w in 𝓝 (v i), w ∈ S ↔ w - v i ∈ cross (m i) := by
  obtain ⟨e, h1, h2, -, h3⟩ := h.events
  have key (i : ι) : ∃ (a : ℕ) (ha : a < x.length) (ha' : a < e.length), x[a].name? = some i ∧
      e[a] = v i ∧ v i ∈ S ∧ ∀ᶠ w in 𝓝 (v i), w ∈ S ↔ w - v i ∈ cross (m i) := by
    obtain ⟨g, hg, hgi⟩ := List.mem_filterMap.1 (hx i)
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hg
    have ha' : a < e.length := h2.length_eq ▸ ha
    have h4 : IsUprightEvent m v S x[a] e[a] := (List.forall₂_iff_get.1 h2).2 a ha ha'
    refine ⟨a, ha, ha', hgi, ?_⟩
    generalize x[a] = g at h4 hgi
    cases g with
    | min p => cases hgi
    | max p => cases hgi
    | disc p j =>
      obtain rfl : j = i := Option.some.inj hgi
      obtain ⟨h5, -, h6, h7⟩ := h4
      rw [h6]
      exact ⟨rfl, h5, h7⟩
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · obtain ⟨a, ha, ha', h4, h5, -⟩ := key i
    obtain ⟨b, hb, hb', h6, h7, -⟩ := key j
    have h8 : e.Nodup := h1.imp fun h => ne_of_apply_ne Complex.im h.ne'
    obtain rfl : a = b :=
      (h8.getElem_inj_iff (hi := ha') (hj := hb')).1 (h5.trans (hij.trans h7.symm))
    exact Option.some.inj (h4.symm.trans h6)
  · obtain ⟨a, -, ha', -, h5, h6, h7⟩ := key i
    have h8 := h3 _ (List.getElem_mem ha')
    rw [h5] at h8
    exact ⟨h6, h8.1, h8.2, h7⟩

/-- **A storey over the standard box is a drawing in this box**, with boxes of any small size. -/
theorem IsStorey.eventually_isUprightBoxDrawing {k : ℕ}
    (h : IsStorey m v s t (((k : ℝ) + 1) / 2) (places k) x (places k) S) (hs : 0 < s) (ht : t < 1)
    (hx : ∀ i, i ∈ discs x) : ∀ᶠ l : ℝ in 𝓝[>] 0, IsUprightBoxDrawing m k x
      (fun i => v i + (((k : ℝ) + 1) / 2 : ℝ)) (fun _ => l)
      ((fun z => z - (((k : ℝ) + 1) / 2 : ℝ)) ⁻¹' S) := by
  have : Finite ι := finite_univ_iff.1 ((discs x).finite_toSet.subset fun i _ => hx i)
  obtain ⟨hv, h1⟩ := h.vertex hx
  set c : ℂ := ((((k : ℝ) + 1) / 2 : ℝ) : ℂ) with hc
  have h2 (i : ι) : ∀ᶠ r : ℝ in 𝓝[>] 0, closedBall (v i + c) r ⊆
      interior (standardBox k) ∩ {z | z - c ∈ S ↔ z - (v i + c) ∈ cross (m i)} := by
    refine ((tendsto_closedBall_smallSets _).mono_left nhdsWithin_le_nhds).eventually
      (eventually_smallSets_subset.2 (inter_mem (isOpen_interior.mem_nhds ?_) ?_))
    · have h3 := abs_lt.1 (h.abs_re_lt _ (h1 i).1)
      have h4 := (h1 i).2
      rw [mem_interior_standardBox]
      simp only [hc, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · have h3 : Tendsto (fun z => z - c) (𝓝 (v i + c)) (𝓝 (v i)) :=
        (continuous_sub_right c).tendsto' _ _ (add_sub_cancel_right _ _)
      filter_upwards [h3.eventually (h1 i).2.2.2] with z hz
      rwa [add_comm, ← sub_sub]
  have h3 (i j : ι) : ∀ᶠ r : ℝ in 𝓝[>] 0, i ≠ j → r + r < dist (v i + c) (v j + c) := by
    refine eventually_imp_distrib_left.2 fun hij => ?_
    have h3 : Tendsto (fun r : ℝ => r + r) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_id.add continuous_id).tendsto' _ _ (add_zero 0)).mono_left nhdsWithin_le_nhds
    exact h3.eventually_lt_const (dist_pos.2 fun h => hij (hv (add_right_cancel h)))
  obtain ⟨r, hr, h4, h5⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
    ((eventually_all.2 h2).and (eventually_all.2 fun i => eventually_all.2 (h3 i)))).exists
  obtain ⟨δ, hδ0, hδ⟩ := exists_between (lt_min hs (lt_min (sub_pos.2 ht) one_half_pos))
  rw [lt_min_iff, lt_min_iff] at hδ
  have h6 : ∀ᶠ l : ℝ in 𝓝[>] 0, ∀ i, l * (m i + 2) ≤ r := eventually_all.2 fun i => by
    have h0 : (0 : ℝ) < m i + 2 := by positivity
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (div_pos hr h0))] with l hl
    exact ((lt_div_iff₀ h0).1 hl).le
  filter_upwards [h6, self_mem_nhdsWithin] with l hl hl0
  have h7 (i : ι) : closedBall (v i + c) (l * (m i + 2)) ⊆ closedBall (v i + c) r :=
    closedBall_subset_closedBall (hl i)
  refine ⟨⟨δ, ⟨hδ0, hδ.2.2⟩, ?_⟩, fun _ => hl0, fun i z hz => (h4 i (h7 i hz)).1, fun i j hij =>
    (closedBall_disjoint_closedBall (h5 i j hij)).mono (h7 i) (h7 j), fun i z hz =>
      (h4 i (h7 i hz)).2⟩
  simp only [← hc, add_sub_cancel_right]
  rw [image_preimage_eq _ fun z => ⟨z + c, add_sub_cancel_right z c⟩]
  obtain ⟨e, h7, h8, h9, -⟩ := h.events
  exact ⟨h.isClosed, h.abs_re_lt, fun z hz => h.below z (hz.trans hδ.1.le),
    fun z hz => h.above z (by linarith), e, h7, h8, h9⟩

end Checks.BoxTangle

end
