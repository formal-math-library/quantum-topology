import Canon.Lemmas.BordismPresentation.StringNet.Value.Ccw
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Module

/-!
# Convex polygons given by their corners

A convex polygon is given by finitely many points and the map to the next one counterclockwise;
three consecutive points may be on a line. Each point of its boundary is on exactly one side
without its end, and each ray from an inner point leaves it in exactly one boundary point.
-/

namespace BordismPresentation.StringNets

open Set

variable {ι : Type*} {s : Set ι} {next : ι → ι} {pos : ι → ℂ}

theorem cross_sub_right (u v w : ℂ) : cross u (v - w) = cross u v - cross u w := by
  simp only [cross, Complex.sub_re, Complex.sub_im]; ring

theorem cross_add_right (u v w : ℂ) : cross u (v + w) = cross u v + cross u w := by
  simp only [cross, Complex.add_re, Complex.add_im]; ring

/-- The height of `z` over the side from the point of `i` to the next one, times its length. -/
def sideHeight (next : ι → ι) (pos : ι → ℂ) (i : ι) (z : ℂ) : ℝ :=
  cross (pos (next i) - pos i) (z - pos i)

/-- The height is affine. -/
theorem sideHeight_lineMap (i : ι) (x y : ℂ) (t : ℝ) :
    sideHeight next pos i (AffineMap.lineMap x y t) =
      (1 - t) * sideHeight next pos i x + t * sideHeight next pos i y := by
  simp only [sideHeight, cross, AffineMap.lineMap_apply_module, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

@[simp]
theorem sideHeight_pos (i : ι) : sideHeight next pos i (pos i) = 0 := by
  simp [sideHeight, cross]

@[simp]
theorem sideHeight_pos_next (i : ι) : sideHeight next pos i (pos (next i)) = 0 :=
  cross_self _

/-- The points of `s`, joined by `next`, are the corners, some of them straight, of a convex
polygon with the polygon on the left of its sides. -/
structure IsPolygon (s : Set ι) (next : ι → ι) (pos : ι → ℂ) : Prop where
  finite : s.Finite
  nonempty : s.Nonempty
  mapsTo : MapsTo next s s
  injOn_next : InjOn next s
  injOn : InjOn pos s
  weak : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ sideHeight next pos i (pos j)
  strict : ∀ i ∈ s, ∃ j ∈ s, 0 < sideHeight next pos i (pos j)

/-- The closed polygon. -/
def polygon (s : Set ι) (next : ι → ι) (pos : ι → ℂ) : Set ℂ :=
  {z | ∀ i ∈ s, 0 ≤ sideHeight next pos i z}

/-- The points of the polygon on none of its sides. -/
def openPolygon (s : Set ι) (next : ι → ι) (pos : ι → ℂ) : Set ℂ :=
  {z | ∀ i ∈ s, 0 < sideHeight next pos i z}

/-- The point with parameter `t` on the side from the point of `i` to the next one. -/
noncomputable def sidePoint (next : ι → ι) (pos : ι → ℂ) (i : ι) (t : ℝ) : ℂ :=
  AffineMap.lineMap (pos i) (pos (next i)) t

theorem sidePoint_eq (i : ι) (t : ℝ) :
    sidePoint next pos i t = pos i + t • (pos (next i) - pos i) := by
  rw [sidePoint, AffineMap.lineMap_apply_module]
  module

@[simp]
theorem sidePoint_zero (i : ι) : sidePoint next pos i 0 = pos i := by simp [sidePoint]

@[simp]
theorem sidePoint_one (i : ι) : sidePoint next pos i 1 = pos (next i) := by simp [sidePoint]

@[simp]
theorem sideHeight_sidePoint (i : ι) (t : ℝ) :
    sideHeight next pos i (sidePoint next pos i t) = 0 := by
  rw [sidePoint, sideHeight_lineMap]
  simp

theorem sideHeight_sidePoint' (i j : ι) (t : ℝ) :
    sideHeight next pos i (sidePoint next pos j t) =
      (1 - t) * sideHeight next pos i (pos j) + t * sideHeight next pos i (pos (next j)) :=
  sideHeight_lineMap i _ _ t

theorem openPolygon_subset : openPolygon s next pos ⊆ polygon s next pos :=
  fun _ hz i hi => (hz i hi).le

theorem continuous_sideHeight (i : ι) : Continuous (sideHeight next pos i) := by
  unfold sideHeight cross
  fun_prop

theorem isClosed_polygon (s : Set ι) : IsClosed (polygon s next pos) := by
  have e : polygon s next pos = ⋂ i ∈ s, {z | 0 ≤ sideHeight next pos i z} := by
    ext; simp [polygon]
  rw [e]
  exact isClosed_biInter fun i _ => isClosed_le continuous_const (continuous_sideHeight i)

theorem isOpen_openPolygon (hs : s.Finite) : IsOpen (openPolygon s next pos) := by
  have e : openPolygon s next pos = ⋂ i ∈ s, {z | 0 < sideHeight next pos i z} := by
    ext; simp [openPolygon]
  rw [e]
  exact hs.isOpen_biInter fun i _ => isOpen_lt continuous_const (continuous_sideHeight i)

namespace IsPolygon

variable (h : IsPolygon s next pos)
include h

/-- Every corner follows another one. -/
theorem exists_prev {i : ι} (hi : i ∈ s) : ∃ j ∈ s, next j = i :=
  ((h.finite.injOn_iff_bijOn_of_mapsTo h.mapsTo).1 h.injOn_next).surjOn hi

theorem pos_mem {i : ι} (hi : i ∈ s) : pos i ∈ polygon s next pos :=
  fun j hj => h.weak j hj i hi

theorem next_sub_ne_zero {i : ι} (hi : i ∈ s) : pos (next i) - pos i ≠ 0 := fun e => by
  obtain ⟨j, -, hj⟩ := h.strict i hi
  simp [sideHeight, e, cross] at hj

theorem next_ne {i : ι} (hi : i ∈ s) : next i ≠ i := fun e =>
  h.next_sub_ne_zero hi (by rw [e, sub_self])

/-- A side on the line of another one runs in the same direction. -/
theorem pos_of_parallel {i j : ι} (hi : i ∈ s) (hj : j ∈ s) {c : ℝ}
    (hline : sideHeight next pos i (pos j) = 0)
    (hc : pos (next j) - pos j = c • (pos (next i) - pos i)) : 0 < c := by
  rcases lt_trichotomy c 0 with hc0 | rfl | hc0
  · obtain ⟨k, hk, hpos⟩ := h.strict i hi
    have h1 := h.weak j hj k hk
    rw [sideHeight, hc, cross_smul_left] at h1
    have h2 : sideHeight next pos i (pos k) = cross (pos (next i) - pos i) (pos k - pos j) +
        sideHeight next pos i (pos j) := by
      simp only [sideHeight, cross, Complex.sub_re, Complex.sub_im]; ring
    rw [hline, add_zero] at h2
    rw [h2] at hpos
    exact absurd h1 (not_le.2 (mul_neg_of_neg_of_pos hc0 hpos))
  · exact absurd (by simpa using hc) (h.next_sub_ne_zero hj)
  · exact hc0

/-- A side with both ends on the line of another runs in the same direction. -/
theorem exists_pos_smul {i j : ι} (hi : i ∈ s) (hj : j ∈ s)
    (h0 : sideHeight next pos i (pos j) = 0) (h1 : sideHeight next pos i (pos (next j)) = 0) :
    ∃ c : ℝ, 0 < c ∧ pos (next j) - pos j = c • (pos (next i) - pos i) := by
  obtain ⟨c, hc⟩ := exists_eq_smul_of_cross_eq_zero (h.next_sub_ne_zero hi)
    (v := pos (next j) - pos j) (by
      simp only [sideHeight, cross_sub_right] at h0 h1
      rw [cross_sub_right]; linarith)
  exact ⟨c, h.pos_of_parallel hi hj h0 hc, hc⟩

/-- A direction with the polygon on its left along every side is zero. -/
theorem eq_zero_of_cross_nonneg {w : ℂ}
    (hw : ∀ i ∈ s, 0 ≤ cross (pos (next i) - pos i) w) : w = 0 := by
  by_contra hw0
  classical
  set t := h.finite.toFinset
  have ht : ∀ {i}, i ∈ t ↔ i ∈ s := h.finite.mem_toFinset
  have hsum : ∑ i ∈ t, cross (pos (next i) - pos i) w = 0 := by
    have h1 : ∑ i ∈ t, pos (next i) = ∑ i ∈ t, pos i := by
      refine Finset.sum_nbij next (fun i hi => ht.2 (h.mapsTo (ht.1 hi)))
        (fun i hi j hj e => h.injOn_next (ht.1 hi) (ht.1 hj) e) (fun i hi => ?_) fun _ _ => rfl
      obtain ⟨j, hj, e⟩ := h.exists_prev (ht.1 hi)
      exact ⟨j, ht.2 hj, e⟩
    have h2 : ∑ i ∈ t, cross (pos (next i) - pos i) w =
        cross (∑ i ∈ t, (pos (next i) - pos i)) w := by
      simp only [cross, Complex.re_sum, Complex.im_sum, Finset.sum_mul, Finset.sum_sub_distrib,
        Complex.sub_re, Complex.sub_im, sub_mul]
    rw [h2, Finset.sum_sub_distrib, h1, sub_self]
    simp [cross]
  have h0 : ∀ i ∈ s, cross w (pos (next i) - pos i) = 0 := fun i hi => by
    rw [cross_swap, (Finset.sum_eq_zero_iff_of_nonneg fun j hj => hw j (ht.1 hj)).1 hsum i
      (ht.2 hi), neg_zero]
  choose! c hc using fun i hi => exists_eq_smul_of_cross_eq_zero hw0 (h0 i hi)
  obtain ⟨i, hi⟩ := h.nonempty
  -- the corner of the line of side `i` farthest along it starts a side that runs back
  let T := {k | k ∈ s ∧ sideHeight next pos i (pos k) = 0}
  obtain ⟨k, ⟨hk, hk0⟩, hmax⟩ := Set.exists_max_image T
    (fun k => ((pos (next i) - pos i) * (starRingEnd ℂ) (pos k)).re)
    (h.finite.subset fun k hk => hk.1) ⟨i, hi, sideHeight_pos i⟩
  have hci : c i ≠ 0 := fun e => h.next_sub_ne_zero hi (by simp [hc i hi, e])
  have hk' : pos (next k) - pos k = (c k / c i) • (pos (next i) - pos i) := by
    rw [hc i hi, hc k hk, smul_smul, div_mul_cancel₀ _ hci]
  have hnext : sideHeight next pos i (pos (next k)) = 0 := by
    have e : pos (next k) - pos i = (pos k - pos i) + (pos (next k) - pos k) := by ring
    have hk0' : cross (pos (next i) - pos i) (pos k - pos i) = 0 := hk0
    rw [sideHeight, e, cross_add_right, hk', cross_smul_right, cross_self, hk0', mul_zero, add_zero]
  have hpos := h.pos_of_parallel hi hk hk0 hk'
  have h1 := hmax (next k) ⟨h.mapsTo hk, hnext⟩
  have h2 : pos (next k) = pos k + (c k / c i) • (pos (next i) - pos i) := by rw [← hk']; ring
  have h3 : 0 < (pos (next i) - pos i).re ^ 2 + (pos (next i) - pos i).im ^ 2 := by
    have := Complex.normSq_pos.2 (h.next_sub_ne_zero hi)
    rw [Complex.normSq_apply] at this
    nlinarith
  rw [h2] at h1
  simp only [map_add, mul_add, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul] at h1
  nlinarith [mul_pos hpos h3]

/-- A boundary point of the polygon is on a side, not at its end. -/
theorem exists_sidePoint {q : ℂ} (hq : q ∈ polygon s next pos) {i : ι} (hi : i ∈ s)
    (h0 : sideHeight next pos i q = 0) :
    ∃ j ∈ s, ∃ t ∈ Ico (0 : ℝ) 1, q = sidePoint next pos j t := by
  classical
  let T := {j | j ∈ s ∧ sideHeight next pos j q = 0}
  have hT : T.Finite := h.finite.subset fun _ hj => hj.1
  choose! τ hτ using fun j (hj : j ∈ T) => exists_eq_smul_of_cross_eq_zero
    (h.next_sub_ne_zero hj.1) hj.2
  let dist' := fun j => τ j * ‖pos (next j) - pos j‖
  have hnorm : ∀ j ∈ s, 0 < ‖pos (next j) - pos j‖ := fun j hj =>
    norm_pos_iff.2 (h.next_sub_ne_zero hj)
  -- beyond the end of a side is the next side, before its start the one before
  have up : ∀ j ∈ T, 1 ≤ τ j → next j ∈ T ∧ 0 ≤ dist' (next j) ∧ dist' (next j) < dist' j := by
    intro j hj ht
    have hn := h.mapsTo hj.1
    have hqn : q - pos (next j) = (τ j - 1) • (pos (next j) - pos j) := by
      linear_combination (norm := module) hτ j hj
    have h1 : 0 ≤ sideHeight next pos (next j) q := hq _ hn
    have h2 := h.weak _ hn j hj.1
    have e : pos j - pos (next j) = (-1 : ℝ) • (pos (next j) - pos j) := by module
    rw [sideHeight, e, cross_smul_right] at h2
    rw [sideHeight, hqn, cross_smul_right] at h1
    have h3 : sideHeight next pos (next j) q = 0 := by
      rw [sideHeight, hqn, cross_smul_right]
      nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0:ℝ) ≤ τ j - 1)]
    have hmem : next j ∈ T := ⟨hn, h3⟩
    refine ⟨hmem, ?_⟩
    rcases eq_or_lt_of_le ht with ht1 | ht1
    · have h4 : τ (next j) = 0 := by
        have h5 := hτ _ hmem
        rw [hqn, ← ht1, sub_self, zero_smul] at h5
        exact (smul_eq_zero.1 h5.symm).resolve_right (h.next_sub_ne_zero hn)
      refine ⟨by simp [dist', h4], ?_⟩
      simp only [dist', h4, zero_mul, ← ht1, one_mul]
      exact hnorm j hj.1
    · have h4 : cross (pos (next j) - pos j) (pos (next (next j)) - pos (next j)) = 0 := by
        rw [sideHeight, hqn, cross_smul_right] at h3
        rw [cross_swap, (mul_eq_zero.1 h3).resolve_left (by linarith), neg_zero]
      obtain ⟨c, hc⟩ := exists_eq_smul_of_cross_eq_zero (h.next_sub_ne_zero hj.1) h4
      have hc0 : 0 < c := h.pos_of_parallel hj.1 hn (sideHeight_pos_next j) hc
      have h5 := hτ _ hmem
      rw [hqn, hc, smul_smul] at h5
      have h6 : τ j - 1 = τ (next j) * c := smul_left_injective ℝ (h.next_sub_ne_zero hj.1) h5
      have h7 : dist' (next j) = (τ j - 1) * ‖pos (next j) - pos j‖ := by
        simp only [dist']
        rw [hc, norm_smul, Real.norm_of_nonneg hc0.le, h6]
        ring
      refine ⟨h7 ▸ mul_nonneg (by linarith) (norm_nonneg _), ?_⟩
      rw [h7]
      simp only [dist']
      linarith [hnorm j hj.1]
  have down : ∀ j ∈ T, τ j < 0 → ∃ k ∈ T, dist' j < dist' k := by
    intro j hj ht
    obtain ⟨k, hk, rfl⟩ := h.exists_prev hj.1
    have hqk : q - pos k = (pos (next k) - pos k) + τ (next k) •
        (pos (next (next k)) - pos (next k)) := by
      linear_combination (norm := module) hτ _ hj
    have h1 : 0 ≤ sideHeight next pos k q := hq _ hk
    rw [sideHeight, hqk, cross_add_right, cross_self, zero_add, cross_smul_right] at h1
    have h2 := h.weak k hk _ (h.mapsTo hj.1)
    have e : pos (next (next k)) - pos k = (pos (next k) - pos k) +
      (pos (next (next k)) - pos (next k)) := by ring
    rw [sideHeight, e, cross_add_right, cross_self, zero_add] at h2
    have h3 : cross (pos (next k) - pos k) (pos (next (next k)) - pos (next k)) = 0 := by
      nlinarith [mul_nonpos_of_nonpos_of_nonneg ht.le h2]
    have hmem : k ∈ T := ⟨hk, by
      rw [sideHeight, hqk, cross_add_right, cross_self, zero_add, cross_smul_right, h3, mul_zero]⟩
    obtain ⟨c, hc⟩ := exists_eq_smul_of_cross_eq_zero (h.next_sub_ne_zero hk) h3
    have hc0 : 0 < c := h.pos_of_parallel hk hj.1 (sideHeight_pos_next k) hc
    have h4 : q - pos k = (1 + τ (next k) * c) • (pos (next k) - pos k) := by
      rw [hqk, hc, smul_smul]; module
    rw [hτ k hmem] at h4
    have h5 : τ k = 1 + τ (next k) * c := smul_left_injective ℝ (h.next_sub_ne_zero hk) h4
    refine ⟨k, hmem, ?_⟩
    simp only [dist']
    rw [hc, norm_smul, Real.norm_of_nonneg hc0.le, h5]
    nlinarith [hnorm k hk]
  obtain ⟨m, hm, hmmax⟩ := Set.exists_max_image T dist' hT ⟨i, hi, h0⟩
  have hm0 : 0 ≤ dist' m := by
    by_contra hlt
    obtain ⟨k, hk, hgt⟩ := down m hm (neg_of_mul_neg_left (not_le.1 hlt) (norm_nonneg _))
    linarith [hmmax k hk]
  obtain ⟨j, ⟨hj, hj0⟩, hmin⟩ := Set.exists_min_image {j | j ∈ T ∧ 0 ≤ dist' j} dist'
    (hT.subset fun _ hj => hj.1) ⟨m, hm, hm0⟩
  refine ⟨j, hj.1, τ j, ⟨nonneg_of_mul_nonneg_left hj0 (hnorm j hj.1), ?_⟩, ?_⟩
  · by_contra ht
    obtain ⟨hn, hn0, hlt⟩ := up j hj (not_lt.1 ht)
    linarith [hmin (next j) ⟨hn, hn0⟩]
  · rw [sidePoint_eq, ← hτ j hj]; ring

/-- No corner lies inside a side. -/
theorem pos_ne_sidePoint {i k : ι} (hi : i ∈ s) (hk : k ∈ s) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    pos k ≠ sidePoint next pos i t := by
  intro e
  set φ : ℂ → ℝ := fun z => ((pos (next i) - pos i) * (starRingEnd ℂ) z).re with hφ
  -- the corners inside sides in the direction of side `i`
  let A := {k | k ∈ s ∧ ∃ j ∈ s, ∃ c : ℝ, 0 < c ∧
    pos (next j) - pos j = c • (pos (next i) - pos i) ∧
    ∃ u ∈ Ioo (0 : ℝ) 1, pos k = sidePoint next pos j u}
  have hA : A.Finite := h.finite.subset fun _ hk => hk.1
  obtain ⟨k, ⟨hk, j, hj, c, hc, hdir, u, hu, he⟩, hmin⟩ := Set.exists_min_image A (φ ∘ pos) hA
    ⟨k, hk, i, hi, 1, one_pos, (one_smul ℝ _).symm, t, ht, e⟩
  obtain ⟨l, hl, rfl⟩ := h.exists_prev hk
  rw [sidePoint_eq] at he
  set v := pos (next j) - pos j with hv
  set w := pos (next l) - pos l with hw
  have hP : pos j - pos l = w + (-u) • v := by
    rw [hw]; linear_combination (norm := module) (-1 : ℂ) • he
  have h1 : 0 ≤ cross w (pos j - pos l) := h.weak l hl j hj
  have h2 : 0 ≤ cross w (pos (next j) - pos l) := h.weak l hl _ (h.mapsTo hj)
  rw [hP, cross_add_right, cross_self, zero_add, cross_smul_right] at h1
  rw [show pos (next j) - pos l = w + (1 - u) • v by
    rw [hw, hv]; linear_combination (norm := module) (-1 : ℂ) • he,
    cross_add_right, cross_self, zero_add, cross_smul_right] at h2
  have h3 : cross v w = 0 := by
    rw [cross_swap, neg_eq_zero]
    nlinarith [hu.1, hu.2]
  obtain ⟨b, hb⟩ := exists_eq_smul_of_cross_eq_zero (h.next_sub_ne_zero hj) h3
  have hline : sideHeight next pos j (pos l) = 0 := by
    rw [sideHeight, show pos l - pos j = (-1 : ℝ) • (w + (-u) • v) by
      rw [← hP]; module, ← hv, cross_smul_right, cross_add_right, h3, cross_smul_right,
      cross_self]
    ring
  have hb0 : 0 < b := h.pos_of_parallel hj hl hline hb
  have hl' : pos l = pos j + (u - b) • v := by
    have := hP; rw [hb] at this
    linear_combination (norm := module) (-1 : ℂ) • this
  have hbc : w = (b * c) • (pos (next i) - pos i) := by rw [hb, ← hv, hdir, smul_smul]
  have hnorm : 0 < φ (pos (next i) - pos i) := by
    have h4 := Complex.normSq_pos.2 (h.next_sub_ne_zero hi)
    rw [hφ]
    rw [Complex.normSq_apply] at h4
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    linarith
  rcases lt_trichotomy (u - b) 0 with hlt | heq | hgt
  · -- the start of side `j` is inside side `l`
    have hmem : j ∈ A := ⟨hj, l, hl, b * c, mul_pos hb0 hc, hbc, (b - u) / b,
      ⟨div_pos (by linarith) hb0, (div_lt_one hb0).2 (by linarith [hu.1])⟩, by
        rw [sidePoint_eq, ← hw, hb, smul_smul, div_mul_cancel₀ _ hb0.ne', hl']; module⟩
    have := hmin j hmem
    have he' : φ (pos (next l)) = φ (pos j) + u * c * φ (pos (next i) - pos i) := by
      rw [hφ, he, hdir]
      simp [Complex.mul_re]; ring
    simp only [Function.comp] at this
    nlinarith [mul_pos (mul_pos hu.1 hc) hnorm]
  · have : l = j := h.injOn hl hj (by rw [hl', heq, zero_smul, add_zero])
    subst this
    rw [← hv] at hw
    have h4 : (1 - u) • v = 0 := by linear_combination (norm := module) he
    exact h.next_sub_ne_zero hj ((smul_eq_zero.1 h4).resolve_left (by linarith [hu.2]))
  · -- the start of side `l` is inside side `j`, before the point
    have hmem : l ∈ A := ⟨hl, j, hj, c, hc, hdir, u - b,
      ⟨hgt, by linarith [hu.2]⟩, by rw [sidePoint_eq, hl']⟩
    have := hmin l hmem
    have he' : φ (pos (next l)) = φ (pos l) + b * c * φ (pos (next i) - pos i) := by
      rw [show pos (next l) = pos l + w by rw [hw]; ring, hbc, hφ]
      simp [Complex.mul_re]; ring
    simp only [Function.comp] at this
    nlinarith [mul_pos (mul_pos hb0 hc) hnorm]

/-- Sides without their ends do not meet. -/
theorem sidePoint_inj {i j : ι} (hi : i ∈ s) (hj : j ∈ s) {t u : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (hu : u ∈ Ico (0 : ℝ) 1) (e : sidePoint next pos i t = sidePoint next pos j u) :
    i = j ∧ t = u := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [sidePoint_zero] at e
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · exact ⟨h.injOn hi hj (by simpa using e), rfl⟩
    · exact absurd e (h.pos_ne_sidePoint hj hi ⟨hu0, hu.2⟩)
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · rw [sidePoint_zero] at e
    exact absurd e.symm (h.pos_ne_sidePoint hi hj ⟨ht0, ht.2⟩)
  have h0 : sideHeight next pos i (sidePoint next pos j u) = 0 := by
    rw [← e, sideHeight_sidePoint]
  rw [sideHeight_sidePoint'] at h0
  have ha := h.weak i hi j hj
  have hb := h.weak i hi _ (h.mapsTo hj)
  have hu1 : 0 < 1 - u := by linarith [hu.2]
  obtain ⟨c, hc, hdir⟩ := h.exists_pos_smul hi hj (by nlinarith [mul_nonneg hu0.le hb])
    (by nlinarith [mul_nonneg hu1.le ha])
  rw [sidePoint_eq, sidePoint_eq, hdir, smul_smul] at e
  have hj' : pos j = pos i + (t - u * c) • (pos (next i) - pos i) := by
    linear_combination (norm := module) (-1 : ℂ) • e
  rcases lt_trichotomy (t - u * c) 0 with hlt | heq | hgt
  · refine absurd ?_ (h.pos_ne_sidePoint hj hi (t := (u * c - t) / c)
      ⟨div_pos (by linarith) hc, (div_lt_one hc).2 (by nlinarith [hu.2])⟩)
    rw [sidePoint_eq, hdir, smul_smul, div_mul_cancel₀ _ hc.ne', hj']; module
  · have hij : i = j := h.injOn hi hj (by rw [hj', heq, zero_smul, add_zero])
    subst hij
    have h1 : (c - 1) • (pos (next i) - pos i) = 0 := by
      linear_combination (norm := module) (-1 : ℂ) • hdir
    have hc1 : c = 1 := by
      linarith [(smul_eq_zero.1 h1).resolve_right (h.next_sub_ne_zero hi)]
    exact ⟨rfl, by subst hc1; linarith⟩
  · refine absurd ?_ (h.pos_ne_sidePoint hi hj ⟨hgt, by nlinarith [ht.2, mul_pos hu0 hc]⟩)
    rw [sidePoint_eq, hj']

theorem sidePoint_mem {i : ι} (hi : i ∈ s) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    sidePoint next pos i t ∈ polygon s next pos := fun j hj => by
  rw [sideHeight_sidePoint']
  have := h.weak j hj i hi
  have := h.weak j hj _ (h.mapsTo hi)
  have : 0 ≤ 1 - t := by linarith [ht.2]
  have := ht.1
  positivity

omit h in
theorem sidePoint_notMem {i : ι} (hi : i ∈ s) (t : ℝ) :
    sidePoint next pos i t ∉ openPolygon s next pos := fun hq =>
  (hq i hi).ne' (sideHeight_sidePoint i t)

/-- Some inner point lies in every convex set with the corners. -/
theorem exists_center : ∃ c ∈ openPolygon s next pos,
    ∀ K : Set ℂ, Convex ℝ K → (∀ i ∈ s, pos i ∈ K) → c ∈ K := by
  classical
  set t := h.finite.toFinset with ht
  have ht0 : t.Nonempty := h.finite.toFinset_nonempty.2 h.nonempty
  have hcard : (0 : ℝ) < t.card := by exact_mod_cast ht0.card_pos
  refine ⟨(t.card : ℝ)⁻¹ • ∑ j ∈ t, pos j, fun i hi => ?_, fun K hK hmem => ?_⟩
  · have h1 : sideHeight next pos i ((t.card : ℝ)⁻¹ • ∑ j ∈ t, pos j) =
        (t.card : ℝ)⁻¹ * ∑ j ∈ t, sideHeight next pos i (pos j) := by
      simp only [sideHeight, cross_sub_right, cross_smul_right, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, mul_sub]
      rw [inv_mul_cancel_left₀ hcard.ne']
      congr 1
      simp only [cross, Complex.re_sum, Complex.im_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [h1]
    obtain ⟨j, hj, hpos⟩ := h.strict i hi
    exact mul_pos (inv_pos.2 hcard) (Finset.sum_pos' (fun k hk => h.weak i hi k
      (h.finite.mem_toFinset.1 hk)) ⟨j, h.finite.mem_toFinset.2 hj, hpos⟩)
  · rw [Finset.smul_sum]
    exact hK.sum_mem (fun _ _ => inv_nonneg.2 hcard.le) (by simp [hcard.ne'])
      fun j hj => hmem j (h.finite.mem_toFinset.1 hj)

theorem openPolygon_nonempty : (openPolygon s next pos).Nonempty :=
  let ⟨c, hc, _⟩ := h.exists_center
  ⟨c, hc⟩

/-- Every ray from an inner point leaves the polygon at a point of a side. -/
theorem exists_ray {c : ℂ} (hc : c ∈ openPolygon s next pos) {z : ℂ} (hz : z ≠ c) :
    ∃ j ∈ s, ∃ t ∈ Ico (0 : ℝ) 1, ∃ l : ℝ, 0 < l ∧
      z = c + l • (sidePoint next pos j t - c) := by
  classical
  set w := z - c with hw
  let g : ι → ℝ := fun i => cross (pos (next i) - pos i) w
  obtain ⟨i₀, hi₀, hneg⟩ : ∃ i ∈ s, g i < 0 := by
    by_contra hne
    push Not at hne
    exact hz (sub_eq_zero.1 (h.eq_zero_of_cross_nonneg hne))
  obtain ⟨i, ⟨hi, hgi⟩, hmin⟩ := Set.exists_min_image {i | i ∈ s ∧ g i < 0}
    (fun i => sideHeight next pos i c / -g i) (h.finite.subset fun _ hi => hi.1) ⟨i₀, hi₀, hneg⟩
  set T := sideHeight next pos i c / -g i
  have hT : 0 < T := div_pos (hc i hi) (neg_pos.2 hgi)
  have hside : ∀ j, sideHeight next pos j (c + T • w) = sideHeight next pos j c + T * g j := by
    intro j
    rw [sideHeight, show c + T • w - pos j = (c - pos j) + T • w by ring, cross_add_right,
      cross_smul_right]
    rfl
  have hq : c + T • w ∈ polygon s next pos := fun j hj => by
    rw [hside]
    rcases lt_or_ge (g j) 0 with hgj | hgj
    · have hle : T * -g j ≤ sideHeight next pos j c :=
        (le_div_iff₀ (neg_pos.2 hgj)).1 (hmin j ⟨hj, hgj⟩)
      linarith
    · nlinarith [hc j hj]
  have hq0 : sideHeight next pos i (c + T • w) = 0 := by
    have : T * -g i = sideHeight next pos i c := div_mul_cancel₀ _ (neg_ne_zero.2 hgi.ne)
    rw [hside]
    linarith
  obtain ⟨j, hj, t, ht, he⟩ := h.exists_sidePoint hq hi hq0
  refine ⟨j, hj, t, ht, T⁻¹, inv_pos.2 hT, ?_⟩
  rw [← he, hw, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hT.ne']
  module

/-- The ray leaves once. -/
theorem ray_unique {c : ℂ} (hc : c ∈ openPolygon s next pos) {i j : ι} (hi : i ∈ s) (hj : j ∈ s)
    {t u l m : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (hu : u ∈ Ico (0 : ℝ) 1) (hl : 0 < l) (hm : 0 < m)
    (e : l • (sidePoint next pos i t - c) = m • (sidePoint next pos j u - c)) :
    i = j ∧ t = u ∧ l = m := by
  -- compare in the height over a side through one of the two points
  have key : ∀ {i j : ι} {t u l m : ℝ}, i ∈ s → j ∈ s → t ∈ Ico (0 : ℝ) 1 → u ∈ Ico (0 : ℝ) 1 →
      0 < l → 0 < m → l • (sidePoint next pos i t - c) = m • (sidePoint next pos j u - c) →
      m ≤ l := by
    intro i j t u l m hi hj ht hu hl hm e
    have h1 := h.sidePoint_mem hi (Ico_subset_Icc_self ht) j hj
    have h2 := hc j hj
    have h3 := congrArg (fun v => cross (pos (next j) - pos j) v) e
    simp only [cross_smul_right] at h3
    have e1 : ∀ x, cross (pos (next j) - pos j) (x - c) =
        sideHeight next pos j x - sideHeight next pos j c := fun x => by
      simp only [sideHeight, cross_sub_right]; ring
    rw [e1, e1, sideHeight_sidePoint] at h3
    nlinarith [mul_nonneg hl.le h1]
  obtain rfl : l = m := le_antisymm (key hj hi hu ht hm hl e.symm) (key hi hj ht hu hl hm e)
  obtain ⟨rfl, rfl⟩ := h.sidePoint_inj hi hj ht hu
    (sub_left_injective (smul_right_injective ℂ hl.ne' e))
  exact ⟨rfl, rfl, rfl⟩

end IsPolygon

end BordismPresentation.StringNets
