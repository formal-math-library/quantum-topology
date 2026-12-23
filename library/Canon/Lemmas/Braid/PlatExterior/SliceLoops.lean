/-
The loops of the slice of a plat exterior.
-/
import Canon.Lemmas.Braid.PlatExterior.SliceType
import Canon.Lemmas.Braid.PageCircle
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The loops of the slice

The rectangle with round holes at `0, …, n - 1` is a deformation retract of the page, relative to
the base point.  So its fundamental group is free on the meridians of the holes: the loops which
go straight from the base point to the lowest point of a hole, once around it and back.

## Main definitions

* `Braid.PlatExterior.sliceToPage`: the inclusion of the slice in the page.
* `Braid.PlatExterior.lowPath`: the straight paths below the holes.
* `Braid.PlatExterior.sliceMeridian`: the meridians.

## Main results

* `Braid.PlatExterior.mem_frontier_slice_iff`: the frontier of the slice consists of the sides
  of the rectangle and of the circles.
* `Braid.PlatExterior.exists_joinedIn_frontier_slice`: every frontier point is joined in the
  frontier to the point below the base point or to the lowest point of a circle.
* `Braid.PlatExterior.bijective_mapOfEq_sliceToPage`: the slice and the page have the same
  fundamental group.
* `Braid.PlatExterior.exists_mulEquiv_slice`: it is free on the meridians.
-/

noncomputable section

open Set Metric MulOpposite Topology unitInterval

namespace Braid

namespace PlatExterior

open Straighten

variable {n : ℕ}

/-! ### The frontier -/

/-- Two places are at distance at least one. -/
theorem one_le_norm_natCast_sub {j k : ℕ} (h : j ≠ k) : 1 ≤ ‖(j : ℂ) - (k : ℂ)‖ := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, le_abs]
  rcases lt_or_gt_of_ne h with h | h
  · exact Or.inr (by linarith [(by exact_mod_cast h : (j : ℝ) + 1 ≤ k)])
  · exact Or.inl (by linarith [(by exact_mod_cast h : (k : ℝ) + 1 ≤ j)])

/-- A point near one place is far from the others. -/
theorem le_norm_sub_of_norm_sub_le {j k : ℕ} (h : j ≠ k) {p : ℂ} (hp : ‖p - (k : ℂ)‖ ≤ 1 / 8) :
    1 / 8 ≤ ‖p - (j : ℂ)‖ := by
  have h1 := one_le_norm_natCast_sub h
  have h2 := norm_sub_le_norm_sub_add_norm_sub (j : ℂ) p (k : ℂ)
  rw [norm_sub_rev (j : ℂ) p] at h2
  linarith

/-- A point near a place is strictly inside the rectangle. -/
theorem strict_box_of_norm_sub_le (k : Fin n) {p : ℂ} (hp : ‖p - (k.val : ℂ)‖ ≤ 1 / 8) :
    p.re ∈ Ioo (-1 : ℝ) (n - 1 / 8) ∧ p.im ∈ Ioo (-3 : ℝ) 3 := by
  have h1 := abs_le.1 ((Complex.abs_re_le_norm _).trans hp)
  have h2 := abs_le.1 ((Complex.abs_im_le_norm _).trans hp)
  rw [Complex.sub_re, Complex.natCast_re] at h1
  rw [Complex.sub_im, Complex.natCast_im] at h2
  have h3 : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  have h4 : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The circles lie in the slice. -/
theorem mem_slice_of_norm_sub_eq (k : Fin n) {p : ℂ} (hp : ‖p - (k.val : ℂ)‖ = 1 / 8) :
    p ∈ slice n := by
  obtain ⟨h1, h2⟩ := strict_box_of_norm_sub_le k hp.le
  refine ⟨⟨Ioo_subset_Icc_self h1, Ioo_subset_Icc_self h2⟩, fun j => ?_⟩
  rcases eq_or_ne j k with rfl | hj
  · exact hp.ge
  · exact le_norm_sub_of_norm_sub_le (Fin.val_ne_of_ne hj) hp.le

/-- The sides of the rectangle lie in the slice. -/
theorem mem_slice_of_side {p : ℂ} (hp : p ∈ box n)
    (h : p.re = -1 ∨ p.re = (n : ℝ) - 1 / 8 ∨ p.im = -3 ∨ p.im = 3) : p ∈ slice n := by
  refine ⟨hp, fun k => le_of_not_gt fun hk => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := strict_box_of_norm_sub_le k hk.le
  rcases h with h | h | h | h <;> linarith

/-- The frontier of the slice: the sides of the rectangle and the circles. -/
theorem mem_frontier_slice_iff {p : ℂ} :
    p ∈ frontier (slice n) ↔ p ∈ slice n ∧ (p.re = -1 ∨ p.re = (n : ℝ) - 1 / 8 ∨ p.im = -3 ∨
      p.im = 3 ∨ ∃ k : Fin n, ‖p - (k.val : ℂ)‖ = 1 / 8) := by
  rw [(isClosed_slice n).frontier_eq, mem_sdiff]
  refine and_congr_right fun hp => ⟨fun hnot => ?_, fun h hint => ?_⟩
  · by_contra hc
    push Not at hc
    obtain ⟨h1, h2, h3, h4, h5⟩ := hc
    let U : Set ℂ := (Complex.reCLM ⁻¹' Ioo (-1 : ℝ) (n - 1 / 8) ∩
      Complex.imCLM ⁻¹' Ioo (-3 : ℝ) 3) ∩ ⋂ k : Fin n, {q | 1 / 8 < ‖q - (k.val : ℂ)‖}
    have hU : IsOpen U := ((isOpen_Ioo.preimage Complex.reCLM.continuous).inter
      (isOpen_Ioo.preimage Complex.imCLM.continuous)).inter
        (isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (by fun_prop))
    have hsub : U ⊆ slice n := fun q hq =>
      ⟨⟨Ioo_subset_Icc_self hq.1.1, Ioo_subset_Icc_self hq.1.2⟩,
        fun k => (mem_iInter.1 hq.2 k).le⟩
    obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, a5⟩ := hp
    exact hnot (interior_maximal hsub hU
      ⟨⟨⟨lt_of_le_of_ne a1 h1.symm, lt_of_le_of_ne a2 h2⟩,
        lt_of_le_of_ne a3 h3.symm, lt_of_le_of_ne a4 h4⟩,
        mem_iInter.2 fun k => lt_of_le_of_ne (a5 k) (h5 k).symm⟩)
  · have hbox : box n = Icc (-1 : ℝ) (n - 1 / 8) ×ℂ Icc (-3 : ℝ) 3 := rfl
    have hb := interior_mono (fun q hq => hq.1) hint (t := box n)
    rw [hbox, Complex.interior_reProdIm, interior_Icc, interior_Icc] at hb
    obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hb
    rcases h with h | h | h | h | ⟨k, hk⟩
    iterate 4 linarith
    have hc := interior_mono (s := slice n) (t := (ball (k.val : ℂ) (1 / 8))ᶜ)
      (fun q hq hqb => absurd (hq.2 k) (not_le.2 (by rwa [mem_ball, dist_eq_norm] at hqb))) hint
    rw [interior_compl, closure_ball _ (by norm_num)] at hc
    exact hc (by rw [mem_closedBall, dist_eq_norm, hk])

/-- The frontier lies in the slice. -/
theorem mem_slice_of_mem_frontier {p : ℂ} (hp : p ∈ frontier (slice n)) : p ∈ slice n :=
  (mem_frontier_slice_iff.1 hp).1

/-- A frontier point near a place lies on its circle. -/
theorem norm_sub_eq_of_mem_frontier (k : Fin n) {p : ℂ} (hp : p ∈ frontier (slice n))
    (hk : ‖p - (k.val : ℂ)‖ < 1 / 4) : ‖p - (k.val : ℂ)‖ = 1 / 8 := by
  obtain ⟨-, h⟩ := mem_frontier_slice_iff.1 hp
  have h1 := abs_le.1 ((Complex.abs_re_le_norm (p - (k.val : ℂ))).trans hk.le)
  have h2 := abs_le.1 ((Complex.abs_im_le_norm (p - (k.val : ℂ))).trans hk.le)
  rw [Complex.sub_re, Complex.natCast_re] at h1
  rw [Complex.sub_im, Complex.natCast_im] at h2
  have h3 : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  have h4 : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
  rcases h with h | h | h | h | ⟨j, hj⟩
  iterate 4 linarith
  rcases eq_or_ne j k with rfl | hjk
  · exact hj
  · have h5 := one_le_norm_natCast_sub (Fin.val_ne_of_ne hjk)
    have h6 := norm_sub_le_norm_sub_add_norm_sub (j.val : ℂ) p (k.val : ℂ)
    rw [norm_sub_rev (j.val : ℂ) p] at h6
    linarith

/-- The point of the lower side below the base point. -/
def lowSidePoint (n : ℕ) : ℂ :=
  ⟨n - 1 / 4, -3⟩

/-- The lowest point of the circle about a place. -/
def lowPoint (k : ℕ) : ℂ :=
  (k : ℂ) - ((1 / 8 : ℝ) : ℂ) * Complex.I

/-- The lowest point of a hole has imaginary part `-1/8`. -/
theorem lowPoint_im (k : ℕ) : (lowPoint k).im = -(1 / 8) := by
  simp [lowPoint]

/-- The lowest point of a hole is at distance `1/8` from its centre. -/
theorem norm_lowPoint_sub (k : ℕ) : ‖lowPoint k - (k : ℂ)‖ = 1 / 8 := by
  rw [lowPoint, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]

/-- The lowest point of a hole is on the frontier of the slice. -/
theorem lowPoint_mem_frontier (k : Fin n) : lowPoint k.val ∈ frontier (slice n) :=
  mem_frontier_slice_iff.2 ⟨mem_slice_of_norm_sub_eq k (norm_lowPoint_sub _),
    Or.inr (Or.inr (Or.inr (Or.inr ⟨k, norm_lowPoint_sub _⟩)))⟩

/-- The low point of the side is on the frontier of the slice. -/
theorem lowSidePoint_mem_frontier (hn : 1 ≤ n) : lowSidePoint n ∈ frontier (slice n) := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : lowSidePoint n ∈ box n :=
    ⟨⟨by simp [lowSidePoint]; linarith, by simp [lowSidePoint]; linarith⟩,
      by simp [lowSidePoint], by simp [lowSidePoint]⟩
  exact mem_frontier_slice_iff.2
    ⟨mem_slice_of_side hb (Or.inr (Or.inr (Or.inl rfl))), Or.inr (Or.inr (Or.inl rfl))⟩

/-- Every frontier point is joined in the frontier to the point of the lower side below the base
point or to the lowest point of a circle. -/
theorem exists_joinedIn_frontier_slice (hn : 1 ≤ n) {p : ℂ} (hp : p ∈ frontier (slice n)) :
    JoinedIn (frontier (slice n)) (lowSidePoint n) p ∨
      ∃ k : Fin n, JoinedIn (frontier (slice n)) (lowPoint k.val) p := by
  have hR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hps, h⟩ := mem_frontier_slice_iff.1 hp
  -- a side of the rectangle is convex and lies in the frontier
  let side : ℂ → Prop := fun q => q.re = -1 ∨ q.re = (n : ℝ) - 1 / 8 ∨ q.im = -3 ∨ q.im = 3
  have hside : ∀ q ∈ box n, side q → q ∈ frontier (slice n) := fun q hq hs =>
    mem_frontier_slice_iff.2 ⟨mem_slice_of_side hq hs, by
      rcases hs with hs | hs | hs | hs <;> simp [hs]⟩
  have hseg : ∀ {x y : ℂ}, x ∈ box n → y ∈ box n →
      ((x.re = -1 ∧ y.re = -1) ∨ (x.re = (n : ℝ) - 1 / 8 ∧ y.re = (n : ℝ) - 1 / 8) ∨
        (x.im = -3 ∧ y.im = -3) ∨ (x.im = 3 ∧ y.im = 3)) →
      JoinedIn (frontier (slice n)) x y := by
    intro x y hx hy hxy
    refine ⟨Path.segment x y, fun t => hside _ ?_ ?_⟩
    · rw [Path.segment_apply, AffineMap.lineMap_apply_module]
      exact (isClosed_box_and_convex n).2 hx hy (sub_nonneg.2 t.2.2) t.2.1 (by ring)
    · rw [Path.segment_apply, AffineMap.lineMap_apply_module]
      simp only [side, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      rcases hxy with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
      · exact Or.inl (by ring)
      · exact Or.inr (Or.inl (by ring))
      · exact Or.inr (Or.inr (Or.inl (by ring)))
      · exact Or.inr (Or.inr (Or.inr (by ring)))
  have hcorner : ∀ x y : ℝ, (x = -1 ∨ x = (n : ℝ) - 1 / 8) → (y = -3 ∨ y = 3) →
      (⟨x, y⟩ : ℂ) ∈ box n := by
    rintro x y (rfl | rfl) (rfl | rfl) <;>
      exact ⟨⟨by dsimp only; linarith, by dsimp only; linarith⟩, by norm_num, by norm_num⟩
  have hlow : lowSidePoint n ∈ box n :=
    (mem_slice_of_mem_frontier (lowSidePoint_mem_frontier hn)).1
  have hbox := hps.1
  rcases h with h | h | h | h | ⟨k, hk⟩
  · exact Or.inl ((hseg hlow (hcorner (-1) (-3) (Or.inl rfl) (Or.inl rfl))
      (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))).trans
      (hseg (hcorner (-1) (-3) (Or.inl rfl) (Or.inl rfl)) hbox (Or.inl ⟨rfl, h⟩)))
  · exact Or.inl ((hseg hlow (hcorner _ (-3) (Or.inr rfl) (Or.inl rfl))
      (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))).trans
      (hseg (hcorner _ (-3) (Or.inr rfl) (Or.inl rfl)) hbox (Or.inr (Or.inl ⟨rfl, h⟩))))
  · exact Or.inl (hseg hlow hbox (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))))
  · exact Or.inl (((hseg hlow (hcorner (-1) (-3) (Or.inl rfl) (Or.inl rfl))
      (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))).trans
      (hseg (hcorner (-1) (-3) (Or.inl rfl) (Or.inl rfl))
        (hcorner (-1) 3 (Or.inl rfl) (Or.inr rfl)) (Or.inl ⟨rfl, rfl⟩))).trans
      (hseg (hcorner (-1) 3 (Or.inl rfl) (Or.inr rfl)) hbox
        (Or.inr (Or.inr (Or.inr ⟨rfl, h⟩)))))
  · refine Or.inr ⟨k, ((isPathConnected_sphere
      (Module.lt_rank_of_lt_finrank (by simp [Complex.finrank_real_complex]))
      (k.val : ℂ) (by norm_num : (0 : ℝ) ≤ 1 / 8)).joinedIn _ ?_ _ ?_).mono fun q hq => ?_⟩
    · rw [mem_sphere, dist_eq_norm, norm_lowPoint_sub]
    · rw [mem_sphere, dist_eq_norm, hk]
    · rw [mem_sphere, dist_eq_norm] at hq
      exact mem_frontier_slice_iff.2
        ⟨mem_slice_of_norm_sub_eq k hq, Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hq⟩)))⟩

/-! ### Retraction of the page -/

/-- The nearest point of an interval. -/
def clampTo (a b x : ℝ) : ℝ :=
  max a (min b x)

/-- Clamping gives a point of the interval. -/
theorem clampTo_mem {a b : ℝ} (h : a ≤ b) (x : ℝ) : clampTo a b x ∈ Icc a b :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

/-- Clamping fixes the points of the interval. -/
theorem clampTo_eq_self {a b x : ℝ} (h : x ∈ Icc a b) : clampTo a b x = x := by
  rw [clampTo, min_eq_right h.2, max_eq_right h.1]

/-- Only the point itself is clamped to an interior point of the interval. -/
theorem eq_of_clampTo_mem_Ioo {a b x : ℝ} (h : clampTo a b x ∈ Ioo a b) : clampTo a b x = x := by
  rw [clampTo] at h ⊢
  rcases le_total b x with hb | hb
  · rw [min_eq_left hb] at h ⊢
    rcases le_total a b with hab | hab
    · rw [max_eq_right hab] at h
      exact absurd h.2 (lt_irrefl _)
    · rw [max_eq_left hab] at h
      exact absurd h.1 (lt_irrefl _)
  · rw [min_eq_right hb] at h ⊢
    rcases le_total a x with hax | hax
    · exact max_eq_right hax
    · rw [max_eq_left hax] at h
      exact absurd h.1 (lt_irrefl _)

/-- A point between a number and its nearest point has the same nearest point. -/
theorem clampTo_convex {a b : ℝ} (h : a ≤ b) (x : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    clampTo a b (x + s * (clampTo a b x - x)) = clampTo a b x := by
  obtain ⟨hs0, hs1⟩ := hs
  rcases le_total x a with ha | ha
  · have e : clampTo a b x = a := by
      rw [clampTo, min_eq_right (ha.trans h), max_eq_left ha]
    rw [e, clampTo, min_eq_right (by nlinarith), max_eq_left (by nlinarith)]
  rcases le_total x b with hb | hb
  · rw [clampTo_eq_self ⟨ha, hb⟩, sub_self, mul_zero, add_zero, clampTo_eq_self ⟨ha, hb⟩]
  · have e : clampTo a b x = b := by
      rw [clampTo, min_eq_left hb, max_eq_right h]
    rw [e, clampTo, min_eq_left (by nlinarith), max_eq_right h]

/-- The nearest point of the rectangle. -/
def boxClamp (n : ℕ) (p : ℂ) : ℂ :=
  ⟨clampTo (-1) ((n : ℝ) - 1 / 8) p.re, clampTo (-3) 3 p.im⟩

/-- The retraction of the page to the slice: to the rectangle, then out of the discs along the
rays from their centres. -/
def sliceRetract (n : ℕ) (p : ℂ) : ℂ :=
  boxClamp n p + ∑ k : Fin n, (max 0 (1 / 8 - ‖boxClamp n p - (k.val : ℂ)‖) *
    ‖boxClamp n p - (k.val : ℂ)‖⁻¹) • (boxClamp n p - (k.val : ℂ))

/-- Clamping to the box fixes its points. -/
theorem boxClamp_eq_self {p : ℂ} (hp : p ∈ box n) : boxClamp n p = p :=
  Complex.ext (clampTo_eq_self hp.1) (clampTo_eq_self hp.2)

/-- Clamping to the box gives a point of the box. -/
theorem boxClamp_mem (hn : 1 ≤ n) (p : ℂ) : boxClamp n p ∈ box n := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨clampTo_mem (by linarith) _, clampTo_mem (by norm_num) _⟩

/-- A point whose nearest point of the rectangle is near a place is its own nearest point. -/
theorem boxClamp_eq_of_near (k : Fin n) {p : ℂ} (h : ‖boxClamp n p - (k.val : ℂ)‖ ≤ 1 / 8) :
    boxClamp n p = p := by
  obtain ⟨h1, h2⟩ := strict_box_of_norm_sub_le k h
  exact Complex.ext (eq_of_clampTo_mem_Ioo h1) (eq_of_clampTo_mem_Ioo h2)

/-- Clamping a point of the page does not bring it to the centre of a hole. -/
theorem norm_boxClamp_sub_ne_zero (k : Fin n) {p : ℂ} (hp : p ∈ page n) :
    ‖boxClamp n p - (k.val : ℂ)‖ ≠ 0 := fun h => by
  rw [boxClamp_eq_of_near k (by rw [h]; norm_num)] at h
  exact hp.2 k (sub_eq_zero.1 (norm_eq_zero.1 h))

/-- Away from the discs the retraction is the nearest point of the rectangle. -/
theorem sliceRetract_of_far {p : ℂ} (h : ∀ k : Fin n, 1 / 8 ≤ ‖boxClamp n p - (k.val : ℂ)‖) :
    sliceRetract n p = boxClamp n p := by
  rw [sliceRetract, Finset.sum_eq_zero, add_zero]
  intro k _
  rw [max_eq_left (sub_nonpos.2 (h k)), zero_mul, zero_smul]

/-- In a disc the retraction is the projection to the circle. -/
theorem sliceRetract_of_near (k : Fin n) {p : ℂ} (hp : p ∈ page n)
    (h : ‖boxClamp n p - (k.val : ℂ)‖ ≤ 1 / 8) :
    sliceRetract n p = (k.val : ℂ) + ((1 / 8) / ‖p - (k.val : ℂ)‖) • (p - (k.val : ℂ)) := by
  have hne := norm_boxClamp_sub_ne_zero k hp
  have e := boxClamp_eq_of_near k h
  rw [sliceRetract, Finset.sum_eq_single k]
  · rw [e] at h hne ⊢
    rw [max_eq_right (sub_nonneg.2 h), div_eq_mul_inv (1 / 8 : ℝ), sub_mul,
      mul_inv_cancel₀ hne, sub_smul, one_smul]
    abel
  · intro j _ hj
    rw [max_eq_left (sub_nonpos.2 (le_norm_sub_of_norm_sub_le (Fin.val_ne_of_ne hj) h)),
      zero_mul, zero_smul]
  · exact fun h => absurd (Finset.mem_univ k) h

/-- The retraction sends the page into the slice. -/
theorem sliceRetract_mem (hn : 1 ≤ n) {p : ℂ} (hp : p ∈ page n) :
    sliceRetract n p ∈ slice n := by
  by_cases h : ∀ k : Fin n, 1 / 8 ≤ ‖boxClamp n p - (k.val : ℂ)‖
  · rw [sliceRetract_of_far h]
    exact ⟨boxClamp_mem hn p, h⟩
  · push Not at h
    obtain ⟨k, hk⟩ := h
    rw [sliceRetract_of_near k hp hk.le]
    have hne : ‖p - (k.val : ℂ)‖ ≠ 0 := fun h0 => hp.2 k (sub_eq_zero.1 (norm_eq_zero.1 h0))
    refine mem_slice_of_norm_sub_eq k ?_
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hne]

/-- The retraction fixes the slice. -/
theorem sliceRetract_eq_self {p : ℂ} (hp : p ∈ slice n) : sliceRetract n p = p := by
  rw [sliceRetract_of_far fun k => by rw [boxClamp_eq_self hp.1]; exact hp.2 k,
    boxClamp_eq_self hp.1]

/-- The slice is a part of the page. -/
theorem slice_subset_page : slice n ⊆ page n := fun p hp =>
  ⟨by linarith [hp.1.1.2], fun k h => by
    have := hp.2 k
    rw [h, sub_self, norm_zero] at this
    norm_num at this⟩

/-- The straight homotopy from the identity to the retraction stays in the page. -/
theorem lineMap_sliceRetract_mem (hn : 1 ≤ n) {p : ℂ} (hp : p ∈ page n) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : p + s • (sliceRetract n p - p) ∈ page n := by
  obtain ⟨hs0, hs1⟩ := hs
  refine ⟨?_, fun j hj => ?_⟩
  · have h1 := (sliceRetract_mem hn hp).1.1.2
    have h2 := hp.1
    simp only [Complex.add_re, Complex.sub_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rcases hs0.eq_or_lt with rfl | hs0
    · linarith
    · nlinarith
  by_cases h : ∀ k : Fin n, 1 / 8 ≤ ‖boxClamp n p - (k.val : ℂ)‖
  · rw [sliceRetract_of_far h] at hj
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have e : boxClamp n (p + s • (boxClamp n p - p)) = boxClamp n p := by
      refine Complex.ext ?_ ?_
      · simpa [boxClamp] using
          clampTo_convex (a := -1) (b := (n : ℝ) - 1 / 8) (by linarith) p.re ⟨hs0, hs1⟩
      · simpa [boxClamp] using
          clampTo_convex (a := -3) (b := 3) (by norm_num) p.im ⟨hs0, hs1⟩
    rw [hj, boxClamp_eq_self (p := (j.val : ℂ))] at e
    · have := h j
      rw [← e, sub_self, norm_zero] at this
      norm_num at this
    · obtain ⟨h1, h2⟩ := strict_box_of_norm_sub_le j (p := (j.val : ℂ)) (by simp)
      exact ⟨Ioo_subset_Icc_self h1, Ioo_subset_Icc_self h2⟩
  · push Not at h
    obtain ⟨k, hk⟩ := h
    have e := boxClamp_eq_of_near k hk.le
    rw [sliceRetract_of_near k hp hk.le] at hj
    rw [e] at hk
    set u := p - (k.val : ℂ) with hu
    have hu0 : 0 < ‖u‖ := norm_pos_iff.2 (sub_ne_zero.2 (hp.2 k))
    set c : ℝ := 1 - s + s * (1 / 8 / ‖u‖) with hc
    have hc0 : 0 < c := by
      rcases hs1.eq_or_lt with rfl | hs1
      · rw [hc]; simp [hu0]
      · have : 0 ≤ s * (1 / 8 / ‖u‖) := by positivity
        linarith
    have e2 : p + s • ((k.val : ℂ) + (1 / 8 / ‖u‖) • u - p) = (k.val : ℂ) + c • u := by
      simp only [hc, hu, Complex.real_smul]
      push_cast
      ring
    rw [e2] at hj
    rcases eq_or_ne j k with rfl | hjk
    · rw [add_eq_left, smul_eq_zero] at hj
      rcases hj with hj | hj
      · linarith
      · exact hu0.ne' (norm_eq_zero.2 hj)
    · have h1 := one_le_norm_natCast_sub (Fin.val_ne_of_ne hjk)
      rw [← hj, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hc0.le, hc, add_mul,
        mul_assoc, div_mul_cancel₀ _ hu0.ne'] at h1
      nlinarith

/-- The retraction is continuous on the page. -/
theorem continuousOn_sliceRetract (n : ℕ) : ContinuousOn (sliceRetract n) (page n) := by
  have hc : Continuous (boxClamp n) := by
    refine Complex.equivRealProdCLM.symm.continuous.comp
      (f := fun p : ℂ => (clampTo (-1) ((n : ℝ) - 1 / 8) p.re, clampTo (-3) 3 p.im)) ?_
    unfold clampTo
    fun_prop
  refine hc.continuousOn.add (continuousOn_finsetSum _ fun k _ => ?_)
  exact ((Continuous.continuousOn (by fun_prop)).mul ((Continuous.continuousOn (by fun_prop)).inv₀
    fun p hp => norm_boxClamp_sub_ne_zero k hp)).smul (Continuous.continuousOn (by fun_prop))

/-- The inclusion of the slice in the page. -/
def sliceToPage (n : ℕ) : C(↥(slice n), ↥(page n)) :=
  ⟨Set.inclusion slice_subset_page, continuous_inclusion slice_subset_page⟩

/-- The base point of the slice. -/
def sliceBase (hn : 1 ≤ n) : ↥(slice n) :=
  ⟨base n, base_mem_slice hn⟩

/-- The slice is path connected. -/
theorem isPathConnected_slice (hn : 1 ≤ n) : IsPathConnected (slice n) := by
  have h : slice n = sliceRetract n '' page n := by
    refine Subset.antisymm (fun p hp => ⟨p, slice_subset_page hp, sliceRetract_eq_self hp⟩) ?_
    rintro _ ⟨p, hp, rfl⟩
    exact sliceRetract_mem hn hp
  rw [h]
  exact (isPathConnected_page n).image' (continuousOn_sliceRetract n)

/-- The inclusion of the slice in the page induces a bijection of fundamental groups. -/
theorem bijective_mapOfEq_sliceToPage (hn : 1 ≤ n) :
    Function.Bijective (FundamentalGroup.mapOfEq (sliceToPage n)
      (x := sliceBase hn) (y := ⟨base n, base_mem_page n⟩) rfl) := by
  let k : C(↥(page n), ↥(slice n)) :=
    ⟨fun p => ⟨sliceRetract n p.1, sliceRetract_mem hn p.2⟩,
      (continuousOn_sliceRetract n).domRestrict.subtype_mk _⟩
  refine FundamentalGroup.bijective_mapOfEq_of_homotopicRel (sliceToPage n) k rfl
    (Subtype.ext (sliceRetract_eq_self (base_mem_slice hn))) ?_ ?_
  · rw [show k.comp (sliceToPage n) = ContinuousMap.id _ from
      ContinuousMap.ext fun p => Subtype.ext (sliceRetract_eq_self p.2)]
    exact ⟨ContinuousMap.HomotopyRel.refl _ _⟩
  · refine ⟨{
      toFun := fun q => ⟨q.2.1 + (1 - (q.1 : ℝ)) • (sliceRetract n q.2.1 - q.2.1),
        lineMap_sliceRetract_mem hn q.2.2 ⟨sub_nonneg.2 q.1.2.2, by linarith [q.1.2.1]⟩⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have h1 := (continuousOn_sliceRetract n).domRestrict
        have h2 : Continuous fun q : I × ↥(page n) => sliceRetract n q.2.1 :=
          h1.comp continuous_snd
        fun_prop
      map_zero_left := fun p => Subtype.ext (by
        simp only [Set.Icc.coe_zero, sub_zero, one_smul, add_sub_cancel]
        rfl)
      map_one_left := fun p => Subtype.ext (by simp)
      prop' := fun s p hp => ?_ }⟩
    obtain rfl : p = ⟨base n, base_mem_page n⟩ := hp
    refine Subtype.ext ?_
    show base n + (1 - (s : ℝ)) • (sliceRetract n (base n) - base n) = sliceRetract n (base n)
    rw [sliceRetract_eq_self (base_mem_slice hn), sub_self, smul_zero, add_zero]

/-! ### Paths below the holes and the meridians -/

/-- A point of the rectangle at least `1 / 8` below the axis lies in the slice. -/
theorem mem_slice_of_im_le {p : ℂ} (hp : p ∈ box n) (h : p.im ≤ -(1 / 8)) : p ∈ slice n := by
  refine ⟨hp, fun k => le_trans ?_ (Complex.abs_im_le_norm _)⟩
  rw [Complex.sub_im, Complex.natCast_im, sub_zero, le_abs]
  exact Or.inr (by linarith)

/-- The straight path between two points below the holes. -/
def lowPath {p q : ↥(slice n)} (hp : (p : ℂ).im ≤ -(1 / 8)) (hq : (q : ℂ).im ≤ -(1 / 8)) :
    Path p q :=
  (Path.segment (p : ℂ) q).subtypeMk fun t =>
    have him : (Path.segment (p : ℂ) q t).im ≤ -(1 / 8) := by
      rw [Path.segment_apply, AffineMap.lineMap_apply_module]
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      nlinarith [t.2.1, t.2.2]
    mem_slice_of_im_le (by
      rw [Path.segment_apply, AffineMap.lineMap_apply_module]
      exact (isClosed_box_and_convex n).2 p.2.1 q.2.1 (sub_nonneg.2 t.2.2) t.2.1 (by ring)) him

/-- The low path is the segment between its two ends. -/
theorem coe_lowPath_apply {p q : ↥(slice n)} (hp : (p : ℂ).im ≤ -(1 / 8))
    (hq : (q : ℂ).im ≤ -(1 / 8)) (t : I) :
    (lowPath hp hq t : ℂ) = (1 - (t : ℝ)) • (p : ℂ) + (t : ℝ) • (q : ℂ) := by
  show Path.segment (p : ℂ) q t = _
  rw [Path.segment_apply, AffineMap.lineMap_apply_module]

/-- The base point lies below all holes. -/
theorem base_im_le : (base n).im ≤ -(1 / 8) := by
  norm_num [base]

/-- The lowest point of a circle, as a point of the slice. -/
def lowPointSlice (k : Fin n) : ↥(slice n) :=
  ⟨lowPoint k.val, mem_slice_of_norm_sub_eq k (norm_lowPoint_sub _)⟩

/-- The straight path from the base point to the lowest point of a circle. -/
def approach (k : Fin n) :
    Path (sliceBase (n := n) (Fin.pos k)) (lowPointSlice k) :=
  lowPath (p := sliceBase _) (q := lowPointSlice k) base_im_le (lowPoint_im _).le

/-- The straight path to the lowest point of a circle stays below the axis. -/
theorem approach_im_neg (k : Fin n) (t : I) : (approach k t : ℂ).im < 0 := by
  have h := coe_lowPath_apply (p := sliceBase (n := n) (Fin.pos k)) (q := lowPointSlice k)
    base_im_le (lowPoint_im _).le t
  rw [show (approach k t : ℂ) = _ from h]
  simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, sliceBase, lowPointSlice, lowPoint_im]
  have := base_im_le (n := n)
  nlinarith [t.2.1, t.2.2]

/-- The circle about a place, as a loop of the slice. -/
def circleLoop (k : Fin n) : Path (lowPointSlice k) (lowPointSlice k) :=
  (slotCircle k.val (1 / 8)).subtypeMk fun t => mem_slice_of_norm_sub_eq k (by
    rw [slotCircle_apply, sub_sub_cancel_left, norm_neg, norm_mul, norm_mul,
      Complex.norm_exp, Complex.norm_I, Complex.norm_real]
    norm_num)

/-- The meridian of a hole. -/
def sliceMeridian (hn : 1 ≤ n) (k : Fin n) : FundamentalGroup ↥(slice n) (sliceBase hn) :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    (((approach k).trans (circleLoop k)).trans (approach k).symm))

/-- The fundamental group of the slice is free on the meridians. -/
theorem exists_mulEquiv_slice (hn : 1 ≤ n) :
    ∃ e : FundamentalGroup ↥(slice n) (sliceBase hn) ≃* FreeGroup (Fin n),
      ∀ k, e (sliceMeridian hn k) = FreeGroup.of k := by
  obtain ⟨ψ, Ψ, hM, hH, hC, hS, hψ⟩ := exists_page_cocycle n
  refine ⟨(MulEquiv.ofBijective _ (bijective_mapOfEq_sliceToPage hn)).trans ψ, fun k => ?_⟩
  have hk := cocycle_slotCircle hM hH hC hS k (δ := 1 / 8) (by norm_num) le_rfl
  set c : Path (base n) (lowPoint k.val) := (approach k).map continuous_subtype_val with hc
  set o : Path (lowPoint k.val) (lowPoint k.val) :=
    (circleLoop k).map continuous_subtype_val with ho
  have hcp : ∀ t, c t ∈ page n := fun t => slice_subset_page (approach k t).2
  have hop : ∀ t, o t ∈ page n := fun t => slice_subset_page (circleLoop k t).2
  have hcc : ∀ t, c t ∈ pageCut n := fun t =>
    mem_pageCut_of_im_neg (hcp t).1 (approach_im_neg k t)
  have hsym : ∀ t, c.symm t ∈ pageCut n := fun t => hcc _
  set g : Path (sliceBase hn) (sliceBase hn) :=
    ((approach k).trans (circleLoop k)).trans (approach k).symm with hg
  set l : Path (base n) (base n) := g.map continuous_subtype_val with hl'
  have hl : ∀ t, l t ∈ page n := fun t => slice_subset_page (g t).2
  have hle : l = (c.trans o).trans c.symm := by
    rw [hl', hg, Path.map_trans, Path.map_trans, ← Path.map_symm]
    rfl
  have hoe : o = slotCircle k.val (1 / 8) := Path.ext rfl
  have hmap : FundamentalGroup.mapOfEq (sliceToPage n) (x := sliceBase hn)
      (y := ⟨base n, base_mem_page n⟩) rfl (sliceMeridian hn k) =
        VanKampen.loopClass (base_mem_page n) l hl := by
    refine (FundamentalGroup.mapOfEq_rfl_apply _ _).trans ?_
    exact congrArg FundamentalGroup.fromPath (congrArg Path.Homotopic.Quotient.mk
      (Path.ext rfl))
  show ψ (FundamentalGroup.mapOfEq (sliceToPage n) (y := ⟨base n, base_mem_page n⟩) rfl
    (sliceMeridian hn k)) = _
  rw [hmap, hψ l hl, hle, hM _ _ (Path.trans_mem hcp hop) (Path.symm_mem hcp), hM _ _ hcp hop,
    hC c hcc, hC c.symm hsym, hoe]
  erw [hk]
  rw [one_mul, mul_one]
  rfl

/-- The meridians generate. -/
theorem closure_range_sliceMeridian (hn : 1 ≤ n) :
    Subgroup.closure (range (sliceMeridian hn)) = ⊤ := by
  obtain ⟨e, he⟩ := exists_mulEquiv_slice hn
  refine Subgroup.map_injective (f := e.toMonoidHom) e.injective ?_
  rw [MonoidHom.map_closure, Subgroup.map_top_of_surjective _ e.surjective, ← range_comp,
    ← FreeGroup.closure_range_of]
  exact congrArg _ (congrArg range (funext he))

end PlatExterior

end Braid
