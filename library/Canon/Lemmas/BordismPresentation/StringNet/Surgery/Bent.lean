/-
Paths with one bend across a straight cut.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.Completion
import Canon.Lemmas.BordismPresentation.StringNet.Value.Line

/-!
# Bent paths

A path of two straight segments of a disc, bending at a point of a straight cut, runs on either
side of the cut once; two such paths with the same ends and different bends meet at their ends
only.

## Main definitions

* `BordismPresentation.StringNets.bentPath`: the path.

## Main results

* `BordismPresentation.StringNets.bentPath_inj`: injectivity, also for two bends.
* `BordismPresentation.StringNets.isPLPath_bentPath`: it is piecewise linear.
-/

namespace BordismPresentation.StringNets

open Set Function
open BordismPresentation.StringNet
open scoped Manifold ComplexConjugate

universe s

variable {S : Type s}

/-- The path through the disc `h` straight from `a` to `x` and from there straight to `c`. -/
noncomputable def bentPath (h : ℂ → S) (a x c : ℂ) (t : ℝ) : S :=
  if t ≤ 1 / 2 then h (((1 - 2 * t : ℝ) : ℂ) * a + ((2 * t : ℝ) : ℂ) * x)
  else h (((1 - (2 - 2 * t) : ℝ) : ℂ) * c + ((2 - 2 * t : ℝ) : ℂ) * x)

theorem bentPath_symm (h : ℂ → S) (a x c : ℂ) (t : ℝ) :
    bentPath h a x c (1 - t) = bentPath h c x a t := by
  rcases lt_trichotomy t (1 / 2) with ht | rfl | ht
  · rw [bentPath, if_neg (by linarith), bentPath, if_pos ht.le]
    congr 1
    push_cast
    ring
  · norm_num [bentPath]
  · rw [bentPath, if_pos (by linarith), bentPath, if_neg ht.not_ge]
    congr 1
    push_cast
    ring

theorem bentPath_half (h : ℂ → S) (a x c : ℂ) (r : ℝ) (hr : r ≤ 1) :
    bentPath h a x c (r / 2) = h (((1 - r : ℝ) : ℂ) * a + (r : ℂ) * x) := by
  rw [bentPath, if_pos (by linarith), show 2 * (r / 2) = r by ring]

/-- The two sorts of points of a bent path. -/
theorem bentPath_cases (h : ℂ → S) (a x c : ℂ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∃ r ∈ Icc (0 : ℝ) 1, t = r / 2 ∧
        bentPath h a x c t = h (((1 - r : ℝ) : ℂ) * a + (r : ℂ) * x)) ∨
      ∃ r ∈ Ico (0 : ℝ) 1, t = 1 - r / 2 ∧
        bentPath h a x c t = h (((1 - r : ℝ) : ℂ) * c + (r : ℂ) * x) := by
  by_cases h2 : t ≤ 1 / 2
  · exact .inl ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, by ring,
      by rw [bentPath, if_pos h2]⟩
  · exact .inr ⟨2 - 2 * t, ⟨by linarith [ht.2], by linarith⟩, by ring,
      by rw [bentPath, if_neg h2]⟩

theorem re_conj_mul_combo (n : ℂ) (r : ℝ) (a x : ℂ) :
    (conj n * (((1 - r : ℝ) : ℂ) * a + (r : ℂ) * x)).re =
      (1 - r) * (conj n * a).re + r * (conj n * x).re := by
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- A segment of the closed upper side reaches the lower side at an end on the line only. -/
theorem eq_right_of_mem_segment_le {n a x y : ℂ} {b : ℝ} (ha : b < (conj n * a).re)
    (hx : b ≤ (conj n * x).re) (hy : y ∈ segment ℝ a x) (hyb : (conj n * y).re ≤ b) :
    y = x ∧ (conj n * x).re = b := by
  obtain ⟨r, hr, rfl⟩ := mem_segment_iff_exists.1 hy
  rw [re_conj_mul_combo] at hyb
  obtain rfl : r = 1 := le_antisymm hr.2 (not_lt.1 fun h1 => by
    nlinarith [mul_nonneg hr.1 (sub_nonneg.2 hx)])
  exact ⟨by simp, le_antisymm (by linarith) hx⟩

/-- Segments from an interior point to frontier points of a piece meet at that point only. -/
theorem eq_of_combo_eq {Q : Set ℂ} (hQ : IsPiece Q) {z x w : ℂ} (hz : z ∈ interior Q)
    (hx : x ∈ frontier Q) (hw : w ∈ frontier Q) {r r' : ℝ} (hr : 0 < r) (hr' : 0 ≤ r')
    (e : ((1 - r : ℝ) : ℂ) * z + (r : ℂ) * x = ((1 - r' : ℝ) : ℂ) * z + (r' : ℂ) * w) :
    x = w ∧ r = r' := by
  have e₁ : r • (x - z) = r' • (w - z) := by
    simp only [Complex.real_smul]
    push_cast at e
    linear_combination e
  have hxz : x - z ≠ 0 := fun h0 => hx.2 (sub_eq_zero.1 h0 ▸ hz)
  have hr0 : r' ≠ 0 := fun h0 => by
    rw [h0, zero_smul, smul_eq_zero] at e₁
    exact e₁.elim hr.ne' hxz
  obtain rfl := eq_of_sameRay hQ.convex hz hx hw
    (.inr (.inr ⟨r, r', hr, hr'.lt_of_ne hr0.symm, e₁⟩))
  exact ⟨rfl, smul_left_injective ℝ hxz e₁⟩

/-- Bent paths with the same ends meet at these only, unless the bends are the same. -/
theorem bentPath_inj {h : ℂ → S} (hinj : InjOn h unitSquare) {n a c x x' : ℂ} {b : ℝ}
    (ha : (conj n * a).re < b) (hc : b < (conj n * c).re) (hx : (conj n * x).re = b)
    (hx' : (conj n * x').re = b) (hax : segment ℝ a x ⊆ unitSquare)
    (hcx : segment ℝ c x ⊆ unitSquare) (hax' : segment ℝ a x' ⊆ unitSquare)
    (hcx' : segment ℝ c x' ⊆ unitSquare) {t t' : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) (e : bentPath h a x c t = bentPath h a x' c t') :
    x = x' ∧ t = t' := by
  rcases bentPath_cases h a x c (Ioo_subset_Icc_self ht) with
      ⟨r, hr, rfl, hv⟩ | ⟨r, hr, rfl, hv⟩ <;>
    rcases bentPath_cases h a x' c ht' with ⟨r', hr', rfl, hv'⟩ | ⟨r', hr', rfl, hv'⟩ <;>
    rw [hv, hv'] at e
  · have h0 := hinj (hax (mem_segment_iff_exists.2 ⟨r, hr, rfl⟩))
      (hax' (mem_segment_iff_exists.2 ⟨r', hr', rfl⟩)) e
    have h1 := congrArg (fun y => (conj n * y).re) h0
    simp only [re_conj_mul_combo, hx, hx'] at h1
    obtain rfl : r = r' := by nlinarith
    refine ⟨?_, rfl⟩
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by linarith [ht.1] : r ≠ 0))
      (add_left_cancel h0)
  · have h0 := hinj (hax (mem_segment_iff_exists.2 ⟨r, hr, rfl⟩))
      (hcx' (mem_segment_iff_exists.2 ⟨r', Ico_subset_Icc_self hr', rfl⟩)) e
    have h1 := congrArg (fun y => (conj n * y).re) h0
    simp only [re_conj_mul_combo, hx, hx'] at h1
    nlinarith [mul_nonneg (sub_nonneg.2 hr.2) (sub_nonneg.2 ha.le),
      mul_pos (sub_pos.2 hr'.2) (sub_pos.2 hc)]
  · have h0 := hinj (hcx (mem_segment_iff_exists.2 ⟨r, Ico_subset_Icc_self hr, rfl⟩))
      (hax' (mem_segment_iff_exists.2 ⟨r', hr', rfl⟩)) e
    have h1 := congrArg (fun y => (conj n * y).re) h0
    simp only [re_conj_mul_combo, hx, hx'] at h1
    nlinarith [mul_nonneg (sub_nonneg.2 hr'.2) (sub_nonneg.2 ha.le),
      mul_pos (sub_pos.2 hr.2) (sub_pos.2 hc)]
  · have h0 := hinj (hcx (mem_segment_iff_exists.2 ⟨r, Ico_subset_Icc_self hr, rfl⟩))
      (hcx' (mem_segment_iff_exists.2 ⟨r', Ico_subset_Icc_self hr', rfl⟩)) e
    have h1 := congrArg (fun y => (conj n * y).re) h0
    simp only [re_conj_mul_combo, hx, hx'] at h1
    obtain rfl : r = r' := by nlinarith
    refine ⟨?_, rfl⟩
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by linarith [ht.2] : r ≠ 0))
      (add_left_cancel h0)

variable [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S} {h : ℂ → S}

/-- A bent path in the square is piecewise linear, in either direction. -/
theorem isPLPath_bentPath (hd : IsEmbeddedDisc σ U h) {a x c : ℂ}
    (hax : segment ℝ a x ⊆ unitSquare) (hcx : segment ℝ c x ⊆ unitSquare) (dir : Bool) :
    IsPLPath fun t => bentPath h a x c (cond dir t (1 - t)) := by
  suffices H : ∀ a c : ℂ, segment ℝ a x ⊆ unitSquare → segment ℝ c x ⊆ unitSquare →
      IsPLPath (bentPath h a x c) by
    cases dir
    · simpa [bentPath_symm] using H c a hcx hax
    · exact H a c hax hcx
  intro a c hax hcx
  rw [IsPLPath, ← Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) ≤ 1 by norm_num)]
  refine isPLMap_union isClosed_Icc isClosed_Icc ?_ ?_
  · refine isPLMap_congr (isPLMap_segment hd (m := a) (z := x) hax
      ((2 : ℝ) • AffineMap.id ℝ ℝ) fun t ht => ?_) fun t ht => ?_
    · simp only [mem_Icc] at ht
      constructor <;> simp <;> linarith
    · rw [show bentPath h a x c t = _ from if_pos ht.2]
      simp
  · refine isPLMap_congr (isPLMap_segment hd (m := c) (z := x) hcx
      (AffineMap.const ℝ ℝ 2 + (-2 : ℝ) • AffineMap.id ℝ ℝ) fun t ht => ?_) fun t ht => ?_
    · simp only [mem_Icc] at ht
      constructor <;> simp <;> linarith
    · rcases ht.1.eq_or_lt with rfl | h2
      · norm_num [bentPath]
      · rw [show bentPath h a x c t = _ from if_neg h2.not_ge]
        simp [sub_eq_add_neg]

end BordismPresentation.StringNets
