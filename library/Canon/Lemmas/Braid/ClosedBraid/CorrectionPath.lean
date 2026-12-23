/-
The segment between the two strands of a letter along which the corrected strand product of a
closed braid has a constant argument.
-/
import Canon.Lemmas.Braid.ClosedBraid.Correction
import Canon.Lemmas.Braid.ClosedBraid.Strand
import Canon.Lemmas.Braid.StrandCrossing

/-!
# The segment of a letter

During a letter `σᵢ^{±1}` of a braid word the two strands of the letter lie, in the complex
coordinate `Braid.ClosedBraid.pageMap` of the page, at two points `c + D` and `c - D` symmetric
about the midpoint `c` of the slots `i` and `i + 1`, and on the segment between them the product
of their two factors is a negative multiple of `D ^ 2`.  For a correction `E`
(`Braid.ClosedBraid.IsCorrection`) the remaining factors of the strand product, times `E`, are a
negative real number there.  So for every direction `u` in the open left half-plane there is a
time of the letter at which the whole product lies on the ray `ℝ_{>0} u` along the segment: the
time at which `D ^ 2` is a positive multiple of `u`.

## Main results

* `Braid.ClosedBraid.IsCorrection.exists_path`: the segment, as a path in the page from one
  strand of the letter to the other.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set

namespace Braid

namespace ClosedBraid

variable {n : ℕ}

/-- The point of the half-plane of positive radius with a given complex coordinate. -/
theorem pageMap_sqrt (z : ℂ) (hz : 0 ≤ z.re + 1 - z.im ^ 2 / 4) :
    pageMap (Real.sqrt (z.re + 1 - z.im ^ 2 / 4), -z.im / 2) = z := by
  apply Complex.ext
  · simp only [pageMap, Real.sq_sqrt hz]
    ring
  · simp only [pageMap]
    ring

/-- A point of the half-plane of non-negative radius is recovered from its complex coordinate. -/
theorem sqrt_pageMap (p : ℝ × ℝ) (hp : 0 ≤ p.1) :
    (Real.sqrt ((pageMap p).re + 1 - (pageMap p).im ^ 2 / 4), -(pageMap p).im / 2) = p := by
  have h : (pageMap p).re + 1 - (pageMap p).im ^ 2 / 4 = p.1 ^ 2 := by
    simp only [pageMap]
    ring
  rw [h, Real.sqrt_sq hp]
  simp only [pageMap]
  ext
  · rfl
  · simp

/-- During the letter number `j` the strands of the closed braid are half turns of the letter. -/
theorem strandPos_letter (w : List (Fin (n - 1) × Bool)) (j : Fin w.length) (q : Fin n) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    strandPos w q (2 * Real.pi * ((j + s) / w.length)) =
      pagePos n (halfTurn (w.get j) (strandPerm (w.take j) q) s) := by
  have hl : (0 : ℝ) < w.length := by exact_mod_cast j.pos
  have hj : (j : ℝ) + 1 ≤ w.length := by exact_mod_cast j.isLt
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h0 : 0 ≤ 2 * Real.pi * ((j + s) / w.length) := by positivity
  have h1 : 2 * Real.pi * ((j + s) / w.length) ≤ 2 * Real.pi := by
    have : ((j : ℝ) + s) / w.length ≤ 1 := by
      rw [div_le_one hl]
      linarith
    nlinarith
  rw [strandPos_of_mem_Icc w q h0 h1]
  have ht : (w.length : ℝ) * (2 * Real.pi * ((j + s) / w.length) / (2 * Real.pi)) = j + s := by
    field_simp
  rw [ht, strand_eq_halfTurn w q j (by linarith) (by linarith), add_sub_cancel_left]

/-- The complex coordinate of the strand that starts a letter in its left slot. -/
theorem pageMap_pagePos_halfTurn_left (a : Fin (n - 1) × Bool) {k : Fin n}
    (hk : k.val = a.1.val) (s : ℝ) :
    pageMap (pagePos n (halfTurn a k s)) =
      ⟨((n : ℝ) - a.1 - 1 / 2) ^ 2 - 3 / 4 +
          ((n : ℝ) - a.1 - 1 / 2) * Real.cos (turnAngle a.2 s),
        -Real.sin (turnAngle a.2 s)⟩ := by
  rw [halfTurn_left a hk]
  have hre : (Complex.exp (turnAngle a.2 s * Complex.I)).re = Real.cos (turnAngle a.2 s) :=
    Complex.exp_ofReal_mul_I_re _
  have him : (Complex.exp (turnAngle a.2 s * Complex.I)).im = Real.sin (turnAngle a.2 s) :=
    Complex.exp_ofReal_mul_I_im _
  have hsc := Real.sin_sq_add_cos_sq (turnAngle a.2 s)
  apply Complex.ext
  · simp only [pageMap, pagePos, Complex.sub_re, Complex.add_re, Complex.natCast_re,
      Complex.mul_re, Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im, Complex.one_im,
      Complex.sub_im, Complex.add_im, Complex.natCast_im, Complex.mul_im, hre, him]
    linear_combination (1 / 4 : ℝ) * hsc
  · simp only [pageMap, pagePos, Complex.sub_re, Complex.add_re, Complex.natCast_re,
      Complex.mul_re, Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im, Complex.one_im,
      Complex.sub_im, Complex.add_im, Complex.natCast_im, Complex.mul_im, hre, him]
    ring

/-- The complex coordinate of the strand that starts a letter in its right slot. -/
theorem pageMap_pagePos_halfTurn_right (a : Fin (n - 1) × Bool) {k : Fin n}
    (hk : k.val = a.1.val + 1) (s : ℝ) :
    pageMap (pagePos n (halfTurn a k s)) =
      ⟨((n : ℝ) - a.1 - 1 / 2) ^ 2 - 3 / 4 -
          ((n : ℝ) - a.1 - 1 / 2) * Real.cos (turnAngle a.2 s),
        Real.sin (turnAngle a.2 s)⟩ := by
  rw [halfTurn_right a hk]
  have hre : (Complex.exp (turnAngle a.2 s * Complex.I)).re = Real.cos (turnAngle a.2 s) :=
    Complex.exp_ofReal_mul_I_re _
  have him : (Complex.exp (turnAngle a.2 s * Complex.I)).im = Real.sin (turnAngle a.2 s) :=
    Complex.exp_ofReal_mul_I_im _
  have hsc := Real.sin_sq_add_cos_sq (turnAngle a.2 s)
  apply Complex.ext
  · simp only [pageMap, pagePos, Complex.add_re, Complex.natCast_re,
      Complex.mul_re, Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im, Complex.one_im,
      Complex.add_im, Complex.natCast_im, Complex.mul_im, hre, him]
    linear_combination (1 / 4 : ℝ) * hsc
  · simp only [pageMap, pagePos, Complex.add_re, Complex.natCast_re,
      Complex.mul_re, Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im, Complex.one_im,
      Complex.add_im, Complex.natCast_im, Complex.mul_im, hre, him]
    ring

/-- The complex coordinate of a strand that a letter does not move. -/
theorem pageMap_pagePos_halfTurn_other (a : Fin (n - 1) × Bool) {k : Fin n}
    (hk : k.val ≠ a.1.val) (hk' : k.val ≠ a.1.val + 1) (s : ℝ) :
    pageMap (pagePos n (halfTurn a k s)) = ((((n : ℝ) - k) ^ 2 - 1 : ℝ) : ℂ) := by
  rw [halfTurn_other a hk hk', pagePos_natCast]
  apply Complex.ext
  · rw [Complex.ofReal_re]
    simp [pageMap]
  · rw [Complex.ofReal_im]
    simp [pageMap]

/-- During a letter the product of the factors of all strands splits off its two strands. -/
theorem prod_sub_pageMap_halfTurn (a : Fin (n - 1) × Bool) (σ : Equiv.Perm (Fin n)) (s : ℝ)
    (z : ℂ) {k k' : Fin n} (hk : (σ k).val = a.1.val) (hk' : (σ k').val = a.1.val + 1) :
    ∏ q, (z - pageMap (pagePos n (halfTurn a (σ q) s))) =
      (z - pageMap (pagePos n (halfTurn a (σ k) s))) *
        (z - pageMap (pagePos n (halfTurn a (σ k') s))) *
        ∏ q ∈ Finset.univ.filter fun q : Fin n => q.val ≠ a.1.val ∧ q.val ≠ a.1.val + 1,
          (z - ((((n : ℝ) - q) ^ 2 - 1 : ℝ) : ℂ)) := by
  rw [Equiv.prod_comp σ fun q => z - pageMap (pagePos n (halfTurn a q s))]
  have hne : σ k' ≠ σ k := by
    intro h
    rw [h] at hk'
    omega
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (σ k)),
    ← Finset.mul_prod_erase (Finset.univ.erase (σ k)) _
      (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩), mul_assoc]
  congr 2
  apply Finset.prod_congr
  · ext q
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
    rw [Ne, Ne, Fin.ext_iff, Fin.ext_iff, hk, hk']
    tauto
  · intro q hq
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hq).2
    rw [pageMap_pagePos_halfTurn_other a h1 h2]

/-- A unit complex number with negative real part has a unit square root with `|re| < im`. -/
theorem exists_sq_eq_of_re_neg {u : ℂ} (hu : ‖u‖ = 1) (hu' : u.re < 0) :
    ∃ v : ℂ, v ^ 2 = u ∧ v.re ^ 2 + v.im ^ 2 = 1 ∧ |v.re| < v.im := by
  obtain ⟨v₀, hv₀⟩ := IsAlgClosed.exists_pow_nat_eq u (n := 2) (by norm_num)
  have hre : ∀ v : ℂ, v ^ 2 = u → v.re ^ 2 - v.im ^ 2 = u.re := by
    intro v hv
    rw [← hv]
    simp [sq, Complex.mul_re]
  have key : ∀ v : ℂ, v ^ 2 = u → 0 < v.im → v.re ^ 2 + v.im ^ 2 = 1 ∧ |v.re| < v.im := by
    intro v hv hpos
    have hn : v.re ^ 2 + v.im ^ 2 = 1 := by
      have h1 : ‖v‖ ^ 2 = 1 := by rw [← norm_pow, hv, hu]
      rw [Complex.sq_norm, Complex.normSq_apply] at h1
      linarith [h1]
    exact ⟨hn, abs_lt_of_sq_lt_sq (by linarith [hre v hv]) hpos.le⟩
  have him : v₀.im ≠ 0 := by
    intro h0
    have h := hre v₀ hv₀
    rw [h0] at h
    nlinarith [sq_nonneg v₀.re]
  rcases lt_or_gt_of_ne him with h | h
  · have hv : (-v₀) ^ 2 = u := by rw [neg_sq, hv₀]
    exact ⟨-v₀, hv, key (-v₀) hv (by simpa using h)⟩
  · exact ⟨v₀, hv₀, key v₀ hv₀ h⟩

/-- In the middle half of a half turn the vector `(ρ cos, -sin)` is once parallel to `(x, y)`. -/
theorem exists_turn_parallel (b : Bool) {ρ x y : ℝ} (hρ : 3 / 2 ≤ ρ) (hxy : |x| < y) :
    ∃ t ∈ Icc (1 / 4 : ℝ) (3 / 4),
      ρ * Real.cos ((bif b then -Real.pi else Real.pi) * t) * y +
        Real.sin ((bif b then -Real.pi else Real.pi) * t) * x = 0 := by
  obtain ⟨hx1, hx2⟩ := abs_lt.1 hxy
  have hy : 0 < y := lt_of_le_of_lt (abs_nonneg x) hxy
  have h2 : 0 < Real.sqrt 2 / 2 := by positivity
  have hc : Continuous fun t : ℝ =>
      ρ * Real.cos ((bif b then -Real.pi else Real.pi) * t) * y +
        Real.sin ((bif b then -Real.pi else Real.pi) * t) * x := by
    fun_prop
  have key := intermediate_value_Icc' (show (1 / 4 : ℝ) ≤ 3 / 4 by norm_num) hc.continuousOn
  have e1 : Real.pi * (1 / 4) = Real.pi / 4 := by ring
  have e2 : Real.pi * (3 / 4) = Real.pi - Real.pi / 4 := by ring
  have e3 : -Real.pi * (1 / 4) = -(Real.pi / 4) := by ring
  have e4 : -Real.pi * (3 / 4) = -(Real.pi - Real.pi / 4) := by ring
  have hp : 0 ≤ Real.sqrt 2 / 2 * (ρ * y + x) := mul_nonneg h2.le (by nlinarith)
  have hm : 0 ≤ Real.sqrt 2 / 2 * (ρ * y - x) := mul_nonneg h2.le (by nlinarith)
  have h0 : (0 : ℝ) ∈ Icc
      (ρ * Real.cos ((bif b then -Real.pi else Real.pi) * (3 / 4)) * y +
        Real.sin ((bif b then -Real.pi else Real.pi) * (3 / 4)) * x)
      (ρ * Real.cos ((bif b then -Real.pi else Real.pi) * (1 / 4)) * y +
        Real.sin ((bif b then -Real.pi else Real.pi) * (1 / 4)) * x) := by
    cases b
    · simp only [cond_false, e1, e2, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four,
        Real.sin_pi_div_four]
      constructor <;> nlinarith
    · simp only [cond_true, e3, e4, Real.cos_neg, Real.sin_neg, Real.cos_pi_sub,
        Real.sin_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
      constructor <;> nlinarith
  obtain ⟨t, ht, hft⟩ := key h0
  exact ⟨t, ht, hft⟩

/-- The smooth transition takes every value of `[1/4, 3/4]` strictly inside the unit interval. -/
theorem exists_smoothTransition_eq {y : ℝ} (hy : y ∈ Icc (1 / 4 : ℝ) (3 / 4)) :
    ∃ s ∈ Ioo (0 : ℝ) 1, Real.smoothTransition s = y := by
  have key := intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
    Real.smoothTransition.continuous.continuousOn
  rw [Real.smoothTransition.zero, Real.smoothTransition.one] at key
  obtain ⟨s, hs, hsy⟩ := key ⟨by linarith [hy.1], by linarith [hy.2]⟩
  refine ⟨s, ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩, hsy⟩
  · rintro rfl
    rw [Real.smoothTransition.zero] at hsy
    linarith [hy.1]
  · rintro rfl
    rw [Real.smoothTransition.one] at hsy
    linarith [hy.2]

/-- The segment between the two strands of a letter stays in the box of the letter, off the axis. -/
theorem segment_bounds {ρ c σ t : ℝ} (hρ : 3 / 2 ≤ ρ) (hc : |c| ≤ 1) (hσ : |σ| ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (ρ - 1 / 2) ^ 2 - 1 ≤ ρ ^ 2 - 3 / 4 + (1 - 2 * t) * (ρ * c) ∧
      ρ ^ 2 - 3 / 4 + (1 - 2 * t) * (ρ * c) ≤ (ρ + 1 / 2) ^ 2 - 1 ∧
      |(2 * t - 1) * σ| ≤ 1 ∧
      3 / 4 ≤ ρ ^ 2 - 3 / 4 + (1 - 2 * t) * (ρ * c) + 1 - ((2 * t - 1) * σ) ^ 2 / 4 := by
  have h1 : |(1 - 2 * t) * c| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) hc
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  have h4 : -ρ ≤ (1 - 2 * t) * (ρ * c) := by nlinarith
  have h5 : (1 - 2 * t) * (ρ * c) ≤ ρ := by nlinarith
  have h6 : |(2 * t - 1) * σ| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) hσ
  have h7 : ((2 * t - 1) * σ) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg ((2 * t - 1) * σ)]
  exact ⟨by nlinarith, by nlinarith, h6, by nlinarith⟩

/-- **The segment of a letter.**  Let `E` be a correction for the word `w`, `j` a letter of `w`
and `u` a complex number of modulus one with negative real part.  Then at some angle `θ` of the
letter `j` the two strands `k`, `k'` that the letter moves are joined by a path `γ` in the page,
at distance at least `1 / 2` from the axis, along which the product of the factors of all the
strands and of `E` lies on the open ray `ℝ_{>0} u`. -/
theorem IsCorrection.exists_path {w : List (Fin (n - 1) × Bool)}
    {E : EuclideanSpace ℝ (Fin 3) → ℂ} (hE : IsCorrection w E) (j : Fin w.length) {u : ℂ}
    (hu : ‖u‖ = 1) (hu' : u.re < 0) :
    ∃ θ ∈ Ioo (2 * Real.pi * (j / w.length)) (2 * Real.pi * ((j + 1) / w.length)),
      ∃ k k' : Fin n, (strandPerm (w.take j) k).val = (w.get j).1.val ∧
        (strandPerm (w.take j) k').val = (w.get j).1.val + 1 ∧
        ∃ γ : ℝ → ℝ × ℝ, ContinuousOn γ (Icc 0 1) ∧ γ 0 = strandPos w k θ ∧
          γ 1 = strandPos w k' θ ∧
          ∀ s ∈ Ioo (0 : ℝ) 1, 1 / 2 ≤ (γ s).1 ∧ ∃ r : ℝ, 0 < r ∧
            (∏ q, (pageMap (γ s) - pageMap (strandPos w q θ))) * E (cyl (γ s) θ) = r • u := by
  have hi : (w.get j).1.val + 1 < n := by
    have := (w.get j).1.isLt
    omega
  have hi' : (w.get j).1.val < n := by omega
  have hρ : (3 / 2 : ℝ) ≤ (n : ℝ) - (w.get j).1 - 1 / 2 := by
    have h : (((w.get j).1.val + 1 + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hi
    push_cast at h
    linarith
  obtain ⟨v, hv, hvn, hvabs⟩ := exists_sq_eq_of_re_neg hu hu'
  obtain ⟨y, hy, hg⟩ := exists_turn_parallel (w.get j).2 hρ hvabs
  obtain ⟨s, hs, hsy⟩ := exists_smoothTransition_eq hy
  have hτ : turnAngle (w.get j).2 s = (bif (w.get j).2 then -Real.pi else Real.pi) * y := by
    rw [turnAngle, hsy]
  rw [← hτ] at hg
  have hl : (0 : ℝ) < w.length := by exact_mod_cast j.pos
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hk₀ : (strandPerm (w.take j) ((strandPerm (w.take j)).symm ⟨(w.get j).1.val, hi'⟩)).val =
      (w.get j).1.val := by simp
  have hk₁ : (strandPerm (w.take j) ((strandPerm (w.take j)).symm ⟨(w.get j).1.val + 1, hi⟩)).val =
      (w.get j).1.val + 1 := by simp
  refine ⟨2 * Real.pi * ((j + s) / w.length), ⟨?_, ?_⟩,
    (strandPerm (w.take j)).symm ⟨(w.get j).1.val, hi'⟩,
    (strandPerm (w.take j)).symm ⟨(w.get j).1.val + 1, hi⟩, hk₀, hk₁, ?_⟩
  · exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (by linarith [hs.1]) hl) hpi
  · exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (by linarith [hs.2]) hl) hpi
  set a := w.get j with ha
  set σ := strandPerm (w.take j)
  set k₀ := σ.symm ⟨a.1.val, hi'⟩
  set k₁ := σ.symm ⟨a.1.val + 1, hi⟩
  set θ := 2 * Real.pi * ((j + s) / w.length) with hθ
  set ρ₀ : ℝ := (n : ℝ) - a.1 - 1 / 2 with hρ₀
  set C : ℝ := ρ₀ * Real.cos (turnAngle a.2 s)
  set S : ℝ := Real.sin (turnAngle a.2 s) with hS
  have hP : pageMap (strandPos w k₀ θ) = ⟨ρ₀ ^ 2 - 3 / 4 + C, -S⟩ := by
    rw [hθ, strandPos_letter w j k₀ hs.1.le hs.2.le, pageMap_pagePos_halfTurn_left a hk₀]
  have hP' : pageMap (strandPos w k₁ θ) = ⟨ρ₀ ^ 2 - 3 / 4 - C, S⟩ := by
    rw [hθ, strandPos_letter w j k₁ hs.1.le hs.2.le, pageMap_pagePos_halfTurn_right a hk₁]
  have hD : (⟨C, -S⟩ : ℂ) = ((C * v.re - S * v.im : ℝ) : ℂ) * v := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      linear_combination v.im * hg - C * hvn
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      linear_combination S * hvn - v.re * hg
  have hcr : C * v.re - S * v.im ≠ 0 := by
    intro h0
    rw [h0] at hD
    have hC0 : C = 0 := by simpa using congrArg Complex.re hD
    have hS0 : S = 0 := by simpa using congrArg Complex.im hD
    have hcos : Real.cos (turnAngle a.2 s) = 0 :=
      (mul_eq_zero.1 hC0).resolve_left (by linarith)
    have h1 := Real.sin_sq_add_cos_sq (turnAngle a.2 s)
    rw [hcos, ← hS, hS0] at h1
    norm_num at h1
  refine ⟨fun t => (Real.sqrt (ρ₀ ^ 2 - 3 / 4 + (1 - 2 * t) * C + 1 - ((2 * t - 1) * S) ^ 2 / 4),
    -((2 * t - 1) * S) / 2), ?_, ?_, ?_, ?_⟩
  · exact Continuous.continuousOn (by fun_prop)
  · have h := sqrt_pageMap (strandPos w k₀ θ) (by linarith [one_le_strandPos_fst w k₀ θ])
    rw [hP] at h
    rw [← h]
    refine Prod.ext ?_ ?_
    · show Real.sqrt (ρ₀ ^ 2 - 3 / 4 + (1 - 2 * 0) * C + 1 - ((2 * 0 - 1) * S) ^ 2 / 4) =
        Real.sqrt (ρ₀ ^ 2 - 3 / 4 + C + 1 - (-S) ^ 2 / 4)
      congr 1
      ring
    · show -((2 * 0 - 1) * S) / 2 = - -S / 2
      ring
  · have h := sqrt_pageMap (strandPos w k₁ θ) (by linarith [one_le_strandPos_fst w k₁ θ])
    rw [hP'] at h
    rw [← h]
    refine Prod.ext ?_ ?_
    · show Real.sqrt (ρ₀ ^ 2 - 3 / 4 + (1 - 2 * 1) * C + 1 - ((2 * 1 - 1) * S) ^ 2 / 4) =
        Real.sqrt (ρ₀ ^ 2 - 3 / 4 - C + 1 - S ^ 2 / 4)
      congr 1
      ring
    · show -((2 * 1 - 1) * S) / 2 = -S / 2
      ring
  · intro t ht
    obtain ⟨b1, b2, hS1, hrad⟩ := segment_bounds hρ (Real.abs_cos_le_one (turnAngle a.2 s))
      (Real.abs_sin_le_one (turnAngle a.2 s)) ht.1.le ht.2.le
    have hpm : pageMap (Real.sqrt (ρ₀ ^ 2 - 3 / 4 + (1 - 2 * t) * C + 1 -
          ((2 * t - 1) * S) ^ 2 / 4), -((2 * t - 1) * S) / 2) =
        ⟨ρ₀ ^ 2 - 3 / 4 + (1 - 2 * t) * C, (2 * t - 1) * S⟩ :=
      pageMap_sqrt ⟨ρ₀ ^ 2 - 3 / 4 + (1 - 2 * t) * C, (2 * t - 1) * S⟩
        (le_trans (by norm_num) hrad)
    have h12 : 1 / 2 ≤ Real.sqrt (ρ₀ ^ 2 - 3 / 4 + (1 - 2 * t) * C + 1 -
        ((2 * t - 1) * S) ^ 2 / 4) :=
      Real.le_sqrt_of_sq_le (le_trans (by norm_num) hrad)
    refine ⟨h12, ?_⟩
    have hn1 : (n : ℝ) - a.1 - 1 = ρ₀ - 1 / 2 := by
      rw [hρ₀]
      ring
    have hn2 : (n : ℝ) - a.1 = ρ₀ + 1 / 2 := by
      rw [hρ₀]
      ring
    have hst : Real.smoothTransition s ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
      rw [hsy]
      exact hy
    have c0 : (0 : ℝ) < (Real.sqrt (ρ₀ ^ 2 - 3 / 4 + (1 - 2 * t) * C + 1 -
        ((2 * t - 1) * S) ^ 2 / 4), -((2 * t - 1) * S) / 2).1 :=
      lt_of_lt_of_le (by norm_num) h12
    have c1 : ((n : ℝ) - a.1 - 1) ^ 2 - 1 ≤ (pageMap (Real.sqrt (ρ₀ ^ 2 - 3 / 4 +
        (1 - 2 * t) * C + 1 - ((2 * t - 1) * S) ^ 2 / 4), -((2 * t - 1) * S) / 2)).re := by
      rw [hpm, hn1]
      exact b1
    have c2 : (pageMap (Real.sqrt (ρ₀ ^ 2 - 3 / 4 +
        (1 - 2 * t) * C + 1 - ((2 * t - 1) * S) ^ 2 / 4), -((2 * t - 1) * S) / 2)).re ≤
        ((n : ℝ) - a.1) ^ 2 - 1 := by
      rw [hpm, hn2]
      exact b2
    have c3 : |(pageMap (Real.sqrt (ρ₀ ^ 2 - 3 / 4 +
        (1 - 2 * t) * C + 1 - ((2 * t - 1) * S) ^ 2 / 4), -((2 * t - 1) * S) / 2)).im| ≤ 1 := by
      rw [hpm]
      exact hS1
    obtain ⟨ρ', hρ', hEρ⟩ := hE j s hst _ c0 c1 c2 c3
    rw [← ha, ← hθ, hpm] at hEρ
    refine ⟨4 * t * (1 - t) * ρ' * (C * v.re - S * v.im) ^ 2,
      mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) ht.1) (sub_pos.2 ht.2)) hρ')
        (lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hcr).symm), ?_⟩
    have hq : ∀ q, pageMap (strandPos w q θ) = pageMap (pagePos n (halfTurn a (σ q) s)) :=
      fun q => by rw [hθ, strandPos_letter w j q hs.1.le hs.2.le]
    have hL : pageMap (pagePos n (halfTurn a (σ k₀) s)) = ⟨ρ₀ ^ 2 - 3 / 4 + C, -S⟩ :=
      pageMap_pagePos_halfTurn_left a hk₀ s
    have hR : pageMap (pagePos n (halfTurn a (σ k₁) s)) = ⟨ρ₀ ^ 2 - 3 / 4 - C, S⟩ :=
      pageMap_pagePos_halfTurn_right a hk₁ s
    have e1 : (⟨ρ₀ ^ 2 - 3 / 4 + (1 - 2 * t) * C, (2 * t - 1) * S⟩ : ℂ) -
        ⟨ρ₀ ^ 2 - 3 / 4 + C, -S⟩ = -((2 * t : ℝ) : ℂ) * ⟨C, -S⟩ := by
      apply Complex.ext <;> simp <;> ring
    have e2 : (⟨ρ₀ ^ 2 - 3 / 4 + (1 - 2 * t) * C, (2 * t - 1) * S⟩ : ℂ) -
        ⟨ρ₀ ^ 2 - 3 / 4 - C, S⟩ = ((2 * (1 - t) : ℝ) : ℂ) * ⟨C, -S⟩ := by
      apply Complex.ext <;> simp <;> ring
    simp only [hq]
    rw [hpm, prod_sub_pageMap_halfTurn a σ s _ hk₀ hk₁, hL, hR, e1, e2, hD, mul_assoc,
      mul_comm (Finset.prod _ _) (E _), hEρ, Complex.real_smul, ← hv]
    push_cast
    ring

end ClosedBraid

end Braid
