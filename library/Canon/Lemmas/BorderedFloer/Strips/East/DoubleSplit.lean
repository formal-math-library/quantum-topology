/-
Functions on two merging sheets as pairs of functions of the height.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleCover
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Functions on two merging sheets

A function on the double cover over a disc is an even and an odd part: a function of the cover and
one times the difference of the two preimages.  So it is a pair of functions of the cover with the
same value at the origin, and on either sheet it differs from the function of that sheet by their
difference times a factor that is smooth in `(p, q)` and vanishes with them.  In the variable of
the cover the logarithms of the two sheets likewise differ from those of two merged chords by
smooth small terms.  So near two merged sheets the unknowns are two functions on fixed half
discs, and the merging adds local terms to their equations.

## Main definitions

* `BorderedFloer.Strips.East.outerRoot`: the preimage on the outer sheet.
* `BorderedFloer.Strips.East.sheetCorrection`, `BorderedFloer.Strips.East.sheetMixing`: the small
  terms.
* `BorderedFloer.Strips.East.pairFunction`: the function of a pair.

## Main results

* `BorderedFloer.Strips.East.exists_pairFunction`: every function is that of a pair.
* `BorderedFloer.Strips.East.doubleLog_outer`, `BorderedFloer.Strips.East.doubleLog_inner`: the
  two sheets.
-/

open Set Filter Metric Complex SectorPuncture
open scoped ComplexConjugate Real Topology ContDiff

noncomputable section

namespace BorderedFloer.Strips.East

/-- The difference of the preimage of `w` on the outer sheet and the other. -/
def rootGap (p q : ℝ) (w : ℂ) : ℂ :=
  (w + (p - q : ℝ)) * exp (log (1 + (4 * p * q : ℝ) / (w + (p - q : ℝ)) ^ 2) / 2)

/-- The preimage of `w` on the outer sheet. -/
def outerRoot (p q : ℝ) (w : ℂ) : ℂ :=
  (w + (p - q : ℝ) + rootGap p q w) / 2

/-- The small part of the logarithm on a sheet with merged exponent `κ`. -/
def sheetCorrection (κ a b p q : ℝ) (w : ℂ) : ℂ :=
  κ * log (outerRoot p q w / w) + a * log (1 - p / outerRoot p q w) +
    b * log (1 + q / outerRoot p q w)

/-- The factor of the difference of the pair on the sheets. -/
def sheetMixing (p q : ℝ) (w : ℂ) : ℂ :=
  (rootGap p q w / w - 1) / 2

/-- The function on the double cover of a pair of functions of the cover. -/
def pairFunction (η₁ η₂ : ℂ → ℂ) (p q : ℝ) (z : ℂ) : ℂ :=
  (η₁ (doubleCover p q z) + η₂ (doubleCover p q z)) / 2 +
    dslope (fun w => η₁ w - η₂ w) 0 (doubleCover p q z) * (z + (p * q : ℝ) / z) / 2

/-- At no merging the preimage is the point. -/
@[simp] theorem outerRoot_zero (w : ℂ) : outerRoot 0 0 w = w := by
  simp [outerRoot, rootGap]

/-- At no merging the correction vanishes. -/
@[simp] theorem sheetCorrection_zero (κ a b : ℝ) {w : ℂ} (hw : w ≠ 0) :
    sheetCorrection κ a b 0 0 w = 0 := by
  simp [sheetCorrection, hw]

/-- At no merging the sheets do not mix. -/
@[simp] theorem sheetMixing_zero {w : ℂ} (hw : w ≠ 0) : sheetMixing 0 0 w = 0 := by
  simp [sheetMixing, rootGap, hw]

section

variable {p q : ℝ} {w : ℂ} (hp : |p| < ‖w‖ / 8) (hq : |q| < ‖w‖ / 8)
include hp hq

private theorem le_norm_shift : 3 * ‖w‖ / 4 ≤ ‖w + ((p - q : ℝ) : ℂ)‖ := by
  have h := norm_sub_le (w + ((p - q : ℝ) : ℂ)) ((p - q : ℝ) : ℂ)
  rw [add_sub_cancel_right, norm_real, Real.norm_eq_abs] at h
  linarith [abs_sub p q]

private theorem shift_ne_zero : w + ((p - q : ℝ) : ℂ) ≠ 0 := fun h => by
  have := le_norm_shift hp hq
  rw [h, norm_zero] at this
  linarith [abs_nonneg p]

private theorem norm_ratio_le :
    ‖((4 * p * q : ℝ) : ℂ) / (w + ((p - q : ℝ) : ℂ)) ^ 2‖ ≤ 1 / 9 := by
  have h := le_norm_shift hp hq
  have hw : 0 < ‖w‖ := by linarith [abs_nonneg p]
  rw [norm_div, norm_pow, norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos four_pos,
    div_le_iff₀ (pow_pos (norm_pos_iff.2 (shift_ne_zero hp hq)) 2)]
  calc 4 * |p| * |q| ≤ 4 * (‖w‖ / 8) * (‖w‖ / 8) := by gcongr
    _ = 1 / 9 * (3 * ‖w‖ / 4) ^ 2 := by ring
    _ ≤ _ := by gcongr

private theorem ratio_re_pos :
    0 < (1 + ((4 * p * q : ℝ) : ℂ) / (w + ((p - q : ℝ) : ℂ)) ^ 2).re := by
  have h := norm_ratio_le hp hq
  have := neg_abs_le (((4 * p * q : ℝ) : ℂ) / (w + ((p - q : ℝ) : ℂ)) ^ 2).re
  have := abs_re_le_norm (((4 * p * q : ℝ) : ℂ) / (w + ((p - q : ℝ) : ℂ)) ^ 2)
  simp only [add_re, one_re]
  linarith

/-- The square of the difference is the discriminant. -/
theorem rootGap_sq :
    rootGap p q w ^ 2 = (w + ((p - q : ℝ) : ℂ)) ^ 2 + ((4 * p * q : ℝ) : ℂ) := by
  have h0 := shift_ne_zero hp hq
  have hne : 1 + ((4 * p * q : ℝ) : ℂ) / (w + ((p - q : ℝ) : ℂ)) ^ 2 ≠ 0 := fun h =>
    (ratio_re_pos hp hq).ne' (by rw [h, zero_re])
  rw [rootGap, mul_pow, ← Complex.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
    exp_log hne, mul_add, mul_one, mul_div_cancel₀ _ (pow_ne_zero 2 h0)]

private theorem outerRoot_bounds :
    ‖outerRoot p q w - (w + ((p - q : ℝ) : ℂ))‖ ≤ ‖w + ((p - q : ℝ) : ℂ)‖ / 18 ∧
      ‖outerRoot p q w - w‖ < ‖w‖ / 2 := by
  set w' := w + ((p - q : ℝ) : ℂ) with hw'
  set u := ((4 * p * q : ℝ) : ℂ) / w' ^ 2
  set e := exp (log (1 + u) / 2)
  have hne : 1 + u ≠ 0 := fun h => (ratio_re_pos hp hq).ne'
    (show (1 + u).re = 0 by rw [h, zero_re])
  have he : e * e = 1 + u := by rw [← Complex.exp_add, add_halves, exp_log hne]
  have hre : 0 < e.re := by
    rw [exp_re]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩)
    all_goals
      simp only [div_ofNat_im, log_im]
      have := neg_pi_lt_arg (1 + u)
      have := arg_le_pi (1 + u)
      have : arg (1 + u) < π := arg_lt_pi_iff.2 (.inl (ratio_re_pos hp hq).le)
      linarith
  have h1 : ‖e - 1‖ ≤ 1 / 9 := by
    have hprod : (e - 1) * (e + 1) = u := by linear_combination he
    have h2 : 1 ≤ ‖e + 1‖ := le_trans (by simp; linarith) (re_le_norm (e + 1))
    calc ‖e - 1‖ ≤ ‖e - 1‖ * ‖e + 1‖ := le_mul_of_one_le_right (norm_nonneg _) h2
      _ = ‖u‖ := by rw [← norm_mul, hprod]
      _ ≤ _ := norm_ratio_le hp hq
  have hb : ‖outerRoot p q w - w'‖ ≤ ‖w'‖ / 18 := by
    rw [show outerRoot p q w - w' = w' * (e - 1) / 2 by
      simp only [outerRoot, rootGap, w', e, u]; ring, norm_div, norm_mul, RCLike.norm_ofNat]
    nlinarith [norm_nonneg w']
  refine ⟨hb, ?_⟩
  have hpq : ‖((p - q : ℝ) : ℂ)‖ ≤ |p| + |q| := by
    rw [norm_real, Real.norm_eq_abs]
    exact abs_sub p q
  have h3 : ‖w'‖ ≤ ‖w‖ + (|p| + |q|) := (norm_add_le _ _).trans (by linarith)
  calc ‖outerRoot p q w - w‖ = ‖(outerRoot p q w - w') + ((p - q : ℝ) : ℂ)‖ := by
        rw [hw']; congr 1; ring
    _ ≤ ‖outerRoot p q w - w'‖ + ‖((p - q : ℝ) : ℂ)‖ := norm_add_le _ _
    _ < _ := by linarith [norm_nonneg w]

/-- The preimage on the outer sheet is not small. -/
theorem le_norm_outerRoot : ‖w‖ / 2 < ‖outerRoot p q w‖ := by
  have h := (outerRoot_bounds hp hq).2
  have := norm_sub_norm_le w (outerRoot p q w)
  rw [norm_sub_rev] at this
  linarith

/-- It is not zero. -/
theorem outerRoot_ne_zero : outerRoot p q w ≠ 0 :=
  norm_pos_iff.1 ((half_pos (by linarith [abs_nonneg p] : 0 < ‖w‖)).trans (le_norm_outerRoot hp hq))

/-- The other preimage. -/
theorem rootGap_eq : rootGap p q w = outerRoot p q w + ((p * q : ℝ) : ℂ) / outerRoot p q w := by
  have hz := outerRoot_ne_zero hp hq
  have h := rootGap_sq hp hq
  push_cast at h
  field_simp
  simp only [outerRoot]
  push_cast
  linear_combination (1 / 4 : ℂ) * h

/-- **It lies over `w`.** -/
theorem doubleCover_outerRoot : doubleCover p q (outerRoot p q w) = w := by
  have h := rootGap_eq hp hq
  simp only [doubleCover]
  push_cast at h ⊢
  have : rootGap p q w = 2 * outerRoot p q w - (w + ((p : ℂ) - q)) := by
    simp only [outerRoot]; push_cast; ring
  linear_combination h - this

/-- It lies in the closed upper half-plane with `w`. -/
theorem outerRoot_im_nonneg (hw : 0 ≤ w.im) : 0 ≤ (outerRoot p q w).im := by
  have h := doubleCover_im p q (outerRoot p q w)
  rw [doubleCover_outerRoot hp hq] at h
  have hn := le_norm_outerRoot hp hq
  have hpos : 0 < 1 + p * q / normSq (outerRoot p q w) := by
    have h0 : 0 < normSq (outerRoot p q w) := normSq_pos.2 (outerRoot_ne_zero hp hq)
    rw [← sub_neg_eq_add, sub_pos, ← neg_div, div_lt_one h0, normSq_eq_norm_sq]
    calc -(p * q) ≤ |p| * |q| := by rw [← abs_mul]; exact neg_le_abs _
      _ ≤ (‖w‖ / 8) * (‖w‖ / 8) := by gcongr
      _ < (‖w‖ / 2) ^ 2 := by nlinarith [abs_nonneg p]
      _ ≤ _ := by gcongr
  exact nonneg_of_mul_nonneg_left (h ▸ hw) hpos

/-- The mixing is small. -/
theorem norm_sheetMixing_lt : ‖sheetMixing p q w‖ < 1 / 4 := by
  have hw : 0 < ‖w‖ := by linarith [abs_nonneg p]
  have hs : ‖w + ((p - q : ℝ) : ℂ)‖ ≤ ‖w‖ + (|p| + |q|) :=
    (norm_add_le _ _).trans (by rw [norm_real, Real.norm_eq_abs]; linarith [abs_sub p q])
  have h : rootGap p q w - w =
      2 * (outerRoot p q w - (w + ((p - q : ℝ) : ℂ))) + ((p - q : ℝ) : ℂ) := by
    simp only [outerRoot]
    ring
  have hn : ‖rootGap p q w - w‖ < ‖w‖ / 2 := by
    rw [h]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, RCLike.norm_ofNat, norm_real, Real.norm_eq_abs]
    linarith [(outerRoot_bounds hp hq).1, abs_sub p q]
  rw [sheetMixing, norm_div, RCLike.norm_ofNat, show rootGap p q w / w - 1 = (rootGap p q w - w) / w
    by rw [sub_div, div_self (norm_pos_iff.1 hw)], norm_div, div_lt_iff₀ two_pos, div_lt_iff₀ hw]
  linarith

private theorem correction_re_pos :
    0 < (outerRoot p q w / w).re ∧ 0 < (1 - (p : ℂ) / outerRoot p q w).re ∧
      0 < (1 + (q : ℂ) / outerRoot p q w).re := by
  have hz := le_norm_outerRoot hp hq
  have hw : 0 < ‖w‖ := by linarith [abs_nonneg p]
  have key : ∀ x : ℂ, ‖x‖ < 1 → 0 < (1 + x).re := fun x hx => by
    have := neg_abs_le x.re
    have := abs_re_le_norm x
    simp only [add_re, one_re]
    linarith
  have hsmall : ∀ r : ℝ, |r| < ‖w‖ / 8 → ‖(r : ℂ) / outerRoot p q w‖ < 1 := fun r hr => by
    rw [norm_div, norm_real, Real.norm_eq_abs, div_lt_one (by linarith)]
    linarith
  refine ⟨?_, ?_, key _ (hsmall q hq)⟩
  · rw [show outerRoot p q w / w = 1 + (outerRoot p q w - w) / w by
      rw [sub_div, div_self (norm_pos_iff.1 hw)]; ring]
    refine key _ ?_
    rw [norm_div, div_lt_one hw]
    linarith [(outerRoot_bounds hp hq).2]
  · rw [sub_eq_add_neg]
    exact key _ (by rw [norm_neg]; exact hsmall p hp)

/-- The small terms are smooth in the pair and the point together. -/
theorem contDiffAt_outerRoot {n : ℕ∞} :
    ContDiffAt ℝ n (fun v : (ℝ × ℝ) × ℂ => rootGap v.1.1 v.1.2 v.2) ((p, q), w) ∧
      ContDiffAt ℝ n (fun v : (ℝ × ℝ) × ℂ => outerRoot v.1.1 v.1.2 v.2) ((p, q), w) := by
  have hP : ContDiff ℝ n fun v : (ℝ × ℝ) × ℂ => v.1.1 := contDiff_fst.comp contDiff_fst
  have hQ : ContDiff ℝ n fun v : (ℝ × ℝ) × ℂ => v.1.2 := contDiff_snd.comp contDiff_fst
  have hs : ContDiff ℝ n fun v : (ℝ × ℝ) × ℂ => v.2 + ((v.1.1 - v.1.2 : ℝ) : ℂ) :=
    contDiff_snd.add (ofRealCLM.contDiff.comp (hP.sub hQ))
  have hu : ContDiffAt ℝ n (fun v : (ℝ × ℝ) × ℂ =>
      1 + ((4 * v.1.1 * v.1.2 : ℝ) : ℂ) / (v.2 + ((v.1.1 - v.1.2 : ℝ) : ℂ)) ^ 2) ((p, q), w) :=
    contDiffAt_const.add ((ofRealCLM.contDiff.comp
      ((contDiff_const.mul hP).mul hQ)).contDiffAt.mul
        ((hs.pow 2).contDiffAt.inv (pow_ne_zero 2 (shift_ne_zero hp hq))))
  have hl : ContDiffAt ℝ n (fun v : (ℝ × ℝ) × ℂ => log (1 + ((4 * v.1.1 * v.1.2 : ℝ) : ℂ) /
      (v.2 + ((v.1.1 - v.1.2 : ℝ) : ℂ)) ^ 2)) ((p, q), w) :=
    ContDiffAt.comp (g := log) ((p, q), w)
      ((contDiffAt_log (mem_slitPlane_iff.2 (.inl (ratio_re_pos hp hq)))).restrict_scalars ℝ) hu
  have hg := hs.contDiffAt.mul
    ((Complex.contDiff_exp (𝕜 := ℝ)).contDiffAt.comp ((p, q), w) (hl.div_const 2))
  exact ⟨hg, (hs.contDiffAt.add hg).div_const 2⟩

/-- The correction and the mixing are smooth. -/
theorem contDiffAt_sheetCorrection (κ a b : ℝ) {n : ℕ∞} :
    ContDiffAt ℝ n (fun v : (ℝ × ℝ) × ℂ => sheetCorrection κ a b v.1.1 v.1.2 v.2) ((p, q), w) ∧
      ContDiffAt ℝ n (fun v : (ℝ × ℝ) × ℂ => sheetMixing v.1.1 v.1.2 v.2) ((p, q), w) := by
  obtain ⟨h1, h2, h3⟩ := correction_re_pos hp hq
  obtain ⟨hg, hz⟩ := contDiffAt_outerRoot hp hq (n := n)
  have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith [abs_nonneg p] : (0 : ℝ) < ‖w‖)
  have hwd : ContDiffAt ℝ n (fun v : (ℝ × ℝ) × ℂ => v.2) ((p, q), w) := contDiffAt_snd
  have hP : ContDiffAt ℝ n (fun v : (ℝ × ℝ) × ℂ => ((v.1.1 : ℝ) : ℂ)) ((p, q), w) :=
    (ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_fst)).contDiffAt
  have hQ : ContDiffAt ℝ n (fun v : (ℝ × ℝ) × ℂ => ((v.1.2 : ℝ) : ℂ)) ((p, q), w) :=
    (ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_fst)).contDiffAt
  have hlog : ∀ {f : (ℝ × ℝ) × ℂ → ℂ}, ContDiffAt ℝ n f ((p, q), w) → 0 < (f ((p, q), w)).re →
      ContDiffAt ℝ n (fun v => log (f v)) ((p, q), w) := fun hf hre =>
    ((contDiffAt_log (mem_slitPlane_iff.2 (.inl hre))).restrict_scalars ℝ).comp _ hf
  have hz0 := outerRoot_ne_zero hp hq
  exact ⟨((contDiffAt_const.mul (hlog (hz.mul (hwd.inv hw0)) h1)).add
      (contDiffAt_const.mul (hlog (contDiffAt_const.sub (hP.mul (hz.inv hz0))) h2))).add
        (contDiffAt_const.mul (hlog (contDiffAt_const.add (hQ.mul (hz.inv hz0))) h3)),
    ((hg.mul (hwd.inv hw0)).sub contDiffAt_const).div_const 2⟩

/-- The small terms are holomorphic. -/
theorem differentiableAt_sheetCorrection (κ a b : ℝ) :
    DifferentiableAt ℂ (sheetCorrection κ a b p q) w ∧
      DifferentiableAt ℂ (sheetMixing p q) w := by
  obtain ⟨h1, h2, h3⟩ := correction_re_pos hp hq
  have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith [abs_nonneg p] : (0 : ℝ) < ‖w‖)
  have hs : DifferentiableAt ℂ (fun x : ℂ => x + ((p - q : ℝ) : ℂ)) w :=
    differentiableAt_id.add_const _
  have hg : DifferentiableAt ℂ (rootGap p q) w :=
    hs.mul ((((differentiableAt_const _).div (hs.pow 2)
      (pow_ne_zero 2 (shift_ne_zero hp hq))).const_add 1 |>.clog
        (mem_slitPlane_iff.2 (.inl (ratio_re_pos hp hq)))).div_const 2).cexp
  have hz : DifferentiableAt ℂ (outerRoot p q) w := (hs.add hg).div_const 2
  have hz0 := outerRoot_ne_zero hp hq
  exact ⟨(((hz.div differentiableAt_id hw0).clog (mem_slitPlane_iff.2 (.inl h1))).const_mul
      (κ : ℂ)).add ((((differentiableAt_const (p : ℂ)).div hz hz0).const_sub 1 |>.clog
      (mem_slitPlane_iff.2 (.inl h2))).const_mul (a : ℂ)) |>.add
      ((((differentiableAt_const (q : ℂ)).div hz hz0).const_add 1 |>.clog
      (mem_slitPlane_iff.2 (.inl h3))).const_mul (b : ℂ)),
    ((hg.div differentiableAt_id hw0).sub_const 1).div_const 2⟩

/-- The small terms are real on the axis. -/
theorem sheetCorrection_conj (κ a b : ℝ) :
    sheetCorrection κ a b p q (conj w) = conj (sheetCorrection κ a b p q w) ∧
      sheetMixing p q (conj w) = conj (sheetMixing p q w) := by
  obtain ⟨h1, h2, h3⟩ := correction_re_pos hp hq
  have harg : ∀ {x : ℂ}, 0 < x.re → log (conj x) = conj (log x) := fun {x} hx =>
    log_conj x fun h => by linarith [(arg_eq_pi_iff.1 h).1]
  have hg : rootGap p q (conj w) = conj (rootGap p q w) := by
    simp only [rootGap]
    rw [map_mul, ← Complex.exp_conj, map_div₀, ← harg (ratio_re_pos hp hq)]
    simp [map_ofNat]
  have hz : outerRoot p q (conj w) = conj (outerRoot p q w) := by
    simp [outerRoot, hg, map_ofNat]
  refine ⟨?_, by simp [sheetMixing, hg, map_ofNat]⟩
  simp only [sheetCorrection, map_add, map_mul, conj_ofReal, ← harg h1, ← harg h2, ← harg h3, hz]
  simp

end

variable {p q a b c : ℝ} {w : ℂ} {η₁ η₂ : ℂ → ℂ}

/-- The function of a pair on the two preimages. -/
theorem pairFunction_sheets (hp : |p| < ‖w‖ / 8) (hq : |q| < ‖w‖ / 8) (hpq : p * q ≠ 0)
    (h₀ : η₁ 0 = η₂ 0) :
    pairFunction η₁ η₂ p q (outerRoot p q w) = η₁ w + (η₁ w - η₂ w) * sheetMixing p q w ∧
      pairFunction η₁ η₂ p q (-((p * q : ℝ) : ℂ) / outerRoot p q w) =
        η₂ w - (η₁ w - η₂ w) * sheetMixing p q w := by
  have hz0 := outerRoot_ne_zero hp hq
  have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith [abs_nonneg p] : (0 : ℝ) < ‖w‖)
  have hd : dslope (fun w => η₁ w - η₂ w) 0 w = (η₁ w - η₂ w) / w := by
    rw [dslope_of_ne _ hw0, slope_def_field]
    simp [h₀]
  have hgap := rootGap_eq hp hq
  constructor
  · rw [pairFunction, doubleCover_outerRoot hp hq, hd, ← hgap, sheetMixing]
    field_simp
    ring
  · rw [pairFunction, doubleCover_swap hpq hz0, doubleCover_outerRoot hp hq, hd, sheetMixing,
      show -((p * q : ℝ) : ℂ) / outerRoot p q w + ((p * q : ℝ) : ℂ) /
        (-((p * q : ℝ) : ℂ) / outerRoot p q w) = -rootGap p q w by
          rw [hgap]
          have : ((p * q : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hpq
          field_simp
          ring]
    field_simp
    ring

/-- **The logarithm on the outer sheet.** -/
theorem doubleLog_outer (hp : |p| < ‖w‖ / 8) (hq : |q| < ‖w‖ / 8) (hw : 0 ≤ w.im) :
    doubleLog p q a b c (outerRoot p q w) =
      ((a + b - c : ℝ) : ℂ) * upperLog w + sheetCorrection (a + b - c) a b p q w := by
  have hz := le_norm_outerRoot hp hq
  have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith [abs_nonneg p] : (0 : ℝ) < ‖w‖)
  rw [doubleLog_eq a b c (outerRoot_im_nonneg hp hq hw) (by linarith [norm_nonneg w])
    (by linarith [norm_nonneg w]),
    sheetCorrection]
  have h := upperLog_mul hw hw0 (correction_re_pos hp hq).1
  rw [mul_div_cancel₀ _ hw0] at h
  rw [h]
  ring

/-- **The logarithm on the other sheet.** -/
theorem doubleLog_inner (hp : p < ‖w‖ / 8) (hq : q < ‖w‖ / 8) (hp₀ : 0 < p) (hq₀ : 0 < q)
    (hw : 0 ≤ w.im) :
    doubleLog p q a b c (-((p * q : ℝ) : ℂ) / outerRoot p q w) =
      ((a - c) * Real.log p + (b - c) * Real.log q : ℝ) + ((a - c) * π : ℝ) * I +
        c * upperLog w + sheetCorrection c b a p q w := by
  have hp' : |p| < ‖w‖ / 8 := by rwa [abs_of_pos hp₀]
  have hq' : |q| < ‖w‖ / 8 := by rwa [abs_of_pos hq₀]
  have hz := le_norm_outerRoot hp' hq'
  have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith : (0 : ℝ) < ‖w‖)
  rw [doubleLog_swap a b c hp₀ hq₀ (outerRoot_im_nonneg hp' hq' hw) (by linarith) (by linarith),
    sheetCorrection]
  have h := upperLog_mul hw hw0 (correction_re_pos hp' hq').1
  rw [mul_div_cancel₀ _ hw0] at h
  rw [h]
  ring

/-- The function of a holomorphic pair is holomorphic. -/
theorem differentiableAt_pairFunction {R : ℝ} (hη₁ : DifferentiableOn ℂ η₁ (ball 0 R))
    (hη₂ : DifferentiableOn ℂ η₂ (ball 0 R)) {z : ℂ} (hz : z ≠ 0)
    (hR : ‖doubleCover p q z‖ < R) : DifferentiableAt ℂ (pairFunction η₁ η₂ p q) z := by
  have hc : DifferentiableAt ℂ (doubleCover p q) z := (hasDerivAt_doubleCover hz).differentiableAt
  have hn : ball (0 : ℂ) R ∈ 𝓝 (doubleCover p q z) :=
    isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hR)
  have hd := ((differentiableOn_dslope (ball_mem_nhds (0 : ℂ)
    ((norm_nonneg _).trans_lt hR))).2 (hη₁.sub hη₂)).differentiableAt hn
  exact (((hη₁.differentiableAt hn).comp z hc).add ((hη₂.differentiableAt hn).comp z hc)
    |>.div_const 2).add (((hd.comp z hc).mul (differentiableAt_id.add
      ((differentiableAt_const _).div differentiableAt_id hz))).div_const 2)

/-- **Every function on the double cover over a disc is that of a pair**, real on the axis with
it. -/
theorem exists_pairFunction {G : ℂ → ℂ} {R : ℝ} (hp : 0 < p) (hq : 0 < q) (hR : 0 < R)
    (hG : DifferentiableOn ℂ G {z | z ≠ 0 ∧ ‖doubleCover p q z‖ < R})
    (hconj : ∀ z, z ≠ 0 → ‖doubleCover p q z‖ < R → G (conj z) = conj (G z)) :
    ∃ η₁ η₂ : ℂ → ℂ, DifferentiableOn ℂ η₁ (ball 0 R) ∧ DifferentiableOn ℂ η₂ (ball 0 R) ∧
      η₁ 0 = η₂ 0 ∧ (∀ x ∈ ball (0 : ℂ) R, η₁ (conj x) = conj (η₁ x) ∧ η₂ (conj x) = conj (η₂ x)) ∧
      ∀ z, z ≠ 0 → ‖doubleCover p q z‖ < R → G z = pairFunction η₁ η₂ p q z := by
  set Ω := {z : ℂ | z ≠ 0 ∧ ‖doubleCover p q z‖ < R}
  have hΩ : IsOpen Ω := isOpen_iff_mem_nhds.2 fun z hz => inter_mem (isOpen_ne.mem_nhds hz.1)
    ((hasDerivAt_doubleCover hz.1).continuousAt.norm.eventually_lt continuousAt_const hz.2)
  have hpq : ((p * q : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (mul_pos hp hq).ne'
  set D : ℂ → ℂ := fun x => (x + ((p - q : ℝ) : ℂ)) ^ 2 + ((4 * p * q : ℝ) : ℂ)
  -- roots
  have hroots : ∀ {x z z' : ℂ}, z * z' = -((p * q : ℝ) : ℂ) → z + z' = x + ((p - q : ℝ) : ℂ) →
      z ≠ 0 ∧ z' ≠ 0 ∧ doubleCover p q z = x ∧ doubleCover p q z' = x := by
    intro x z z' hm hs
    have h0 : z ≠ 0 := fun h => hpq (by simpa [h] using hm.symm)
    have h0' : z' ≠ 0 := fun h => hpq (by simpa [h] using hm.symm)
    refine ⟨h0, h0', ?_, ?_⟩
    · rw [doubleCover, sub_eq_iff_eq_add, eq_comm, ← eq_sub_iff_add_eq', eq_comm]
      field_simp
      push_cast at hs hm ⊢
      linear_combination z * hs - hm
    · rw [doubleCover, sub_eq_iff_eq_add, eq_comm, ← eq_sub_iff_add_eq', eq_comm]
      field_simp
      push_cast at hs hm ⊢
      linear_combination z' * hs - hm
  set sqr : ℂ → ℂ := fun x => x ^ (2⁻¹ : ℂ)
  have hsqr : ∀ x, sqr x ^ 2 = x := fun x => Complex.cpow_nat_inv_pow x two_ne_zero
  set zp : ℂ → ℂ := fun x => (x + ((p - q : ℝ) : ℂ) + sqr (D x)) / 2
  set zm : ℂ → ℂ := fun x => (x + ((p - q : ℝ) : ℂ) - sqr (D x)) / 2
  have hpair : ∀ x, zp x * zm x = -((p * q : ℝ) : ℂ) ∧ zp x + zm x = x + ((p - q : ℝ) : ℂ) := by
    refine fun x => ⟨?_, by simp only [zp, zm]; ring⟩
    have := hsqr (D x)
    simp only [zp, zm, D] at this ⊢
    push_cast at this ⊢
    linear_combination (-1 / 4 : ℂ) * this
  set sl : ℂ → ℂ → ℂ := fun z z' => if z = z' then deriv G z else (G z - G z') / (z - z')
  set f : ℂ → ℂ := fun x => (G (zp x) + G (zm x)) / 2
  set g : ℂ → ℂ := fun x => sl (zp x) (zm x)
  -- the two functions do not see the order of the roots
  have hswap : ∀ x z z', z * z' = -((p * q : ℝ) : ℂ) → z + z' = x + ((p - q : ℝ) : ℂ) →
      f x = (G z + G z') / 2 ∧ g x = sl z z' := by
    intro x z z' hm hs
    obtain ⟨e1, e2⟩ := hpair x
    have hz : (z - zp x) * (z - zm x) = 0 := by linear_combination z * (hs - e2) + e1 - hm
    rcases mul_eq_zero.1 hz with h | h
    · obtain rfl := sub_eq_zero.1 h
      obtain rfl : z' = zm x := by linear_combination hs - e2
      exact ⟨rfl, rfl⟩
    · obtain rfl := sub_eq_zero.1 h
      obtain rfl : z' = zp x := by linear_combination hs - e2
      refine ⟨by simp only [f]; ring, ?_⟩
      simp only [g, sl]
      split_ifs with h1 h2 h2
      · rw [h1]
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · rw [← neg_sub (G (zm x)), ← neg_sub (zm x), neg_div_neg_eq]
  have hmem : ∀ x ∈ ball (0 : ℂ) R, ∀ z z', z * z' = -((p * q : ℝ) : ℂ) →
      z + z' = x + ((p - q : ℝ) : ℂ) → z ∈ Ω ∧ z' ∈ Ω := fun x hx z z' hm hs => by
    obtain ⟨h1, h2, h3, h4⟩ := hroots hm hs
    exact ⟨⟨h1, by rw [h3]; exact mem_ball_zero_iff.1 hx⟩,
      ⟨h2, by rw [h4]; exact mem_ball_zero_iff.1 hx⟩⟩
  -- holomorphy where the roots are distinct
  have hdist : ∀ x₀ ∈ ball (0 : ℂ) R, D x₀ ≠ 0 →
      DifferentiableAt ℂ f x₀ ∧ DifferentiableAt ℂ g x₀ := by
    intro x₀ hx₀ hD₀
    set s : ℂ → ℂ := fun x => sqr (D x₀) * exp (log (D x / D x₀) / 2)
    have hs0 : sqr (D x₀) ≠ 0 := fun h => hD₀ (by rw [← hsqr (D x₀), h]; simp)
    have hDd : DifferentiableAt ℂ D x₀ := ((differentiableAt_id.add_const _).pow 2).add_const _
    have hsd : DifferentiableAt ℂ s x₀ :=
      (((hDd.div_const _).clog (by simp [hD₀, slitPlane])).div_const 2).cexp.const_mul _
    have hgood : ∀ᶠ x in 𝓝 x₀, D x ≠ 0 ∧ x ∈ ball (0 : ℂ) R ∧ s x ^ 2 = D x := by
      filter_upwards [hDd.continuousAt.eventually_ne hD₀, isOpen_ball.eventually_mem hx₀]
        with x hx hxR
      refine ⟨hx, hxR, ?_⟩
      rw [mul_pow, hsqr, ← Complex.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero,
        exp_log (div_ne_zero hx hD₀), mul_div_cancel₀ _ hD₀]
    set a₁ : ℂ → ℂ := fun x => (x + ((p - q : ℝ) : ℂ) + s x) / 2
    set a₂ : ℂ → ℂ := fun x => (x + ((p - q : ℝ) : ℂ) - s x) / 2
    have ha : ∀ x, s x ^ 2 = D x → a₁ x * a₂ x = -((p * q : ℝ) : ℂ) ∧
        a₁ x + a₂ x = x + ((p - q : ℝ) : ℂ) := fun x hx => by
      refine ⟨?_, by simp only [a₁, a₂]; ring⟩
      simp only [a₁, a₂, D] at hx ⊢
      push_cast at hx ⊢
      linear_combination (-1 / 4 : ℂ) * hx
    have hsx : s x₀ ^ 2 = D x₀ := (hgood.self_of_nhds).2.2
    obtain ⟨hm1, hm2⟩ := hmem x₀ hx₀ _ _ (ha x₀ hsx).1 (ha x₀ hsx).2
    have h1 : DifferentiableAt ℂ (fun x => G (a₁ x)) x₀ := (hG.differentiableAt
      (hΩ.mem_nhds hm1)).comp x₀ (((differentiableAt_id.add_const _).add hsd).div_const 2)
    have h2 : DifferentiableAt ℂ (fun x => G (a₂ x)) x₀ := (hG.differentiableAt
      (hΩ.mem_nhds hm2)).comp x₀ (((differentiableAt_id.add_const _).sub hsd).div_const 2)
    have hne : s x₀ ≠ 0 := fun h => hD₀ (by rw [← hsx, h]; simp)
    refine ⟨((h1.add h2).div_const 2).congr_of_eventuallyEq (hgood.mono fun x hx =>
      (hswap x _ _ (ha x hx.2.2).1 (ha x hx.2.2).2).1),
        ((h1.sub h2).div hsd hne).congr_of_eventuallyEq
      (hgood.mono fun x hx => ?_)⟩
    have hsne : s x ≠ 0 := fun h => hx.1 (by rw [← hx.2.2, h]; simp)
    rw [(hswap x _ _ (ha x hx.2.2).1 (ha x hx.2.2).2).2]
    have hdiff : a₁ x - a₂ x = s x := by simp only [a₁, a₂]; ring
    simp only [sl, if_neg (sub_ne_zero.1 (hdiff ▸ hsne)), hdiff, Pi.div_apply, Pi.sub_apply]
  -- continuity at the double roots
  have hcts : ∀ x₀ ∈ ball (0 : ℂ) R, D x₀ = 0 → ContinuousAt f x₀ ∧ ContinuousAt g x₀ := by
    intro x₀ hx₀ hD₀
    have hs0 : sqr (D x₀) = 0 := sq_eq_zero_iff.1 ((hsqr _).trans hD₀)
    have hsc : Tendsto (fun x => sqr (D x)) (𝓝 x₀) (𝓝 0) := by
      have hD : Tendsto (fun x => √‖D x‖) (𝓝 x₀) (𝓝 0) := by
        have h : ContinuousAt D x₀ := by fun_prop
        simpa [hD₀] using (h.norm.sqrt).tendsto
      refine squeeze_zero_norm (fun x => le_of_eq ?_) hD
      rw [← Real.sqrt_sq (norm_nonneg (sqr (D x))), ← norm_pow, hsqr]
    have hzz : zp x₀ = zm x₀ := by simp only [zp, zm, hs0, add_zero, sub_zero]
    have ht : Tendsto (fun x => (zp x, zm x)) (𝓝 x₀) (𝓝 (zp x₀, zp x₀)) := by
      have hlin : Tendsto (fun x : ℂ => x + ((p - q : ℝ) : ℂ)) (𝓝 x₀) (𝓝 _) :=
        (continuous_add_const _).tendsto x₀
      refine Tendsto.prodMk_nhds ?_ ?_
      · simpa [zp, hs0] using (hlin.add hsc).div_const 2
      · simpa [zp, zm, hs0] using (hlin.sub hsc).div_const 2
    have hmz := (hmem x₀ hx₀ _ _ (hpair x₀).1 (hpair x₀).2).1
    have hGa : AnalyticAt ℂ G (zp x₀) := hG.analyticAt (hΩ.mem_nhds hmz)
    have hsl : Tendsto (fun v : ℂ × ℂ => sl v.1 v.2) (𝓝 (zp x₀, zp x₀)) (𝓝 (deriv G (zp x₀))) := by
      have hd : Tendsto (fun v : ℂ × ℂ => deriv G v.1) (𝓝 (zp x₀, zp x₀)) (𝓝 (deriv G (zp x₀))) :=
        hGa.deriv.continuousAt.tendsto.comp (continuous_fst.tendsto _)
      have ho := hGa.hasStrictDerivAt.isLittleO
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.1 hd ε hε, ho.def (half_pos hε)] with v hv hv'
      simp only [sl]
      split_ifs with he
      · exact hv
      · simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at hv'
        have hn : 0 < ‖v.1 - v.2‖ := norm_pos_iff.2 (sub_ne_zero.2 he)
        rw [dist_eq, div_sub' (sub_ne_zero.2 he), norm_div, div_lt_iff₀ hn]
        calc ‖G v.1 - G v.2 - (v.1 - v.2) * deriv G (zp x₀)‖ ≤ ε / 2 * ‖v.1 - v.2‖ := hv'
          _ < ε * ‖v.1 - v.2‖ := by gcongr; linarith
    refine ⟨?_, ?_⟩
    · have h := ((hGa.continuousAt.tendsto.comp ((continuous_fst.tendsto _).comp ht)).add
        (hGa.continuousAt.tendsto.comp ((continuous_snd.tendsto _).comp ht))).div_const 2
      show Tendsto f (𝓝 x₀) (𝓝 _)
      simpa [f, hzz, Function.comp_def] using h
    · show Tendsto g (𝓝 x₀) (𝓝 _)
      simpa [g, sl, hzz, Function.comp_def] using hsl.comp ht
  have hfg : DifferentiableOn ℂ f (ball 0 R) ∧ DifferentiableOn ℂ g (ball 0 R) := by
    have key : ∀ x₀ ∈ ball (0 : ℂ) R, DifferentiableAt ℂ f x₀ ∧ DifferentiableAt ℂ g x₀ := by
      intro x₀ hx₀
      by_cases hD₀ : D x₀ = 0
      · have hev : ∀ᶠ x in 𝓝[≠] x₀, D x ≠ 0 ∧ x ∈ ball (0 : ℂ) R := by
          have hn0 : x₀ + ((p - q : ℝ) : ℂ) ≠ 0 := fun h => by
            simp only [D, h] at hD₀
            exact hpq (by push_cast at hD₀ ⊢; linear_combination hD₀ / 4)
          have hs2 : ∀ᶠ x in 𝓝 x₀, x + (x₀ + 2 * ((p - q : ℝ) : ℂ)) ≠ 0 :=
            ContinuousAt.eventually_ne (by fun_prop) fun h => hn0 (by linear_combination h / 2)
          filter_upwards [nhdsWithin_le_nhds (isOpen_ball.eventually_mem hx₀), self_mem_nhdsWithin,
            nhdsWithin_le_nhds hs2]
            with x hx hne hsum
          refine ⟨fun h => hsum ?_, hx⟩
          have : (x - x₀) * (x + (x₀ + 2 * ((p - q : ℝ) : ℂ))) = 0 := by
            simp only [D] at h hD₀
            linear_combination h - hD₀
          exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
        obtain ⟨hc1, hc2⟩ := hcts x₀ hx₀ hD₀
        exact ⟨(analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
            (hev.mono fun x hx => (hdist x hx.2 hx.1).1) hc1).differentiableAt,
          (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
            (hev.mono fun x hx => (hdist x hx.2 hx.1).2) hc2).differentiableAt⟩
      · exact hdist x₀ hx₀ hD₀
    exact ⟨fun x hx => (key x hx).1.differentiableWithinAt,
      fun x hx => (key x hx).2.differentiableWithinAt⟩
  have hreal : ∀ x ∈ ball (0 : ℂ) R, f (conj x) = conj (f x) ∧ g (conj x) = conj (g x) := by
    intro x hx
    obtain ⟨e1, e2⟩ := hpair x
    obtain ⟨h1, h2⟩ := hswap (conj x) (conj (zp x)) (conj (zm x))
      (by rw [← map_mul, e1, map_neg, conj_ofReal]) (by rw [← map_add, e2, map_add, conj_ofReal])
    obtain ⟨hm1, hm2⟩ := hmem x hx _ _ e1 e2
    refine ⟨?_, ?_⟩
    · rw [h1, hconj _ hm1.1 hm1.2, hconj _ hm2.1 hm2.2]
      simp [f, map_ofNat]
    · rw [h2]
      simp only [g, sl, (starRingEnd ℂ).injective.eq_iff]
      split_ifs with h
      · have hev : (fun z => conj (G (conj z))) =ᶠ[𝓝 (zp x)] G := by
          filter_upwards [hΩ.mem_nhds hm1] with z hz
          rw [hconj z hz.1 hz.2, conj_conj]
        have := hev.deriv_eq
        rw [show (fun z => conj (G (conj z))) = conj ∘ G ∘ conj from rfl, deriv_conj_conj] at this
        simp only [Function.comp_apply] at this
        rw [← conj_conj (deriv G (conj (zp x))), this]
      · simp [hconj _ hm1.1 hm1.2, hconj _ hm2.1 hm2.2, map_div₀]
  refine ⟨fun x => f x + x * g x / 2, fun x => f x - x * g x / 2,
    hfg.1.add ((differentiableOn_id.mul hfg.2).div_const 2),
    hfg.1.sub ((differentiableOn_id.mul hfg.2).div_const 2), by simp, fun x hx => ?_,
    fun z hz hzR => ?_⟩
  · obtain ⟨h1, h2⟩ := hreal x hx
    simp [h1, h2, map_div₀, map_ofNat]
  · set x := doubleCover p q z with hx
    have hprod : z * (-((p * q : ℝ) : ℂ) / z) = -((p * q : ℝ) : ℂ) := mul_div_cancel₀ _ hz
    have hsum : z + -((p * q : ℝ) : ℂ) / z = x + ((p - q : ℝ) : ℂ) := by
      simp only [x, doubleCover]
      push_cast
      ring
    obtain ⟨hf, hg⟩ := hswap x _ _ hprod hsum
    have hds : dslope (fun w => (f w + w * g w / 2) - (f w - w * g w / 2)) 0 x = g x := by
      have hfun : (fun w => (f w + w * g w / 2) - (f w - w * g w / 2)) = fun w =>
        (w - 0) • g w := by
        funext w; simp
      rw [hfun]
      rcases eq_or_ne x 0 with h0 | h0
      · rw [h0, dslope_same]
        have hg0 := (hfg.2.differentiableAt (ball_mem_nhds (0 : ℂ) hR)).hasDerivAt
        have := (((hasDerivAt_id (0 : ℂ)).sub_const 0).smul hg0).deriv
        simpa [Pi.smul_def', Pi.mul_def] using this
      · exact dslope_sub_smul_of_ne _ h0
    rw [pairFunction, ← hx, hds, show z + ((p * q : ℝ) : ℂ) / z =
      z - -((p * q : ℝ) : ℂ) / z by ring, hf, hg]
    simp only [sl]
    split_ifs with he
    · rw [← he, sub_self]
      ring
    · rw [div_mul_cancel₀ _ (sub_ne_zero.2 he)]
      ring

end BorderedFloer.Strips.East
