/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Diagram.StripTangle.BraidMoves
import Canon.Lemmas.Tangle.StrandLinking
import Canon.Lemmas.Tangle.Zigzag

/-!
# Straightening a strand as a motion

A strand that turns twice moves, without a cusp, to a strand that rises all the time.

## Main results

* `Diagram.StripTangle.picturesMove_zigzagRight`, `Diagram.StripTangle.picturesMove_zigzagLeft`: the
  moves.
-/

open FurtherTheory.CylinderValues (slabPicture)
open FurtherNotions.UndirectedTangle
open Set TangleB
open scoped ContDiff Topology

namespace Diagram.StripTangle

variable {a c m n : ℕ} {P : List (ℕ × (Bool ⊕ Bool) × ℕ)}

/-- The smooth transition does not stop before it has ended. -/
theorem smoothTransition_eq {x y : ℝ} (hxy : x ≤ y)
    (h : Real.smoothTransition x = Real.smoothTransition y) : x = y ∨ y ≤ 0 ∨ 1 ≤ x := by
  by_contra! H
  obtain ⟨h1, h2, h3⟩ := H
  have hx : 0 < x := not_le.1 fun hx =>
    (Real.smoothTransition.pos_of_pos h2).ne (h ▸ (Real.smoothTransition.zero_of_nonpos hx).symm)
  have hy : y < 1 := not_le.1 fun hy =>
    (Real.smoothTransition.lt_one_of_lt_one h3).ne
      (h.trans (Real.smoothTransition.one_of_one_le hy))
  exact (Real.smoothTransition_lt_of_lt hx.le hy.le (hxy.lt_of_ne h1)).ne h

/-- A zigzag moves to a strand that rises all the time. -/
theorem picturesMove_zigzag {w b d : ℝ} (ha : b ∈ Ioo 0 w) (hb : b + 2 * d ∈ Ioo 0 w) (hd : d ≠ 0)
    (h : Shows 1 1 P (zigzagStrand w b d ha hb hd true)) : PicturesMove 1 1 P [] := by
  let Z := Curve.zigzag b d
  let X : ℝ → ℝ := fun t => b + 2 * d * Real.smoothTransition (2 * t - 1 / 2)
  have hZ : ContDiff ℝ ∞ Z := Curve.zigzag_contDiff b d
  have hX : ContDiff ℝ ∞ X := contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (by fun_prop)))
  have hZd (t : ℝ) : HasDerivAt Z (deriv Z t) t := (hZ.differentiable (by simp) t).hasDerivAt
  let p : ℝ → Fin 1 → ℝ → ℝ × ℝ := fun s _ t =>
    ((1 - s) * (Z t).1 + s * X t, (1 - s) * (Z t).2.2 + s * (2 * t))
  have hp (i : Fin 1) : ContDiff ℝ ∞ fun q : ℝ × ℝ => p q.1 i q.2 :=
    (((contDiff_const.sub contDiff_fst).mul (hZ.fst.comp contDiff_snd)).add
      (contDiff_fst.mul (hX.comp contDiff_snd))).prodMk
        (((contDiff_const.sub contDiff_fst).mul (hZ.snd.snd.comp contDiff_snd)).add
          (contDiff_fst.mul (contDiff_const.mul contDiff_snd)))
  have hX0 {t : ℝ} (ht : t ≤ 1 / 4) : X t = b := by
    simp only [X]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]
  have hX1 {t : ℝ} (ht : 3 / 4 ≤ t) : X t = b + 2 * d := by
    simp only [X]
    rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (p s i) t ≠ 0 := by
    intro s hs i t ht h0
    have h1 : HasDerivAt (p s i) (deriv (p s i) t) t :=
      (((hp i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) t).hasDerivAt
    rw [h0] at h1
    have p1 : HasDerivAt (fun t => (p s i t).1) 0 t := h1.fst
    have p2 : HasDerivAt (fun t => (p s i t).2) 0 t := h1.snd
    have z1 : HasDerivAt (fun t => (Z t).1) (deriv Z t).1 t := (hZd t).fst
    have z2 : HasDerivAt (fun t => (Z t).2.1) (deriv Z t).2.1 t := (hZd t).snd.fst
    have z3 : HasDerivAt (fun t => (Z t).2.2) (deriv Z t).2.2 t := (hZd t).snd.snd
    rcases hs.1.eq_or_lt with rfl | hs0
    · exact Curve.zigzag_deriv_ne_zero b hd t (Prod.ext (z1.unique (by simpa [p] using p1))
        (Prod.ext (z2.unique (hasDerivAt_const t (0 : ℝ))) (z3.unique (by simpa [p] using p2))))
    have hh : HasDerivAt (fun t : ℝ => s * (2 * t)) (s * (2 * 1)) t :=
      ((hasDerivAt_id t).const_mul 2).const_mul s
    have key {c : ℝ} (hc : (fun t => (Z t).2.2) =ᶠ[𝓝 t] fun t => 4 * t - c) : False := by
      have e : HasDerivAt (fun t => (Z t).2.2) (4 * 1) t :=
        (((hasDerivAt_id t).const_mul 4).sub_const c).congr_of_eventuallyEq hc
      have := p2.unique ((e.const_mul (1 - s)).add hh)
      linarith [hs.2]
    rcases lt_or_ge t (1 / 3) with ht1 | ht1
    · refine key (c := 0) ?_
      filter_upwards [Iio_mem_nhds ht1] with u hu
      simp [Z, Curve.zigzag_of_le_third b d hu.le]
    rcases lt_or_ge (2 / 3) t with ht2 | ht2
    · refine key (c := 2) ?_
      filter_upwards [Ioi_mem_nhds ht2] with u hu
      simp [Z, Curve.zigzag_of_ge_two_thirds b d hu.le]
    obtain ⟨c, hc, e⟩ := Curve.exists_deriv_zigzag_fst b d t
    obtain ⟨k, hk, e'⟩ := Curve.exists_pos_hasDerivAt_smoothTransition (x := 2 * t - 1 / 2)
      (by linarith) (by linarith)
    have hin : HasDerivAt (fun t : ℝ => 2 * t - 1 / 2) (2 * 1) t :=
      ((hasDerivAt_id t).const_mul 2).sub_const _
    have := p1.unique ((e.const_mul (1 - s)).add
      ((((e'.comp t hin).const_mul (2 * d)).const_add b).const_mul s))
    have h2 : d * ((1 - s) * c + s * (4 * k)) = 0 := by linear_combination -this
    have h3 : 0 < (1 - s) * c + s * (4 * k) :=
      add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hs.2) hc) (by positivity)
    exact (mul_ne_zero hd h3.ne') h2
  have hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, InjOn (p s i) (Icc 0 1) := by
    intro s hs i t ht t' ht' h
    wlog htt : t ≤ t' generalizing t t'
    · exact (this ht' ht h.symm (le_of_not_ge htt)).symm
    have hx := congrArg Prod.fst h
    have hz := congrArg Prod.snd h
    rcases hs.1.eq_or_lt with rfl | hs0
    · exact Curve.zigzag_injective b hd t t' (Prod.ext (by simpa [p] using hx)
        (Prod.ext rfl (by simpa [p] using hz)))
    have m1 := Curve.smoothStep_monotone (show 4 * t - 1 ≤ 4 * t' - 1 by linarith)
    have m2 := Curve.smoothStep_monotone (show 4 * t - 2 ≤ 4 * t' - 2 by linarith)
    have m3 := Real.smoothTransition.monotone (show 2 * t - 1 / 2 ≤ 2 * t' - 1 / 2 by linarith)
    have key : d * ((1 - s) * (Curve.smoothStep (4 * t' - 1) - Curve.smoothStep (4 * t - 1) +
        (Curve.smoothStep (4 * t' - 2) - Curve.smoothStep (4 * t - 2))) + s * (2 *
          (Real.smoothTransition (2 * t' - 1 / 2) - Real.smoothTransition (2 * t - 1 / 2)))) =
        0 := by
      simp only [p, Z, X, Curve.zigzag] at hx
      linear_combination -hx
    have n1 := mul_nonneg (sub_nonneg.2 hs.2) (add_nonneg (sub_nonneg.2 m1) (sub_nonneg.2 m2))
    have e := le_antisymm m3 (sub_nonpos.1 (nonpos_of_mul_nonpos_right (by
      linarith [(mul_eq_zero.1 key).resolve_left hd]) (mul_pos hs0 two_pos)))
    have h4 : 0 < (1 - s) * 4 + s * 2 := by linarith [hs.2]
    rcases smoothTransition_eq (by linarith) e with h | h | h
    · linarith
    · have := hz
      simp only [p, Z, Curve.zigzag_of_le_third b d (show t ≤ 1 / 3 by linarith),
        Curve.zigzag_of_le_third b d (show t' ≤ 1 / 3 by linarith)] at this
      exact mul_left_cancel₀ h4.ne' (by linear_combination this)
    · have := hz
      simp only [p, Z, Curve.zigzag_of_ge_two_thirds b d (show 2 / 3 ≤ t by linarith),
        Curve.zigzag_of_ge_two_thirds b d (show 2 / 3 ≤ t' by linarith)] at this
      exact mul_left_cancel₀ h4.ne' (by linear_combination this)
  obtain ⟨S, hS, hm⟩ := exists_movesIn_of_levels (k := 1) (w := w) (h := 2) (δ := 1 / 4)
    (ha.1.trans ha.2) two_pos (by norm_num) (by norm_num) hp hder hinj
    (x := fun e _ => if e then b + 2 * d else b) (z := fun e _ => if e then 2 else 0)
    (y := fun _ _ _ => 0) (e := fun _ => 0)
    (fun s hs _ t ht => ⟨convex_Ioo 0 w (Curve.zigzag_fst_mem ha.1 ha.2 hb.1 hb.2 t)
        (Curve.add_mul_mem_Ioo ha.1 ha.2 hb.1 hb.2 (Real.smoothTransition.nonneg _)
          (Real.smoothTransition.le_one _)) (sub_nonneg.2 hs.2) hs.1 (by ring),
      convex_Ioo 0 2 (Curve.zigzag_height_mem b d ht)
        (show 2 * t ∈ Ioo (0 : ℝ) 2 from ⟨by linarith [ht.1], by linarith [ht.2]⟩)
          (sub_nonneg.2 hs.2) hs.1 (by ring)⟩)
    (by simp)
    (fun s _ _ t ht => by
      have h3 : t ≤ 1 / 3 := ht.2.trans (by norm_num)
      simp only [p, Z, hX0 ht.2, Curve.zigzag_of_le_third b d h3, Bool.false_eq_true, if_false]
      ring)
    (fun s _ _ t ht => by
      have h3 : 3 / 4 ≤ t := by linarith [ht.1]
      have h4 : 2 / 3 ≤ t := by linarith
      simp only [p, Z, hX1 h3, Curve.zigzag_of_ge_two_thirds b d h4, if_true]
      ring)
    (by simp [p, Z, Curve.zigzag_zero])
    (fun s _ _ => by
      simp only [p, Z, Curve.zigzag_one, if_true]
      ring)
    (fun _ _ => contDiff_const) (by simp) (by simp) (by simp)
    (fun _ _ i j hij => absurd (Subsingleton.elim i j) hij)
    (fun _ i j hij => absurd (Subsingleton.elim i j) hij)
  have e : (S false).orientedCarrier = (zigzagStrand w b d ha hb hd true).orientedCarrier := by
    rw [orientedCarrier_of_one_arc, orientedCarrier_zigzagStrand]
    refine congrArg (curveRays · _) (funext fun t => ((hS false).2.2.2 0 t).trans ?_)
    simp [p, Z, Curve.zigzag]
  refine PicturesMove.of_movesIn (W := []) (hS false).2.2.1 ((hS true).1.trans (hS false).1.symm)
    ((hS true).2.1.trans (hS false).2.1.symm) ?_
    (h.congr (hS false).1.symm (hS false).2.1.symm e.symm) (isMorseWord_nil_of_alone _ ?_)
  · rw [(hS false).1, (hS false).2.1]
    exact hm
  · have key : ∀ j ∈ (S true).jets, j.2.2.2 ≠ 0 ∧ j.1.2.1 = 0 := by
      rintro j (⟨i, t, -, rfl⟩ | ⟨k, -⟩)
      · have e : (S true).arc i = fun t => (X t, 0, 2 * t) := funext fun t => by
          rw [(hS true).2.2.2]
          simp [p]
        have h1 : HasDerivAt ((S true).arc i) (deriv X t, 0, 2 * 1) t := by
          rw [e]
          exact (hX.differentiable (by simp) t).hasDerivAt.prodMk
            ((hasDerivAt_const t (0 : ℝ)).prodMk ((hasDerivAt_id t).const_mul 2))
        exact ⟨by simp [h1.deriv], by simp [e]⟩
      · exact k.elim0
    exact fun j hj => ⟨(key j hj).1, fun j' hj' hp =>
      eq_of_proj_eq_of_depth_eq hp ((key j' hj').2.trans (key j hj).2.symm)⟩

/-- A strand that turns over a maximum and then over a minimum may be straightened. -/
theorem picturesMove_zigzagRight :
    PicturesMove 1 1 [(1, .inr true, 0), (0, .inr false, 1)] [] := by
  have hA := isTensor_tensor (cap true) (strands [false]) rfl
  have hB := isTensor_tensor (strands [false]) (cup true) rfl
  have sA := (shows_cap true).isTensor_left hA (shows_strands [false])
  have sB := (shows_strands [false]).isTensor_right hB (shows_cup true)
  exact picturesMove_zigzag _ _ _ (sA.isProduct (isProduct_zigzagRight true hA hB) sB)

/-- A strand that turns over a maximum to its left and then over a minimum may be straightened. -/
theorem picturesMove_zigzagLeft :
    PicturesMove 1 1 [(0, .inr true, 1), (1, .inr false, 0)] [] := by
  have hA := isTensor_tensor (strands [false]) (cap false) rfl
  have hB := isTensor_tensor (cup false) (strands [false]) rfl
  have sA := (shows_strands [false]).isTensor_right hA (shows_cap false)
  have sB := (shows_cup false).isTensor_left hB (shows_strands [false])
  exact picturesMove_zigzag _ _ _ (sA.isProduct (isProduct_zigzagLeft true hA hB) sB)

end Diagram.StripTangle
