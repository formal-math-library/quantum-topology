/-
Properties of a smooth placement of a cube beside a seam.
-/
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.PlacedTangle
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.SeamPlacement

/-!
# Placements of tubes beside a seam

A placement of a cube for a set of points is a horizontal homeomorphism onto a part of the cube
with the prescribed values on the boundary, which is smooth on that set.  For the tubes around a
framed tangle there is one onto either side of the seam of a sum.

## Main results

* `FiniteTypeFoundations.exists_isPlacement_left`, `exists_isPlacement_right`.
* `FiniteTypeFoundations.IsPlacement.exists_eq`: the image of the cube.
-/

open Set
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations

variable {g f h k c : ℕ}

/-- `H` carries the cube horizontally onto the part of the cube between `σ (-1) z` and `σ 1 z`,
by `σ` on the boundary and by the smooth map `φ` on the set `C`. -/
structure IsPlacement (σ : ℝ → ℝ → ℝ) (C : Set Space) (φ : ℝ × ℝ → ℝ) (H : Space → Space) :
    Prop where
  /-- The map of the set is smooth. -/
  contDiff : ContDiff ℝ ∞ φ
  /-- It increases in the first coordinate. -/
  deriv_pos : ∀ x, ∀ z ∈ Icc (-1 : ℝ) 1, 0 < deriv (fun t => φ (t, z)) x
  /-- The homeomorphism is continuous. -/
  continuous : Continuous H
  /-- It is horizontal. -/
  coord : ∀ q, H q 1 = q 1 ∧ H q 2 = q 2
  /-- It increases in the first coordinate. -/
  strictMono : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, StrictMono fun x => H !₂[x, y, z] 0
  /-- The values on the boundary. -/
  boundary : ∀ q, |q 0| = 1 ∨ |q 1| = 1 ∨ |q 2| = 1 → |q 2| ≤ 1 → H q 0 = σ (q 0) (q 2)
  /-- The values on the set. -/
  agree : ∀ q ∈ C, H q 0 = φ (q 0, q 2)

namespace IsPlacement

variable {σ : ℝ → ℝ → ℝ} {C : Set Space} {φ : ℝ × ℝ → ℝ} {H : Space → Space}
  (P : IsPlacement σ C φ H)
include P

theorem eq_horizontalMap {q : Space} (hq : q ∈ C) : H q = horizontalMap φ q :=
  space_ext (P.agree q hq) (P.coord q).1 (P.coord q).2

theorem injOn : InjOn H standardCube := fun p hp q hq e => by
  have e1 : p 1 = q 1 := (P.coord p).1.symm.trans ((congrArg (fun r : Space => r 1) e).trans
    (P.coord q).1)
  have e2 : p 2 = q 2 := (P.coord p).2.symm.trans ((congrArg (fun r : Space => r 2) e).trans
    (P.coord q).2)
  refine space_ext ((P.strictMono _ (abs_le.1 hp.2.1) _ (abs_le.1 hp.2.2)).injective ?_) e1 e2
  show H !₂[p 0, p 1, p 2] 0 = H !₂[q 0, p 1, p 2] 0
  rw [space_eta, e1, e2, space_eta, e]

/-- Where a point goes in the first coordinate. -/
theorem bounds {q : Space} (hq : q ∈ standardCube) :
    (σ (-1) (q 2) ≤ H q 0 ∧ H q 0 ≤ σ 1 (q 2)) ∧
      (-1 < q 0 → σ (-1) (q 2) < H q 0) ∧ (q 0 < 1 → H q 0 < σ 1 (q 2)) := by
  have hm := P.strictMono _ (abs_le.1 hq.2.1) _ (abs_le.1 hq.2.2)
  have h0 : H !₂[-1, q 1, q 2] 0 = σ (-1) (q 2) :=
    P.boundary !₂[-1, q 1, q 2] (Or.inl (by simp)) hq.2.2
  have h1 : H !₂[1, q 1, q 2] 0 = σ 1 (q 2) :=
    P.boundary !₂[1, q 1, q 2] (Or.inl (by simp)) hq.2.2
  have he : H !₂[q 0, q 1, q 2] 0 = H q 0 := by rw [space_eta]
  refine ⟨⟨?_, ?_⟩, fun hx => ?_, fun hx => ?_⟩
  · rw [← h0, ← he]; exact hm.monotone (abs_le.1 hq.1).1
  · rw [← h1, ← he]; exact hm.monotone (abs_le.1 hq.1).2
  · rw [← h0, ← he]; exact hm hx
  · rw [← h1, ← he]; exact hm hx

/-- **The image of the cube.** -/
theorem exists_eq {q : Space} (hy : |q 1| ≤ 1) (hz : |q 2| ≤ 1) (h0 : σ (-1) (q 2) ≤ q 0)
    (h1 : q 0 ≤ σ 1 (q 2)) : ∃ p ∈ standardCube, H p = q := by
  have e0 : H !₂[-1, q 1, q 2] 0 = σ (-1) (q 2) :=
    P.boundary !₂[-1, q 1, q 2] (Or.inl (by simp)) hz
  have e1 : H !₂[1, q 1, q 2] 0 = σ 1 (q 2) :=
    P.boundary !₂[1, q 1, q 2] (Or.inl (by simp)) hz
  have hc : Continuous fun x => H !₂[x, q 1, q 2] 0 := by
    have := P.continuous
    fun_prop
  obtain ⟨x, hx, ex⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hc.continuousOn
    (show q 0 ∈ Icc _ _ from ⟨e0.trans_le h0, h1.trans_eq e1.symm⟩)
  exact ⟨!₂[x, q 1, q 2], ⟨abs_le.2 hx, hy, hz⟩,
    space_ext ex (P.coord _).1 (P.coord _).2⟩

/-- A framed curve through the set becomes a framed curve. -/
theorem placed_curve {γ v : ℝ → Space} (hγ : ContDiff ℝ ∞ γ) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (horizontalMap φ ∘ γ) ∧
      ContDiff ℝ ∞ (fun t => fderiv ℝ (horizontalMap φ) (γ t) (v t)) ∧
      ∀ t, |γ t 2| ≤ 1 → deriv γ t ≠ 0 → (∀ r : ℝ, v t ≠ r • deriv γ t) →
        deriv (horizontalMap φ ∘ γ) t ≠ 0 ∧
          ∀ r : ℝ, fderiv ℝ (horizontalMap φ) (γ t) (v t) ≠
            r • deriv (horizontalMap φ ∘ γ) t := by
  have hΦ := contDiff_horizontalMap P.contDiff
  refine ⟨hΦ.comp hγ, ((hΦ.fderiv_right le_rfl).comp hγ).clm_apply hv, fun t ht hd hn => ?_⟩
  have hinj := fderiv_horizontalMap_injective P.contDiff (q := γ t)
    (P.deriv_pos _ _ (abs_le.1 ht)).ne'
  rw [fderiv_comp_deriv t (hΦ.differentiable (by norm_num) _)
    (hγ.differentiable (by norm_num) _)]
  exact ⟨fun e => hd (hinj (e.trans (map_zero _).symm)),
    fun r e => hn r (hinj (e.trans (map_smul _ _ _).symm))⟩

end IsPlacement

/-- The closed tubes of radius two around arcs and circles. -/
def tubeSet (K : ArcIndex g f → ℝ × ℂ → Space) (J : Fin c → ℝ × ℂ → Space) : Set Space :=
  (⋃ a, K a '' (Icc 0 1 ×ˢ Metric.closedBall 0 2)) ∪
    ⋃ j, J j '' (Icc 0 1 ×ˢ Metric.closedBall 0 2)

variable {S : FramedTangleB (g + f) c} {K : ArcIndex g f → ℝ × ℂ → Space}
  {J : Fin c → ℝ × ℂ → Space}

theorem openCube_subset_standardCube : openCube ⊆ standardCube := fun _ h =>
  ⟨h.1.le, h.2.1.le, h.2.2.le⟩

/-- A tube is periodic. -/
theorem AreTubesOf.periodic (hT : AreTubesOf S K J) (j : Fin c) {w : ℂ} (hw : ‖w‖ ≤ 2) (t : ℝ) :
    J j (Int.fract t, w) = J j (t, w) := by
  have hp : Function.Periodic (fun s => J j (s, w)) 1 := fun s => (hT.2.2.2.2.1 j s w hw).2
  have h := hp.sub_int_mul_eq (x := t) ⌊t⌋
  rw [mul_one] at h
  exact h

theorem AreTubesOf.mem_tubeSet_arc (_hT : AreTubesOf S K J) (a : ArcIndex g f) {t : ℝ} {w : ℂ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hw : ‖w‖ ≤ 2) : K a (t, w) ∈ tubeSet K J :=
  Or.inl (mem_iUnion.2 ⟨a, (t, w), ⟨ht, mem_closedBall_zero_iff.2 hw⟩, rfl⟩)

theorem AreTubesOf.mem_tubeSet_circle (hT : AreTubesOf S K J) (j : Fin c) (t : ℝ) {w : ℂ}
    (hw : ‖w‖ ≤ 2) : J j (t, w) ∈ tubeSet K J :=
  Or.inr (mem_iUnion.2 ⟨j, (Int.fract t, w),
    ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, mem_closedBall_zero_iff.2 hw⟩,
    hT.periodic j hw t⟩)

theorem AreTubesOf.isCompact_tubeSet (hT : AreTubesOf S K J) : IsCompact (tubeSet K J) :=
  (isCompact_iUnion fun a => (isCompact_Icc.prod (isCompact_closedBall _ _)).image
    (hT.1 a).1.continuous).union
  (isCompact_iUnion fun j => (isCompact_Icc.prod (isCompact_closedBall _ _)).image
    (hT.2.1 j).1.continuous)

/-- The two summed coordinates of a point of a tube in a face lie near a foot. -/
theorem endPoint_stretched (a : ArcIndex g f) (b : Bool) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    |(endPoint a b w : Space) 0| < 1 ∧ |(endPoint a b w : Space) 1| < 1 ∧
      |(endPoint a b w : Space) 2| ≤ 1 ∧
      ((endPoint a b w : Space) 2 = 1 →
        7 / 12 ≤ ((g : ℝ) + 1) / 2 * ((endPoint a b w : Space) 0 + 1) ∧
          ((g : ℝ) + 1) / 2 * ((endPoint a b w : Space) 0 + 1) ≤ g + 5 / 12) ∧
      ((endPoint a b w : Space) 2 = -1 →
        7 / 12 ≤ ((f : ℝ) + 1) / 2 * ((endPoint a b w : Space) 0 + 1) ∧
          ((f : ℝ) + 1) / 2 * ((endPoint a b w : Space) 0 + 1) ≤ f + 5 / 12) := by
  have hi := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
  have hr := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  have key : ∀ {n : ℕ} (j : Fin n) (top l : Bool),
      |(footFacePoint top j l w : Space) 0| < 1 ∧ |(footFacePoint top j l w : Space) 1| < 1 ∧
      (footFacePoint top j l w : Space) 2 = faceHeight top ∧
      7 / 12 ≤ ((n : ℝ) + 1) / 2 * ((footFacePoint top j l w : Space) 0 + 1) ∧
      ((n : ℝ) + 1) / 2 * ((footFacePoint top j l w : Space) 0 + 1) ≤ n + 5 / 12 := by
    intro n j top l
    rw [coe_footFacePoint top j l hw]
    have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
    have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    have hX : -(5 / 12) ≤ (if l then -1 else 1) * (1 / 4 + w.im / 12) ∧
        (if l then -1 else 1) * (1 / 4 + w.im / 12) ≤ 5 / 12 := by
      cases l <;> simp <;> constructor <;> linarith [hi.1, hi.2]
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    have e : ∀ X : ℝ, ((n : ℝ) + 1) / 2 *
        (handlePoint j X (-(w.re / 12)) (faceHeight top) 0 + 1) = (j : ℕ) + 1 + X := fun X => by
      simp [handlePoint]; field_simp
    refine ⟨abs_zero_lt_one (i := j) ?_, ?_, by simp [handlePoint], ?_, ?_⟩
    · rw [handleCoord_handlePoint, sub_self, add_zero, abs_lt]
      constructor <;> linarith [hX.1, hX.2]
    · show |-(w.re / 12)| < 1
      rw [abs_lt]; constructor <;> linarith [hr.1, hr.2]
    · rw [e]; linarith [hX.1]
    · rw [e]; linarith [hX.2]
  rcases a with j | j
  · rw [endPoint_inl]
    obtain ⟨h0, h1, h2, h3⟩ := key j true (!b)
    refine ⟨h0, h1, by rw [h2]; simp [faceHeight], fun _ => h3, fun e => ?_⟩
    rw [h2] at e; norm_num [faceHeight] at e
  · rw [endPoint_inr]
    obtain ⟨h0, h1, h2, h3⟩ := key j false b
    refine ⟨h0, h1, by rw [h2]; simp [faceHeight], fun e => ?_, fun _ => h3⟩
    rw [h2] at e; norm_num [faceHeight] at e

/-- The tubes meet the boundary only near the feet. -/
theorem AreTubesOf.tubeSet_stretched (hT : AreTubesOf S K J) {q : Space} (hq : q ∈ tubeSet K J) :
    |q 0| < 1 ∧ |q 1| < 1 ∧ |q 2| ≤ 1 ∧
      (q 2 = 1 → 7 / 12 ≤ ((g : ℝ) + 1) / 2 * (q 0 + 1) ∧
        ((g : ℝ) + 1) / 2 * (q 0 + 1) ≤ g + 5 / 12) ∧
      (q 2 = -1 → 7 / 12 ≤ ((f : ℝ) + 1) / 2 * (q 0 + 1) ∧
        ((f : ℝ) + 1) / 2 * (q 0 + 1) ≤ f + 5 / 12) := by
  have hin : ∀ {p : Space}, p ∈ openCube → |p 0| < 1 ∧ |p 1| < 1 ∧ |p 2| ≤ 1 ∧
      (p 2 = 1 → 7 / 12 ≤ ((g : ℝ) + 1) / 2 * (p 0 + 1) ∧
        ((g : ℝ) + 1) / 2 * (p 0 + 1) ≤ g + 5 / 12) ∧
      (p 2 = -1 → 7 / 12 ≤ ((f : ℝ) + 1) / 2 * (p 0 + 1) ∧
        ((f : ℝ) + 1) / 2 * (p 0 + 1) ≤ f + 5 / 12) := fun {p} hp => by
    refine ⟨hp.1, hp.2.1, hp.2.2.le, fun e => ?_, fun e => ?_⟩ <;>
      exact absurd hp.2.2 (by rw [e]; norm_num)
  rcases hq with hq | hq <;> obtain ⟨a, ⟨t, w⟩, ⟨ht, hw⟩, rfl⟩ := mem_iUnion.1 hq
  · have hw' : ‖w‖ ≤ 2 := mem_closedBall_zero_iff.1 hw
    rcases ht.1.eq_or_lt with h0 | h0
    · obtain rfl : t = 0 := h0.symm
      rw [(hT.2.2.1 a w hw').1]; exact endPoint_stretched a false hw'
    rcases ht.2.eq_or_lt with h1 | h1
    · obtain rfl : t = 1 := h1
      rw [(hT.2.2.1 a w hw').2]; exact endPoint_stretched a true hw'
    exact hin (hT.2.2.2.1 a t ⟨h0, h1⟩ w hw')
  · exact hin (hT.2.2.2.2.1 a t w (mem_closedBall_zero_iff.1 hw)).1

/-- **The tubes fit left of the seam.** -/
theorem exists_isPlacement_left (hT : AreTubesOf S K J) (h k : ℕ) :
    ∃ φ H, IsPlacement (sideLeftCoord g f h k) (tubeSet K J) φ H := by
  obtain ⟨φ, H, h1, h2, h3, h4, h5, h6, h7⟩ :=
    exists_leftPlacement g f h k hT.isCompact_tubeSet
      (fun q hq => let h := hT.tubeSet_stretched hq; ⟨h.1, h.2.1, h.2.2.1⟩)
      (fun q hq e => ((hT.tubeSet_stretched hq).2.2.2.1 e).2)
      (fun q hq e => ((hT.tubeSet_stretched hq).2.2.2.2 e).2)
  exact ⟨φ, H, h1, h2, h3, h4, h5, h6, h7⟩

/-- **The tubes fit right of the seam.** -/
theorem exists_isPlacement_right (hT : AreTubesOf S K J) (h k : ℕ) :
    ∃ φ H, IsPlacement (sideRightCoord h k g f) (tubeSet K J) φ H := by
  obtain ⟨φ, H, h1, h2, h3, h4, h5, h6, h7⟩ :=
    exists_rightPlacement h k g f hT.isCompact_tubeSet
      (fun q hq => let h := hT.tubeSet_stretched hq; ⟨h.1, h.2.1, h.2.2.1⟩)
      (fun q hq e => ((hT.tubeSet_stretched hq).2.2.2.1 e).1)
      (fun q hq e => ((hT.tubeSet_stretched hq).2.2.2.2 e).1)
  exact ⟨φ, H, h1, h2, h3, h4, h5, h6, h7⟩

end FiniteTypeFoundations

end
