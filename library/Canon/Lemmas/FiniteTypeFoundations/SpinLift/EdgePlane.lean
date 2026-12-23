/-
The frames of the bases through an edge in the plane orthogonal to it.
-/
import Canon.Lemmas.FiniteTypeFoundations.SpinLift.Plane

/-!
# The plane of an edge

For bases with the same first two vectors the last two frame vectors lie in the orthogonal plane.
There the first is the direction of the third vector and the second is a quarter turn from it.

## Main results

* `FiniteTypeFoundations.SpinLift.exists_edgePlane`
* `FiniteTypeFoundations.SpinLift.IsEdgePlane.frame_two`, `IsEdgePlane.frame_three`
-/

noncomputable section

open Complex ComplexConjugate
open Hyperbolic.SiteCells

namespace FiniteTypeFoundations.SpinLift

/-- A plane orthogonal to two vectors that holds all vectors orthogonal to both. -/
structure IsEdgePlane (a b x₀ x₁ : Space) : Prop where
  isPlane : IsPlane a b
  coord_left : planeCoord a b x₀ = 0
  coord_right : planeCoord a b x₁ = 0
  eq_planeVec : ∀ x, polar x x₀ = 0 → polar x x₁ = 0 → x = planeVec a b (planeCoord a b x)

/-- The orthogonal plane of the first two vectors of a good basis, oriented by its frame. -/
theorem exists_edgePlane {v : Fin 4 → Space} (hv : IsGood v) :
    IsEdgePlane (frame v 2) (-frame v 3) (v 0) (v 1) ∧
      (conj (planeCoord (frame v 2) (-frame v 3) (v 2)) *
        planeCoord (frame v 2) (-frame v 3) (v 3)).im < 0 := by
  have hf := isAdapted_frame hv.linearIndependent hv.future
  have hi := hf.isFrame
  have h2 : eta 2 = -1 := if_neg (by decide)
  have h3 : eta 3 = -1 := if_neg (by decide)
  have p02 := hf.perp 0 2 (by decide)
  have p03 := hf.perp 0 3 (by decide)
  have p12 := hf.perp 1 2 (by decide)
  have p13 := hf.perp 1 3 (by decide)
  have p23 := hf.perp 2 3 (by decide)
  refine ⟨⟨⟨(hi.quad_eq 2).trans h2, ?_,
      by rw [map_neg, hi.polar_eq_zero 2 3 (by decide), neg_zero]⟩,
    ?_, ?_, fun x h0 h1 => ?_⟩, ?_⟩
  · rw [← neg_one_smul ℝ (frame v 3), quad_smul, hi.quad_eq, h3]
    norm_num
  · simp [planeCoord, polar_comm (v 0), p02, p03, Complex.ext_iff]
  · simp [planeCoord, polar_comm (v 1), p12, p13, Complex.ext_iff]
  · have hz := hf.polar_frame_eq_zero (x := x) (q := 2) fun i hi' => by
      rcases (show ∀ i : Fin 4, i < 2 → i = 0 ∨ i = 1 by decide) i hi' with rfl | rfl
      exacts [h0, h1]
    conv_lhs => rw [hi.eq_sum x]
    simp [Fin.sum_univ_four, hz 0 (by decide), hz 1 (by decide), h2, h3, planeVec, planeCoord,
      neg_div]
  · have q2 := hf.pos 2
    have q3 := hf.pos 3
    rw [h2] at q2
    rw [h3] at q3
    simp [planeCoord, polar_comm (v 2), polar_comm (v 3), p23]
    nlinarith

namespace IsEdgePlane

variable {a b x₀ x₁ : Space} (h : IsEdgePlane a b x₀ x₁) {v : Fin 4 → Space} (hv : IsGood v)
  (h0 : v 0 = x₀) (h1 : v 1 = x₁)
include h hv h0 h1

/-- **The third frame vector is the direction of the third vector.** -/
theorem frame_two : planeCoord a b (v 2) ≠ 0 ∧
    frame v 2 = planeVec a b (planeCoord a b (v 2) / ‖planeCoord a b (v 2)‖) := by
  have hf := isAdapted_frame hv.linearIndependent hv.future
  set z := planeCoord a b (frame v 2)
  set w := planeCoord a b (v 2)
  have hz : frame v 2 = planeVec a b z :=
    h.eq_planeVec _ (h0 ▸ hf.perp 0 2 (by decide)) (h1 ▸ hf.perp 1 2 (by decide))
  have hpair : ∀ y x, polar (planeVec a b y) x = -2 * (conj y * planeCoord a b x).re :=
      fun y x => by
    simp [planeVec, planeCoord, polar_comm a x, polar_comm b x]
    ring
  have hn : ‖z‖ = 1 := by
    have h2 := hf.isFrame.quad_eq 2
    rw [hz, h.isPlane.quad_planeVec, show eta 2 = -1 from if_neg (by decide)] at h2
    nlinarith [norm_nonneg z]
  have him : (conj z * w).im = 0 := by
    set J := planeVec a b (I * z)
    have hlow : ∀ i, i < 2 → polar J (frame v i) = 0 :=
      hf.polar_frame_eq_zero fun i hi => by
        rcases (show ∀ i : Fin 4, i < 2 → i = 0 ∨ i = 1 by decide) i hi with rfl | rfl
        · rw [h0, hpair, h.coord_left]
          simp
        · rw [h1, hpair, h.coord_right]
          simp
    have hJ : ∀ i, i < 3 → polar J (frame v i) = 0 := fun i hi => by
      rcases (show ∀ i : Fin 4, i < 3 → i < 2 ∨ i = 2 by decide) i hi with hi | rfl
      · exact hlow i hi
      · rw [hz, h.isPlane.polar_planeVec]
        simp
        ring
    have e : J = (eta 3 * polar J (frame v 3) / 2) • frame v 3 := by
      conv_lhs => rw [hf.isFrame.eq_sum J]
      simp [Fin.sum_univ_four, hJ 0 (by decide), hJ 1 (by decide), hJ 2 (by decide)]
    have hJ2 : polar J (v 2) = 0 := by
      rw [e, map_smul, LinearMap.smul_apply, hf.perp 2 3 (by decide), smul_zero]
    rw [hpair] at hJ2
    simp at hJ2 ⊢
    linarith
  have hpos : 0 < (conj z * w).re := by
    have := hf.pos 2
    rw [hz, hpair, show eta 2 = -1 from if_neg (by decide)] at this
    linarith
  have hw : w = ((conj z * w).re : ℂ) * z := by
    have e : conj z * w = ((conj z * w).re : ℂ) := Complex.ext rfl (by simpa using him)
    rw [← e, mul_assoc, mul_comm w, ← mul_assoc, mul_comm (conj z), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, hn]
    simp
  have hne : w ≠ 0 := fun e => by simp [e] at hpos
  refine ⟨hne, ?_⟩
  rw [hz]
  congr 1
  rw [eq_div_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hne)), hw, norm_mul, hn, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, ← hw, mul_comm]
  exact hw.symm

/-- **The last frame vector is a quarter turn from the third**, against the sense of the turn from
the fourth vector to the third. -/
theorem frame_three (hneg : (conj (planeCoord a b (v 2)) * planeCoord a b (v 3)).im < 0) :
    frame v 3 = planeVec a b (-I * (planeCoord a b (v 2) / ‖planeCoord a b (v 2)‖)) := by
  obtain ⟨hne, h2⟩ := h.frame_two hv h0 h1
  have hf := isAdapted_frame hv.linearIndependent hv.future
  set w := planeCoord a b (v 2)
  set z := w / (‖w‖ : ℂ) with hzdef
  set y := planeCoord a b (frame v 3)
  have hy : frame v 3 = planeVec a b y :=
    h.eq_planeVec _ (h0 ▸ hf.perp 0 3 (by decide)) (h1 ▸ hf.perp 1 3 (by decide))
  have hpair : ∀ u x, polar (planeVec a b u) x = -2 * (conj u * planeCoord a b x).re :=
      fun u x => by
    simp [planeVec, planeCoord, polar_comm a x, polar_comm b x]
    ring
  have hn : ‖y‖ = 1 := by
    have h3 := hf.isFrame.quad_eq 3
    rw [hy, h.isPlane.quad_planeVec, show eta 3 = -1 from if_neg (by decide)] at h3
    nlinarith [norm_nonneg y]
  have hre : (conj y * z).re = 0 := by
    have h23 := hf.isFrame.polar_eq_zero 3 2 (by decide)
    rw [h2, hy, h.isPlane.polar_planeVec] at h23
    linarith
  have hzn : ‖z‖ = 1 := by
    rw [hzdef, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      div_self (norm_ne_zero_iff.2 hne)]
  have hy' : y = -(((conj y * z).im : ℂ) * I) * z := by
    have e : conj y * z = ((conj y * z).im : ℂ) * I :=
      Complex.ext (by simpa using hre) (by simp)
    have e' := congrArg conj e
    simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal, Complex.conj_I, mul_neg] at e'
    rw [← e', mul_assoc, mul_comm (conj z), Complex.mul_conj, Complex.normSq_eq_norm_sq, hzn]
    simp
  set c := (conj y * z).im
  have hc2 : c * c = 1 := by
    have := congrArg (fun u : ℂ => ‖u‖) hy'
    simp [hn, hzn] at this
    nlinarith [abs_mul_abs_self c]
  have hcpos : 0 < c := by
    have h3 := hf.pos 3
    rw [hy, hpair, show eta 3 = -1 from if_neg (by decide), hy', map_mul, map_neg, map_mul,
      Complex.conj_ofReal, Complex.conj_I, hzdef, map_div₀, Complex.conj_ofReal] at h3
    have e : (-((c : ℂ) * -I) * (conj w / (‖w‖ : ℂ)) * planeCoord a b (v 3)).re =
        -(c * ((conj w * planeCoord a b (v 3)).im / ‖w‖)) := by
      simp [Complex.div_ofReal_re, Complex.div_ofReal_im]
      ring
    rw [e] at h3
    have hw := norm_pos_iff.2 hne
    by_contra hcn
    nlinarith [div_neg_of_neg_of_pos hneg hw]
  rw [hy]
  congr 1
  rw [hy', show c = 1 by nlinarith]
  simp

end IsEdgePlane

end FiniteTypeFoundations.SpinLift

end
