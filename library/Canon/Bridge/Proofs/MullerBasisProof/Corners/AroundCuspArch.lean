/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MullerBasisProof.Bigon.Coordinates
import Canon.Bridge.Proofs.MullerBasisProof.Corners.AroundCusp
import Canon.Lemmas.Skein.MullerBasisProof.Corners.Recognition.Cusp

/-!
# Paths around the origin of a chart at a cusp

In a chart at the cusp which a boundary side leaves, every path of the half-plane without the
origin from the negative half of the axis to the positive one is around the cusp: it is
homotopic with fixed ends to a small half-circle with its ends slid along the two sides, the
half-plane without the origin being contractible.

## Main statements

* `Surface.IdealRealization.IsCuspCorner.isAroundCusp`: such paths are around the cusp.
-/

open scoped Manifold Topology unitInterval
open Set Skein Skein.MullerBasisProof

noncomputable section

namespace Surface.IdealRealization

open ClosurePattern

universe u v

variable {F : Type u} {E : Type v} {side : F → Fin 3 → E} [Finite F] [Nonempty F]
  [hs : Fact (SideLeTwo side)] {c : ℝ} {ψ : EuclideanHalfSpace 2 → IdealRealization side}

/-- A segment of the axis on one side of the origin. -/
private theorem exists_axisPath {u v : ℝ} (huv : 0 < u * v) :
    ∃ (p : puncturedHalfPlane) (p' : puncturedHalfPlane) (P : Path p p') (υ : ℝ → ℝ),
      p.1 = halfPlanePt 0 u ∧ p'.1 = halfPlanePt 0 v ∧ Continuous υ ∧
        (∀ t, 0 < u * υ t) ∧ ∀ t : ℝ, (P.extend t).1 = halfPlanePt 0 (υ t) := by
  have hu : u ≠ 0 := fun e => by simp [e] at huv
  set υ : ℝ → ℝ := fun t =>
    (1 - (projIcc 0 1 zero_le_one t : ℝ)) * u + projIcc 0 1 zero_le_one t * v with hυ
  have hυc : Continuous υ := by fun_prop
  have hpos : ∀ t, 0 < u * υ t := by
    intro t
    obtain ⟨h0, h1⟩ := (projIcc (0 : ℝ) 1 zero_le_one t).2
    simp only [hυ]
    rcases h1.eq_or_lt with e | e
    · rw [e]
      linarith
    · nlinarith [mul_pos (sub_pos.2 e) (mul_self_pos.2 hu), mul_nonneg h0 huv.le]
  have hne : ∀ t, halfPlanePt 0 (υ t) ≠ 0 := fun t =>
    halfPlanePt_zero_ne_zero fun e => by simpa [e] using hpos t
  refine ⟨⟨_, hne 0⟩, ⟨_, hne 1⟩, ⟨⟨fun t : I => ⟨_, hne t⟩,
    ((continuous_halfPlanePt.comp (continuous_const.prodMk hυc)).comp
      continuous_subtype_val).subtype_mk _⟩, rfl, rfl⟩, υ, by simp [hυ], by simp [hυ], hυc, hpos,
    fun t => ?_⟩
  change halfPlanePt 0 (υ (projIcc 0 1 zero_le_one t : ℝ)) = _
  simp only [hυ, projIcc_val]

/-- **Paths around the origin of a chart at a cusp are around the cusp.** -/
theorem IsCuspCorner.isAroundCusp {b : BoundarySide side}
    (hψ : IsCuspCorner b.1.1 b.1.2 c ψ) (hc : 0 < c) (hc' : c ≤ 1 / 16)
    (hsurj : ∀ e : E, ∃ f k, side f k = e) {z : ℝ → EuclideanHalfSpace 2}
    (hz : ContinuousOn z (Icc 0 1)) (hz0 : ∀ t ∈ Icc (0 : ℝ) 1, z t ≠ 0) {s s' : ℝ}
    (hs0 : 0 < s) (hs1 : 0 < s') (h0 : z 0 = halfPlanePt 0 (-s)) (h1 : z 1 = halfPlanePt 0 s')
    {g : ℝ → IdealRealization side} (hg : ∀ t ∈ Icc (0 : ℝ) 1, g t = ψ (z t)) :
    IsAroundCusp b g := by
  have := MullerBigon.contractibleSpace_puncturedHalfPlane
  obtain ⟨c₀, n, a, k, hfan, hb⟩ := exists_isBoundaryFan_first hs.out b
  obtain ⟨eb, ek⟩ := Prod.mk.inj hb
  rw [← eb, ← ek] at hψ
  set φ : puncturedHalfPlane → IdealRealization side := fun x => ψ x.1 with hφdef
  have hφ : Continuous φ :=
    (hψ.contMDiffOn hfan.first hc.le).continuousOn.comp_continuous continuous_subtype_val
      fun x => x.2
  -- the half-circle of radius `c / 2`
  have hr : 0 < c / 2 := by linarith
  have hr4 : c / 2 < 1 / 4 := by linarith
  set w : ℝ → ℂ := fun t => ((c / 2 : ℝ) : ℂ) *
    Complex.exp ((Real.pi * (projIcc 0 1 zero_le_one t : ℝ) - Real.pi / 2 : ℝ) * Complex.I) with hw
  have hwn : ∀ t, ‖w t‖ = c / 2 := fun t => by
    rw [hw, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
  have hw0 : ∀ t, 0 ≤ (w t).re := fun t => by
    obtain ⟨a0, a1⟩ := (projIcc (0 : ℝ) 1 zero_le_one t).2
    rw [hw, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    refine mul_nonneg hr.le (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩) <;>
      nlinarith [Real.pi_pos]
  have hwne : ∀ t, w t ≠ 0 := fun t e => hr.ne' (by rw [← hwn t, e, norm_zero])
  have hsne : ∀ t, squeezeInv c (w t) ≠ 0 := fun t =>
    mt (squeezeInv_eq_zero_iff hc (hw0 t) (hwn t).le).1 (hwne t)
  have hwc : Continuous w := by fun_prop
  let qM : Path (⟨squeezeInv c (w 0), hsne 0⟩ : puncturedHalfPlane)
      ⟨squeezeInv c (w 1), hsne 1⟩ :=
    ⟨⟨fun t : I => ⟨_, hsne t⟩,
      (((continuousOn_squeezeInv hc).comp_continuous hwc fun t => ⟨hw0 t, (hwn t).le⟩).comp
        continuous_subtype_val).subtype_mk _⟩, rfl, rfl⟩
  have hfM : IsFanPath side n a k (qM.map hφ).extend := by
    refine hfan.isFanPath_halfCircle hr hr4 fun t ht => ?_
    have e : (qM.map hφ).extend t = ψ (squeezeInv c (w t)) := by
      rw [Path.extend_apply _ ht]
      rfl
    rw [e]
    obtain ⟨m1, m2⟩ := chart_squeezeInv hψ hc (hw0 t) (hwn t).le (hwne t)
    refine ⟨m1, ?_⟩
    rw [m2, bCuspCentre_fan hfan]
    simp only [hw, projIcc_of_mem _ ht]
  -- its ends on the axis
  set s₀ := Real.tan (1 / 2) with hs₀
  have hs₀p : 0 < s₀ :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by norm_num) (by linarith [Real.pi_gt_three])
  have hq : c / 2 / c = 1 / 2 := by field_simp
  have hwM : ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ, Real.pi * t - Real.pi / 2 = θ → Real.cos θ = 0 →
      w t = ((c / 2 * Real.sin θ : ℝ) : ℂ) * Complex.I := by
    intro t ht θ e hcos
    simp only [hw, projIcc_of_mem _ ht, e]
    refine Complex.ext ?_ ?_
    · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, hcos, Complex.re_ofReal_mul,
        Complex.I_re, mul_zero, mul_zero]
    · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Complex.im_ofReal_mul,
        Complex.I_im, mul_one]
  have hwM0 : w 0 = ((-(c / 2) : ℝ) : ℂ) * Complex.I := by
    rw [hwM 0 (left_mem_Icc.2 zero_le_one) (-(Real.pi / 2)) (by ring) (by simp),
      Real.sin_neg, Real.sin_pi_div_two, mul_neg, mul_one]
  have hwM1 : w 1 = ((c / 2 : ℝ) : ℂ) * Complex.I := by
    rw [hwM 1 (right_mem_Icc.2 zero_le_one) (Real.pi / 2) (by ring) Real.cos_pi_div_two,
      Real.sin_pi_div_two, mul_one]
  have hM0 : squeezeInv c (w 0) = halfPlanePt 0 (-s₀) := by
    rw [hwM0, squeezeInv]
    simp [neg_div, hq, hs₀]
  have hM1 : squeezeInv c (w 1) = halfPlanePt 0 s₀ := by
    rw [hwM1, squeezeInv]
    simp [hq, hs₀]
  -- the two segments of the sides
  obtain ⟨A, A', qL, υ, hA, hA', hυc, hυ, hqL⟩ :=
    exists_axisPath (u := -s) (v := -s₀) (by nlinarith)
  obtain ⟨B', B, qR, τ, hB', hB, hτc, hτ, hqR⟩ :=
    exists_axisPath (u := s₀) (v := s') (mul_pos hs₀p hs1)
  obtain rfl : A' = ⟨squeezeInv c (w 0), hsne 0⟩ := Subtype.ext (hA'.trans hM0.symm)
  obtain rfl : B' = ⟨squeezeInv c (w 1), hsne 1⟩ := Subtype.ext (hB'.trans hM1.symm)
  have hA0 : A = ⟨z 0, hz0 0 (left_mem_Icc.2 zero_le_one)⟩ := Subtype.ext (hA.trans h0.symm)
  have hB0 : B = ⟨z 1, hz0 1 (right_mem_Icc.2 zero_le_one)⟩ := Subtype.ext (hB.trans h1.symm)
  subst hA0 hB0
  let Z : Path (⟨z 0, hz0 0 (left_mem_Icc.2 zero_le_one)⟩ : puncturedHalfPlane)
      ⟨z 1, hz0 1 (right_mem_Icc.2 zero_le_one)⟩ :=
    ⟨⟨fun t : I => ⟨z t, hz0 t t.2⟩,
      (hz.comp_continuous continuous_subtype_val fun t => t.2).subtype_mk _⟩, rfl, rfl⟩
  have hhom : (((qL.map hφ).trans (qM.map hφ)).trans (qR.map hφ)).Homotopic (Z.map hφ) := by
    rw [← Path.map_trans, ← Path.map_trans]
    exact (SimplyConnectedSpace.paths_homotopic ((qL.trans qM).trans qR) Z).map ⟨φ, hφ⟩
  -- the segment of the first side
  have hυs : ∀ t, υ t < 0 := fun t => by nlinarith [hυ t]
  have hυ' : ∀ t, 0 < -υ t := fun t => neg_pos.2 (hυs t)
  have hθ : ∀ {u : ℝ}, 0 < u → c * Real.arctan u ∈ Ioo (0 : ℝ) (1 / 4) := fun {u} hu =>
    ⟨mul_pos hc (Real.arctan_pos.2 hu),
      by nlinarith [Real.arctan_lt_pi_div_two u, Real.pi_le_four, Real.arctan_pos.2 hu]⟩
  let wL : ℝ → idealTriangle := fun t => ⟨sideAt (k 0) (c * Real.arctan (-υ t)),
    sideAt_mem _ (hθ (hυ' t)).1 (by linarith [(hθ (hυ' t)).2])⟩
  have hqLw : ∀ t ∈ Icc (0 : ℝ) 1, (qL.map hφ).extend t = mk side (a 0) (wL t) := by
    intro t ht
    obtain ⟨X, hX2, hX1, hX⟩ :=
      hψ.isSidePoint_neg hfan.first hc hc' hsurj (hυ' t)
    rw [neg_neg] at hX
    rw [Path.extend_apply _ ht]
    change ψ (qL ⟨t, ht⟩).1 = _
    rw [← Path.extend_apply qL ht, hqL t, ← hX]
    refine congrArg (mk side (a 0)) (Subtype.ext ?_)
    simp only [wL]
    rw [eq_sideAt X.2 hX2, hX1]
  have hwLc : ContinuousOn wL (Icc 0 1) :=
    (((continuous_sideAt _).comp (by fun_prop)).subtype_mk _).continuousOn
  -- the segment of the last side
  obtain ⟨f', k', hbk', hpos⟩ := hψ.exists_isSidePoint_pos hfan.first hc hc' hsurj
  have hlast : f' = a (n - 1) ∧ k' = k (n - 1) + 2 := by
    obtain ⟨X, hX2, -, hX⟩ := hpos s₀ hs₀p
    obtain ⟨-, he⟩ := cuspArc_ends hc hc' hfan hψ hr le_rfl
    have e : cuspArc ψ c (c / 2) 1 = ψ (halfPlanePt 0 s₀) := by
      rw [← hM1, hwM1, cuspArc]
      congr 2
      refine Complex.ext ?_ ?_ <;> simp
    rw [e, ← hX] at he
    obtain ⟨hf, hXs⟩ := eq_of_mk_eq_sidePt hfan.last
      ⟨by linarith, by linarith⟩ he
    refine ⟨hf, side_unique X.2 hX2 ?_⟩
    rw [hXs]
    exact sideAt_add_two _ _
  obtain ⟨rfl, rfl⟩ := hlast
  have hτ' : ∀ t, 0 < τ t := fun t => pos_of_mul_pos_right (hτ t) hs₀p.le
  let wR : ℝ → idealTriangle := fun t =>
    ⟨sideAt (k (n - 1) + 2) (1 - c * Real.arctan (τ t)),
      sideAt_mem _ (by linarith [(hθ (hτ' t)).2]) (by linarith [(hθ (hτ' t)).1])⟩
  have hqRw : ∀ t ∈ Icc (0 : ℝ) 1, (qR.map hφ).extend t = mk side (a (n - 1)) (wR t) := by
    intro t ht
    obtain ⟨X, hX2, hX1, hX⟩ := hpos (τ t) (hτ' t)
    rw [Path.extend_apply _ ht]
    change ψ (qR ⟨t, ht⟩).1 = _
    rw [← Path.extend_apply qR ht, hqR t, ← hX]
    refine congrArg (mk side (a (n - 1))) (Subtype.ext ?_)
    simp only [wR]
    rw [eq_sideAt X.2 hX2, hX1]
  have hwRc : ContinuousOn wR (Icc 0 1) :=
    (((continuous_sideAt _).comp (by fun_prop)).subtype_mk _).continuousOn
  have hfp : IsFanPath side n a k
      (((qL.map hφ).trans (qM.map hφ)).trans (qR.map hφ)).extend := by
    refine IsFanPath.trans_right hs.out
      (IsFanPath.trans_left hs.out hfM hfan.first hwLc (fun t _ => sideAt_add_two _ _) hqLw)
      hfan.last hwRc (fun t _ => ?_) hqRw
    rw [show k (n - 1) + 1 = k (n - 1) + 2 + 2 from (add_two_add_two _).symm]
    exact sideAt_add_two _ _
  exact ⟨c₀, n, a, k, _, _, (Z.map hφ).toContinuousMap, hfan, Prod.ext eb ek, hfp,
    fun t => (Path.extend_extends' _ t).symm, fun t => (hg t t.2).symm, hhom⟩

end Surface.IdealRealization
