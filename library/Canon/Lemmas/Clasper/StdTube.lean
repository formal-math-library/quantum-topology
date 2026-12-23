/-
The standard solid torus of the model of a graph clasper: injectivity, position in the chart
domains, the Borromean rings at a node, the clasp along an edge, and orientation.
-/
import Canon.Clasper.Graph
import Canon.Lemmas.Manifold.SmoothDomain
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The standard solid torus of a graph clasper

The solid tori around the components of the framed link associated with a graph clasper are the
images, under the star charts, of the standard solid torus `Clasper.stdTube` and of its rotations
to the three slots.  This file shows that the standard solid torus, taken with the radius `2`
of its disc coordinate (twice the radius that `Clasper.GraphClasper.IsSurgeryTube` prescribes),
is embedded and in good position:

* `Clasper.slotRot_injective`, `Clasper.contDiff_slotRot`, `Clasper.preservesAt_slotRot`: the
  rotations to the slots are smooth, injective and orientation preserving;
* `Clasper.exists_int_of_stdTube_eq`: the parametrisation is injective up to the period `2π`;
* `Clasper.stdTube_mem_leafDomain_of_norm_le_two`,
  `Clasper.slotRot_stdTube_mem_chartDomain_of_norm_le_two`: it lies in the chart domains;
* `Clasper.slotRot_stdTube_ne_of_ne`: the solid tori at the three slots of a node are pairwise
  disjoint (their cores form Borromean rings);
* `Clasper.stdTube_ne_stdFlip_stdTube`: the solid torus is disjoint from its image under either
  symmetry of the band (the two cores are clasped);
* `Clasper.contDiff_stdTube`, `Clasper.det_fderiv_stdTube`, `Clasper.preservesAt_stdTube`: the
  parametrisation is smooth, its Jacobian determinant is `(2 + Re w / 20) / 400`, and it
  preserves the orientation of `ℝ × ℂ`.

The last section constructs `Clasper.discCompress`, a smooth orientation-preserving embedding of
`ℂ` into the disc of radius `2` which is the identity on the closed unit disc.  Composed with it,
the standard solid torus becomes a parametrisation defined for all values of the disc
coordinate.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-! ### Trigonometric inequalities -/

/-- The value `3 s - 4 s ^ 3` (the sine of the triple angle) is at most `-1/2` when the cosine
of the angle shifted by a twelfth of a turn lies between `-3/5` and `-3/10`. -/
theorem sinThree_le_of_shift {c s r : ℝ} (e1 : c ^ 2 + s ^ 2 = 1) (hr : r ^ 2 = 3)
    (hlo : -(3 / 5) ≤ (r * c - s) / 2) (hhi : (r * c - s) / 2 ≤ -(3 / 10)) :
    3 * s - 4 * s ^ 3 ≤ -(1 / 2) := by
  have hid : 3 * s - 4 * s ^ 3 = 3 * ((r * c - s) / 2) - 4 * ((r * c - s) / 2) ^ 3 := by
    linear_combination (-(-3 * r * c + 9 * s) / 2) * e1 + ((r * c ^ 3 - 3 * c ^ 2 * s) / 2) * hr
  rw [hid]
  set X := (r * c - s) / 2
  have h1 : 0 ≤ X + 3 / 5 := by linarith
  have h2 : 0 ≤ -(3 / 10) - X := by linarith
  have h3 : 0 ≤ 18 / 5 - 4 * X := by linarith
  have h := mul_nonneg (mul_nonneg h1 h2) h3
  nlinarith [h]

/-- Two points `1 + ρ (c + i s)` and `1 + ρ' (c' + i s')` of circles about `1`, the first being
the second turned by a third of a turn about the origin (`r` stands for `√3`): the sine of the
triple angle of the first is at most `-1/2`. -/
theorem node_core {c s c' s' ρ ρ' r : ℝ} (e1 : c ^ 2 + s ^ 2 = 1) (e2 : c' ^ 2 + s' ^ 2 = 1)
    (hr : r ^ 2 = 3) (hr0 : 0 < r) (hρ : 19 / 10 ≤ ρ) (hρ2 : ρ ≤ 21 / 10) (hρ' : 19 / 10 ≤ ρ')
    (hρ2' : ρ' ≤ 21 / 10)
    (hR : 1 + ρ * c = -(1 + ρ' * c') / 2 - r / 2 * (ρ' * s'))
    (hI : ρ * s = r / 2 * (1 + ρ' * c') - ρ' * s' / 2) :
    3 * s - 4 * s ^ 3 ≤ -(1 / 2) := by
  have hA : 3 / 2 + ρ * c = -(ρ' * c') / 2 - r / 2 * (ρ' * s') := by linarith
  have hB : ρ * s - r / 2 = r / 2 * (ρ' * c') - ρ' * s' / 2 := by linarith
  have h1 : (3 / 2 + ρ * c) ^ 2 + (ρ * s - r / 2) ^ 2 = ρ' ^ 2 := by
    rw [hA, hB]
    linear_combination (ρ' ^ 2 * (1 + r ^ 2) / 4) * e2 + (ρ' ^ 2 / 4) * hr
  have D1 : ρ * (3 * c - r * s) = ρ' ^ 2 - ρ ^ 2 - 3 := by
    linear_combination h1 - ρ ^ 2 * e1 - (1 / 4) * hr
  have hr1 : (1732 : ℝ) / 1000 < r := by nlinarith
  have hr2 : r < (17321 : ℝ) / 10000 := by nlinarith
  have hρsq1 : (361 : ℝ) / 100 ≤ ρ ^ 2 := by nlinarith
  have hρsq2 : ρ ^ 2 ≤ (441 : ℝ) / 100 := by nlinarith
  have hρsq1' : (361 : ℝ) / 100 ≤ ρ' ^ 2 := by nlinarith
  have hρsq2' : ρ' ^ 2 ≤ (441 : ℝ) / 100 := by nlinarith
  have hrρ1 : (19 : ℝ) / 10 * (1732 / 1000) ≤ ρ * r := by nlinarith
  have hrρ2 : ρ * r ≤ (21 : ℝ) / 10 * (17321 / 10000) := by nlinarith
  have D2 : 2 * (ρ * r) * ((r * c - s) / 2) = ρ' ^ 2 - ρ ^ 2 - 3 := by
    linear_combination D1 + (ρ * c) * hr
  have hP : 0 < 2 * (ρ * r) := by positivity
  refine sinThree_le_of_shift e1 hr ?_ ?_
  · by_contra hcon
    have hlt : (r * c - s) / 2 < -(3 / 5) := not_le.1 hcon
    have h2 := mul_lt_mul_of_pos_left hlt hP
    rw [D2] at h2
    linarith
  · by_contra hcon
    have hlt : -(3 / 10) < (r * c - s) / 2 := not_le.1 hcon
    have h2 := mul_lt_mul_of_pos_left hlt hP
    rw [D2] at h2
    linarith

/-- In the situation of `Clasper.node_core`, the sine of the triple angle of the second point is
at least `1/2`. -/
theorem node_core' {c s c' s' ρ ρ' r : ℝ} (e1 : c ^ 2 + s ^ 2 = 1) (e2 : c' ^ 2 + s' ^ 2 = 1)
    (hr : r ^ 2 = 3) (hr0 : 0 < r) (hρ : 19 / 10 ≤ ρ) (hρ2 : ρ ≤ 21 / 10) (hρ' : 19 / 10 ≤ ρ')
    (hρ2' : ρ' ≤ 21 / 10)
    (hR : 1 + ρ * c = -(1 + ρ' * c') / 2 - r / 2 * (ρ' * s'))
    (hI : ρ * s = r / 2 * (1 + ρ' * c') - ρ' * s' / 2) :
    1 / 2 ≤ 3 * s' - 4 * s' ^ 3 := by
  have e1' : c ^ 2 + (-s) ^ 2 = 1 := by rw [neg_sq]; exact e1
  have e2' : c' ^ 2 + (-s') ^ 2 = 1 := by rw [neg_sq]; exact e2
  have hR' : 1 + ρ' * c' = -(1 + ρ * c) / 2 - r / 2 * (ρ * -s) := by
    linear_combination (1 / 2) * hR - (r / 2) * hI - ((1 + ρ' * c') / 4) * hr
  have hI' : ρ' * -s' = r / 2 * (1 + ρ * c) - ρ * -s / 2 := by
    linear_combination (-(r / 2)) * hR - (1 / 2) * hI + (ρ' * s' / 4) * hr
  have h := node_core e2' e1' hr hr0 hρ' hρ2' hρ hρ2 hR' hI'
  have h2 : 3 * -s' - 4 * (-s') ^ 3 = -(3 * s' - 4 * s' ^ 3) := by ring
  rw [h2] at h
  linarith

/-- The value `3 s - 4 s ^ 3` (the sine of the triple angle) is at least `1/2` when the sine is
positive and the cosine lies between `7/10` and `91/100`. -/
theorem half_le_sinThree {c s : ℝ} (e1 : c ^ 2 + s ^ 2 = 1) (hc1 : 7 / 10 ≤ c)
    (hc2 : c ≤ 91 / 100) (hs : 0 < s) : 1 / 2 ≤ 3 * s - 4 * s ^ 3 := by
  have hs2 : s ^ 2 ≤ 51 / 100 := by nlinarith
  have hs1 : (1719 : ℝ) / 10000 ≤ s ^ 2 := by nlinarith
  have h1 : 0 ≤ s - 41 / 100 := by
    by_contra hcon
    have : s < 41 / 100 := by linarith
    nlinarith
  have h2 : 0 ≤ 715 / 1000 - s := by
    by_contra hcon
    have : 715 / 1000 < s := by linarith
    nlinarith
  have h3 : 0 ≤ s + 1125 / 1000 := by linarith
  have h := mul_nonneg (mul_nonneg h1 h2) h3
  nlinarith [h]

/-- Two unit vectors `(c, s)` and `(c', s')` with `ρ (c, s) + ρ' (c', s') = (16/5, 0)`: the
cosine of the first lies between `7/10` and `91/100`. -/
theorem clasp_cos_mem {c s c' s' ρ ρ' : ℝ} (e1 : c ^ 2 + s ^ 2 = 1) (e2 : c' ^ 2 + s' ^ 2 = 1)
    (hρ : 19 / 10 ≤ ρ) (hρ2 : ρ ≤ 21 / 10) (hρ' : 19 / 10 ≤ ρ') (hρ2' : ρ' ≤ 21 / 10)
    (hR : ρ * c + ρ' * c' = 16 / 5) (hI : ρ * s + ρ' * s' = 0) :
    7 / 10 ≤ c ∧ c ≤ 91 / 100 := by
  have D : 32 / 5 * ρ * c = 256 / 25 + ρ ^ 2 - ρ' ^ 2 := by
    linear_combination ρ ^ 2 * e1 + (16 / 5 - ρ * c + ρ' * c') * hR + (ρ' * s' - ρ * s) * hI -
      ρ' ^ 2 * e2
  have hρsq1 : (361 : ℝ) / 100 ≤ ρ ^ 2 := by nlinarith
  have hρsq2 : ρ ^ 2 ≤ (441 : ℝ) / 100 := by nlinarith
  have hρsq1' : (361 : ℝ) / 100 ≤ ρ' ^ 2 := by nlinarith
  have hρsq2' : ρ' ^ 2 ≤ (441 : ℝ) / 100 := by nlinarith
  have hP : 0 < 32 / 5 * ρ := by positivity
  constructor
  · by_contra hcon
    have hlt : c < 7 / 10 := not_le.1 hcon
    have h2 := mul_lt_mul_of_pos_left hlt hP
    rw [D] at h2
    nlinarith
  · by_contra hcon
    have hlt : 91 / 100 < c := not_le.1 hcon
    have h2 := mul_lt_mul_of_pos_left hlt hP
    rw [D] at h2
    nlinarith

/-- Two unit vectors `(c, s)` and `(c', s')` with `ρ (c, s) + ρ' (c', s') = (16/5, 0)`: the
sines of their triple angles are at least `1/2` in absolute value and have opposite signs. -/
theorem clasp_core {c s c' s' ρ ρ' : ℝ} (e1 : c ^ 2 + s ^ 2 = 1) (e2 : c' ^ 2 + s' ^ 2 = 1)
    (hρ : 19 / 10 ≤ ρ) (hρ2 : ρ ≤ 21 / 10) (hρ' : 19 / 10 ≤ ρ') (hρ2' : ρ' ≤ 21 / 10)
    (hR : ρ * c + ρ' * c' = 16 / 5) (hI : ρ * s + ρ' * s' = 0) :
    (1 / 2 ≤ 3 * s - 4 * s ^ 3 ∧ 3 * s' - 4 * s' ^ 3 ≤ -(1 / 2)) ∨
      (3 * s - 4 * s ^ 3 ≤ -(1 / 2) ∧ 1 / 2 ≤ 3 * s' - 4 * s' ^ 3) := by
  obtain ⟨hc1, hc2⟩ := clasp_cos_mem e1 e2 hρ hρ2 hρ' hρ2' hR hI
  obtain ⟨hc1', hc2'⟩ := clasp_cos_mem e2 e1 hρ' hρ2' hρ hρ2 (by linarith) (by linarith)
  have e1' : c ^ 2 + (-s) ^ 2 = 1 := by rw [neg_sq]; exact e1
  have e2' : c' ^ 2 + (-s') ^ 2 = 1 := by rw [neg_sq]; exact e2
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0] at e1
    nlinarith
  have hρ0 : 0 < ρ := by linarith
  have hρ0' : 0 < ρ' := by linarith
  rcases lt_or_gt_of_ne hs0 with hs | hs
  · right
    have hs' : 0 < s' := by
      by_contra hcon
      have h1 : s' ≤ 0 := not_lt.1 hcon
      have h2 : ρ * s < 0 := mul_neg_of_pos_of_neg hρ0 hs
      have h3 : ρ' * s' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hρ0'.le h1
      linarith
    have h1 := half_le_sinThree e1' hc1 hc2 (by linarith)
    have h2 := half_le_sinThree e2 hc1' hc2' hs'
    constructor
    · have : 3 * -s - 4 * (-s) ^ 3 = -(3 * s - 4 * s ^ 3) := by ring
      rw [this] at h1
      linarith
    · exact h2
  · left
    have hs' : s' < 0 := by
      by_contra hcon
      have h1 : 0 ≤ s' := not_lt.1 hcon
      have h2 : 0 < ρ * s := mul_pos hρ0 hs
      have h3 : 0 ≤ ρ' * s' := mul_nonneg hρ0'.le h1
      linarith
    have h1 := half_le_sinThree e1 hc1 hc2 hs
    have h2 := half_le_sinThree e2' hc1' hc2' (by linarith)
    constructor
    · exact h1
    · have : 3 * -s' - 4 * (-s') ^ 3 = -(3 * s' - 4 * s' ^ 3) := by ring
      rw [this] at h2
      linarith

/-! ### The slots and the coordinates of the standard solid torus -/

/-- The directions of the three slots: `1`, `-1/2 + (√3/2) i` and `-1/2 - (√3/2) i`. -/
theorem slotDir_eq_cases (k : Fin 3) :
    slotDir k = ![1, ⟨-1 / 2, Real.sqrt 3 / 2⟩, ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩] k := by
  fin_cases k
  · simp [slotDir]
  · have h : (2 * Real.pi * ((1 : ℕ) : ℝ) / 3 : ℝ) = Real.pi - Real.pi / 3 := by push_cast; ring
    show slotDir 1 = ⟨-1 / 2, Real.sqrt 3 / 2⟩
    unfold slotDir
    rw [show ((1 : Fin 3) : ℕ) = 1 from rfl, h, Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    apply Complex.ext
    · simp
      ring
    · simp
  · have h : (2 * Real.pi * ((2 : ℕ) : ℝ) / 3 : ℝ) = Real.pi / 3 + Real.pi := by push_cast; ring
    show slotDir 2 = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩
    unfold slotDir
    rw [show ((2 : Fin 3) : ℕ) = 2 from rfl, h, Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_add_pi, Real.sin_add_pi,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    apply Complex.ext
    · simp
      ring
    · simp

/-- The directions of two distinct slots differ by a third of a turn, in one sense or in the
other. -/
theorem slotDir_eq_mul_of_ne {k k' : Fin 3} (h : k ≠ k') :
    slotDir k' = slotDir k * ⟨-1 / 2, Real.sqrt 3 / 2⟩ ∨
      slotDir k' = slotDir k * ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [slotDir_eq_cases k, slotDir_eq_cases k']
  fin_cases k <;> fin_cases k'
  · exact absurd rfl h
  · left
    simp
  · right
    simp
  · right
    apply Complex.ext
    · simp
      nlinarith
    · simp
      ring
  · exact absurd rfl h
  · left
    apply Complex.ext
    · simp
      nlinarith
    · simp
      ring
  · left
    apply Complex.ext
    · simp
      nlinarith
    · simp
      ring
  · right
    apply Complex.ext
    · simp
      nlinarith
    · simp
      ring
  · exact absurd rfl h

/-- The height and the two plane coordinates of a point of the standard solid torus. -/
theorem stdTube_coords (t : ℝ) (w : ℂ) :
    (stdTube (t, w)).1 = -(Real.sin (3 * t) / 4) - w.im / 20 ∧
      (stdTube (t, w)).2.re = 1 + (2 + w.re / 20) * Real.cos t ∧
      (stdTube (t, w)).2.im = (2 + w.re / 20) * Real.sin t := by
  unfold stdTube
  refine ⟨rfl, ?_, ?_⟩
  · simp [Complex.exp_ofReal_mul_I_re]
  · simp [Complex.exp_ofReal_mul_I_im]

/-- The radius `2 + Re w / 20` of the circle on which a point of the standard solid torus lies
is between `19/10` and `21/10` when `‖w‖ ≤ 2`, and its height differs from that of the core by
at most `1/10`. -/
theorem stdTube_radius_mem {w : ℂ} (hw : ‖w‖ ≤ 2) :
    19 / 10 ≤ 2 + w.re / 20 ∧ 2 + w.re / 20 ≤ 21 / 10 ∧ |w.im| ≤ 2 := by
  have hre : |w.re| ≤ 2 := (Complex.abs_re_le_norm w).trans hw
  have him : |w.im| ≤ 2 := (Complex.abs_im_le_norm w).trans hw
  rw [abs_le] at hre
  exact ⟨by linarith, by linarith, him⟩

/-! ### The rotations to the slots -/

/-- The rotation to a slot is injective. -/
theorem slotRot_injective (k : Fin 3) : Function.Injective (slotRot k) := by
  intro p q h
  have h1 : p.1 = q.1 := by
    have h' := congrArg Prod.fst h
    exact h'
  have h2 : slotDir k * p.2 = slotDir k * q.2 := by
    have h' := congrArg Prod.snd h
    exact h'
  exact Prod.ext h1 (mul_left_cancel₀ (Complex.exp_ne_zero _) h2)

/-- The rotation to a slot is smooth. -/
theorem contDiff_slotRot (k : Fin 3) : ContDiff ℝ ∞ (slotRot k) :=
  contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)

/-- The rotation to a slot preserves the standard orientation of `ℝ × ℂ`. -/
theorem preservesAt_slotRot (k : Fin 3) (p : ℝ × ℂ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (slotRot k) p := by
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  have h1 : HasFDerivAt (fun y : ℝ × ℂ => y.1) (ContinuousLinearMap.fst ℝ ℝ ℂ) p := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun y : ℝ × ℂ => y.2) (ContinuousLinearMap.snd ℝ ℝ ℂ) p := hasFDerivAt_snd
  have h : HasFDerivAt (slotRot k) _ p := h1.prodMk (h2.const_mul (slotDir k))
  have hk0 : slotDir k ≠ 0 := Complex.exp_ne_zero _
  have hpos := Complex.normSq_pos.2 hk0
  rw [Complex.normSq_apply] at hpos
  rw [h.fderiv, ContinuousLinearMap.det, Manifold3.det_eq_det_matrix, Matrix.det_fin_three]
  simp [Manifold3.realComplexBasis_repr_zero, Manifold3.realComplexBasis_repr_one,
    Manifold3.realComplexBasis_repr_two, Manifold3.realComplexBasis_zero,
    Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two]
  linarith

/-! ### Injectivity -/

/-- The parametrisation of the standard solid torus is injective up to the period `2π` of its
first variable, as long as the radius `2 + Re w / 20` is positive. -/
theorem exists_int_of_stdTube_eq {t t' : ℝ} {w w' : ℂ} (hw : -40 < w.re) (hw' : -40 < w'.re)
    (h : stdTube (t, w) = stdTube (t', w')) :
    w = w' ∧ ∃ m : ℤ, t' = t + m * (2 * Real.pi) := by
  have hρ : 0 < 2 + w.re / 20 := by linarith
  have hρ' : 0 < 2 + w'.re / 20 := by linarith
  have h1 : (stdTube (t, w)).1 = (stdTube (t', w')).1 := congrArg Prod.fst h
  have h2 : (stdTube (t, w)).2 = (stdTube (t', w')).2 := congrArg Prod.snd h
  simp only [stdTube] at h1 h2
  have h3 : ((2 + w.re / 20 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I) =
      ((2 + w'.re / 20 : ℝ) : ℂ) * Complex.exp ((t' : ℂ) * Complex.I) := add_left_cancel h2
  have h4 := congrArg norm h3
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one,
    mul_one, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hρ.le,
    Real.norm_of_nonneg hρ'.le] at h4
  rw [h4] at h3
  have hne : ((2 + w'.re / 20 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ'.ne'
  have h5 : Complex.exp ((t : ℂ) * Complex.I) = Complex.exp ((t' : ℂ) * Complex.I) :=
    mul_left_cancel₀ hne h3
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h5
  have h6 : t = t' + n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simpa using this
  have h7 : Real.sin (3 * t) = Real.sin (3 * t') := by
    have : 3 * t = 3 * t' + ((3 * n : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [h6]
      push_cast
      ring
    rw [this, Real.sin_add_int_mul_two_pi]
  refine ⟨Complex.ext (by linarith) ?_, -n, ?_⟩
  · rw [h7] at h1
    linarith
  · rw [h6]
    push_cast
    ring

/-! ### Position in the chart domains -/

/-- The standard solid torus with the disc coordinate `‖w‖ ≤ 2` lies in the chart domain of a
leaf, at distance more than `1/2` from the vertical axis. -/
theorem stdTube_mem_leafDomain_of_norm_le_two (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    stdTube (t, w) ∈ leafDomain ∧ 1 / 2 < ‖(stdTube (t, w)).2‖ := by
  obtain ⟨hρ1, hρ2, him⟩ := stdTube_radius_mem hw
  obtain ⟨a1, a2, a3⟩ := stdTube_coords t w
  rw [abs_le] at him
  have hcs : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := Real.sin_sq_add_cos_sq t
  have hs3 := Real.sin_le_one (3 * t)
  have hs3' := Real.neg_one_le_sin (3 * t)
  have hc1 : Real.cos t ≤ 1 := Real.cos_le_one t
  have hc2 : -1 ≤ Real.cos t := Real.neg_one_le_cos t
  have hs1 : Real.sin t ≤ 1 := Real.sin_le_one t
  have hs2 : -1 ≤ Real.sin t := Real.neg_one_le_sin t
  have hn : ‖(stdTube (t, w)).2‖ ^ 2 =
      1 + 2 * (2 + w.re / 20) * Real.cos t + (2 + w.re / 20) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, a2, a3]
    linear_combination (2 + w.re / 20) ^ 2 * hcs
  have h0 := norm_nonneg (stdTube (t, w)).2
  have hh : |(stdTube (t, w)).1| < 1 := by
    rw [a1, abs_lt]
    constructor <;> linarith
  have hlow : 1 / 2 < ‖(stdTube (t, w)).2‖ := by
    by_contra hcon
    have : ‖(stdTube (t, w)).2‖ ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith
  refine ⟨⟨?_, by linarith⟩, hlow⟩
  by_cases hpos : 0 < 1 + (2 + w.re / 20) * Real.cos t
  · right
    refine ⟨hh, ?_, ?_, ?_⟩
    · rw [a2]
      exact hpos
    · rw [a2]
      nlinarith
    · rw [a3, abs_lt]
      constructor <;> nlinarith
  · left
    refine ⟨hh, ?_⟩
    have : ‖(stdTube (t, w)).2‖ ^ 2 < 9 := by nlinarith
    nlinarith

/-- The standard solid torus with the disc coordinate `‖w‖ ≤ 2`, at the slot of a place, lies in
the chart domain of the constituent at that place. -/
theorem slotRot_stdTube_mem_chartDomain_of_norm_le_two {nl nd nn : ℕ}
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    slotRot (endSlot x) (stdTube (t, w)) ∈ chartDomain (endConstituent x) := by
  have h := (stdTube_mem_leafDomain_of_norm_le_two t hw).1
  have h0 : ∀ p : ℝ × ℂ, slotRot 0 p = p := fun p => by
    simp [slotRot, slotDir]
  rcases x with l | d | ⟨v, k⟩
  · show slotRot 0 _ ∈ leafDomain
    rw [h0]
    exact h
  · show slotRot 0 _ ∈ diskLeafDomain
    rw [h0]
    exact h.1
  · show slotRot k _ ∈ nodeDomain
    rcases h.1 with ⟨h1, h2⟩ | h'
    · left
      refine ⟨h1, ?_⟩
      show ‖slotDir k * _‖ < 3
      rw [norm_mul, slotDir, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact h2
    · right
      exact Set.mem_iUnion.2 ⟨k, Set.mem_image_of_mem _ h'⟩

/-! ### The Borromean rings at a node -/

/-- The standard solid tori with the disc coordinate `‖w‖ ≤ 2` at two distinct slots of a node
are disjoint. -/
theorem slotRot_stdTube_ne_of_ne {k k' : Fin 3} (h : k ≠ k') (t t' : ℝ) {w w' : ℂ}
    (hw : ‖w‖ ≤ 2) (hw' : ‖w'‖ ≤ 2) :
    slotRot k (stdTube (t, w)) ≠ slotRot k' (stdTube (t', w')) := by
  intro heq
  obtain ⟨hρ1, hρ2, him⟩ := stdTube_radius_mem hw
  obtain ⟨hρ1', hρ2', him'⟩ := stdTube_radius_mem hw'
  obtain ⟨a1, a2, a3⟩ := stdTube_coords t w
  obtain ⟨b1, b2, b3⟩ := stdTube_coords t' w'
  rw [abs_le] at him him'
  have hr : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have e1 : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  have e2 : Real.cos t' ^ 2 + Real.sin t' ^ 2 = 1 := Real.cos_sq_add_sin_sq t'
  have e1' : Real.cos t ^ 2 + (-Real.sin t) ^ 2 = 1 := by rw [neg_sq]; exact e1
  have e2' : Real.cos t' ^ 2 + (-Real.sin t') ^ 2 = 1 := by rw [neg_sq]; exact e2
  have hfst : (stdTube (t, w)).1 = (stdTube (t', w')).1 := by
    have h1 := congrArg Prod.fst heq
    exact h1
  have hsnd : slotDir k * (stdTube (t, w)).2 = slotDir k' * (stdTube (t', w')).2 := by
    have h2 := congrArg Prod.snd heq
    exact h2
  have hk0 : slotDir k ≠ 0 := Complex.exp_ne_zero _
  rw [a1, b1, Real.sin_three_mul, Real.sin_three_mul] at hfst
  rcases slotDir_eq_mul_of_ne h with hk | hk
  · rw [hk, mul_assoc] at hsnd
    have hz := mul_left_cancel₀ hk0 hsnd
    have hR := congrArg Complex.re hz
    have hI := congrArg Complex.im hz
    rw [Complex.mul_re, a2, b2, b3] at hR
    rw [Complex.mul_im, a3, b2, b3] at hI
    have h1 := node_core e1 e2 hr hr0 hρ1 hρ2 hρ1' hρ2' (by linarith) (by linarith)
    have h2 := node_core' e1 e2 hr hr0 hρ1 hρ2 hρ1' hρ2' (by linarith) (by linarith)
    linarith
  · rw [hk, mul_assoc] at hsnd
    have hz := mul_left_cancel₀ hk0 hsnd
    have hR := congrArg Complex.re hz
    have hI := congrArg Complex.im hz
    rw [Complex.mul_re, a2, b2, b3] at hR
    rw [Complex.mul_im, a3, b2, b3] at hI
    have h1 := node_core e1' e2' hr hr0 hρ1 hρ2 hρ1' hρ2' (by linarith) (by linarith)
    have h2 := node_core' e1' e2' hr hr0 hρ1 hρ2 hρ1' hρ2' (by linarith) (by linarith)
    have h3 : 3 * -Real.sin t - 4 * (-Real.sin t) ^ 3 =
        -(3 * Real.sin t - 4 * Real.sin t ^ 3) := by ring
    have h4 : 3 * -Real.sin t' - 4 * (-Real.sin t') ^ 3 =
        -(3 * Real.sin t' - 4 * Real.sin t' ^ 3) := by ring
    rw [h3] at h1
    rw [h4] at h2
    linarith

/-! ### The clasp along an edge -/

/-- The standard solid torus with the disc coordinate `‖w‖ ≤ 2` is disjoint from its image under
either symmetry of the band: the solid tori around the two knots of an edge are disjoint. -/
theorem stdTube_ne_stdFlip_stdTube (b : Bool) (t t' : ℝ) {w w' : ℂ} (hw : ‖w‖ ≤ 2)
    (hw' : ‖w'‖ ≤ 2) : stdTube (t, w) ≠ stdFlip b (stdTube (t', w')) := by
  intro heq
  obtain ⟨hρ1, hρ2, him⟩ := stdTube_radius_mem hw
  obtain ⟨hρ1', hρ2', him'⟩ := stdTube_radius_mem hw'
  obtain ⟨a1, a2, a3⟩ := stdTube_coords t w
  obtain ⟨b1, b2, b3⟩ := stdTube_coords t' w'
  rw [abs_le] at him him'
  have e1 : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
  have e2 : Real.cos t' ^ 2 + Real.sin t' ^ 2 = 1 := Real.cos_sq_add_sin_sq t'
  have e2' : Real.cos t' ^ 2 + (-Real.sin t') ^ 2 = 1 := by rw [neg_sq]; exact e2
  have h26 : (26 / 5 : ℂ) = ((26 / 5 : ℝ) : ℂ) := by
    push_cast
    rfl
  have hfst := congrArg Prod.fst heq
  have hR := congrArg (fun p : ℝ × ℂ => p.2.re) heq
  have hI := congrArg (fun p : ℝ × ℂ => p.2.im) heq
  cases b
  · simp only [stdFlip, Bool.false_eq_true, if_false, Complex.sub_re, Complex.sub_im, h26,
      Complex.ofReal_re, Complex.ofReal_im] at hfst hR hI
    rw [a1, b1, Real.sin_three_mul, Real.sin_three_mul] at hfst
    rw [a2, b2] at hR
    rw [a3, b3] at hI
    rcases clasp_core e1 e2 hρ1 hρ2 hρ1' hρ2' (by linarith) (by linarith) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · linarith
    · linarith
  · simp only [stdFlip, if_true, Complex.sub_re, Complex.sub_im, h26, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im] at hfst hR hI
    rw [a1, b1, Real.sin_three_mul, Real.sin_three_mul] at hfst
    rw [a2, b2] at hR
    rw [a3, b3] at hI
    rcases clasp_core e1 e2' hρ1 hρ2 hρ1' hρ2' (by linarith) (by linarith) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h4 : 3 * -Real.sin t' - 4 * (-Real.sin t') ^ 3 =
          -(3 * Real.sin t' - 4 * Real.sin t' ^ 3) := by ring
      rw [h4] at h2
      linarith
    · have h4 : 3 * -Real.sin t' - 4 * (-Real.sin t') ^ 3 =
          -(3 * Real.sin t' - 4 * Real.sin t' ^ 3) := by ring
      rw [h4] at h2
      linarith

/-! ### The differential -/

/-- The parametrisation of the standard solid torus is smooth. -/
theorem contDiff_stdTube : ContDiff ℝ ∞ stdTube := by
  unfold stdTube
  refine ContDiff.prodMk ?_ ?_
  · exact ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_fst)).div_const 4).neg.sub
      ((Complex.imCLM.contDiff.comp contDiff_snd).div_const 20)
  · refine contDiff_const.add (ContDiff.mul ?_ ?_)
    · exact Complex.ofRealCLM.contDiff.comp
        (contDiff_const.add ((Complex.reCLM.contDiff.comp contDiff_snd).div_const 20))
    · exact Complex.contDiff_exp.comp
        ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)

/-- The Jacobian determinant of the parametrisation of the standard solid torus at `(t, w)` is
`(2 + Re w / 20) / 400`. -/
theorem det_fderiv_stdTube (p : ℝ × ℂ) :
    (fderiv ℝ stdTube p).det = (2 + p.2.re / 20) / 400 := by
  have h1 : HasFDerivAt (fun y : ℝ × ℂ => y.1) (ContinuousLinearMap.fst ℝ ℝ ℂ) p := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun y : ℝ × ℂ => y.2) (ContinuousLinearMap.snd ℝ ℝ ℂ) p := hasFDerivAt_snd
  have hsin := ((h1.const_mul 3).sin.mul_const (4⁻¹ : ℝ)).neg
  have him := (Complex.imCLM.hasFDerivAt.comp p h2).mul_const (20⁻¹ : ℝ)
  have hre := ((Complex.reCLM.hasFDerivAt.comp p h2).mul_const (20⁻¹ : ℝ)).const_add 2
  have hρ := Complex.ofRealCLM.hasFDerivAt.comp p hre
  have hexp := ((Complex.ofRealCLM.hasFDerivAt.comp p h1).mul_const Complex.I).cexp
  have h := (hsin.sub him).prodMk ((hρ.mul hexp).const_add 1)
  have hst : HasFDerivAt stdTube _ p := h
  rw [hst.fderiv]
  have hcs : Real.sin p.1 ^ 2 + Real.cos p.1 ^ 2 = 1 := Real.sin_sq_add_cos_sq p.1
  rw [ContinuousLinearMap.det, Manifold3.det_eq_det_matrix, Matrix.det_fin_three]
  simp [Manifold3.realComplexBasis_repr_zero, Manifold3.realComplexBasis_repr_one,
    Manifold3.realComplexBasis_repr_two, Manifold3.realComplexBasis_zero,
    Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  linear_combination ((2 + p.2.re / 20) / 400) * hcs

/-- The parametrisation of the standard solid torus preserves the standard orientation of
`ℝ × ℂ` wherever the radius `2 + Re w / 20` is positive. -/
theorem preservesAt_stdTube {p : ℝ × ℂ} (hp : -40 < p.2.re) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      stdTube p := by
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  rw [det_fderiv_stdTube]
  have h : 0 < 2 + p.2.re / 20 := by linarith
  positivity

/-! ### Compressing the disc coordinate -/

/-- The profile of the compression of the disc coordinate: `x ↦ x / (1 + x e^{-1/x})` for
`x > 0`, and `x ↦ x` for `x ≤ 0`. -/
def compressProfile (x : ℝ) : ℝ := x / (1 + x * expNegInvGlue x)

/-- The denominator of the profile is at least `1`. -/
theorem one_le_compressProfile_den (x : ℝ) : 1 ≤ 1 + x * expNegInvGlue x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [expNegInvGlue.zero_of_nonpos hx]
    simp
  · have h := mul_nonneg hx.le (expNegInvGlue.nonneg x)
    linarith

/-- The profile is the identity on the nonpositive numbers. -/
theorem compressProfile_of_nonpos {x : ℝ} (hx : x ≤ 0) : compressProfile x = x := by
  simp [compressProfile, expNegInvGlue.zero_of_nonpos hx]

/-- The profile is positive on the positive numbers. -/
theorem compressProfile_pos {x : ℝ} (hx : 0 < x) : 0 < compressProfile x :=
  div_pos hx (by linarith [one_le_compressProfile_den x])

/-- The profile is bounded by `1`. -/
theorem compressProfile_le_one (x : ℝ) : compressProfile x ≤ 1 := by
  rcases le_or_gt x 0 with hx | hx
  · rw [compressProfile_of_nonpos hx]
    linarith
  · unfold compressProfile
    rw [div_le_one (by linarith [one_le_compressProfile_den x])]
    have hg : expNegInvGlue x = Real.exp (-x⁻¹) := by simp [expNegInvGlue, not_le.2 hx]
    have h1 := Real.add_one_le_exp (-x⁻¹)
    have h2 : x * (-x⁻¹ + 1) ≤ x * Real.exp (-x⁻¹) := mul_le_mul_of_nonneg_left h1 hx.le
    have h3 : x * (-x⁻¹ + 1) = x - 1 := by
      field_simp
      ring
    rw [hg]
    linarith

/-- The profile is strictly increasing. -/
theorem strictMono_compressProfile : StrictMono compressProfile := by
  intro x y hxy
  rcases le_or_gt y 0 with hy | hy
  · rw [compressProfile_of_nonpos hy, compressProfile_of_nonpos (hxy.le.trans hy)]
    exact hxy
  rcases le_or_gt x 0 with hx | hx
  · rw [compressProfile_of_nonpos hx]
    exact hx.trans_lt (compressProfile_pos hy)
  unfold compressProfile
  have hgx : expNegInvGlue x = Real.exp (-x⁻¹) := by simp [expNegInvGlue, not_le.2 hx]
  have hgy : expNegInvGlue y = Real.exp (-y⁻¹) := by simp [expNegInvGlue, not_le.2 hy]
  have hEx := Real.exp_pos (-x⁻¹)
  have hEy0 := Real.exp_pos (-y⁻¹)
  have hdx : 0 < 1 + x * Real.exp (-x⁻¹) := by positivity
  have hdy : 0 < 1 + y * Real.exp (-y⁻¹) := by positivity
  rw [hgx, hgy, div_lt_div_iff₀ hdx hdy]
  have hd : 0 < x⁻¹ - y⁻¹ := by
    have h := inv_strictAnti₀ hx hxy
    linarith
  have hEy : Real.exp (-y⁻¹) < 1 := by
    rw [Real.exp_lt_one_iff]
    have h := inv_pos.2 hy
    linarith
  have hsplit : Real.exp (-x⁻¹) = Real.exp (-y⁻¹) * Real.exp (-(x⁻¹ - y⁻¹)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h1 := Real.add_one_le_exp (-(x⁻¹ - y⁻¹))
  have h2a : Real.exp (-y⁻¹) * (1 - Real.exp (-(x⁻¹ - y⁻¹))) ≤
      Real.exp (-y⁻¹) * (x⁻¹ - y⁻¹) := mul_le_mul_of_nonneg_left (by linarith) hEy0.le
  have h2b : Real.exp (-y⁻¹) * (x⁻¹ - y⁻¹) < 1 * (x⁻¹ - y⁻¹) := mul_lt_mul_of_pos_right hEy hd
  have h2 : Real.exp (-y⁻¹) - Real.exp (-x⁻¹) < x⁻¹ - y⁻¹ := by
    rw [hsplit]
    linarith
  have h3 : x * y * (x⁻¹ - y⁻¹) = y - x := by
    field_simp
  have h4 := mul_lt_mul_of_pos_left h2 (mul_pos hx hy)
  rw [h3] at h4
  linarith

/-- The profile is smooth. -/
theorem contDiff_compressProfile : ContDiff ℝ ∞ compressProfile := by
  unfold compressProfile
  refine contDiff_id.div (contDiff_const.add (contDiff_id.mul expNegInvGlue.contDiff))
    fun x => ?_
  have h := one_le_compressProfile_den x
  exact (by linarith : (0 : ℝ) < 1 + x * expNegInvGlue x).ne'

/-- The derivative of the profile. -/
theorem hasDerivAt_compressProfile (x : ℝ) :
    HasDerivAt compressProfile ((1 - expNegInvGlue x) / (1 + x * expNegInvGlue x) ^ 2) x := by
  have hg : HasDerivAt expNegInvGlue (x⁻¹ ^ 2 * expNegInvGlue x) x := by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x
  have hden := one_le_compressProfile_den x
  have hne : (1 : ℝ) + x * expNegInvGlue x ≠ 0 :=
    (by linarith : (0 : ℝ) < 1 + x * expNegInvGlue x).ne'
  have h := (hasDerivAt_id x).div (((hasDerivAt_id x).mul hg).const_add 1) hne
  have h' : HasDerivAt compressProfile _ x := h
  refine h'.congr_deriv ?_
  simp only [Pi.mul_apply, id]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · congr 1
    field_simp
    ring

/-- The derivative of the profile is positive. -/
theorem compressProfile_deriv_pos (x : ℝ) :
    0 < (1 - expNegInvGlue x) / (1 + x * expNegInvGlue x) ^ 2 := by
  have hden := one_le_compressProfile_den x
  have hlt : expNegInvGlue x < 1 := by
    rcases le_or_gt x 0 with hx | hx
    · rw [expNegInvGlue.zero_of_nonpos hx]
      exact zero_lt_one
    · have hg : expNegInvGlue x = Real.exp (-x⁻¹) := by simp [expNegInvGlue, not_le.2 hx]
      rw [hg, Real.exp_lt_one_iff]
      have h := inv_pos.2 hx
      linarith
  have h1 : 0 < 1 - expNegInvGlue x := by linarith
  have h2 : 0 < 1 + x * expNegInvGlue x := by linarith
  positivity

/-- The radius `1 + compressProfile (r - 1)` to which the compression moves the circle of
radius `r > 0` is positive. -/
theorem compressRadius_pos {r : ℝ} (hr : 0 < r) : 0 < 1 + compressProfile (r - 1) := by
  rcases le_or_gt r 1 with h | h
  · rw [compressProfile_of_nonpos (by linarith)]
    linarith
  · have h1 := compressProfile_pos (by linarith : 0 < r - 1)
    linarith

/-- The compression of the disc coordinate: the radial map of `ℂ` which is the identity on the
closed unit disc and moves a point at the distance `r > 1` from the origin to the distance
`1 + compressProfile (r - 1) < 2`. -/
def discCompress (w : ℂ) : ℂ := ((1 + compressProfile (‖w‖ - 1)) / ‖w‖) • w

/-- The compression is the identity on the closed unit disc. -/
theorem discCompress_of_norm_le_one {w : ℂ} (hw : ‖w‖ ≤ 1) : discCompress w = w := by
  rcases eq_or_ne w 0 with rfl | h0
  · simp [discCompress]
  · have hn : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 h0
    unfold discCompress
    rw [compressProfile_of_nonpos (by linarith)]
    have h1 : (1 + (‖w‖ - 1)) / ‖w‖ = 1 := by
      field_simp
      ring
    rw [h1, one_smul]

/-- The distance from the origin of the image of a point under the compression. -/
theorem norm_discCompress (w : ℂ) : ‖discCompress w‖ = 1 + compressProfile (‖w‖ - 1) := by
  rcases eq_or_ne w 0 with rfl | h0
  · rw [discCompress, smul_zero, norm_zero, zero_sub, compressProfile_of_nonpos (by norm_num)]
    norm_num
  · have hn : 0 < ‖w‖ := norm_pos_iff.2 h0
    have hR := compressRadius_pos hn
    unfold discCompress
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hn.le)]
    field_simp

/-- The compression maps `ℂ` into the closed disc of radius `2`. -/
theorem norm_discCompress_le_two (w : ℂ) : ‖discCompress w‖ ≤ 2 := by
  rw [norm_discCompress]
  have h := compressProfile_le_one (‖w‖ - 1)
  linarith

/-- The compression is injective. -/
theorem discCompress_injective : Function.Injective discCompress := by
  intro w z h
  have hn := congrArg norm h
  rw [norm_discCompress, norm_discCompress] at hn
  have hr : ‖w‖ = ‖z‖ := by
    have h1 := strictMono_compressProfile.injective
      (by linarith : compressProfile (‖w‖ - 1) = compressProfile (‖z‖ - 1))
    linarith
  rcases eq_or_ne w 0 with rfl | h0
  · rw [norm_zero] at hr
    exact (norm_eq_zero.1 hr.symm).symm
  · have hpos : 0 < ‖w‖ := norm_pos_iff.2 h0
    have hk : (1 + compressProfile (‖w‖ - 1)) / ‖w‖ ≠ 0 :=
      (div_pos (compressRadius_pos hpos) hpos).ne'
    unfold discCompress at h
    rw [← hr] at h
    exact smul_right_injective ℂ hk h

/-- Near the origin the compression is the identity. -/
theorem discCompress_eventuallyEq_id : discCompress =ᶠ[nhds 0] id := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
  exact discCompress_of_norm_le_one (mem_ball_zero_iff.1 hz).le

/-- The compression is smooth. -/
theorem contDiff_discCompress : ContDiff ℝ ∞ discCompress := by
  rw [contDiff_iff_contDiffAt]
  intro w
  rcases eq_or_ne w 0 with rfl | h0
  · exact contDiffAt_id.congr_of_eventuallyEq discCompress_eventuallyEq_id
  · have hn : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖) w := contDiffAt_norm ℝ h0
    have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => 1 + compressProfile (‖z‖ - 1)) w :=
      contDiffAt_const.add
        (contDiff_compressProfile.contDiffAt.comp w (hn.sub contDiffAt_const))
    exact (h1.div hn (norm_ne_zero_iff.2 h0)).smul contDiffAt_id

/-- The derivative of the compression at a point `w ≠ 0` is `v ↦ a v + ℓ(v) w` for a positive
number `a` and a linear form `ℓ` with `a + ℓ(w) > 0`. -/
theorem hasFDerivAt_discCompress {w : ℂ} (h0 : w ≠ 0) :
    ∃ (a : ℝ) (ℓ : ℂ →L[ℝ] ℝ), 0 < a ∧ 0 < a + ℓ w ∧
      HasFDerivAt discCompress (a • ContinuousLinearMap.id ℝ ℂ + ℓ.smulRight w) w := by
  have hq : 0 < ‖w‖ := norm_pos_iff.2 h0
  have hs : w.re * w.re + w.im * w.im ≠ 0 := by
    rw [← Complex.normSq_apply]
    exact (Complex.normSq_pos.2 h0).ne'
  have hsq : Real.sqrt (w.re * w.re + w.im * w.im) = ‖w‖ := by
    rw [Complex.norm_def, Complex.normSq_apply]
  obtain ⟨n', hn', hn'w⟩ : ∃ n' : ℂ →L[ℝ] ℝ, HasFDerivAt (fun z : ℂ => ‖z‖) n' w ∧
      n' w = ‖w‖ := by
    have hre : HasFDerivAt (fun z : ℂ => z.re) Complex.reCLM w := Complex.reCLM.hasFDerivAt
    have him : HasFDerivAt (fun z : ℂ => z.im) Complex.imCLM w := Complex.imCLM.hasFDerivAt
    have hN : HasFDerivAt (fun z : ℂ => Real.sqrt (z.re * z.re + z.im * z.im))
        ((1 / (2 * Real.sqrt (w.re * w.re + w.im * w.im))) •
          (w.re • Complex.reCLM + w.re • Complex.reCLM +
            (w.im • Complex.imCLM + w.im • Complex.imCLM))) w :=
      ((hre.mul hre).add (him.mul him)).sqrt hs
    refine ⟨_, hN.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_), ?_⟩
    · show ‖z‖ = Real.sqrt (z.re * z.re + z.im * z.im)
      rw [Complex.norm_def, Complex.normSq_apply]
    · show 1 / (2 * Real.sqrt (w.re * w.re + w.im * w.im)) *
        (w.re * w.re + w.re * w.re + (w.im * w.im + w.im * w.im)) = ‖w‖
      have h1 : w.re * w.re + w.im * w.im = ‖w‖ * ‖w‖ := by
        rw [← hsq]
        exact (Real.mul_self_sqrt (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))).symm
      have h2 : w.re * w.re + w.re * w.re + (w.im * w.im + w.im * w.im) = 2 * (‖w‖ * ‖w‖) := by
        linarith
      rw [hsq, h2]
      field_simp
  have hψ := hasDerivAt_compressProfile (‖w‖ - 1)
  have hD := compressProfile_deriv_pos (‖w‖ - 1)
  set D := (1 - expNegInvGlue (‖w‖ - 1)) / (1 + (‖w‖ - 1) * expNegInvGlue (‖w‖ - 1)) ^ 2
  have h1 : HasDerivAt (fun r : ℝ => r - 1) 1 ‖w‖ := (hasDerivAt_id ‖w‖).sub_const 1
  have h2 : HasDerivAt (fun r : ℝ => compressProfile (r - 1)) (D * 1) ‖w‖ :=
    HasDerivAt.comp (h₂ := compressProfile) ‖w‖ hψ h1
  have h3 : HasDerivAt (fun r : ℝ => 1 + compressProfile (r - 1)) (D * 1) ‖w‖ := h2.const_add 1
  have hκ : HasDerivAt (fun r : ℝ => (1 + compressProfile (r - 1)) / r)
      ((D * 1 * ‖w‖ - (1 + compressProfile (‖w‖ - 1)) * 1) / ‖w‖ ^ 2) ‖w‖ :=
    h3.div (hasDerivAt_id ‖w‖) hq.ne'
  have hk : HasFDerivAt (fun z : ℂ => (1 + compressProfile (‖z‖ - 1)) / ‖z‖)
      (((D * 1 * ‖w‖ - (1 + compressProfile (‖w‖ - 1)) * 1) / ‖w‖ ^ 2) • n') w :=
    hκ.comp_hasFDerivAt w hn'
  have hρ : HasFDerivAt discCompress
      (((1 + compressProfile (‖w‖ - 1)) / ‖w‖) • ContinuousLinearMap.id ℝ ℂ +
        (((D * 1 * ‖w‖ - (1 + compressProfile (‖w‖ - 1)) * 1) / ‖w‖ ^ 2) • n').smulRight w) w :=
    hk.smul (hasFDerivAt_id w)
  refine ⟨_, _, div_pos (compressRadius_pos hq) hq, ?_, hρ⟩
  show 0 < (1 + compressProfile (‖w‖ - 1)) / ‖w‖ +
    (D * 1 * ‖w‖ - (1 + compressProfile (‖w‖ - 1)) * 1) / ‖w‖ ^ 2 * n' w
  have h4 : (1 + compressProfile (‖w‖ - 1)) / ‖w‖ +
      (D * 1 * ‖w‖ - (1 + compressProfile (‖w‖ - 1)) * 1) / ‖w‖ ^ 2 * ‖w‖ = D := by
    field_simp
    ring
  rw [hn'w, h4]
  exact hD

/-- The derivative of the compression is injective at every point. -/
theorem injective_fderiv_discCompress (w : ℂ) :
    Function.Injective (fderiv ℝ discCompress w) := by
  rcases eq_or_ne w 0 with rfl | h0
  · rw [discCompress_eventuallyEq_id.fderiv_eq, fderiv_id]
    exact fun x y h => h
  · obtain ⟨a, ℓ, ha, hal, hd⟩ := hasFDerivAt_discCompress h0
    rw [hd.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hv' : a • v + ℓ v • w = 0 := hv
    have h1 := congrArg ℓ hv'
    rw [map_add, map_smul, map_smul, map_zero, smul_eq_mul, smul_eq_mul] at h1
    have h2 : ℓ v * (a + ℓ w) = 0 := by linarith
    have h3 : ℓ v = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · exact h
      · exact absurd h hal.ne'
    rw [h3, zero_smul, add_zero] at hv'
    exact (smul_eq_zero.1 hv').resolve_left ha.ne'

end Clasper
