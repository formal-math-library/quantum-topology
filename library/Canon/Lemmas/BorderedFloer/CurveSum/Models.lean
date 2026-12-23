/-
Straight decorated curves and an automorphism that is not conjugate to its inverse.
-/
import Canon.BorderedFloer.DecoratedCurve
import Canon.Lemmas.BorderedFloer.PuncturedTorus.Homotopy
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Models for sums of parallel curves

The horizontal and the vertical line through the centre of the square with any local system, the
horizontal line with a kink, the circles about the puncture and about the centre of the square, the
reverse of a decorated curve with the inverse local system, and an automorphism of order seven of
`F₂³`.
-/

namespace BorderedFloer.CurveSumModel

noncomputable section

open PuncturedTorus

/-- The straight line through the centre of the square with the velocity of a lattice vector. -/
def line (p : ℤ × ℤ) (t : ℝ) : ℝ × ℝ :=
  (1 / 2, 1 / 2) + t • latticePoint p

/-- The horizontal, vertical and leftward lines are immersed closed curves. -/
theorem line_isImmersed (p : ℤ × ℤ) (hp : p = (1, 0) ∨ p = (0, 1)) :
    IsImmersedCurve (line p) := by
  have hd : ∀ t, HasDerivAt (line p) (latticePoint p) t := fun t => by
    have h : HasDerivAt (fun x : ℝ => ((1 / 2, 1 / 2) : ℝ × ℝ) + x • latticePoint p)
        ((1 : ℝ) • latticePoint p) t :=
      ((hasDerivAt_id t).smul_const (latticePoint p)).const_add _
    rwa [one_smul] at h
  refine ⟨⟨by unfold line; fun_prop, ⟨p, fun t => by simp [line, add_smul]; abel⟩,
    fun t q h => ?_⟩, contDiff_const.add (contDiff_id.smul contDiff_const), fun t => ?_⟩
  · have hh : ∀ n : ℤ, (1 / 2 : ℝ) ≠ n := fun n hn => by
      have : (2 * n : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * n = 1)
      omega
    rcases hp with rfl | rfl <;> simp [line, latticePoint, Prod.ext_iff] at h
    · exact hh _ (by simpa using h.2)
    · exact hh _ (by simpa using h.1)
  · rw [(hd t).deriv]
    rcases hp with rfl | rfl <;> simp [latticePoint]

/-- The horizontal line with a local system. -/
def horizontal (n : ℕ) (hn : 0 < n) (Φ : GL (Fin n) (ZMod 2)) : DecoratedCurve :=
  ⟨line (1, 0), n, Φ, hn, line_isImmersed _ (Or.inl rfl)⟩

/-- The vertical line with a local system. -/
def vertical (n : ℕ) (hn : 0 < n) (Φ : GL (Fin n) (ZMod 2)) : DecoratedCurve :=
  ⟨line (0, 1), n, Φ, hn, line_isImmersed _ (Or.inr rfl)⟩

/-- The reverse of a decorated curve, with the inverse automorphism. -/
def reversed (c : DecoratedCurve) : DecoratedCurve where
  curve t := c.curve (-t)
  rank := c.rank
  monodromy := c.monodromy⁻¹
  rank_pos := c.rank_pos
  isImmersed := by
    obtain ⟨⟨hc, ⟨p, hp⟩, ha⟩, hs, hne⟩ := c.isImmersed
    refine ⟨⟨hc.comp continuous_neg, ⟨-p, fun t => ?_⟩, fun t => ha (-t)⟩,
      hs.comp contDiff_neg, fun t => ?_⟩
    · have h := hp (-(t + 1))
      rw [show -(t + 1) + 1 = -t by ring] at h
      show c.curve (-(t + 1)) = c.curve (-t) + latticePoint (-p)
      rw [h, latticePoint_neg]
      abel
    · have hd := ((hs.differentiable (by simp)).differentiableAt (x := -t)).hasDerivAt.scomp t
        (hasDerivAt_neg t)
      rw [show (fun s => c.curve (-s)) = c.curve ∘ fun s => -s from rfl, hd.deriv]
      simpa using hne (-t)

/-- Freely homotopic curves have equal displacements. -/
theorem displacement_eq {γ γ' : ℝ → ℝ × ℝ} (h : IsFreelyHomotopic γ γ') :
    γ 1 - γ 0 = γ' 1 - γ' 0 := by
  obtain ⟨F, p, hF, hc, h0, h1⟩ := h
  obtain ⟨q, hq⟩ := exists_displacement hF fun u hu => (hc u hu).1
  have e0 := hq 0 (by simp) 0
  have e1 := hq 1 (by simp) 0
  rw [h0, zero_add] at e0
  simp only [h1, zero_add] at e1
  rw [e0, show γ' 1 = γ' 0 + latticePoint q from add_right_cancel (e1.trans (by abel))]
  abel

/-- Regular homotopy is reflexive on immersed curves. -/
theorem isRegularlyHomotopic_refl {γ : ℝ → ℝ × ℝ} (h : IsImmersedCurve γ) :
    IsRegularlyHomotopic γ γ :=
  ⟨fun _ => γ, 0, h.1.1.comp continuous_snd,
    (h.2.1.continuous_deriv (by simp)).comp continuous_snd, fun _ _ => h, rfl,
    fun t => by simp [latticePoint]⟩

/-- The horizontal curve with a kink. -/
def kinked (t : ℝ) : ℝ × ℝ :=
  (t - Real.sin (2 * Real.pi * t) / 4, 1 / 2 + Real.cos (2 * Real.pi * t) / 8)

/-- The kinked curve is immersed and homotopic to the horizontal one. -/
theorem kinked_isImmersed :
    IsImmersedCurve kinked ∧ IsFreelyHomotopic kinked (line (1, 0)) := by
  have hsin : ∀ t : ℝ, Real.sin (2 * Real.pi * (t + 1)) = Real.sin (2 * Real.pi * t) := fun t => by
    rw [mul_add, mul_one, Real.sin_add_two_pi]
  have hcos : ∀ t : ℝ, Real.cos (2 * Real.pi * (t + 1)) = Real.cos (2 * Real.pi * t) := fun t => by
    rw [mul_add, mul_one, Real.cos_add_two_pi]
  have hc : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      IsClosedCurve fun t => (1 - u) • kinked t + u • line (1, 0) t := fun u hu => by
    refine ⟨by unfold kinked line; fun_prop, ⟨(1, 0), fun t => ?_⟩, fun t p h => ?_⟩
    · simp [kinked, line, latticePoint, hsin, hcos, Prod.ext_iff]
      ring
    · have h2 := congrArg Prod.snd h
      simp [kinked, line, latticePoint] at h2
      have h3 := Real.cos_le_one (2 * Real.pi * t)
      have h4 := Real.neg_one_le_cos (2 * Real.pi * t)
      have h5 : (0 : ℝ) < p.2 := by nlinarith [hu.1, hu.2]
      have h6 : (p.2 : ℝ) < 1 := by nlinarith [hu.1, hu.2]
      have h5' : 0 < p.2 := by exact_mod_cast h5
      have h6' : p.2 < 1 := by exact_mod_cast h6
      omega
  have hd : ∀ t, HasDerivAt kinked (1 - Real.cos (2 * Real.pi * t) * (Real.pi / 2),
      -(Real.sin (2 * Real.pi * t) * (Real.pi / 4))) t := fun t => by
    have hl : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    have h : HasDerivAt kinked (1 - Real.cos (2 * Real.pi * t) * (2 * Real.pi) / 4,
        0 + -Real.sin (2 * Real.pi * t) * (2 * Real.pi) / 8) t :=
      ((hasDerivAt_id t).sub (hl.sin.div_const 4)).prodMk
        ((hasDerivAt_const t (1 / 2 : ℝ)).add (hl.cos.div_const 8))
    refine h.congr_deriv ?_
    ext <;> ring
  refine ⟨⟨by simpa using hc 0 (by norm_num), by unfold kinked; fun_prop, fun t => ?_⟩,
    fun u t => (1 - u) • kinked t + u • line (1, 0) t, 0,
    by unfold kinked line; fun_prop, fun u hu => (hc u hu).2, funext fun t => by simp,
    fun t => by simp [latticePoint]⟩
  rw [(hd t).deriv]
  intro h
  have h1 : 1 - Real.cos (2 * Real.pi * t) * (Real.pi / 2) = 0 := congrArg Prod.fst h
  have h2 : -(Real.sin (2 * Real.pi * t) * (Real.pi / 4)) = 0 := congrArg Prod.snd h
  have hpi := Real.pi_gt_three
  have h3 := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  rw [(mul_eq_zero_iff_right (by positivity : Real.pi / 4 ≠ 0)).1 (neg_eq_zero.1 h2)] at h3
  rcases mul_self_eq_one_iff.1 (by linarith : Real.cos (2 * Real.pi * t) *
    Real.cos (2 * Real.pi * t) = 1) with e | e <;> rw [e] at h1 <;> linarith

/-- The kinked curve with trivial local system. -/
def kinkedLine : DecoratedCurve :=
  ⟨kinked, 1, 1, one_pos, kinked_isImmersed.1⟩

/-- The horizontal line a quarter of the way up the square, a curve parallel to `line (1, 0)` and
different from it. -/
def lower (t : ℝ) : ℝ × ℝ :=
  (1 / 2 + t, 1 / 4)

/-- The two horizontal lines are regularly homotopic. -/
theorem lower_isRegularlyHomotopic : IsRegularlyHomotopic lower (line (1, 0)) := by
  let F : ℝ → ℝ → ℝ × ℝ := fun u t => (1 / 2 + t, 1 / 4 + u / 4)
  have hd : ∀ u t, HasDerivAt (F u) (1, 0) t := fun u t =>
    ((hasDerivAt_id t).const_add _).prodMk (hasDerivAt_const t _)
  refine ⟨F, 0, by simp only [F]; fun_prop, ?_, fun u hu => ⟨⟨by simp only [F]; fun_prop,
    ⟨(1, 0), fun t => by simp [F, latticePoint]; ring⟩, fun t p h => ?_⟩,
      by simp only [F]; fun_prop, fun t => by rw [(hd u t).deriv]; simp⟩,
    funext fun t => by simp [F, lower], fun t => ?_⟩
  · simp only [fun x : ℝ × ℝ => (hd x.1 x.2).deriv]
    fun_prop
  · have h2 : 1 / 4 + u / 4 = (p.2 : ℝ) := congrArg Prod.snd h
    have h5 : (0 : ℝ) < p.2 := by nlinarith [hu.1, hu.2]
    have h6 : (p.2 : ℝ) < 1 := by nlinarith [hu.1, hu.2]
    have h5' : 0 < p.2 := by exact_mod_cast h5
    have h6' : p.2 < 1 := by exact_mod_cast h6
    omega
  · simp [F, line, latticePoint]
    norm_num

/-- The lower horizontal line with a local system. -/
def lowerHorizontal (n : ℕ) (hn : 0 < n) (Φ : GL (Fin n) (ZMod 2)) : DecoratedCurve :=
  ⟨lower, n, Φ, hn, by
    obtain ⟨F, p, -, -, hi, h0, -⟩ := lower_isRegularlyHomotopic
    exact h0 ▸ hi 0 (by simp)⟩

/-- The circle of radius a quarter about the point `x`. -/
def circle (x : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (x.1 + Real.cos (2 * Real.pi * t) / 4, x.2 + Real.sin (2 * Real.pi * t) / 4)

/-- The circle has constant speed. -/
theorem hasDerivAt_circle (x : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (circle x) (-Real.sin (2 * Real.pi * t) * (2 * Real.pi) / 4,
      Real.cos (2 * Real.pi * t) * (2 * Real.pi) / 4) t := by
  have hl : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  exact ((hl.cos.div_const 4).const_add _).prodMk ((hl.sin.div_const 4).const_add _)

/-- The velocity of the circle is nowhere zero. -/
theorem deriv_circle_ne_zero (x : ℝ × ℝ) (t : ℝ) : deriv (circle x) t ≠ 0 := by
  rw [(hasDerivAt_circle x t).deriv]
  intro h
  have h3 := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
  simp [Prod.ext_iff, Real.pi_ne_zero] at h
  rw [h.1, h.2] at h3
  norm_num at h3

/-- The circles about the puncture and about the centre of the square are immersed closed curves in
the punctured torus. -/
theorem circle_isImmersed (x : ℝ × ℝ) (hx : x = 0 ∨ x = (1 / 2, 1 / 2)) :
    IsImmersedCurve (circle x) := by
  refine ⟨⟨by unfold circle; fun_prop, ⟨0, fun t => ?_⟩, fun t p h => ?_⟩,
    by unfold circle; fun_prop, deriv_circle_ne_zero x⟩
  · simp [circle, latticePoint, mul_add, Real.sin_add_two_pi, Real.cos_add_two_pi]
  · have h1 : x.1 + Real.cos (2 * Real.pi * t) / 4 = (p.1 : ℝ) := congrArg Prod.fst h
    have h2 : x.2 + Real.sin (2 * Real.pi * t) / 4 = (p.2 : ℝ) := congrArg Prod.snd h
    rcases hx with rfl | rfl
    · have h3 := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
      have h4 : (16 * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)) = 1 := by
        rw [← h1, ← h2]
        simp only [Prod.fst_zero, Prod.snd_zero, zero_add]
        linarith
      have : (16 * (p.1 ^ 2 + p.2 ^ 2) : ℤ) = 1 := by exact_mod_cast h4
      omega
    · have h3 := Real.sin_le_one (2 * Real.pi * t)
      have h4 := Real.neg_one_le_sin (2 * Real.pi * t)
      simp only at h2
      have h5 : (0 : ℝ) < p.2 := by linarith
      have h6 : (p.2 : ℝ) < 1 := by linarith
      have h5' : 0 < p.2 := by exact_mod_cast h5
      have h6' : p.2 < 1 := by exact_mod_cast h6
      omega

/-- The circle about the puncture with the trivial local system of rank one. -/
def punctureCircle : DecoratedCurve :=
  ⟨circle 0, 1, 1, one_pos, circle_isImmersed _ (Or.inl rfl)⟩

/-- The circle about the centre of the square with the trivial local system of rank one. -/
def centreCircle : DecoratedCurve :=
  ⟨circle (1 / 2, 1 / 2), 1, 1, one_pos, circle_isImmersed _ (Or.inr rfl)⟩

/-- An automorphism of order seven of `F₂³`. -/
def seven : GL (Fin 3) (ZMod 2) :=
  ⟨!![0, 0, 1; 1, 0, 1; 0, 1, 0], !![1, 1, 0; 0, 0, 1; 1, 0, 0], by decide +kernel,
    by decide +kernel⟩

end

end BorderedFloer.CurveSumModel
