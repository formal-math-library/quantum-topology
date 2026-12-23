/-
A cubic and a pair of vertical lines as curves transversal to the real axis of the plane.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.PlaneTransversal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Two models with the real axis

The cubic `y = x ^ 3 - x` crosses the real axis at `-1`, `0` and `1`; there are classes of Whitney
disks between every two crossings, and for the basepoint `5 i` the index is the difference of the
heights `1`, `0`, `1` and the multiplicity is zero.  The two lines `x = 0` and `x = 1` cross it at
`0` and `1`, and no class joins these points; the index and the multiplicity of every class from
one of them to itself are zero for the basepoint `1 / 2 + i`.

## Main results

* `FloerAnalysis.PlaneTransversal.Cubic.exists_class`, `maslov_eq`, `multiplicity_eq`.
* `FloerAnalysis.PlaneTransversal.TwoLines.isEmpty_class`, `maslov_eq`, `multiplicity_eq`.
-/

open scoped Manifold ContDiff Real Topology

open Complex HeegaardFloer HeegaardFloer.PlaneModel Metric Set
open ModelDisk (circlePt)

noncomputable section

namespace FloerAnalysis.PlaneTransversal

/-- The torus of one curve of the plane is the curve. -/
theorem mem_torus_axisFamily {B : Set ℂ} {p : Fin 1 → ℂ} :
    p ∈ torus.model (fun p : Fin 1 → ℂ => p) (fun _ => B) ↔ p 0 ∈ B := by
  rw [torus_eq]
  rfl

/-- The points of the two tori of the axis and a curve are the points of the curve on the axis. -/
theorem exists_eq_point {B : Set ℂ}
    (x : ↥(torus axisFamily ∩ torus fun _ : Fin 1 => B)) :
    ∃ c : ℂ, c.im = 0 ∧ c ∈ B ∧ (x : SymmetricProductSpace ℂ 1) = Φ fun _ => c := by
  obtain ⟨p, hp⟩ := (ComplexTransport.generatorEquiv Φ.toEquiv
    (CoefficientDiffeomorph.plane_apply ω) axisFamily fun _ => B).surjective x
  obtain ⟨p, hA, hB⟩ := p
  have h1 := (mem_torus_axisFamily).1 hA
  have h2 := (mem_torus_axisFamily).1 hB
  have he : p = fun _ => p 0 := funext fun k => by rw [Subsingleton.elim k 0]
  exact ⟨p 0, h1, h2, hp ▸ congrArg Φ he⟩

/-- A point of the curve on the axis, as a point of the two tori. -/
def point {B : Set ℂ} (c : ℂ) (h : c.im = 0 ∧ c ∈ B) :
    ↥(torus axisFamily ∩ torus fun _ : Fin 1 => B) :=
  ⟨Φ fun _ => c, ⟨fun _ => c, fun _ => h.1, (CoefficientDiffeomorph.plane_apply ω _).symm⟩,
    ⟨fun _ => c, fun _ => h.2, (CoefficientDiffeomorph.plane_apply ω _).symm⟩⟩

/-- The point of the symmetric product of a point of the curve on the axis. -/
@[simp]
theorem coe_point {B : Set ℂ} (c : ℂ) (h : c.im = 0 ∧ c ∈ B) :
    (point c h : SymmetricProductSpace ℂ 1) = Φ fun _ => c := rfl

/-- A Whitney disk of the plane gives a class in the first symmetric product. -/
theorem nonempty_class {B : Set ℂ} {x y : ℂ} {u : C(closedBall (0 : ℂ) 1, ℂ)}
    (hu : IsWhitneyDisk {w : ℂ | w.im = 0} B x y u) :
    Nonempty (WhitneyClass (torus axisFamily) (torus fun _ : Fin 1 => B) (Φ fun _ => x)
      (Φ fun _ => y)) :=
  ⟨MaslovTransport.classEquiv Φ.toHomeomorph (CoefficientDiffeomorph.plane_apply ω) axisFamily
    (fun _ => B) (fun _ => x) (fun _ => y)
    (Quot.mk _ ⟨planeDisk u, isWhitneyDisk_planeDisk_iff.2 hu⟩)⟩

namespace Cubic

/-- The cubic `y = x ^ 3 - x`. -/
abbrev curve : Set ℂ := {w : ℂ | w.im = w.re ^ 3 - w.re}

/-- The angle of its tangent line. -/
def angle (w : ℂ) : ℝ := Real.arctan (3 * w.re ^ 2 - 1)

/-- The basepoint `5 i`. -/
abbrev basepoint : ℂ := 5 * I

/-- The tangent lines of the cubic. -/
theorem hasAngle : HasAngle curve angle := by
  refine ⟨(Real.continuous_arctan.comp (by fun_prop)).continuousOn, fun p hp τ => ?_⟩
  rw [isTangentVector_plane_iff]
  have hdir : Complex.exp (angle p * I) =
      (Real.cos (angle p) : ℂ) * (1 + (3 * p.re ^ 2 - 1 : ℝ) * I) := by
    have hc := Real.cos_arctan_pos (3 * p.re ^ 2 - 1)
    have ht : Real.sin (angle p) = Real.cos (angle p) * (3 * p.re ^ 2 - 1) := by
      have h := Real.tan_arctan (3 * p.re ^ 2 - 1)
      rw [Real.tan_eq_sin_div_cos, div_eq_iff hc.ne'] at h
      rw [angle, h]
      ring
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, Complex.re_ofReal_mul, Complex.add_re, Complex.one_re,
        Complex.re_ofReal_mul, Complex.I_re]
      ring
    · rw [Complex.exp_ofReal_mul_I_im, Complex.im_ofReal_mul, Complex.add_im, Complex.one_im,
        Complex.im_ofReal_mul, Complex.I_im, ht]
      ring
  constructor
  · rintro ⟨γ, h0, hγ, -, hd⟩
    have hre : HasDerivAt (fun t => (γ t).re) τ.re 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd
    have him : HasDerivAt (fun t => (γ t).im) τ.im 0 :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hd
    have h3 : HasDerivAt (fun t => (γ t).im) (3 * p.re ^ 2 * τ.re - τ.re) 0 := by
      rw [show (fun t => (γ t).im) = fun t => (γ t).re ^ 3 - (γ t).re from funext hγ]
      simpa [h0] using (hre.fun_pow 3).fun_sub hre
    have hτ := him.unique h3
    refine ⟨τ.re / Real.cos (angle p), ?_⟩
    rw [hdir, ← mul_assoc, ← Complex.ofReal_mul,
      div_mul_cancel₀ _ (show Real.cos (angle p) ≠ 0 from (Real.cos_arctan_pos _).ne')]
    apply Complex.ext
    · rw [Complex.re_ofReal_mul, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul,
        Complex.I_re]
      ring
    · rw [Complex.im_ofReal_mul, Complex.add_im, Complex.one_im, Complex.im_ofReal_mul,
        Complex.I_im, hτ]
      ring
  · rintro ⟨r, rfl⟩
    set s := r * Real.cos (angle p)
    refine ⟨fun t => ((p.re + t * s : ℝ) : ℂ) + (((p.re + t * s) ^ 3 - (p.re + t * s) : ℝ) : ℂ) * I,
      ?_, fun t => ?_, by fun_prop, ?_⟩
    · apply Complex.ext
      · simp only [zero_mul, add_zero, Complex.add_re, Complex.re_ofReal_mul, Complex.I_re,
          mul_zero, Complex.ofReal_re]
      · simp only [zero_mul, add_zero, Complex.add_im, Complex.im_ofReal_mul, Complex.I_im,
          mul_one, Complex.ofReal_im, zero_add, show p.im = p.re ^ 3 - p.re from hp]
    · simp only [mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul,
        Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, mul_one, add_zero, zero_add]
    · have hx : HasDerivAt (fun t : ℝ => p.re + t * s) s 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const s).const_add p.re
      have hy : HasDerivAt (fun t : ℝ => (p.re + t * s) ^ 3 - (p.re + t * s))
          (3 * p.re ^ 2 * s - s) 0 := by
        simpa using (hx.fun_pow 3).fun_sub hx
      refine (hx.ofReal_comp.add (hy.ofReal_comp.mul_const I)).congr_deriv ?_
      rw [hdir]
      simp only [s]
      push_cast
      ring

/-- The crossings are `-1`, `0` and `1`. -/
theorem mem_iff {c : ℂ} : c.im = 0 ∧ c ∈ curve ↔ c = -1 ∨ c = 0 ∨ c = 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [mem_ofPred_eq, h1] at h2
    have h3 : c.re * ((c.re - 1) * (c.re + 1)) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h | h
    · exact Or.inr (Or.inl (Complex.ext h h1))
    rcases mul_eq_zero.1 h with h | h
    · exact Or.inr (Or.inr (Complex.ext (sub_eq_zero.1 h) h1))
    · exact Or.inl (Complex.ext (by simp; linarith) (by simpa using h1))
  · rintro (rfl | rfl | rfl) <;> norm_num

open Classical in
/-- The height: one at `±1`, zero at `0`. -/
def height (c : ℂ) : ℤ := if c = 0 then 0 else 1

/-- At a crossing the tangent is not horizontal. -/
theorem sin_angle_ne_zero {c : ℂ} (h : c.im = 0 ∧ c ∈ curve) : Real.sin (angle c) ≠ 0 := by
  rw [angle, Real.sin_arctan]
  rcases mem_iff.1 h with rfl | rfl | rfl <;> norm_num

/-- At a crossing the corner angle is the angle of the tangent in `(0, π)`. -/
theorem lineAngle_eq {c : ℂ} (h : c.im = 0 ∧ c ∈ curve) :
    lineAngle 1 (Complex.exp (angle c * I)) = angle c + (1 - height c : ℤ) * π := by
  classical
  rcases eq_or_ne c 0 with rfl | hc
  · have ha : angle 0 = -(π / 4) := by simp [angle, Real.arctan_neg, Real.arctan_one]
    have hπ := Real.pi_pos
    rw [ha]
    simp only [height]
    have hw : Complex.exp (((-(π / 4) : ℝ) : ℂ) * I) =
        ((-1 : ℝ) : ℂ) * (Complex.exp (((3 * π / 4 : ℝ) : ℂ) * I) * 1) := by
      rw [show ((-(π / 4) : ℝ) : ℂ) * I = ((3 * π / 4 : ℝ) : ℂ) * I - π * I by push_cast; ring,
        Complex.exp_sub, Complex.exp_pi_mul_I]
      push_cast
      ring
    rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) * 1 by simp, hw, lineAngle_real_mul ?_ one_ne_zero
      (by norm_num), lineAngle_exp_mul one_ne_zero (by linarith) (by linarith)]
    · simp
      ring
    · rw [mul_one, div_one, Complex.exp_ofReal_mul_I_im]
      exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  · have hs : 3 * c.re ^ 2 - 1 = 2 := by
      rcases mem_iff.1 h with rfl | rfl | rfl
      · norm_num
      · exact absurd rfl hc
      · norm_num
    simp only [height, if_neg hc, sub_self, Int.cast_zero, zero_mul, add_zero]
    have h0 : 0 < angle c := by
      rw [angle, hs]
      exact Real.arctan_pos.2 two_pos
    have := lineAngle_exp_mul (a := 1) one_ne_zero h0
      (by
        have := Real.arctan_lt_pi_div_two (3 * c.re ^ 2 - 1)
        rw [angle]
        linarith [Real.pi_pos])
    simpa using this

/-- Every class between two crossings has the difference of the heights as its index, and no
other. -/
theorem maslov_eq {x y : ℂ} (hx : x.im = 0 ∧ x ∈ curve) (hy : y.im = 0 ∧ y ∈ curve)
    (ψ : WhitneyClass (torus axisFamily) (torus fun _ : Fin 1 => curve) (Φ fun _ => x)
      (Φ fun _ => y)) (μ : ℤ) :
    IsMaslovIndex axisFamily (fun _ => curve) ψ μ ↔ μ = height x - height y := by
  rw [isMaslovIndex_iff hasAngle (sin_angle_ne_zero hx) (sin_angle_ne_zero hy), lineAngle_eq hx,
    lineAngle_eq hy]
  push_cast
  constructor
  · intro h
    have h1 : π * (μ : ℝ) = π * ((height x : ℝ) - height y) := by linarith
    exact_mod_cast mul_left_cancel₀ Real.pi_ne_zero h1
  · rintro rfl
    push_cast
    ring

/-- At the basepoint every multiplicity is zero. -/
theorem multiplicity_eq {x y : ℂ}
    (ψ : WhitneyClass (torus axisFamily) (torus fun _ : Fin 1 => curve) (Φ fun _ => x)
      (Φ fun _ => y)) (n : ℤ)
    (h : HasClassMultiplicity SymmetricProductSpace.mk axisFamily (fun _ => curve) basepoint ψ n) :
    n = 0 :=
  multiplicity_eq_zero (fun t ht => by simp [basepoint]; linarith)
    (fun t ht h => by simp [basepoint] at h; linarith) ψ n h

/-- Some disk joins any two crossings. -/
theorem exists_class {x y : ℂ} (hx : x.im = 0 ∧ x ∈ curve) (hy : y.im = 0 ∧ y ∈ curve) :
    Nonempty (WhitneyClass (torus axisFamily) (torus fun _ : Fin 1 => curve) (Φ fun _ => x)
      (Φ fun _ => y)) := by
  rcases eq_or_ne x y with rfl | hne
  · exact nonempty_class (u := ContinuousMap.const _ x)
      ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => hx.1, fun _ _ _ => hx.2⟩
  set a := x.re
  set b := y.re
  have hab : a * a + a * b + b * b = 1 ∧ a * b * (a + b) = 0 := by
    rcases mem_iff.1 hx with rfl | rfl | rfl <;> rcases mem_iff.1 hy with rfl | rfl | rfl <;>
      first
        | exact absurd rfl hne
        | norm_num [a, b]
  let X : ℂ → ℝ := fun z => (a + b) / 2 + (b - a) / 2 * z.im
  let Y : ℂ → ℝ := fun z => -(b - a) ^ 2 / 4 * (X z + a + b) * max 0 (-z.re) ^ 2
  refine nonempty_class (u := ⟨fun z => (X z : ℂ) + (Y z : ℂ) * I, by fun_prop⟩) ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    apply Complex.ext
    · simp [X, hz, a, b]
      ring
    · simp [X, Y, hz, hx.1]
  · intro z hz
    apply Complex.ext
    · simp [X, hz, a, b]
      ring
    · simp [X, Y, hz, hy.1]
  · intro z _ hre
    simp [Y, max_eq_left (neg_nonpos.2 hre)]
  · intro z hn hre
    have hc : (z : ℂ).re ^ 2 = 1 - (z : ℂ).im ^ 2 := by
      have h := Complex.sq_norm (z : ℂ)
      rw [hn, Complex.normSq_apply] at h
      nlinarith
    show ((X z : ℂ) + (Y z : ℂ) * I).im = ((X z : ℂ) + (Y z : ℂ) * I).re ^ 3 -
      ((X z : ℂ) + (Y z : ℂ) * I).re
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      Complex.I_re, Complex.add_re, Complex.mul_re, mul_one, mul_zero, add_zero, zero_add,
      sub_self]
    simp only [Y, max_eq_right (neg_nonneg.2 hre), neg_sq, hc, X]
    set t := (z : ℂ).im
    linear_combination (-((a + b) / 2 + (b - a) / 2 * t)) * hab.1 + hab.2

/-- Classes have a multiplicity at the basepoint. -/
theorem exists_multiplicity {x y : ℂ}
    (ψ : WhitneyClass (torus axisFamily) (torus fun _ : Fin 1 => curve) (Φ fun _ => x)
      (Φ fun _ => y)) :
    ∃ n, HasClassMultiplicity SymmetricProductSpace.mk axisFamily (fun _ => curve) basepoint
      ψ n :=
  CLS.exists_hasClassMultiplicity (fun _ h => by simp [basepoint] at h)
    (fun _ h => by simp [basepoint] at h) ψ

end Cubic

namespace TwoLines

/-- The lines `x = 0` and `x = 1`. -/
abbrev curve : Set ℂ := {w : ℂ | w.re = 0 ∨ w.re = 1}

/-- The basepoint `1 / 2 + i`. -/
abbrev basepoint : ℂ := 1 / 2 + I

/-- The tangent lines are vertical. -/
theorem hasAngle : HasAngle curve fun _ => π / 2 := by
  refine ⟨continuousOn_const, fun p hp τ => ?_⟩
  have he : Complex.exp (((π / 2 : ℝ) : ℂ) * I) = I := by
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  rw [he, isTangentVector_plane_iff]
  constructor
  · rintro ⟨γ, h0, hγ, hc, hd⟩
    have hev : (fun t => (γ t).re) =ᶠ[𝓝 0] fun _ => p.re := by
      have hc' : ContinuousAt (fun t => (γ t).re) 0 := Complex.continuous_re.continuousAt.comp hc
      have hu := hc'.preimage_mem_nhds (Metric.ball_mem_nhds ((γ 0).re) (by norm_num : (0:ℝ) < 1))
      filter_upwards [hu] with t ht
      rw [Set.mem_preimage, Metric.mem_ball, h0, Real.dist_eq] at ht
      rcases hγ t with h | h <;> rcases hp with h' | h' <;> simp only [h, h'] at ht ⊢ <;>
        norm_num at ht
    have h1 : HasDerivAt (fun t => (γ t).re) τ.re 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hd
    have hτ := h1.unique ((hasDerivAt_const 0 p.re).congr_of_eventuallyEq hev)
    exact ⟨τ.im, Complex.ext (by simp [hτ]) (by simp)⟩
  · rintro ⟨r, rfl⟩
    refine ⟨fun t => p + t * ((r : ℂ) * I), by simp, fun t => ?_, by fun_prop, ?_⟩
    · rcases hp with h | h
      · exact Or.inl (by simpa using h)
      · exact Or.inr (by simpa using h)
    · simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const ((r : ℂ) * I)).const_add p

/-- Every class has index zero, and no other. -/
theorem maslov_eq {x y : ℂ}
    (ψ : WhitneyClass (torus axisFamily) (torus fun _ : Fin 1 => curve) (Φ fun _ => x)
      (Φ fun _ => y)) (μ : ℤ) :
    IsMaslovIndex axisFamily (fun _ => curve) ψ μ ↔ μ = 0 := by
  rw [isMaslovIndex_iff hasAngle (by simp) (by simp)]
  simp [Real.pi_ne_zero]

/-- At the basepoint every multiplicity is zero. -/
theorem multiplicity_eq {x y : ℂ}
    (ψ : WhitneyClass (torus axisFamily) (torus fun _ : Fin 1 => curve) (Φ fun _ => x)
      (Φ fun _ => y)) (n : ℤ)
    (h : HasClassMultiplicity SymmetricProductSpace.mk axisFamily (fun _ => curve) basepoint ψ n) :
    n = 0 :=
  multiplicity_eq_zero (fun t ht => by simp [basepoint]; linarith)
    (fun t _ h => by simp [basepoint] at h) ψ n h

/-- No class joins points of the two lines: the arc on the lines is connected. -/
theorem isEmpty_class {x y : ℂ} (hxy : x.re = 0 ∧ y.re = 1 ∨ x.re = 1 ∧ y.re = 0) :
    IsEmpty (WhitneyClass (torus axisFamily) (torus fun _ : Fin 1 => curve) (Φ fun _ => x)
      (Φ fun _ => y)) := by
  refine ⟨fun ψ => ?_⟩
  obtain ⟨ξ, -⟩ := (MaslovTransport.classEquiv Φ.toHomeomorph
    (CoefficientDiffeomorph.plane_apply ω) axisFamily (fun _ => curve) (fun _ => x)
    fun _ => y).surjective ψ
  induction ξ using Quot.ind with
  | _ uh =>
    obtain ⟨U, hU⟩ := uh
    rw [← planeDisk_eval U] at hU
    have hu := isWhitneyDisk_planeDisk_iff.1 hU
    set u : C(closedBall (0 : ℂ) 1, ℂ) := ⟨fun z => U z 0, by fun_prop⟩
    have hπ := Real.pi_pos
    have h1 : u (circlePt (π / 2)) = y := hu.2.1 _ ModelDisk.coe_circlePt_pi_div_two
    have h0 : u (circlePt (3 * π / 2)) = x := hu.1 _ coe_circlePt_three_pi_div_two
    obtain ⟨t, ht, hmid⟩ := intermediate_value_uIcc (f := fun t => (u (circlePt t)).re)
      (a := π / 2) (b := 3 * π / 2)
      ((Complex.continuous_re.comp
        (u.continuous.comp ModelDisk.continuous_circlePt)).continuousOn)
      (show (1 / 2 : ℝ) ∈ uIcc (u (circlePt (π / 2))).re (u (circlePt (3 * π / 2))).re by
        rw [h0, h1, mem_uIcc]
        rcases hxy with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e'] <;> norm_num)
    rw [uIcc_of_le (by linarith)] at ht
    rcases hu.2.2.2 (circlePt t) (ModelDisk.norm_circlePt t)
        (by rw [ModelDisk.re_circlePt]; exact cos_nonpos_of_mem ht) with h | h <;>
      · simp only at hmid
        rw [h] at hmid
        norm_num at hmid

end TwoLines

end FloerAnalysis.PlaneTransversal

end
