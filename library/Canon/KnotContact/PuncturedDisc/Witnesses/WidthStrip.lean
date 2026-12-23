/-
A disc with one negative puncture that runs from one axis of a plane oval to the other.
-/
import Canon.KnotContact.PuncturedDisc.Witnesses.WidthOval
import Canon.Lemmas.KnotContact.HalfPlane.TwoEnds
import Canon.Lemmas.KnotContact.StripMap
import Canon.Lemmas.FurtherProofs.KnotContact.Quadric.Cylindrical
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# A strip between the axes of an oval

The points of `KnotContact.RigidDiscs.widthOval` at the parameters `t` and `t + π` are opposite, and
the covectors along `(cos t, sin t, 0)` annihilate the tangent lines at both.  In strip coordinates
`w` the map below runs with `im w` over the segment between two such points, and `t` goes from
`π / 2` to `0` with `re w`.  It is holomorphic for a cylindrical structure that depends on the
position of the segment.

## Main definitions

* `KnotContact.RigidDiscs.widthStructure`: the structure.
* `KnotContact.RigidDiscs.widthStrip`: the disc.
-/

noncomputable section

namespace KnotContact.RigidDiscs

open scoped RealInnerProductSpace ContDiff Topology
open Complex (I)
open Real (sin cos arctan)

/-! ### Decay at the ends of a strip -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A constant is bounded with all derivatives. -/
theorem isExpBound_const_vector (n : ℕ) (v : F) : IsExpBound n 0 fun _ : ℂ => v := by
  simpa using (isExpBound_const n 1).clm_comp (Complex.reCLM.smulRight v)

/-- A smooth function of `exp (-k re w)`. -/
theorem isExpBound_comp_exp {k : ℝ} (hk : 0 < k) {f : ℝ → F} (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0)
    (n : ℕ) : IsExpBound n (-k) fun w : ℂ => f (Real.exp (-k * w.re)) := by
  induction n generalizing f with
  | zero =>
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1)
      (hf.continuous_deriv (by simp)).continuousOn
    refine isExpBound_zero_of_le (hf.continuous.comp (by fun_prop)).continuousOn (C := C) (R := 0)
      fun w _ hr => ?_
    have h1 : Real.exp (-k * w.re) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => hf.differentiable (by simp) x) hC ⟨le_rfl, zero_le_one⟩ ⟨(Real.exp_pos _).le, h1⟩
    simpa [h0] using this
  | succ n ih =>
    have ha : IsExpBound n (-k) fun w : ℂ =>
        (-k * Real.exp (-k * w.re)) • deriv f (Real.exp (-k * w.re)) :=
      ih (f := fun x => (-k * x) • deriv f x)
        ((contDiff_const.mul contDiff_id).smul (hf.iterate_deriv 1)) (by simp)
    refine ((ih hf h0).mono (Nat.zero_le n) le_rfl).succ_of_partials (fun w _ => ?_) ha
      (b := fun _ => 0) (by simpa using ha.clm_comp (0 : F →L[ℝ] F))
    have h1 : HasDerivAt (fun x : ℝ => f (Real.exp (-k * x)))
        ((-k * Real.exp (-k * w.re)) • deriv f (Real.exp (-k * w.re))) w.re := by
      have h2 := ((hasDerivAt_id w.re).const_mul (-k)).exp
      exact ((hf.differentiable (by simp) _).hasDerivAt.scomp w.re h2).congr_deriv
        (by simp [mul_comm])
    refine (h1.hasFDerivAt.comp w Complex.reCLM.hasFDerivAt).hasFDerivWithinAt.congr_fderiv ?_
    ext
    simp [derivMap_apply]

/-- Two such functions, one of them multiplied by an affine function across the strip, decay at the
end where the exponential does. -/
theorem isExpDecaying_comp_exp {k σ : ℝ} (hk : 0 < k) (hσ : σ = 1 ∨ σ = -1) {f g : ℝ → F}
    (hf : ContDiff ℝ ∞ f) (hf0 : f 0 = 0) (hg : ContDiff ℝ ∞ g) (hg0 : g 0 = 0) (a b : ℝ) :
    IsExpDecaying σ fun w : ℂ => (a * w.im + b) • f (Real.exp (-k * (σ * w.re))) +
      g (Real.exp (-k * (σ * w.re))) := by
  have hA : ∀ (a b : ℝ) n, IsExpBound n 0 fun w : ℂ => a * w.im + b := fun a b n => by
    have h1 : IsExpBound 0 0 fun w : ℂ => a * w.im + b := by
      refine isExpBound_zero_of_le (by fun_prop) (C := |a| * Real.pi + |b|) (R := 0)
        fun w hw _ => ?_
      rw [zero_mul, Real.exp_zero, mul_one]
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hw.1]
      exact mul_le_mul_of_nonneg_left hw.2 (abs_nonneg a)
    cases n with
    | zero => exact h1
    | succ n =>
      refine h1.succ_of_partials (fun w _ => ?_) (isExpBound_const_vector n 0)
        (isExpBound_const_vector n a)
      refine ((Complex.imCLM.hasFDerivAt (x := w)).const_mul a).add_const b
        |>.hasFDerivWithinAt.congr_fderiv ?_
      ext
      simp [derivMap_apply, mul_comm]
  have hB : ∀ a b : ℝ, IsExpBelow 0 fun w : ℂ => (a * w.im + b) • f (Real.exp (-k * w.re)) +
      g (Real.exp (-k * w.re)) := fun a b =>
    (isExpBelow_of_bound (γ' := 0 + -k) (fun n => (hA a b n).bilinear
      (isExpBound_comp_exp hk hf hf0 n) (ContinuousLinearMap.lsmul ℝ ℝ)) (by linarith)).add
      (isExpBelow_of_bound (isExpBound_comp_exp hk hg hg0) (by linarith))
  rcases hσ with rfl | rfl
  · simpa using (isExpBelow_zero_iff.1 (hB a b)).2
  · refine isExpDecaying_neg_one_of_flip ((hB (-a) (a * Real.pi + b)).congr fun w _ => ?_)
    simp [endFlip]
    ring_nf

/-! ### The structure -/

/-- The entry of the structure on the contact planes. -/
def widthShear (x : Phase) : ℝ :=
  -(level x * (1 + 3 * direction x 1 ^ 2) / (2 * (2 + direction x 0 ^ 2)))

/-- The structure that acts on the contact planes by a matrix with this entry in both rows. -/
def widthStructure : Phase → Phase →L[ℝ] Phase :=
  planarStructure widthShear fun x => 2 * (1 + widthShear x ^ 2)

theorem isCylindrical_widthStructure : IsCylindrical widthStructure := by
  have hd (i : Fin 3) : ContDiffOn ℝ ∞ (fun x : Phase => direction x i) {x | x.2 ≠ 0} :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn contDiffOn_direction
  have ha : ContDiffOn ℝ ∞ widthShear {x | x.2 ≠ 0} :=
    ((contDiffOn_level.mul (contDiffOn_const.add (contDiffOn_const.mul ((hd 1).pow 2)))).div
      (contDiffOn_const.mul (contDiffOn_const.add ((hd 0).pow 2))) fun x _ => by positivity).neg
  have hs (x : Phase) (c : ℝ) (hc : 0 < c) : widthShear (x.1, c • x.2) = widthShear x := by
    simp only [widthShear, level_scale x hc, direction_scale x hc]
  exact isCylindrical_planarStructure ha (contDiffOn_const.mul (contDiffOn_const.add (ha.pow 2)))
    (fun x _ => by positivity) (fun x c _ hc => hs x c hc) fun x c _ hc => by simp only [hs x c hc]

/-! ### The map -/

/-- The parameter of the point that the boundary of the strip reaches. -/
def widthAngle (s : ℝ) : ℝ :=
  arctan (Real.exp (-(2 / Real.pi) * s))

theorem hasDerivAt_widthAngle (s : ℝ) : HasDerivAt widthAngle
    (-(2 / Real.pi) * (sin (widthAngle s) * cos (widthAngle s))) s := by
  refine (((hasDerivAt_id s).const_mul (-(2 / Real.pi))).exp.arctan).congr_deriv ?_
  rw [widthAngle, Real.sin_arctan, Real.cos_arctan, div_mul_div_comm, Real.mul_self_sqrt
    (by positivity)]
  simp
  ring

/-- The map in strip coordinates. -/
def widthLine (w : ℂ) : Phase :=
  ((2 / Real.pi * w.im + -1) • widthCurve (widthAngle w.re),
    !₂[Real.exp (6 / Real.pi * w.re), Real.exp (4 / Real.pi * w.re), 0])

/-- The covector points along the normal of the curve. -/
theorem widthLine_snd (w : ℂ) : ∃ r : ℝ, 0 < r ∧
    Real.exp (6 / Real.pi * w.re) = r * cos (widthAngle w.re) ∧
    Real.exp (4 / Real.pi * w.re) = r * sin (widthAngle w.re) := by
  have hc := Real.cos_arctan_pos (Real.exp (-(2 / Real.pi) * w.re))
  have ht : Real.exp (4 / Real.pi * w.re) =
      Real.exp (6 / Real.pi * w.re) * Real.tan (widthAngle w.re) := by
    rw [widthAngle, Real.tan_arctan, ← Real.exp_add]
    congr 1
    ring
  refine ⟨Real.exp (6 / Real.pi * w.re) / cos (widthAngle w.re), div_pos (Real.exp_pos _) hc,
    (div_mul_cancel₀ _ hc.ne').symm, ?_⟩
  rw [ht, Real.tan_eq_sin_div_cos]
  ring

/-- The derivative of the map along the strip. -/
def widthSpeed (w : ℂ) : Phase :=
  (((2 / Real.pi * w.im + -1) * (-(2 / Real.pi) *
      (sin (widthAngle w.re) * cos (widthAngle w.re)))) • deriv widthCurve (widthAngle w.re),
    !₂[6 / Real.pi * Real.exp (6 / Real.pi * w.re), 4 / Real.pi * Real.exp (4 / Real.pi * w.re), 0])

theorem hasFDerivAt_widthLine (w : ℂ) : HasFDerivAt widthLine
    (derivMap (widthSpeed w) ((2 / Real.pi) • widthCurve (widthAngle w.re), 0)) w := by
  have h1 : HasDerivAt (fun s => widthCurve (widthAngle s)) _ w.re :=
    (hasDerivAt_widthCurve _).differentiableAt.hasDerivAt.scomp w.re (hasDerivAt_widthAngle w.re)
  have h2 (k : ℝ) : HasDerivAt (fun s => Real.exp (k * s)) (k * Real.exp (k * w.re)) w.re :=
    (((hasDerivAt_id w.re).const_mul k).exp).congr_deriv (by simp [mul_comm])
  have h3 := hasDerivAt_vec (h2 (6 / Real.pi)) (h2 (4 / Real.pi)) (hasDerivAt_const w.re (0 : ℝ))
  have h4 := (((Complex.imCLM.hasFDerivAt (x := w)).const_mul (2 / Real.pi)).add_const (-1)).smul
    (h1.hasFDerivAt.comp w Complex.reCLM.hasFDerivAt)
  refine (h4.prodMk (h3.hasFDerivAt.comp w Complex.reCLM.hasFDerivAt)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp [derivMap_apply, widthSpeed]
  module

theorem direction_widthLine (w : ℂ) :
    direction (widthLine w) = !₂[cos (widthAngle w.re), sin (widthAngle w.re), 0] := by
  obtain ⟨r, hr, h1, h2⟩ := widthLine_snd w
  have hp : (widthLine w).2 = r • !₂[cos (widthAngle w.re), sin (widthAngle w.re), 0] := by
    rw [widthLine, h1, h2]
    ext i
    fin_cases i <;> simp
  rw [direction, hp, norm_smul, norm_vec_eq_one (by
    linear_combination Real.sin_sq_add_cos_sq (widthAngle w.re)), Real.norm_of_nonneg hr.le,
    mul_one, inv_smul_smul₀ hr.ne']

theorem widthLine_snd_ne_zero (w : ℂ) : (widthLine w).2 ≠ 0 := fun h => by
  have := congrArg (fun v : Space => v 0) h
  simp [widthLine] at this

/-- The map is holomorphic in strip coordinates. -/
theorem widthSpeed_add (w : ℂ) : widthSpeed w + widthStructure (widthLine w)
    ((2 / Real.pi) • widthCurve (widthAngle w.re), 0) = 0 := by
  have hd := direction_widthLine w
  have hx := widthLine_snd_ne_zero w
  have hn := norm_smul_direction hx
  set t := widthAngle w.re with ht
  set x := widthLine w with hxw
  set y := 2 / Real.pi * w.im + -1 with hy
  have h0 := Real.sin_sq_add_cos_sq t
  rw [hd] at hn
  have h1 : ‖x.2‖ * cos t = Real.exp (6 / Real.pi * w.re) := by
    simpa [hxw, widthLine] using congrArg (fun v : Space => v 0) hn
  have h2 : ‖x.2‖ * sin t = Real.exp (4 / Real.pi * w.re) := by
    simpa [hxw, widthLine] using congrArg (fun v : Space => v 1) hn
  have hl : level x = y * (2 + cos t ^ 2) := by
    rw [level, hd, hxw, widthLine, ← ht, ← hy, widthCurve, real_inner_smul_left, inner_vec]
    linear_combination 2 * y * h0
  have ha : widthShear x = -(y * (1 + 3 * sin t ^ 2) / 2) := by
    have : 2 + cos t ^ 2 ≠ 0 := by positivity
    simp only [widthShear, hl, hd]
    simp
    field_simp
  set n : Space := !₂[-sin t, cos t, 0]
  have hv : ∀ a : ℝ, ⟪direction x, a • n⟫ = 0 := fun a => by
    rw [hd, real_inner_smul_right, inner_vec]
    ring
  have hK : ((2 / Real.pi) • widthCurve t, (0 : Space)) =
      frameVector x (2 / Real.pi * (2 + cos t ^ 2)) 0
        ((-(4 / Real.pi) * (sin t * cos t)) • n) 0 := by
    rw [frameVector, hd]
    refine Prod.ext ?_ (by simp)
    ext i
    fin_cases i <;> simp [widthCurve, n]
    · linear_combination -2 / Real.pi * cos t * h0
    · ring
  rw [hK, widthStructure, planarStructure_frameVector hx _ _ (hv _) (inner_zero_right _)]
  have hb : (1 + widthShear x ^ 2) / (2 * (1 + widthShear x ^ 2)) = 1 / 2 := by
    have : 1 + widthShear x ^ 2 ≠ 0 := by positivity
    field_simp
  rw [hb, ha, frameVector, hd, widthSpeed, ← ht, ← hy, (hasDerivAt_widthCurve t).deriv, ← h1, ← h2]
  refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;> simp [n]
  · ring
  · ring
  · linear_combination -2 / Real.pi * ‖x.2‖ * cos t * h0
  · ring

/-! ### The disc -/

/-- A map that is holomorphic in strip coordinates is so on the half plane. -/
theorem fderivWithin_comp_halfLog {J : Phase → Phase →L[ℝ] Phase} (hJ : IsCylindrical J)
    {f : ℂ → Phase} {z : ℂ} (h : 0 ≤ z.im) (h0 : z ≠ 0) {a b : Phase}
    (hf : HasFDerivAt f (derivMap a b) (halfLog z)) (hx : (f (halfLog z)).2 ≠ 0)
    (hab : a + J (f (halfLog z)) b = 0) :
    fderivWithin ℝ (fun v => f (halfLog v)) upperHalf z 1 +
      J (f (halfLog z)) (fderivWithin ℝ (fun v => f (halfLog v)) upperHalf z I) = 0 := by
  have hd := hf.comp z ((hasDerivAt_halfLog h h0).hasFDerivAt.restrictScalars ℝ)
  have hba : J (f (halfLog z)) a = b := by
    rw [eq_neg_of_add_eq_zero_left hab, map_neg, hJ.apply_apply _ hx, neg_neg]
  have he : fderivWithin ℝ (fun v => f (halfLog v)) upperHalf z = _ :=
    hd.hasFDerivWithinAt.fderivWithin (uniqueDiffWithinAt_upper h)
  rw [he]
  simp [derivMap_apply, hba]
  rw [eq_neg_of_add_eq_zero_left hab]
  module

theorem widthCurve_add_pi (t : ℝ) : widthCurve (t + Real.pi) = -widthCurve t := by
  ext i
  fin_cases i <;> simp [widthCurve]

/-- On the two edges of the strip the map is on the cone over the lift. -/
theorem widthLine_mem_cone {w : ℂ} (hw : w.im = 0 ∨ w.im = Real.pi) :
    widthLine w ∈ conormalCone widthOval := by
  have hx := widthLine_snd_ne_zero w
  refine ⟨hx, ?_⟩
  rw [← norm_smul_direction hx, direction_widthLine]
  simp only [widthOval_apply, (hasDerivAt_widthCurve _).deriv, real_inner_smul_left, inner_vec]
  rcases hw with h | h
  · exact ⟨widthAngle w.re + Real.pi, by rw [widthCurve_add_pi]; simp [widthLine, h], by
      rw [Real.sin_add_pi, Real.cos_add_pi]; ring⟩
  · exact ⟨widthAngle w.re, by norm_num [widthLine, h], by ring⟩

/-- A real number other than zero is the exponential of a point on an edge of the strip. -/
theorem exists_exp_eq {s : ℝ} (hs : s ≠ 0) :
    ∃ w ∈ endStrip, (w.im = 0 ∨ w.im = Real.pi) ∧ Complex.exp w = s := by
  have hπ := Real.pi_pos
  rcases hs.lt_or_gt with h | h
  · refine ⟨(Real.log (-s) : ℝ) + Real.pi * I, by constructor <;> simp [hπ.le], by simp, ?_⟩
    rw [Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp, Real.exp_log (by linarith)]
    simp
  · refine ⟨(Real.log s : ℝ), by constructor <;> simp [hπ.le], by simp, ?_⟩
    rw [← Complex.ofReal_exp, Real.exp_log h]

theorem contDiff_widthLine : ContDiff ℝ ∞ widthLine := by
  have he (k : ℝ) : ContDiff ℝ ∞ fun w : ℂ => Real.exp (k * w.re) :=
    Real.contDiff_exp.comp (contDiff_const.mul Complex.reCLM.contDiff)
  refine ContDiff.prodMk (((contDiff_const.mul Complex.imCLM.contDiff).add contDiff_const).smul
    (contDiff_widthCurve.comp (Real.contDiff_arctan.comp (he _)))) ?_
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.contDiff.comp
    (contDiff_pi.2 fun i => ?_)
  fin_cases i
  · exact he _
  · exact he _
  · exact contDiff_const

/-- The ends of a map given in strip coordinates. -/
theorem isAsymptoticTo_comp_halfLog {K : SpaceKnot} {c : ReebChord K} {f G : ℂ → Phase} {σ : ℝ}
    (hG : IsExpDecaying σ G) (h : ∀ w ∈ endStrip, ((f w).1 - (chordCylinder c w).1,
      (Real.exp (c.length / Real.pi * w.re))⁻¹ • (f w).2 - (1 : ℝ) • c.start.2) = G w) :
    IsAsymptoticTo (fun z => f (halfLog z)) 0 σ c := by
  refine ⟨1, one_pos, fun n => ?_⟩
  obtain ⟨δ, hδ, C, R, hC⟩ := hG n
  refine ⟨δ, hδ, C, R, fun w hw hr => ?_⟩
  rw [iteratedFDerivWithin_congr (f := G) (fun v hv => ?_) hw]
  · exact hC w hw hr
  · simp only [← h v hv, Complex.ofReal_zero, zero_add, halfLog_exp hv.1 hv.2]

/-- At infinity the map converges to the cylinder over the long axis. -/
theorem isAsymptoticTo_top : IsAsymptoticTo (fun z => widthLine (halfLog z)) 0 1 longWidth := by
  refine isAsymptoticTo_comp_halfLog (isExpDecaying_comp_exp (k := 2 / Real.pi) (by positivity)
    (Or.inl rfl) (f := fun x => (widthCurve (arctan x) - widthCurve 0, (0 : Space)))
    (g := fun x => (0, x • !₂[0, 1, 0])) ?_ (by simp)
    (contDiff_const.prodMk (contDiff_id.smul contDiff_const)) (by simp) (2 / Real.pi) (-1))
      fun w _ => ?_
  · exact ((contDiff_widthCurve.comp Real.contDiff_arctan).sub contDiff_const).prodMk contDiff_const
  · refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;>
      simp [widthLine, widthAngle, chordCylinder, longWidth, widthCurve]
    · ring
    · rw [← Real.exp_neg, ← Real.exp_add]
      ring_nf

/-- At the origin it converges to the cylinder over the short axis. -/
theorem isAsymptoticTo_bot : IsAsymptoticTo (fun z => widthLine (halfLog z)) 0 (-1) shortWidth := by
  refine isAsymptoticTo_comp_halfLog (isExpDecaying_comp_exp (k := 2 / Real.pi) (by positivity)
    (Or.inr rfl) (f := fun x => (widthCurve (Real.pi / 2 - arctan x) - widthCurve (Real.pi / 2),
      (0 : Space))) (g := fun x => (0, x • !₂[1, 0, 0])) ?_ (by simp)
    (contDiff_const.prodMk (contDiff_id.smul contDiff_const)) (by simp) (2 / Real.pi) (-1))
    fun w _ => ?_
  · exact ((contDiff_widthCurve.comp (contDiff_const.sub Real.contDiff_arctan)).sub
      contDiff_const).prodMk contDiff_const
  · have hφ : widthAngle w.re = Real.pi / 2 - arctan (Real.exp (2 / Real.pi * w.re)) := by
      rw [← Real.arctan_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, widthAngle, neg_mul]
    refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;>
      simp [widthLine, hφ, chordCylinder, shortWidth, widthCurve]
    · ring
    · rw [← Real.exp_neg, ← Real.exp_add]
      ring_nf

/-- The strip from the short axis to the long one is a disc with one negative puncture. -/
def widthStrip : ConeDisc widthOval widthStructure where
  arity := 1
  puncture _ := 0
  puncture_strictMono := Subsingleton.strictMono (α := Fin 1) _
  toFun z := widthLine (halfLog z)
  positive := longWidth
  negative _ := shortWidth
  contDiffOn z hz := by
    have h0 : z ≠ 0 := by simpa using hz.2 0
    exact (contDiff_widthLine.contDiffAt.comp z ((((analyticAt_clog (mem_slitPlane hz.1
      h0)).contDiffAt.comp z (contDiffAt_const.mul contDiffAt_id)).add
        contDiffAt_const).restrict_scalars ℝ)).contDiffWithinAt
  fibre_ne_zero z _ := widthLine_snd_ne_zero _
  holomorphic z hz := fderivWithin_comp_halfLog isCylindrical_widthStructure hz.1
    (by simpa using hz.2 0) (hasFDerivAt_widthLine _) (widthLine_snd_ne_zero _) (widthSpeed_add _)
  boundary s hs := by
    obtain ⟨w, hw, hi, he⟩ := exists_exp_eq (hs 0)
    rw [← he, halfLog_exp hw.1 hw.2]
    exact widthLine_mem_cone hi
  asymptotic_positive := isAsymptoticTo_top
  asymptotic_negative _ := isAsymptoticTo_bot
  cylindrical := isCylindrical_widthStructure

theorem isRigid_widthStrip : widthStrip.IsRigid := by
  show longWidth.degree = ∑ _ : Fin 1, shortWidth.degree + 1
  simp [degree_longWidth, degree_shortWidth]

end KnotContact.RigidDiscs

end
