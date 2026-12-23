/-
A triangle in the plane between three lines, as a map of the closed disc with three marked points.
-/
import Canon.Lemmas.HeegaardFloer.PlaneModel

/-!
# A triangle in the plane

The triangle with vertices `0`, `1`, `i`, between the real axis, the line `re + im = 1` and the
imaginary axis, is the image of a map of the closed unit disc that sends `-i`, `i`, `-1` to `0`,
`1`, `i`, the arc of non-negative real part to the real axis, the arc from `i` to `-1` to the
oblique line and the arc from `-1` to `-i` to the imaginary axis.

## Main results

* `FloerAnalysis.PlaneTriangle.triangleDisk`: the map, with its values on the three arcs.
* `FloerAnalysis.PlaneTriangle.isBoundaryAngle_*`: along each arc the tangent line is constant.
* `FloerAnalysis.PlaneTriangle.isCornerAngle_*`: the interior angles are `π / 2`, `π / 4`, `π / 4`.
* `FloerAnalysis.PlaneTriangle.hasMultiplicity_iff_one`: the multiplicity inside the triangle is
  `1`; `hasMultiplicity_iff_zero`: it is `0` outside.
-/

noncomputable section

namespace FloerAnalysis

namespace PlaneTriangle

open Complex Metric Set HeegaardFloer HeegaardFloer.PlaneModel HeegaardFloer.ModelDisk
open scoped Real Topology Manifold

/-- The real axis. -/
def horizontal : Set ℂ := {w | w.im = 0}

/-- The imaginary axis. -/
def vertical : Set ℂ := {w | w.re = 0}

/-- The line through `1` and `i`. -/
def oblique : Set ℂ := {w | w.re + w.im = 1}

/-- The coordinates of the image of a point of the disc. -/
def triangleMap (z : ℂ) : ℂ :=
  ⟨max z.im 0 + min (1 - |z.im|) (max z.re 0) / 2, min (1 - |z.im|) (max (-z.re) 0)⟩

/-- The map of the disc onto the triangle. -/
def triangleDisk : C(closedBall (0 : ℂ) 1, ℂ) :=
  ⟨fun z => triangleMap z, by
    refine (Complex.equivRealProdCLM.symm.continuous.comp
      (f := fun z : closedBall (0 : ℂ) 1 => (max (z : ℂ).im 0 +
        min (1 - |(z : ℂ).im|) (max (z : ℂ).re 0) / 2,
        min (1 - |(z : ℂ).im|) (max (-(z : ℂ).re) 0))) (by fun_prop)).congr fun z => ?_
    apply Complex.ext <;> simp [triangleMap]⟩

/-- The value of the map at a point of the disc. -/
theorem triangleDisk_apply (z : closedBall (0 : ℂ) 1) : triangleDisk z = triangleMap z := rfl

/-- The imaginary part of a point of the disc lies between `-1` and `1`, and at a point of the
circle its distance to `±1` is at most the absolute value of the real part. -/
theorem one_sub_abs_im_le {z : ℂ} (hz : ‖z‖ = 1) : 0 ≤ 1 - |z.im| ∧ 1 - |z.im| ≤ |z.re| := by
  have h1 := Complex.abs_im_le_norm z
  have h2 : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at this
    nlinarith
  rw [hz] at h1
  refine ⟨by linarith, ?_⟩
  nlinarith [sq_abs z.re, sq_abs z.im, abs_nonneg z.re, abs_nonneg z.im]

/-- On the arc of non-negative real part the map runs along the real axis. -/
theorem triangleMap_right {z : ℂ} (hz : ‖z‖ = 1) (h : 0 ≤ z.re) :
    triangleMap z = ((1 + z.im) / 2 : ℝ) := by
  obtain ⟨h1, h2⟩ := one_sub_abs_im_le hz
  rw [abs_of_nonneg h] at h2
  apply Complex.ext
  · rw [ofReal_re]
    simp only [triangleMap]
    rw [max_eq_left h, min_eq_left h2]
    rcases le_total 0 z.im with hi | hi
    · rw [max_eq_left hi, abs_of_nonneg hi]; ring
    · rw [max_eq_right hi, abs_of_nonpos hi]; ring
  · rw [ofReal_im]
    simp only [triangleMap]
    rw [max_eq_right (neg_nonpos.2 h), min_eq_right h1]

/-- On the arc of non-positive real part the map takes `1 - |im|` as imaginary coordinate. -/
theorem triangleMap_left {z : ℂ} (hz : ‖z‖ = 1) (h : z.re ≤ 0) :
    triangleMap z = ⟨max z.im 0, 1 - |z.im|⟩ := by
  obtain ⟨h1, h2⟩ := one_sub_abs_im_le hz
  rw [abs_of_nonpos h] at h2
  simp only [triangleMap]
  rw [max_eq_right h, min_eq_right h1, max_eq_left (neg_nonneg.2 h), min_eq_left h2]
  simp

/-- The three arcs go to the three lines. -/
theorem triangleDisk_mem (z : closedBall (0 : ℂ) 1) (hz : ‖(z : ℂ)‖ = 1) :
    (0 ≤ (z : ℂ).re → triangleDisk z ∈ horizontal) ∧
      ((z : ℂ).re ≤ 0 → 0 ≤ (z : ℂ).im → triangleDisk z ∈ oblique) ∧
      ((z : ℂ).re ≤ 0 → (z : ℂ).im ≤ 0 → triangleDisk z ∈ vertical) := by
  refine ⟨fun h => ?_, fun h hi => ?_, fun h hi => ?_⟩
  · rw [triangleDisk_apply, triangleMap_right hz h]
    exact ofReal_im _
  · rw [triangleDisk_apply, triangleMap_left hz h]
    show max (z : ℂ).im 0 + (1 - |(z : ℂ).im|) = 1
    rw [max_eq_left hi, abs_of_nonneg hi]
    ring
  · rw [triangleDisk_apply, triangleMap_left hz h]
    exact max_eq_right hi

/-- The values at the three marked points. -/
theorem triangleMap_corners :
    triangleMap (-I) = 0 ∧ triangleMap I = 1 ∧ triangleMap (-1) = I := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Complex.ext <;> norm_num [triangleMap]

/-- The tangent vectors of the oblique line are the real multiples of `i - 1`. -/
theorem isTangentVector_oblique_iff {p τ : ℂ} (hp : p ∈ oblique) :
    IsTangentVector oblique p τ ↔ ∃ r : ℝ, τ = r * (I - 1) := by
  rw [isTangentVector_plane_iff]
  constructor
  · rintro ⟨γ, -, hγ, -, hd⟩
    have h1 : HasDerivAt (fun t => (γ t).re + (γ t).im) (τ.re + τ.im) 0 :=
      (reCLM.hasFDerivAt.comp_hasDerivAt 0 hd).add (imCLM.hasFDerivAt.comp_hasDerivAt 0 hd)
    have h2 : HasDerivAt (fun t => (γ t).re + (γ t).im) 0 0 := by
      simp only [show ∀ t, (γ t).re + (γ t).im = 1 from hγ]
      exact hasDerivAt_const 0 1
    have := h1.unique h2
    exact ⟨τ.im, by apply Complex.ext <;> simp; linarith⟩
  · rintro ⟨r, rfl⟩
    refine ⟨fun t => p + t * (r * (I - 1)), by simp, fun t => ?_, by fun_prop, ?_⟩
    · have : p.re + p.im = 1 := hp
      simp [oblique]
      linarith
    · simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const ((r : ℂ) * (I - 1))).const_add p

/-- The tangent vectors of the real axis. -/
theorem isTangentVector_horizontal_iff {p τ : ℂ} (hp : p ∈ horizontal) :
    IsTangentVector horizontal p τ ↔ ∃ r : ℝ, τ = r * 1 :=
  isTangentVector_real_iff_exists hp

/-- The tangent vectors of the imaginary axis. -/
theorem isTangentVector_vertical_iff {p τ : ℂ} (hp : p ∈ vertical) :
    IsTangentVector vertical p τ ↔ ∃ r : ℝ, τ = r * I :=
  isTangentVector_imag_iff_exists hp

/-- Along the first arc twice the argument of the tangent is constant, zero. -/
theorem isBoundaryAngle_horizontal :
    IsBoundaryAngle (fun p : Fin 1 → ℂ => p) (fun _ => horizontal) (planeDisk triangleDisk)
      (fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ)) (-(π / 2)) (π / 2) fun _ => 0 := by
  refine isBoundaryAngle_of (v := fun _ => 1) continuousOn_const fun t ht => ?_
  have h := (triangleDisk_mem (circlePt t) (norm_circlePt t)).1
    (by rw [re_circlePt]; exact cos_nonneg_of_mem ht)
  exact ⟨h, (isTangentVector_horizontal_iff h).2 ⟨1, by simp⟩, by simp⟩

/-- Along the arc from `i` to `-1` twice the argument of the tangent is constant, `3π / 2`. -/
theorem isBoundaryAngle_oblique :
    IsBoundaryAngle (fun p : Fin 1 → ℂ => p) (fun _ => oblique) (planeDisk triangleDisk)
      (fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ)) (π / 2) π fun _ => 3 * π / 2 := by
  refine isBoundaryAngle_of (v := fun _ => ((Real.sqrt 2)⁻¹ : ℝ) * (I - 1)) continuousOn_const
    fun t ht => ?_
  have h := (triangleDisk_mem (circlePt t) (norm_circlePt t)).2.1
    (by rw [re_circlePt]; exact cos_nonpos_of_mem ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩)
    (by rw [im_circlePt]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1, Real.pi_pos]) ht.2)
  refine ⟨h, (isTangentVector_oblique_iff h).2 ⟨_, rfl⟩, ?_⟩
  have he : Complex.exp (((3 * π / 2 : ℝ) : ℂ) * I) = -I := by
    rw [← coe_circlePt, coe_circlePt_three_pi_div_two]
  rw [he, mul_pow, ← ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num)]
  apply Complex.ext <;> norm_num [pow_two]

/-- Along the arc from `-1` to `-i` twice the argument of the tangent is constant, `π`. -/
theorem isBoundaryAngle_vertical :
    IsBoundaryAngle (fun p : Fin 1 → ℂ => p) (fun _ => vertical) (planeDisk triangleDisk)
      (fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ)) π (3 * π / 2) fun _ => π := by
  refine isBoundaryAngle_of (v := fun _ => I) continuousOn_const fun t ht => ?_
  have h := (triangleDisk_mem (circlePt t) (norm_circlePt t)).2.2
    (by rw [re_circlePt]; exact cos_nonpos_of_mem ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩)
    (by rw [im_circlePt, show Real.sin t = -Real.sin (t - π) by simp [Real.sin_sub_pi]]
        exact neg_nonpos.2 (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1])
          (by linarith [ht.2, Real.pi_pos])))
  exact ⟨h, (isTangentVector_vertical_iff h).2 ⟨1, by simp⟩, by simp⟩

/-- From the real axis to the imaginary axis at `0` the angle is `π / 2`. -/
theorem isCornerAngle_zero {Θ : ℝ} :
    IsCornerAngle (fun p : Fin 1 → ℂ => p) (fun _ => horizontal) (fun _ => vertical)
      (fun _ => (0 : ℂ)) Θ ↔ Θ = π / 2 := by
  rw [isCornerAngle_iff_of (va := 1) (vb := I) (by simp [horizontal])
    (fun τ => isTangentVector_horizontal_iff (by simp [horizontal]))
    (fun τ => isTangentVector_vertical_iff (by simp [vertical])) (by simp), lineAngle_one_I]

/-- From the oblique line to the real axis at `1` the angle is `π / 4`. -/
theorem isCornerAngle_one {Θ : ℝ} :
    IsCornerAngle (fun p : Fin 1 → ℂ => p) (fun _ => oblique) (fun _ => horizontal)
      (fun _ => (1 : ℂ)) Θ ↔ Θ = π / 4 := by
  rw [isCornerAngle_iff_of (va := I - 1) (vb := 1) (by simp [oblique])
    (fun τ => isTangentVector_oblique_iff (by simp [oblique]))
    (fun τ => isTangentVector_horizontal_iff (by simp [horizontal]))
    (by simp [Complex.normSq_apply])]
  have h : lineAngle (I - 1) 1 = π / 4 := by
    have hI : (I - 1 : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.im h
    have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have key : Complex.exp ((π / 4 : ℝ) * I) * (I - 1) = ((-Real.sqrt 2 : ℝ) : ℂ) * 1 := by
      rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_four,
        Real.sin_pi_div_four]
      apply Complex.ext <;> simp; ring
    have h1 := lineAngle_exp_mul hI (θ := π / 4) (by positivity) (by linarith [Real.pi_pos])
    rw [key] at h1
    have h2 := lineAngle_real_mul (a := I - 1) (b := 1) (r := 1) (s := -Real.sqrt 2)
      (by simp [Complex.normSq_apply]) one_ne_zero (by simp)
    rw [ofReal_one, one_mul] at h2
    exact h2.symm.trans h1
  rw [h]

/-- From the imaginary axis to the oblique line at `i` the angle is `π / 4`. -/
theorem isCornerAngle_I {Θ : ℝ} :
    IsCornerAngle (fun p : Fin 1 → ℂ => p) (fun _ => vertical) (fun _ => oblique)
      (fun _ => I) Θ ↔ Θ = π / 4 := by
  rw [isCornerAngle_iff_of (va := I) (vb := I - 1) (by simp [vertical])
    (fun τ => isTangentVector_vertical_iff (by simp [vertical]))
    (fun τ => isTangentVector_oblique_iff (by simp [oblique])) (by simp)]
  have h : lineAngle I (I - 1) = π / 4 := by
    have key : Complex.exp ((π / 4 : ℝ) * I) * I = ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (I - 1) := by
      rw [Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_four,
        Real.sin_pi_div_four]
      apply Complex.ext <;> simp
    have h1 := lineAngle_exp_mul I_ne_zero (θ := π / 4) (by positivity)
      (by linarith [Real.pi_pos])
    rw [key] at h1
    have h2 := lineAngle_real_mul (a := I) (b := I - 1) (r := 1) (s := Real.sqrt 2 / 2)
      (by simp) one_ne_zero (by positivity)
    rw [ofReal_one, one_mul] at h2
    exact h2.symm.trans h1
  rw [h]

/-- The point `a + b i` of the open triangle is reached only from `-b + a i`. -/
theorem diskExtension_eq_iff {w : ℂ} (ha : 0 < w.re) (hb : 0 < w.im) (hab : w.re + w.im < 1)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    diskExtension triangleDisk z = w ↔ z = ⟨-w.im, w.re⟩ := by
  have e : diskExtension triangleDisk z = triangleMap z := dif_pos hz
  rw [e]
  constructor
  · intro h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [triangleMap] at hre him
    have hneg : z.re < 0 := by
      by_contra hc
      rw [max_eq_right (neg_nonpos.2 (not_lt.1 hc))] at him
      linarith [min_le_right (1 - |z.im|) (0 : ℝ)]
    have hi1 : 0 ≤ 1 - |z.im| := by
      have := (Complex.abs_im_le_norm z).trans (mem_closedBall_zero_iff.1 hz)
      linarith
    rw [max_eq_right hneg.le, min_eq_right hi1, zero_div, add_zero] at hre
    have hpos : 0 < z.im := by
      by_contra hc
      rw [max_eq_right (not_lt.1 hc)] at hre
      linarith
    rw [max_eq_left hpos.le] at hre
    rw [max_eq_left (neg_nonneg.2 hneg.le), abs_of_pos hpos] at him
    rcases min_choice (1 - z.im) (-z.re) with hm | hm <;> rw [hm] at him
    · linarith
    · exact Complex.ext (by simp only; linarith) (by simp only; linarith)
  · rintro rfl
    apply Complex.ext <;> simp only [triangleMap]
    · rw [max_eq_left ha.le, max_eq_right (by linarith), min_eq_right
        (by rw [abs_of_pos ha]; linarith)]
      simp
    · rw [max_eq_left (by linarith), min_eq_right (by rw [abs_of_pos ha]; linarith), neg_neg]

/-- The multiplicity of the triangle at its interior points is `1`, and no other number. -/
theorem hasMultiplicity_iff_one {w : ℂ} (ha : 0 < w.re) (hb : 0 < w.im) (hab : w.re + w.im < 1)
    {n : ℤ} :
    HasMultiplicity (fun p : Fin 1 → ℂ => p) w (planeDisk triangleDisk) n ↔ n = 1 := by
  set z₀ : ℂ := ⟨-w.im, w.re⟩ with hz₀
  have hn : ‖z₀‖ < 1 := by
    have h1 : z₀ = (-w.im : ℝ) + (w.re : ℝ) * I := by apply Complex.ext <;> simp [hz₀]
    rw [h1]
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    simp [abs_of_pos ha, abs_of_pos hb]
    linarith
  refine hasMultiplicity_iff_of_crossing hn (fun z hz => diskExtension_eq_iff ha hb hab hz)
    (L := ((-I) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) ?_ (Or.inl rfl) ?_
  · have hev : diskExtension triangleDisk =ᶠ[𝓝 z₀] fun z => (-I) * z := by
      have o : IsOpen {z : ℂ | z.re < 0 ∧ 0 < z.im ∧ -z.re + z.im < 1} :=
        (isOpen_lt continuous_re continuous_const).inter
          ((isOpen_lt continuous_const continuous_im).inter
            (isOpen_lt (continuous_re.neg.add continuous_im) continuous_const))
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hn),
        o.mem_nhds (show z₀ ∈ _ from ⟨by simp [hz₀, hb], by simp [hz₀, ha],
          by simp [hz₀]; linarith⟩)] with z hz hzo
      obtain ⟨h1, h2, h3⟩ := hzo
      rw [show diskExtension triangleDisk z = triangleMap z from
        dif_pos (ball_subset_closedBall hz)]
      apply Complex.ext <;> simp only [triangleMap]
      · rw [max_eq_left h2.le, max_eq_right h1.le, min_eq_right
          (by rw [abs_of_pos h2]; linarith)]
        simp
      · rw [max_eq_left (neg_nonneg.2 h1.le), min_eq_right (by rw [abs_of_pos h2]; linarith)]
        simp
    exact (((-I) • ContinuousLinearMap.id ℂ ℂ).restrictScalars
      ℝ).hasFDerivAt.congr_of_eventuallyEq (hev.trans (Filter.Eventually.of_forall fun z => by
        simp))
  · have h : (((-I) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).det = 1 := by
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
    rw [h]
    norm_num

/-- The multiplicity of the triangle at a point outside is `0`, and no other number. -/
theorem hasMultiplicity_iff_zero {w : ℂ} (h : w.re < 0 ∨ w.im < 0 ∨ 1 < w.re + w.im) {n : ℤ} :
    HasMultiplicity (fun p : Fin 1 → ℂ => p) w (planeDisk triangleDisk) n ↔ n = 0 := by
  refine hasMultiplicity_iff_of_forall_ne fun z hz => ?_
  have hi1 : 0 ≤ 1 - |(z : ℂ).im| := by
    have := (Complex.abs_im_le_norm (z : ℂ)).trans (mem_closedBall_zero_iff.1 z.2)
    linarith
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp only [triangleDisk_apply, triangleMap] at hre him
  have a1 : 0 ≤ min (1 - |(z : ℂ).im|) (max (z : ℂ).re 0) := le_min hi1 (le_max_right _ _)
  have b1 : 0 ≤ min (1 - |(z : ℂ).im|) (max (-(z : ℂ).re) 0) := le_min hi1 (le_max_right _ _)
  have a2 := min_le_left (1 - |(z : ℂ).im|) (max (z : ℂ).re 0)
  have b2 := min_le_left (1 - |(z : ℂ).im|) (max (-(z : ℂ).re) 0)
  have c1 : 0 ≤ max (z : ℂ).im 0 := le_max_right _ _
  have c2 : max (z : ℂ).im 0 ≤ |(z : ℂ).im| := max_le (le_abs_self _) (abs_nonneg _)
  rcases h with h | h | h
  · linarith
  · linarith
  · rcases le_total 0 (z : ℂ).re with hr | hr
    · rw [max_eq_right (neg_nonpos.2 hr), min_eq_right hi1] at him
      linarith
    · rw [max_eq_right hr, min_eq_right hi1] at hre
      linarith

end PlaneTriangle

end FloerAnalysis
