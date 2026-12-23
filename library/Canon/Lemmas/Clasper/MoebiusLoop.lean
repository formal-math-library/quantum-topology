/-
The folded clasper: a graph clasper in `ℝ × ℂ` whose node is joined with itself by a half-twisted
band, so that the node and the band form a Möbius band.
-/
import Canon.Lemmas.Clasper.HexLattice
import Canon.Lemmas.Clasper.IncidenceGraph
import Canon.Lemmas.Clasper.SurgeryTube
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The folded clasper

An edge of a graph clasper may join a node with itself, and its band may be half-twisted.  The
flat model of a node with its three half bands is bent here by an explicit fold of `ℝ × ℂ`, which
wraps one direction of the plane around the vertical axis while turning the plane over, so that
the half bands at the slots `1` and `2` of the node meet after a half twist.  With a disk-leaf
at slot `0` this is a graph clasper for the empty link.

## Main definitions and results

* `Clasper.moebiusFold`, `Clasper.moebiusDeck`, `Clasper.moebiusFold_eq_iff`: the fold, and the
  screw motions that generate its identifications on the region of the chart domains.
* `Clasper.isAtlas_moebius`, `Clasper.moebiusLoop`: the folded star charts form an atlas, from
  `Clasper.isAtlas_folded`; the folded clasper.
* `Clasper.not_simplyConnectedSpace_moebiusLoop`: the node and the edges contain a circle around
  the vertical axis, which they do not meet.
* `Clasper.IsAtlas.not_injOn_of_ends`, `Clasper.exists_loop_of_ends`,
  `Clasper.moebiusLoop_not_injOn`: the star chart of a constituent joined with itself by an edge
  is not injective, and with one node, one disk-leaf and two edges some edge joins the node with
  itself.
* `Clasper.moebiusLoop_twist`: in every atlas of the folded clasper the band of an edge from the
  node to itself is half-twisted.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-! ### The fold -/

/-- The rate `π / L` at which the fold turns along its axis, `L = 13 √3 / 5` being the distance
between the midpoints of the bands at the slots `1` and `2` of a node. -/
def moebiusRate : ℝ := 5 * Real.pi / (13 * Real.sqrt 3)

/-- The square root of `3` is positive and its square is `3`. -/
private theorem sqrt_three' : 0 < Real.sqrt 3 ∧ Real.sqrt 3 * Real.sqrt 3 = 3 :=
  ⟨Real.sqrt_pos.2 (by norm_num), Real.mul_self_sqrt (by norm_num)⟩

/-- The rate of the fold is positive. -/
theorem moebiusRate_pos : 0 < moebiusRate := by
  unfold moebiusRate
  have := sqrt_three'.1
  have := Real.pi_pos
  positivity

/-- Along the distance `L = 13 √3 / 5` the fold turns by the angle `π`. -/
theorem moebiusRate_mul : moebiusRate * (13 * Real.sqrt 3 / 5) = Real.pi := by
  unfold moebiusRate
  have := sqrt_three'.1
  field_simp

/-- The fold: a map of `ℝ × ℂ` into itself which wraps the direction of the imaginary axis of
the plane around the vertical axis, with period `2 L`, while the plane through the line
`Re ζ = -13/10` of height `0` turns about that line, by a half turn in each period of the
wrapping.  It identifies each point with its images under the screw motion
`(h, ζ) ↦ (-h, -13/5 - conj ζ + i L)` and its powers. -/
def moebiusFold (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1 * Real.cos (moebiusRate * p.2.im) - (p.2.re + 13 / 10) * Real.sin (moebiusRate * p.2.im),
    ((12 + (p.2.re + 13 / 10) * Real.cos (moebiusRate * p.2.im) +
        p.1 * Real.sin (moebiusRate * p.2.im) : ℝ) : ℂ) *
      Complex.exp (((2 * (moebiusRate * p.2.im) : ℝ) : ℂ) * Complex.I))

/-- The distance of a point of the image of the fold from the vertical axis. -/
def moebiusRadius (p : ℝ × ℂ) : ℝ :=
  12 + (p.2.re + 13 / 10) * Real.cos (moebiusRate * p.2.im) +
    p.1 * Real.sin (moebiusRate * p.2.im)

/-- The fold is smooth. -/
theorem contDiff_moebiusFold : ContDiff ℝ ∞ moebiusFold := by
  have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun p : ℝ × ℂ => moebiusRate * p.2.im :=
    contDiff_const.mul (Complex.imCLM.contDiff.comp contDiff_snd)
  have hcos : ContDiff ℝ ∞ fun p : ℝ × ℂ => Real.cos (moebiusRate * p.2.im) :=
    Real.contDiff_cos.comp him
  have hsin : ContDiff ℝ ∞ fun p : ℝ × ℂ => Real.sin (moebiusRate * p.2.im) :=
    Real.contDiff_sin.comp him
  unfold moebiusFold
  refine ContDiff.prodMk ?_ ?_
  · exact (contDiff_fst.mul hcos).sub ((hre.add contDiff_const).mul hsin)
  · refine ContDiff.mul ?_ ?_
    · exact Complex.ofRealCLM.contDiff.comp
        ((contDiff_const.add ((hre.add contDiff_const).mul hcos)).add (contDiff_fst.mul hsin))
    · exact Complex.contDiff_exp.comp
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul him)).mul contDiff_const)

/-- The Jacobian determinant of the fold. -/
theorem det_fderiv_moebiusFold (p : ℝ × ℂ) :
    (fderiv ℝ moebiusFold p).det = 2 * moebiusRate * moebiusRadius p := by
  have h1 : HasFDerivAt (fun y : ℝ × ℂ => y.1) (ContinuousLinearMap.fst ℝ ℝ ℂ) p := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun y : ℝ × ℂ => y.2) (ContinuousLinearMap.snd ℝ ℝ ℂ) p := hasFDerivAt_snd
  have hre := Complex.reCLM.hasFDerivAt.comp p h2
  have him := Complex.imCLM.hasFDerivAt.comp p h2
  have hθ := him.const_mul moebiusRate
  have hcos := hθ.cos
  have hsin := hθ.sin
  have hu := hre.add_const (13 / 10 : ℝ)
  have hH := (h1.mul hcos).sub (hu.mul hsin)
  have hr := ((hu.mul hcos).const_add 12).add (h1.mul hsin)
  have hρ := Complex.ofRealCLM.hasFDerivAt.comp p hr
  have hexp := ((Complex.ofRealCLM.hasFDerivAt.comp p (hθ.const_mul 2)).mul_const Complex.I).cexp
  have h := hH.prodMk (hρ.mul hexp)
  have hst : HasFDerivAt moebiusFold _ p := h
  rw [hst.fderiv]
  have hcs := Real.sin_sq_add_cos_sq (moebiusRate * p.2.im)
  have hcs2 := Real.sin_sq_add_cos_sq (2 * (moebiusRate * p.2.im))
  rw [ContinuousLinearMap.det, Manifold3.det_eq_det_matrix, Matrix.det_fin_three]
  simp [Manifold3.realComplexBasis_repr_zero, Manifold3.realComplexBasis_repr_one,
    Manifold3.realComplexBasis_repr_two, Manifold3.realComplexBasis_zero,
    Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two]
  have hc1 : (Complex.cos ((moebiusRate : ℂ) * (p.2.im : ℂ))).re =
      Real.cos (moebiusRate * p.2.im) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_cos, Complex.ofReal_re]
  have hc2 : (Complex.cos ((moebiusRate : ℂ) * (p.2.im : ℂ))).im = 0 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_cos, Complex.ofReal_im]
  have hs1 : (Complex.sin ((moebiusRate : ℂ) * (p.2.im : ℂ))).re =
      Real.sin (moebiusRate * p.2.im) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sin, Complex.ofReal_re]
  have hs2 : (Complex.sin ((moebiusRate : ℂ) * (p.2.im : ℂ))).im = 0 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sin, Complex.ofReal_im]
  have hcast : (2 * ((moebiusRate : ℂ) * (p.2.im : ℂ)) : ℂ) =
      ((2 * (moebiusRate * p.2.im) : ℝ) : ℂ) := by
    push_cast
    ring
  have he1 : (Complex.exp (2 * ((moebiusRate : ℂ) * (p.2.im : ℂ)) * Complex.I)).re =
      Real.cos (2 * (moebiusRate * p.2.im)) := by
    rw [hcast, Complex.exp_ofReal_mul_I_re]
  have he2 : (Complex.exp (2 * ((moebiusRate : ℂ) * (p.2.im : ℂ)) * Complex.I)).im =
      Real.sin (2 * (moebiusRate * p.2.im)) := by
    rw [hcast, Complex.exp_ofReal_mul_I_im]
  simp only [hc1, hc2, hs1, hs2, he1, he2]
  unfold moebiusRadius
  linear_combination
    (2 * moebiusRate * (12 + (p.2.re + 13 / 10) * Real.cos (moebiusRate * p.2.im) +
        p.1 * Real.sin (moebiusRate * p.2.im)) *
      (Real.cos (2 * (moebiusRate * p.2.im)) ^ 2 +
        Real.sin (2 * (moebiusRate * p.2.im)) ^ 2)) * hcs +
    (2 * moebiusRate * (12 + (p.2.re + 13 / 10) * Real.cos (moebiusRate * p.2.im) +
        p.1 * Real.sin (moebiusRate * p.2.im))) * hcs2

/-- The fold preserves the standard orientation of `ℝ × ℂ` wherever its radius is positive. -/
theorem preservesAt_moebiusFold {p : ℝ × ℂ} (hp : 0 < moebiusRadius p) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      moebiusFold p := by
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  rw [det_fderiv_moebiusFold]
  have := moebiusRate_pos
  positivity

/-- The part of `ℝ × ℂ` that contains the chart domains of the folded clasper. -/
def moebiusRegion : Set (ℝ × ℂ) :=
  {p | |p.1| < 1 ∧ -21 / 5 < p.2.re ∧ p.2.re < 47 / 5 ∧ |p.2.im| < 21 / 5}

/-- The image of the region of the chart domains under the fold stays away from the vertical
axis. -/
theorem moebiusRadius_pos {p : ℝ × ℂ} (hp : p ∈ moebiusRegion) : 0 < moebiusRadius p := by
  obtain ⟨h1, h2, h3, -⟩ := hp
  rw [abs_lt] at h1
  unfold moebiusRadius
  have hc := Real.cos_le_one (moebiusRate * p.2.im)
  have hc' := Real.neg_one_le_cos (moebiusRate * p.2.im)
  have hs := Real.sin_le_one (moebiusRate * p.2.im)
  have hs' := Real.neg_one_le_sin (moebiusRate * p.2.im)
  have e1 : -(107 / 10) ≤ (p.2.re + 13 / 10) * Real.cos (moebiusRate * p.2.im) := by
    rcases le_total 0 (p.2.re + 13 / 10) with h | h
    · nlinarith
    · nlinarith
  have e2 : -1 ≤ p.1 * Real.sin (moebiusRate * p.2.im) := by
    rcases le_total 0 p.1 with h | h
    · nlinarith
    · nlinarith
  linarith

/-! ### The screw motions -/

/-- The direction of slot `1`. -/
private theorem slotDir_one'' : slotDir 1 = ⟨-1 / 2, Real.sqrt 3 / 2⟩ := by
  simpa using slotDir_eq_cases 1

/-- The direction of slot `2`. -/
private theorem slotDir_two'' : slotDir 2 = ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ := by
  simpa using slotDir_eq_cases 2

/-- The screw motions under which the fold is invariant: for `n = 1, 2` the half turn about the
line `Re ζ = -13/10` of height `0`, followed by the translation along this line which carries the
point `0` to the point `26/5 · slotDir n`; for `n = 0` the identity. -/
def moebiusDeck (n : Fin 3) (p : ℝ × ℂ) : ℝ × ℂ :=
  if n = 0 then p else (-p.1, 26 / 5 * slotDir n - (starRingEnd ℂ) p.2)

/-- The screw motion of index `0` is the identity. -/
theorem moebiusDeck_zero (p : ℝ × ℂ) : moebiusDeck 0 p = p := by
  simp [moebiusDeck]

/-- The screw motion of index `1` in coordinates: the half turn about the line `Re ζ = -13/10`
of height `0`, followed by the translation by `L = 13 √3 / 5` along it. -/
theorem moebiusDeck_one (p : ℝ × ℂ) :
    moebiusDeck 1 p = (-p.1, ⟨-13 / 5 - p.2.re, p.2.im + 13 * Real.sqrt 3 / 5⟩) := by
  unfold moebiusDeck
  rw [if_neg (by decide), slotDir_one'']
  refine Prod.ext rfl (Complex.ext ?_ ?_)
  · simp
    ring
  · simp
    ring

/-- The screw motion of index `2` in coordinates: the half turn about the line `Re ζ = -13/10`
of height `0`, followed by the translation by `-L = -13 √3 / 5` along it. -/
theorem moebiusDeck_two (p : ℝ × ℂ) :
    moebiusDeck 2 p = (-p.1, ⟨-13 / 5 - p.2.re, p.2.im - 13 * Real.sqrt 3 / 5⟩) := by
  unfold moebiusDeck
  rw [if_neg (by decide), slotDir_two'']
  refine Prod.ext rfl (Complex.ext ?_ ?_)
  · simp
    ring
  · simp
    ring

/-- The fold is invariant under the screw motions. -/
theorem moebiusFold_moebiusDeck (n : Fin 3) (p : ℝ × ℂ) :
    moebiusFold (moebiusDeck n p) = moebiusFold p := by
  have hπ := moebiusRate_mul
  have key : ∀ s : ℝ, (s = 1 ∨ s = -1) →
      moebiusFold (-p.1, ⟨-13 / 5 - p.2.re, p.2.im + s * (13 * Real.sqrt 3 / 5)⟩) =
        moebiusFold p := by
    intro s hs
    have hθ : moebiusRate * (p.2.im + s * (13 * Real.sqrt 3 / 5)) =
        moebiusRate * p.2.im + s * Real.pi := by
      rw [← hπ]
      ring
    have hc : Real.cos (moebiusRate * p.2.im + s * Real.pi) = -Real.cos (moebiusRate * p.2.im) := by
      rcases hs with rfl | rfl
      · rw [one_mul, Real.cos_add_pi]
      · rw [neg_one_mul, ← sub_eq_add_neg, Real.cos_sub_pi]
    have hsn : Real.sin (moebiusRate * p.2.im + s * Real.pi) =
        -Real.sin (moebiusRate * p.2.im) := by
      rcases hs with rfl | rfl
      · rw [one_mul, Real.sin_add_pi]
      · rw [neg_one_mul, ← sub_eq_add_neg, Real.sin_sub_pi]
    have he : Complex.exp (((2 * (moebiusRate * p.2.im + s * Real.pi) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((2 * (moebiusRate * p.2.im) : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      rcases hs with rfl | rfl
      · exact ⟨1, by push_cast; ring⟩
      · exact ⟨-1, by push_cast; ring⟩
    unfold moebiusFold
    simp only [hθ, hc, hsn, he]
    refine Prod.ext ?_ ?_
    · show -p.1 * -Real.cos (moebiusRate * p.2.im) -
        (-13 / 5 - p.2.re + 13 / 10) * -Real.sin (moebiusRate * p.2.im) = _
      ring
    · show ((12 + (-13 / 5 - p.2.re + 13 / 10) * -Real.cos (moebiusRate * p.2.im) +
        -p.1 * -Real.sin (moebiusRate * p.2.im) : ℝ) : ℂ) * _ = _
      congr 2
      ring
  fin_cases n
  · rw [show ((⟨0, by decide⟩ : Fin 3)) = 0 from rfl, moebiusDeck_zero]
  · rw [show ((⟨1, by decide⟩ : Fin 3)) = 1 from rfl, moebiusDeck_one]
    have := key 1 (Or.inl rfl)
    rw [one_mul] at this
    exact this
  · rw [show ((⟨2, by decide⟩ : Fin 3)) = 2 from rfl, moebiusDeck_two]
    have := key (-1) (Or.inr rfl)
    rw [neg_one_mul, ← sub_eq_add_neg] at this
    exact this

/-- The fold identifies two points of the region of the chart domains exactly when a screw
motion carries one to the other. -/
theorem moebiusFold_eq_iff {p p' : ℝ × ℂ} (hp : p ∈ moebiusRegion) (hp' : p' ∈ moebiusRegion) :
    moebiusFold p = moebiusFold p' ↔ ∃ n : Fin 3, moebiusDeck n p = p' := by
  constructor
  · intro h
    have hr := moebiusRadius_pos hp
    have hr' := moebiusRadius_pos hp'
    have h1 : (moebiusFold p).1 = (moebiusFold p').1 := congrArg Prod.fst h
    have h2 : (moebiusFold p).2 = (moebiusFold p').2 := congrArg Prod.snd h
    simp only [moebiusFold] at h1 h2
    have h2' : ((moebiusRadius p : ℝ) : ℂ) *
        Complex.exp (((2 * (moebiusRate * p.2.im) : ℝ) : ℂ) * Complex.I) =
        ((moebiusRadius p' : ℝ) : ℂ) *
          Complex.exp (((2 * (moebiusRate * p'.2.im) : ℝ) : ℂ) * Complex.I) := h2
    have h4 := congrArg norm h2'
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one,
      mul_one, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr.le,
      Real.norm_of_nonneg hr'.le] at h4
    rw [h4] at h2'
    have hne : ((moebiusRadius p' : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr'.ne'
    have h5 := mul_left_cancel₀ hne h2'
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h5
    have h6 : moebiusRate * p.2.im = moebiusRate * p'.2.im + n * Real.pi := by
      have := congrArg Complex.im hn
      simp at this
      linarith
    -- the number of half turns is `0`, `1` or `-1`
    have hκ := moebiusRate_pos
    have hπ := moebiusRate_mul
    have h3 := sqrt_three'.2
    have h3pos := sqrt_three'.1
    have h3lb : (17 / 10 : ℝ) < Real.sqrt 3 := by nlinarith
    have hy : p.2.im - p'.2.im = n * (13 * Real.sqrt 3 / 5) := by
      have e : moebiusRate * (p.2.im - p'.2.im) = moebiusRate * (n * (13 * Real.sqrt 3 / 5)) := by
        rw [mul_sub, h6, mul_left_comm, hπ]
        ring
      exact mul_left_cancel₀ hκ.ne' e
    have hb := (abs_lt.1 hp.2.2.2)
    have hb' := (abs_lt.1 hp'.2.2.2)
    have hn1 : n < 2 := by
      by_contra hcon
      have : (2 : ℝ) ≤ n := by exact_mod_cast not_lt.1 hcon
      nlinarith
    have hn2 : -2 < n := by
      by_contra hcon
      have : (n : ℝ) ≤ -2 := by exact_mod_cast not_lt.1 hcon
      nlinarith
    have hcs := Real.sin_sq_add_cos_sq (moebiusRate * p'.2.im)
    unfold moebiusRadius at h4
    interval_cases n
    · -- one half turn backwards
      refine ⟨1, ?_⟩
      rw [moebiusDeck_one]
      have hθ : moebiusRate * p.2.im = moebiusRate * p'.2.im - Real.pi := by
        rw [h6]
        push_cast
        ring
      rw [hθ, Real.cos_sub_pi, Real.sin_sub_pi] at h1 h4
      set c := Real.cos (moebiusRate * p'.2.im)
      set s := Real.sin (moebiusRate * p'.2.im)
      have e1 : p'.1 = -p.1 := by
        linear_combination (-c) * h1 + (-s) * h4 - (p.1 + p'.1) * hcs
      have e2 : p'.2.re = -13 / 5 - p.2.re := by
        linear_combination s * h1 + (-c) * h4 - (p.2.re + p'.2.re + 13 / 5) * hcs
      refine Prod.ext e1.symm (Complex.ext e2.symm ?_)
      show p.2.im + 13 * Real.sqrt 3 / 5 = p'.2.im
      push_cast at hy
      linarith
    · -- no half turn
      refine ⟨0, ?_⟩
      rw [moebiusDeck_zero]
      have hθ : moebiusRate * p.2.im = moebiusRate * p'.2.im := by
        rw [h6]
        push_cast
        ring
      rw [hθ] at h1 h4
      set c := Real.cos (moebiusRate * p'.2.im)
      set s := Real.sin (moebiusRate * p'.2.im)
      have e1 : p.1 = p'.1 := by
        linear_combination c * h1 + s * h4 + (p'.1 - p.1) * hcs
      have e2 : p.2.re = p'.2.re := by
        linear_combination (-s) * h1 + c * h4 + (p'.2.re - p.2.re) * hcs
      refine Prod.ext e1 (Complex.ext e2 ?_)
      push_cast at hy
      linarith
    · -- one half turn forwards
      refine ⟨2, ?_⟩
      rw [moebiusDeck_two]
      have hθ : moebiusRate * p.2.im = moebiusRate * p'.2.im + Real.pi := by
        rw [h6]
        push_cast
        ring
      rw [hθ, Real.cos_add_pi, Real.sin_add_pi] at h1 h4
      set c := Real.cos (moebiusRate * p'.2.im)
      set s := Real.sin (moebiusRate * p'.2.im)
      have e1 : p'.1 = -p.1 := by
        linear_combination (-c) * h1 + (-s) * h4 - (p.1 + p'.1) * hcs
      have e2 : p'.2.re = -13 / 5 - p.2.re := by
        linear_combination s * h1 + (-c) * h4 - (p.2.re + p'.2.re + 13 / 5) * hcs
      refine Prod.ext e1.symm (Complex.ext e2.symm ?_)
      show p.2.im - 13 * Real.sqrt 3 / 5 = p'.2.im
      push_cast at hy
      linarith
  · rintro ⟨n, rfl⟩
    exact (moebiusFold_moebiusDeck n p).symm

/-! ### The folded clasper -/

/-- The incidences of the folded clasper: the disk-leaf and slot `0` of the node are the two ends
of the edge `0`, and the slots `1` and `2` of the node are the two ends of the edge `1`. -/
def moebiusEnds : Fin 0 ⊕ Fin 1 ⊕ Fin 1 × Fin 3 ≃ Fin 2 × Bool where
  toFun := Sum.elim (fun l => l.elim0) (Sum.elim (fun _ => (0, false))
    (fun vs => if vs.2 = 0 then (0, true) else if vs.2 = 1 then (1, false) else (1, true)))
  invFun eb := if eb.1 = 0 then
      (if eb.2 then Sum.inr (Sum.inr (0, 0)) else Sum.inr (Sum.inl 0))
    else (if eb.2 then Sum.inr (Sum.inr (0, 2)) else Sum.inr (Sum.inr (0, 1)))
  left_inv := by decide
  right_inv := by decide

/-- The twists of the folded clasper: the band of the edge `1`, from the node to itself, is
half-twisted. -/
def moebiusTwist (e : Fin 2) : Bool := decide (e = 1)

/-- The positions of the chart domains before folding: the node at the point `0` and the
disk-leaf at the point `26/5`, facing slot `0` of the node. -/
def moebiusPlace : Fin 0 ⊕ Fin 1 ⊕ Fin 1 → ℝ × ℂ → ℝ × ℂ :=
  Sum.elim (fun l => l.elim0) (Sum.elim (fun _ => rigidChart (-1) (26 / 5)) (fun _ => id))

/-- The points of the domain of a star chart have height less than `1` in absolute value. -/
theorem abs_fst_lt_one_of_mem_chartDomain {nl nd nn : ℕ} (c : Fin nl ⊕ Fin nd ⊕ Fin nn)
    {p : ℝ × ℂ} (hp : p ∈ chartDomain c) : |p.1| < 1 := by
  have hdisk : ∀ {q : ℝ × ℂ}, q ∈ diskLeafDomain → |q.1| < 1 := by
    rintro q (⟨h1, -⟩ | ⟨h1, -⟩)
    · exact h1
    · exact h1
  rcases c with l | d | v
  · exact hdisk (show p ∈ leafDomain from hp).1
  · exact hdisk hp
  · rcases (show p ∈ nodeDomain from hp) with ⟨h1, -⟩ | h
    · exact h1
    · obtain ⟨j, q, hq, rfl⟩ := Set.mem_iUnion.1 h
      exact hq.1

/-- Before folding, the chart domains of the node and of the disk-leaf lie in the region
`moebiusRegion`. -/
theorem moebiusPlace_mem_moebiusRegion (c : Fin 0 ⊕ Fin 1 ⊕ Fin 1) {p : ℝ × ℂ}
    (hp : p ∈ chartDomain c) : moebiusPlace c p ∈ moebiusRegion := by
  have h1 := abs_fst_lt_one_of_mem_chartDomain c hp
  have h2 := norm_lt_of_mem_chartDomain c hp
  have hre := abs_lt.1 ((Complex.abs_re_le_norm p.2).trans_lt h2)
  have him := (Complex.abs_im_le_norm p.2).trans_lt h2
  rcases c with l | d | v
  · exact l.elim0
  · refine ⟨h1, ?_, ?_, ?_⟩
    · show -21 / 5 < ((-1 : ℂ) * p.2 + 26 / 5).re
      simp
      linarith [hre.2]
    · show ((-1 : ℂ) * p.2 + 26 / 5).re < 47 / 5
      simp
      linarith [hre.1]
    · show |((-1 : ℂ) * p.2 + 26 / 5).im| < 21 / 5
      simpa using him
  · exact ⟨h1, show -21 / 5 < p.2.re by linarith [hre.1], show p.2.re < 47 / 5 by linarith [hre.2],
      him⟩

/-- The screw motion of index `2` carries the box around the band at slot `1` of the node onto
the box around the band at slot `2`, through the symmetry of the band that turns it over. -/
theorem moebiusDeck_two_slotRot (q : ℝ × ℂ) :
    moebiusDeck 2 (slotRot 1 q) = slotRot 2 (stdFlip true q) := by
  rw [moebiusDeck_two]
  simp only [slotRot, stdFlip, if_true, slotDir_one'', slotDir_two'']
  refine Prod.ext rfl (Complex.ext ?_ ?_)
  · simp
    ring
  · simp
    ring

/-- The screw motion of index `1` carries the box around the band at slot `2` of the node onto
the box around the band at slot `1`, through the symmetry of the band that turns it over. -/
theorem moebiusDeck_one_slotRot (q : ℝ × ℂ) :
    moebiusDeck 1 (slotRot 2 q) = slotRot 1 (stdFlip true q) := by
  rw [moebiusDeck_one]
  simp only [slotRot, stdFlip, if_true, slotDir_one'', slotDir_two'']
  refine Prod.ext rfl (Complex.ext ?_ ?_)
  · simp
    ring
  · simp
    ring

/-- The direction of slot `0`. -/
private theorem slotDir_zero'' : slotDir 0 = 1 := by
  simpa using slotDir_eq_cases 0

/-- The chart of the disk-leaf and the chart of the node agree on the box around the band at
slot `0`, through the half turn of the band. -/
theorem moebiusDeck_zero_rigidChart (q : ℝ × ℂ) :
    moebiusDeck 0 (rigidChart (-1) (26 / 5) (slotRot 0 q)) = slotRot 0 (stdFlip false q) := by
  rw [moebiusDeck_zero]
  simp only [rigidChart, slotRot, stdFlip, slotDir_zero'', Bool.false_eq_true, if_false]
  refine Prod.ext rfl ?_
  show -1 * (1 * q.2) + 26 / 5 = 1 * (26 / 5 - q.2)
  ring

/-- The chart of the node and the chart of the disk-leaf agree on the box around the band at
slot `0`, through the half turn of the band. -/
theorem moebiusDeck_zero_slotRot (q : ℝ × ℂ) :
    moebiusDeck 0 (slotRot 0 q) = rigidChart (-1) (26 / 5) (slotRot 0 (stdFlip false q)) := by
  rw [moebiusDeck_zero]
  simp only [rigidChart, slotRot, stdFlip, slotDir_zero'', Bool.false_eq_true, if_false]
  refine Prod.ext rfl ?_
  show 1 * q.2 = -1 * (1 * (26 / 5 - q.2)) + 26 / 5
  ring

/-- The screw motions carry the centre of the node and the centre of the disk-leaf far away from
the centre of the disk-leaf. -/
private theorem le_norm_deck_sub {n : Fin 3} (hn : n ≠ 0) :
    42 / 5 ≤ ‖(26 / 5 : ℂ) * slotDir n - 26 / 5‖ ∧
      42 / 5 ≤ ‖(26 / 5 : ℂ) * slotDir n - 52 / 5‖ := by
  have h3 := sqrt_three'.2
  have key : ∀ z : ℂ, (42 / 5 : ℝ) ^ 2 ≤ z.re * z.re + z.im * z.im → 42 / 5 ≤ ‖z‖ := by
    intro z hz
    have h1 := Complex.sq_norm z
    rw [Complex.normSq_apply] at h1
    by_contra hcon
    nlinarith [norm_nonneg z]
  fin_cases n
  · exact absurd rfl hn
  · rw [show ((⟨1, by decide⟩ : Fin 3)) = 1 from rfl, slotDir_one'']
    constructor
    · apply key
      simp
      nlinarith
    · apply key
      simp
      nlinarith
  · rw [show ((⟨2, by decide⟩ : Fin 3)) = 2 from rfl, slotDir_two'']
    constructor
    · apply key
      simp
      nlinarith
    · apply key
      simp
      nlinarith

/-- The number `26/5` is real. -/
private theorem conj_ofNat_div : (starRingEnd ℂ) (26 / 5 : ℂ) = 26 / 5 := by
  rw [map_div₀, Complex.conj_ofNat, Complex.conj_ofNat]

/-- The screw motions of index `1` and `2` do not carry a point of the chart domain of the
node or of the disk-leaf into the chart domain of the disk-leaf, nor a point of the chart
domain of the disk-leaf into that of the node. -/
private theorem deck_ne_of_norm {n : Fin 3} (hn : n ≠ 0) {p p' : ℝ × ℂ} (hp : ‖p.2‖ < 21 / 5)
    (hp' : ‖p'.2‖ < 21 / 5) :
    moebiusDeck n p ≠ rigidChart (-1) (26 / 5) p' ∧
      moebiusDeck n (rigidChart (-1) (26 / 5) p) ≠ p' ∧
      moebiusDeck n (rigidChart (-1) (26 / 5) p) ≠ rigidChart (-1) (26 / 5) p' := by
  obtain ⟨h1, h2⟩ := le_norm_deck_sub hn
  have hc : ‖(starRingEnd ℂ) p.2‖ < 21 / 5 := by rwa [RCLike.norm_conj]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have e := congrArg Prod.snd h
    simp only [moebiusDeck, if_neg hn, rigidChart] at e
    have e' : (26 / 5 : ℂ) * slotDir n - 26 / 5 = (starRingEnd ℂ) p.2 - p'.2 := by
      linear_combination e
    rw [e'] at h1
    linarith [norm_sub_le ((starRingEnd ℂ) p.2) p'.2]
  · have e := congrArg Prod.snd h
    simp only [moebiusDeck, if_neg hn, rigidChart, map_add, map_mul, map_neg, map_one,
      conj_ofNat_div] at e
    have e' : (26 / 5 : ℂ) * slotDir n - 26 / 5 = p'.2 - (starRingEnd ℂ) p.2 := by
      linear_combination e
    rw [e'] at h1
    linarith [norm_sub_le p'.2 ((starRingEnd ℂ) p.2)]
  · have e := congrArg Prod.snd h
    simp only [moebiusDeck, if_neg hn, rigidChart, map_add, map_mul, map_neg, map_one,
      conj_ofNat_div] at e
    have e' : (26 / 5 : ℂ) * slotDir n - 52 / 5 = -p'.2 - (starRingEnd ℂ) p.2 := by
      linear_combination e
    rw [e'] at h2
    have := norm_sub_le (-p'.2) ((starRingEnd ℂ) p.2)
    rw [norm_neg] at this
    linarith

/-- The folded charts of the node and of the disk-leaf form an atlas in which the band from the
node to itself is half-twisted. -/
theorem isAtlas_moebius :
    IsAtlas (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (∅ : Set (ℝ × ℂ))
      (fun l : Fin 0 => (moebiusFold ∘ moebiusPlace (Sum.inl l)) '' stdAnnulus)
      (fun d : Fin 1 => (moebiusFold ∘ moebiusPlace (Sum.inr (Sum.inl d))) '' stdDisc)
      (fun v : Fin 1 => (moebiusFold ∘ moebiusPlace (Sum.inr (Sum.inr v))) '' stdDisc)
      (fun e : Fin 2 =>
        (moebiusFold ∘ moebiusPlace (endConstituent (moebiusEnds.symm (e, false)))) ''
          (slotRot (endSlot (moebiusEnds.symm (e, false))) '' stdBand))
      moebiusEnds moebiusTwist (fun c => moebiusFold ∘ moebiusPlace c) := by
  have hsmooth : ∀ c : Fin 0 ⊕ Fin 1 ⊕ Fin 1, ContDiff ℝ ∞ (moebiusPlace c) := by
    rintro (l | d | v)
    · exact l.elim0
    · exact contDiff_rigidChart _ _
    · exact contDiff_id
  refine isAtlas_folded ∅ moebiusEnds moebiusTwist moebiusPlace moebiusDeck moebiusFold ?_
    (fun c => ((contDiff_moebiusFold.comp (hsmooth c)).contMDiff).contMDiffOn) ?_ ?_ ?_ ?_
    (fun l => l.elim0) (fun _ _ _ => Set.notMem_empty _)
    (fun _ => ⟨∅, by simp, fun p _ => by simp⟩)
  · rintro (l | d | v)
    · exact l.elim0
    · exact rigidChart_injective (by norm_num) _
    · exact Function.injective_id
  · intro c p hp
    have hF := preservesAt_moebiusFold (moebiusRadius_pos (moebiusPlace_mem_moebiusRegion c hp))
    have hFd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) moebiusFold (moebiusPlace c p) :=
      (contDiff_moebiusFold.contMDiff.mdifferentiable (by simp)) _
    have hρd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (moebiusPlace c) p :=
      ((hsmooth c).contMDiff.mdifferentiable (by simp)) _
    refine Manifold.Orientation.PreservesAt.comp hF ?_ hFd hρd
    rcases c with l | d | v
    · exact l.elim0
    · exact preservesAt_rigidChart (by norm_num) _ p
    · exact Manifold.Orientation.preservesAt_id _ p
  · intro c c' p p' hp hp'
    exact moebiusFold_eq_iff (moebiusPlace_mem_moebiusRegion c hp)
      (moebiusPlace_mem_moebiusRegion c' hp')
  · rintro (l | d | ⟨v, k⟩) (l' | d' | ⟨v', k'⟩) hxy he
    all_goals first | exact l.elim0 | exact l'.elim0 | skip
    · exact absurd (by rw [Subsingleton.elim d d']) hxy
    · obtain rfl := Subsingleton.elim d 0
      obtain rfl := Subsingleton.elim v' 0
      fin_cases k'
      · exact ⟨0, moebiusDeck_zero_rigidChart⟩
      · exact absurd he (by decide)
      · exact absurd he (by decide)
    · obtain rfl := Subsingleton.elim d' 0
      obtain rfl := Subsingleton.elim v 0
      fin_cases k
      · exact ⟨0, moebiusDeck_zero_slotRot⟩
      · exact absurd he (by decide)
      · exact absurd he (by decide)
    · obtain rfl := Subsingleton.elim v 0
      obtain rfl := Subsingleton.elim v' 0
      fin_cases k <;> fin_cases k'
      · exact absurd rfl hxy
      · exact absurd he (by decide)
      · exact absurd he (by decide)
      · exact absurd he (by decide)
      · exact absurd rfl hxy
      · exact ⟨2, moebiusDeck_two_slotRot⟩
      · exact absurd he (by decide)
      · exact ⟨1, moebiusDeck_one_slotRot⟩
      · exact absurd rfl hxy
  · intro n c c' p p' hp hp' h
    have hN := norm_lt_of_mem_chartDomain c hp
    have hN' := norm_lt_of_mem_chartDomain c' hp'
    rcases c with l | d | v
    · exact l.elim0
    · rcases c' with l' | d' | v'
      · exact l'.elim0
      · by_cases hn : n = 0
        · subst hn
          rw [moebiusDeck_zero] at h
          exact Or.inl ⟨by rw [Subsingleton.elim d d'],
            rigidChart_injective (by norm_num) _ h⟩
        · exact absurd h (deck_ne_of_norm hn hN hN').2.2
      · by_cases hn : n = 0
        · subst hn
          obtain rfl := Subsingleton.elim d 0
          obtain rfl := Subsingleton.elim v' 0
          exact Or.inr ⟨Sum.inr (Sum.inl 0), Sum.inr (Sum.inr (0, 0)), by simp, by decide, rfl,
            rfl, moebiusDeck_zero_rigidChart⟩
        · exact absurd h (deck_ne_of_norm hn hN hN').2.1
    · rcases c' with l' | d' | v'
      · exact l'.elim0
      · by_cases hn : n = 0
        · subst hn
          obtain rfl := Subsingleton.elim d' 0
          obtain rfl := Subsingleton.elim v 0
          exact Or.inr ⟨Sum.inr (Sum.inr (0, 0)), Sum.inr (Sum.inl 0), by simp, by decide, rfl,
            rfl, moebiusDeck_zero_slotRot⟩
        · exact absurd h (deck_ne_of_norm hn hN hN').1
      · obtain rfl := Subsingleton.elim v 0
        obtain rfl := Subsingleton.elim v' 0
        fin_cases n
        · left
          exact ⟨rfl, by simpa [moebiusDeck_zero, moebiusPlace] using h⟩
        · exact Or.inr ⟨Sum.inr (Sum.inr (0, 2)), Sum.inr (Sum.inr (0, 1)), by simp, by decide, rfl,
            rfl, moebiusDeck_one_slotRot⟩
        · exact Or.inr ⟨Sum.inr (Sum.inr (0, 1)), Sum.inr (Sum.inr (0, 2)), by simp, by decide, rfl,
            rfl, moebiusDeck_two_slotRot⟩

/-- The folded clasper: the graph clasper for the empty link in `ℝ × ℂ` with one node, one
disk-leaf joined to slot `0` of the node, and one edge from slot `1` of the node to its slot `2`
whose band is half-twisted.  The node and this band form a Möbius band. -/
def moebiusLoop :
    GraphClasper (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (∅ : Set (ℝ × ℂ)) where
  numLeaves := 0
  numDiskLeaves := 1
  numNodes := 1
  numEdges := 2
  leaf := fun l => (moebiusFold ∘ moebiusPlace (Sum.inl l)) '' stdAnnulus
  diskLeaf := fun d => (moebiusFold ∘ moebiusPlace (Sum.inr (Sum.inl d))) '' stdDisc
  node := fun v => (moebiusFold ∘ moebiusPlace (Sum.inr (Sum.inr v))) '' stdDisc
  edge := fun e => (moebiusFold ∘ moebiusPlace (endConstituent (moebiusEnds.symm (e, false)))) ''
    (slotRot (endSlot (moebiusEnds.symm (e, false))) '' stdBand)
  exists_atlas' := ⟨moebiusEnds, moebiusTwist, _, isAtlas_moebius⟩

/-! ### The pieces of the folded clasper -/

/-- The node of the folded clasper is the image of the standard disc under the fold. -/
theorem moebiusLoop_node (v : Fin 1) : moebiusLoop.node v = moebiusFold '' stdDisc := rfl

/-- The edge `1` of the folded clasper is the image under the fold of the band at slot `1`. -/
theorem moebiusLoop_edge_one :
    moebiusLoop.edge (1 : Fin 2) = moebiusFold '' (slotRot 1 '' stdBand) := rfl

/-- The band at slot `2` of the node has the same image under the fold as the band at slot
`1`. -/
theorem moebiusFold_image_slotRot_two :
    moebiusFold '' (slotRot 2 '' stdBand) = moebiusFold '' (slotRot 1 '' stdBand) := by
  have hflip : ∀ q ∈ stdBand, stdFlip true q ∈ stdBand := by
    rintro q ⟨h1, h2, h3, h4⟩
    refine ⟨by simpa [stdFlip] using h1, ?_, ?_, ?_⟩
    · simp [stdFlip]; norm_num at *; linarith
    · simp [stdFlip]; norm_num at *; linarith
    · simpa [stdFlip] using h4
  ext z
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨_, ⟨stdFlip true q, hflip q hq, rfl⟩, by
      rw [← moebiusDeck_one_slotRot, moebiusFold_moebiusDeck]⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨_, ⟨stdFlip true q, hflip q hq, rfl⟩, by
      rw [← moebiusDeck_two_slotRot, moebiusFold_moebiusDeck]⟩

/-- The strip of half width `1/10` about the segment from the midpoint of the band at slot `2`
of the standard disc to the midpoint of the band at slot `1` lies in the standard disc and these
two bands. -/
theorem mem_stdDisc_union_bands_of_strip {x y : ℝ} (hx : |x + 13 / 10| ≤ 1 / 10)
    (hy : |y| ≤ 5 / 2) :
    ((0 : ℝ), (⟨x, y⟩ : ℂ)) ∈ stdDisc ∪ slotRot 1 '' stdBand ∪ slotRot 2 '' stdBand := by
  obtain ⟨h3pos, h3⟩ := sqrt_three'
  have h3lb : (17 / 10 : ℝ) < Real.sqrt 3 := by nlinarith
  have h3ub : Real.sqrt 3 < 7 / 4 := by nlinarith
  rw [abs_le] at hx hy
  by_cases h1 : -x / 2 + Real.sqrt 3 / 2 * y ≤ 2
  · by_cases h2 : -x / 2 - Real.sqrt 3 / 2 * y ≤ 2
    · refine Or.inl (Or.inl ⟨rfl, ?_, ?_⟩)
      · have hn := Complex.sq_norm (⟨x, y⟩ : ℂ)
        rw [Complex.normSq_apply] at hn
        simp only at hn
        have hy2 : y * y ≤ 3 := by nlinarith
        by_contra hcon
        nlinarith [norm_nonneg (⟨x, y⟩ : ℂ)]
      · intro k
        rw [slotDir_eq_cases k]
        fin_cases k
        · simp
          linarith
        · simp
          linarith
        · simp
          linarith
    · refine Or.inr ⟨(0, ⟨-x / 2 - Real.sqrt 3 / 2 * y, Real.sqrt 3 / 2 * x - y / 2⟩),
        ⟨rfl, ?_, ?_, ?_⟩, ?_⟩
      · show (2 : ℝ) ≤ -x / 2 - Real.sqrt 3 / 2 * y
        linarith
      · show -x / 2 - Real.sqrt 3 / 2 * y ≤ 16 / 5
        nlinarith
      · show |Real.sqrt 3 / 2 * x - y / 2| ≤ 21 / 10
        rw [abs_le]
        constructor <;> nlinarith
      · refine Prod.ext rfl (Complex.ext ?_ ?_)
        · simp only [slotRot, slotDir_two'', Complex.mul_re]
          linear_combination (x / 4) * h3
        · simp only [slotRot, slotDir_two'', Complex.mul_im]
          linear_combination (y / 4) * h3
  · refine Or.inl (Or.inr ⟨(0, ⟨-x / 2 + Real.sqrt 3 / 2 * y, -(Real.sqrt 3 / 2 * x) - y / 2⟩),
      ⟨rfl, ?_, ?_, ?_⟩, ?_⟩)
    · show (2 : ℝ) ≤ -x / 2 + Real.sqrt 3 / 2 * y
      linarith
    · show -x / 2 + Real.sqrt 3 / 2 * y ≤ 16 / 5
      nlinarith
    · show |-(Real.sqrt 3 / 2 * x) - y / 2| ≤ 21 / 10
      rw [abs_le]
      constructor <;> nlinarith
    · refine Prod.ext rfl (Complex.ext ?_ ?_)
      · simp only [slotRot, slotDir_one'', Complex.mul_re]
        linear_combination (x / 4) * h3
      · simp only [slotRot, slotDir_one'', Complex.mul_im]
        linear_combination (y / 4) * h3

/-- The fold carries the strip about the segment between the midpoints of the bands at the
slots `2` and `1` into the node and the edge `1` of the folded clasper. -/
theorem moebiusFold_strip_mem {x y : ℝ} (hx : |x + 13 / 10| ≤ 1 / 10) (hy : |y| ≤ 5 / 2) :
    moebiusFold (0, ⟨x, y⟩) ∈ moebiusLoop.node (0 : Fin 1) ∪ moebiusLoop.edge (1 : Fin 2) := by
  rw [moebiusLoop_node, moebiusLoop_edge_one]
  rcases mem_stdDisc_union_bands_of_strip hx hy with (h | h) | h
  · exact Or.inl (Set.mem_image_of_mem _ h)
  · exact Or.inr (Set.mem_image_of_mem _ h)
  · right
    rw [← moebiusFold_image_slotRot_two]
    exact Set.mem_image_of_mem _ h

/-! ### The core of the Möbius band -/

/-- The fold carries the segment between the midpoints of the bands at the slots `2` and `1`
onto the circle of radius `12` about the vertical axis, in the plane of height `0`. -/
theorem moebiusFold_core (y : ℝ) : moebiusFold (0, ⟨-13 / 10, y⟩) =
    (0, (12 : ℝ) * Complex.exp (((2 * (moebiusRate * y) : ℝ) : ℂ) * Complex.I)) := by
  unfold moebiusFold
  refine Prod.ext ?_ ?_
  · show (0 : ℝ) * Real.cos (moebiusRate * y) -
      (-13 / 10 + 13 / 10) * Real.sin (moebiusRate * y) = 0
    ring
  · show ((12 + (-13 / 10 + 13 / 10) * Real.cos (moebiusRate * y) +
      0 * Real.sin (moebiusRate * y) : ℝ) : ℂ) * _ = _
    congr 2
    ring

/-- The circle of radius `12` about the vertical axis, in the plane of height `0`, runs in the
node of the folded clasper and its edge `1`. -/
theorem moebiusLoop_circle (θ : ℝ) : ((0 : ℝ), ((12 : ℝ) : ℂ) * Complex.exp (θ * Complex.I)) ∈
    (⋃ v, moebiusLoop.node v) ∪ ⋃ e, moebiusLoop.edge e := by
  obtain ⟨h3pos, h3⟩ := sqrt_three'
  have hκ := moebiusRate_pos
  have hπ := moebiusRate_mul
  -- the angle of the point, between `-π` and `π`
  set φ : ℝ := Complex.arg (Complex.exp (θ * Complex.I)) with hφ
  have hφ1 : -Real.pi < φ := Complex.neg_pi_lt_arg _
  have hφ2 : φ ≤ Real.pi := Complex.arg_le_pi _
  have hexp : Complex.exp ((φ : ℂ) * Complex.I) = Complex.exp (θ * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I (Complex.exp (θ * Complex.I))
    rw [Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_mul] at h
    exact h
  have hy : |φ / (2 * moebiusRate)| ≤ 5 / 2 := by
    rw [abs_le]
    have e : φ / (2 * moebiusRate) * (2 * moebiusRate) = φ := by field_simp
    have hπ' : moebiusRate * (13 * Real.sqrt 3 / 5) = Real.pi := hπ
    constructor
    · by_contra hcon
      have hcon' := not_le.1 hcon
      nlinarith
    · by_contra hcon
      have hcon' := not_le.1 hcon
      nlinarith
  have hmem := moebiusFold_strip_mem (x := -13 / 10) (y := φ / (2 * moebiusRate)) (by norm_num) hy
  rw [moebiusFold_core] at hmem
  have e2 : (2 * (moebiusRate * (φ / (2 * moebiusRate))) : ℝ) = φ := by field_simp
  rw [e2, hexp] at hmem
  rcases hmem with hmem | hmem
  · exact Or.inl (Set.mem_iUnion.2 ⟨(0 : Fin 1), hmem⟩)
  · exact Or.inr (Set.mem_iUnion.2 ⟨(1 : Fin 2), hmem⟩)

/-- The fold does not meet the vertical axis on the region of the chart domains. -/
theorem moebiusFold_snd_ne_zero {p : ℝ × ℂ} (hp : p ∈ moebiusRegion) : (moebiusFold p).2 ≠ 0 := by
  have hr := moebiusRadius_pos hp
  show ((moebiusRadius p : ℝ) : ℂ) * Complex.exp _ ≠ 0
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Complex.exp_ne_zero _)

/-- The union of the node and the edges of the folded clasper is not simply connected: the
circle of radius `12` in it winds once around the vertical axis, which it does not meet. -/
theorem not_simplyConnectedSpace_moebiusLoop :
    ¬ SimplyConnectedSpace ↥((⋃ v, moebiusLoop.node v) ∪ ⋃ e, moebiusLoop.edge e) := by
  refine not_simplyConnectedSpace_of_circle (r := 12) (by norm_num) ?_ moebiusLoop_circle
  rintro p (hp | hp)
  · obtain ⟨v, q, hq, rfl⟩ := Set.mem_iUnion.1 hp
    exact moebiusFold_snd_ne_zero (moebiusPlace_mem_moebiusRegion _
      (stdPiece_subset_chartDomain (Sum.inr (Sum.inr v)) hq))
  · obtain ⟨e, _, hq, rfl⟩ := Set.mem_iUnion.1 hp
    exact moebiusFold_snd_ne_zero (moebiusPlace_mem_moebiusRegion _
      (slotRot_image_stdBand_subset_chartDomain _ hq))

/-! ### An edge from a node to itself -/

/-- The three slots have different directions. -/
private theorem slotDir_injective' : Function.Injective slotDir := by
  obtain ⟨h3pos, -⟩ := sqrt_three'
  intro k k' h
  rw [slotDir_eq_cases k, slotDir_eq_cases k'] at h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  fin_cases k <;> fin_cases k' <;> first | rfl | (exfalso; simp at hre him; try linarith)

section Atlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M} {nl nd nn ne : ℕ}
  {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- If the two ends of an edge lie at the same constituent, then the star chart of this
constituent is not injective: it takes the same value at the midpoints of the two bands. -/
theorem IsAtlas.not_injOn_of_ends (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    {x y : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3} (hxy : x ≠ y) (he : (ends x).1 = (ends y).1)
    (hc : endConstituent x = endConstituent y) :
    ¬ Set.InjOn (χ (endConstituent x)) (chartDomain (endConstituent x)) := by
  intro hinj
  have hq : ((0 : ℝ), (13 / 5 : ℂ)) ∈ stdBand := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> norm_num
  have hqo : ((0 : ℝ), (13 / 5 : ℂ)) ∈ stdOverlap := by
    refine ⟨by simp, ?_, ?_, ?_⟩ <;> norm_num
  have hflip : ∀ b, stdFlip b ((0 : ℝ), (13 / 5 : ℂ)) = ((0 : ℝ), (13 / 5 : ℂ)) := by
    intro b
    cases b
    · simp only [stdFlip, Bool.false_eq_true, if_false]
      exact Prod.ext rfl (by norm_num)
    · simp only [stdFlip, if_true]
      refine Prod.ext (by simp) ?_
      show (26 / 5 : ℂ) - (starRingEnd ℂ) (13 / 5 : ℂ) = 13 / 5
      rw [map_div₀, Complex.conj_ofNat, Complex.conj_ofNat]
      norm_num
  have hp := slotRot_image_stdBand_subset_chartDomain x (Set.mem_image_of_mem _ hq)
  have hp' := slotRot_image_stdBand_subset_chartDomain y (Set.mem_image_of_mem _ hq)
  have heq : χ (endConstituent x) (slotRot (endSlot x) (0, 13 / 5)) =
      χ (endConstituent y) (slotRot (endSlot y) (0, 13 / 5)) :=
    (h.2.2.2.2.2.2.1 _ _ _ _ hp hp').2 (Or.inr ⟨x, y, hxy, he, rfl, rfl, _, hqo, rfl, by
      rw [hflip]⟩)
  rw [← hc] at heq hp'
  have h2 := congrArg Prod.snd (hinj hp hp' heq)
  have h3 : slotDir (endSlot x) = slotDir (endSlot y) := by
    have h4 : slotDir (endSlot x) * (13 / 5) = slotDir (endSlot y) * (13 / 5) := h2
    exact mul_right_cancel₀ (by norm_num) h4
  exact hxy (eq_of_endConstituent_eq_of_endSlot_eq hc (slotDir_injective' h3))

end Atlas

/-- Whatever the incidences of a graph clasper with one node, one disk-leaf, no leaf and two
edges, some edge has both ends at the node. -/
theorem exists_loop_of_ends (ends : Fin 0 ⊕ Fin 1 ⊕ Fin 1 × Fin 3 ≃ Fin 2 × Bool) :
    ∃ e : Fin 2, ∀ b, endConstituent (ends.symm (e, b)) = Sum.inr (Sum.inr 0) := by
  obtain ⟨e, he⟩ : ∃ e : Fin 2, e ≠ (ends (Sum.inr (Sum.inl 0))).1 := by
    by_cases h : (ends (Sum.inr (Sum.inl 0))).1 = 0
    · exact ⟨1, by rw [h]; decide⟩
    · exact ⟨0, fun h' => h h'.symm⟩
  refine ⟨e, fun b => ?_⟩
  rcases hx : ends.symm (e, b) with l | d | ⟨v, k⟩
  · exact l.elim0
  · exfalso
    apply he
    rw [Subsingleton.elim (0 : Fin 1) d, ← hx, Equiv.apply_symm_apply]
  · show Sum.inr (Sum.inr v) = _
    rw [Subsingleton.elim v 0]

/-- Whatever the incidences of a graph clasper with one node, one disk-leaf, no leaf and two
edges, every edge has an end at the node. -/
theorem exists_node_end_of_ends (ends : Fin 0 ⊕ Fin 1 ⊕ Fin 1 × Fin 3 ≃ Fin 2 × Bool)
    (e : Fin 2) : ∃ x, (ends x).1 = e ∧ endConstituent x = Sum.inr (Sum.inr 0) := by
  have key : ∀ b, (∃ v k, ends.symm (e, b) = Sum.inr (Sum.inr (v, k))) ∨
      ends.symm (e, b) = Sum.inr (Sum.inl 0) := by
    intro b
    rcases hx : ends.symm (e, b) with l | d | ⟨v, k⟩
    · exact l.elim0
    · exact Or.inr (by rw [Subsingleton.elim d 0])
    · exact Or.inl ⟨v, k, rfl⟩
  have hnode : ∀ b, (∃ v k, ends.symm (e, b) = Sum.inr (Sum.inr (v, k))) →
      ∃ x, (ends x).1 = e ∧ endConstituent x = Sum.inr (Sum.inr 0) := by
    rintro b ⟨v, k, hx⟩
    refine ⟨ends.symm (e, b), by simp, ?_⟩
    rw [hx]
    show Sum.inr (Sum.inr v) = _
    rw [Subsingleton.elim v 0]
  rcases key false with h | h
  · exact hnode false h
  · rcases key true with h' | h'
    · exact hnode true h'
    · exact absurd (ends.symm.injective (h.trans h'.symm)) (by simp)

/-- In every atlas of the folded clasper the star chart of the node is not injective on its
domain: some edge has both ends at the node. -/
theorem moebiusLoop_not_injOn {ends : Fin 0 ⊕ Fin 1 ⊕ Fin 1 × Fin 3 ≃ Fin 2 × Bool}
    {twist : Fin 2 → Bool} {χ : Fin 0 ⊕ Fin 1 ⊕ Fin 1 → ℝ × ℂ → ℝ × ℂ}
    (h : IsAtlas (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (∅ : Set (ℝ × ℂ)) moebiusLoop.leaf moebiusLoop.diskLeaf moebiusLoop.node moebiusLoop.edge
      ends twist χ) :
    ¬ Set.InjOn (χ (Sum.inr (Sum.inr 0))) nodeDomain := by
  have key : ∀ {leaf : Fin 0 → Set (ℝ × ℂ)} {diskLeaf : Fin 1 → Set (ℝ × ℂ)}
      {node : Fin 1 → Set (ℝ × ℂ)} {edge : Fin 2 → Set (ℝ × ℂ)},
      IsAtlas (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
        (∅ : Set (ℝ × ℂ)) leaf diskLeaf node edge ends twist χ →
      ¬ Set.InjOn (χ (Sum.inr (Sum.inr 0))) nodeDomain := by
    intro leaf diskLeaf node edge h'
    obtain ⟨e, he⟩ := exists_loop_of_ends ends
    have hinj := h'.not_injOn_of_ends (x := ends.symm (e, false)) (y := ends.symm (e, true))
      (fun hxy => by simpa using ends.symm.injective hxy) (by simp) (by rw [he, he])
    rw [he] at hinj
    exact hinj
  exact key h

/-! ### The half twist cannot be removed -/

/-- The derivative of a map of `ℝ × ℂ` at a point where it preserves orientation is bijective. -/
private theorem bijective_fderiv_of_preservesAt {f : ℝ × ℂ → ℝ × ℂ} {p : ℝ × ℂ}
    (h : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex) f p) :
    Function.Bijective (fderiv ℝ f p) := by
  obtain ⟨A, hA, -⟩ := h
  have hA' : ∀ v, A v = fderiv ℝ f p v := fun v => by
    rw [hA v, mfderiv_eq_fderiv]
    rfl
  constructor
  · intro v w hvw
    exact A.injective ((hA' v).trans (hvw.trans (hA' w).symm))
  · intro w
    obtain ⟨v, hv⟩ := A.surjective w
    exact ⟨v, (hA' v).symm.trans hv⟩

/-- If smooth maps `ψ` with invertible derivatives on an open set `U` identify only points of
the same height, then the height is a smooth function on the image of `U`. -/
private theorem exists_height {ψ : ℝ × ℂ → ℝ × ℂ} {U : Set (ℝ × ℂ)} (hU : IsOpen U)
    (hψ : ContDiffOn ℝ ∞ ψ U) (hbij : ∀ p ∈ U, Function.Bijective (fderiv ℝ ψ p))
    (hfst : ∀ p ∈ U, ∀ p' ∈ U, ψ p = ψ p' → p.1 = p'.1) :
    ∃ η : ℝ × ℂ → ℝ, (∀ p ∈ U, η (ψ p) = p.1) ∧ ∀ p ∈ U, ContDiffAt ℝ ∞ η (ψ p) := by
  classical
  let η : ℝ × ℂ → ℝ := fun z => if hz : ∃ p ∈ U, ψ p = z then (Classical.choose hz).1 else 0
  have hη : ∀ p ∈ U, η (ψ p) = p.1 := by
    intro p hp
    have hz : ∃ p' ∈ U, ψ p' = ψ p := ⟨p, hp, rfl⟩
    show (if hz : ∃ p' ∈ U, ψ p' = ψ p then (Classical.choose hz).1 else 0) = p.1
    rw [dif_pos hz]
    exact hfst _ (Classical.choose_spec hz).1 _ hp (Classical.choose_spec hz).2
  refine ⟨η, hη, fun p hp => ?_⟩
  have hcd : ContDiffAt ℝ ∞ ψ p := hψ.contDiffAt (hU.mem_nhds hp)
  let A : (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ) := ContinuousLinearEquiv.ofBijective (fderiv ℝ ψ p)
    (LinearMap.ker_eq_bot.2 (hbij p hp).1) (LinearMap.range_eq_top.2 (hbij p hp).2)
  have hA : HasFDerivAt ψ (A : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ)) p := by
    have hAe : (A : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ)) = fderiv ℝ ψ p :=
      ContinuousLinearMap.ext fun v => by simp [A]
    rw [hAe]
    exact (hcd.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hinv := hcd.to_localInverse hA hn
  have hright := (hcd.hasStrictFDerivAt' hA hn).eventually_right_inverse
  have htend := (hcd.hasStrictFDerivAt' hA hn).localInverse_tendsto
  have hmem := htend.eventually (hU.mem_nhds hp)
  have heq : η =ᶠ[nhds (ψ p)] fun z => (hcd.localInverse hA hn z).1 := by
    filter_upwards [hright, hmem] with z hz1 hz2
    have := hη _ hz2
    rw [hz1] at this
    exact this
  exact ((contDiff_fst.contDiffAt).comp _ hinv).congr_of_eventuallyEq heq

/-- The derivative of the parametrised line `s ↦ P + s v`. -/
private theorem hasDerivAt_line (P v : ℝ × ℂ) : HasDerivAt (fun s : ℝ => P + s • v) v 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add P

/-- There is no function `g` on `ℝ × ℂ`, smooth near the segment from `-13/10 - a i` to
`-13/10 + a i` of height `0` and with nonzero derivative there, which vanishes on a strip of
height `0` about the segment and is invariant under a map `D` which carries the vertical line
through one end of the segment to the vertical line through the other end, reversed. -/
private theorem not_height {g : ℝ × ℂ → ℝ} {a : ℝ} (ha : 0 ≤ a) (ha' : a < 5 / 2)
    {D : ℝ × ℂ → ℝ × ℂ} (hD : ∀ ε : ℝ, D (ε, ⟨-13 / 10, a⟩) = (-ε, ⟨-13 / 10, -a⟩))
    (hgD : ∀ p, g (D p) = g p)
    (hg : ∀ y ∈ Set.Icc (-a) a, ContDiffAt ℝ 1 g (0, ⟨-13 / 10, y⟩))
    (h0 : ∀ x y : ℝ, |x + 13 / 10| ≤ 1 / 10 → |y| ≤ 5 / 2 → g (0, ⟨x, y⟩) = 0)
    (hne : ∀ y ∈ Set.Icc (-a) a, fderiv ℝ g (0, ⟨-13 / 10, y⟩) ≠ 0) : False := by
  have hd : ∀ y ∈ Set.Icc (-a) a,
      HasFDerivAt g (fderiv ℝ g (0, ⟨-13 / 10, y⟩)) (0, ⟨-13 / 10, y⟩) :=
    fun y hy => ((hg y hy).differentiableAt one_ne_zero).hasFDerivAt
  -- the derivative vanishes along the plane of height `0`
  have hplane : ∀ y ∈ Set.Icc (-a) a, ∀ v : ℂ, fderiv ℝ g (0, ⟨-13 / 10, y⟩) (0, v) = 0 := by
    intro y hy v
    have hγ : HasDerivAt (fun s : ℝ => ((0 : ℝ), (⟨-13 / 10, y⟩ : ℂ)) + s • ((0 : ℝ), v))
        (0, v) 0 := hasDerivAt_line _ _
    have h1 : HasDerivAt (fun s : ℝ => g (((0 : ℝ), (⟨-13 / 10, y⟩ : ℂ)) + s • ((0 : ℝ), v)))
        (fderiv ℝ g (0, ⟨-13 / 10, y⟩) (0, v)) 0 := by
      have hd' : HasFDerivAt g (fderiv ℝ g (0, ⟨-13 / 10, y⟩))
          (((0 : ℝ), (⟨-13 / 10, y⟩ : ℂ)) + (0 : ℝ) • ((0 : ℝ), v)) := by
        simpa using hd y hy
      exact hd'.comp_hasDerivAt 0 hγ
    have h2 : (fun s : ℝ => g (((0 : ℝ), (⟨-13 / 10, y⟩ : ℂ)) + s • ((0 : ℝ), v))) =ᶠ[nhds 0]
        fun _ => (0 : ℝ) := by
      have c1 : Continuous fun s : ℝ => |s * v.re| := by fun_prop
      have c2 : Continuous fun s : ℝ => |y + s * v.im| := by fun_prop
      have hopen : IsOpen {s : ℝ | |s * v.re| < 1 / 10 ∧ |y + s * v.im| < 5 / 2} :=
        (isOpen_lt c1 continuous_const).inter (isOpen_lt c2 continuous_const)
      have hmem : (0 : ℝ) ∈ {s : ℝ | |s * v.re| < 1 / 10 ∧ |y + s * v.im| < 5 / 2} := by
        refine ⟨by norm_num, ?_⟩
        simp only [zero_mul, add_zero]
        exact lt_of_le_of_lt (abs_le.2 ⟨hy.1, hy.2⟩) ha'
      filter_upwards [hopen.mem_nhds hmem] with s hs
      have hpt : ((0 : ℝ), (⟨-13 / 10, y⟩ : ℂ)) + s • ((0 : ℝ), v) =
          (0, ⟨-13 / 10 + s * v.re, y + s * v.im⟩) :=
        Prod.ext (by simp) (Complex.ext (by simp) (by simp))
      show g _ = 0
      rw [hpt]
      refine h0 _ _ ?_ hs.2.le
      have e : -13 / 10 + s * v.re + 13 / 10 = s * v.re := by ring
      rw [e]
      exact hs.1.le
    exact h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h2)
  -- so the derivative along the height does not vanish
  have hlam : ∀ y ∈ Set.Icc (-a) a, fderiv ℝ g (0, ⟨-13 / 10, y⟩) (1, 0) ≠ 0 := by
    intro y hy h
    apply hne y hy
    refine ContinuousLinearMap.ext fun w => ?_
    have hw : w = w.1 • ((1 : ℝ), (0 : ℂ)) + ((0 : ℝ), w.2) := by
      refine Prod.ext (by simp) (by simp)
    rw [hw, map_add, map_smul, hplane y hy, h]
    simp
  have hcont : ContinuousOn (fun y : ℝ => fderiv ℝ g (0, ⟨-13 / 10, y⟩) (1, 0))
      (Set.Icc (-a) a) := by
    intro y hy
    have h1 : ContinuousAt (fderiv ℝ g) (0, ⟨-13 / 10, y⟩) :=
      ((hg y hy).fderiv_right (m := 0) (by simp)).continuousAt
    have h2 : Continuous fun y : ℝ => ((0 : ℝ), (⟨-13 / 10, y⟩ : ℂ)) := by
      have e : (fun y : ℝ => ((0 : ℝ), (⟨-13 / 10, y⟩ : ℂ))) =
          fun y : ℝ => ((0 : ℝ), ((-13 / 10 : ℝ) : ℂ) + (y : ℂ) * Complex.I) := by
        funext y
        rw [Complex.mk_eq_add_mul_I]
      rw [e]
      fun_prop
    have h3 : ContinuousAt (fun y : ℝ => fderiv ℝ g (0, ⟨-13 / 10, y⟩)) y :=
      ContinuousAt.comp (g := fderiv ℝ g) h1 h2.continuousAt
    exact (h3.clm_apply continuousAt_const).continuousWithinAt
  have hle : -a ≤ a := by linarith
  -- the invariance reverses the derivative along the height
  have hflip : fderiv ℝ g (0, ⟨-13 / 10, a⟩) (1, 0) = -fderiv ℝ g (0, ⟨-13 / 10, -a⟩) (1, 0) := by
    have hγ1 : HasDerivAt (fun ε : ℝ => ((0 : ℝ), (⟨-13 / 10, a⟩ : ℂ)) + ε • ((1 : ℝ), (0 : ℂ)))
        (1, 0) 0 := hasDerivAt_line _ _
    have hγ2 : HasDerivAt (fun ε : ℝ => ((0 : ℝ), (⟨-13 / 10, -a⟩ : ℂ)) + ε • ((-1 : ℝ), (0 : ℂ)))
        (-1, 0) 0 := hasDerivAt_line _ _
    have h1 : HasDerivAt (fun ε : ℝ => g (((0 : ℝ), (⟨-13 / 10, a⟩ : ℂ)) + ε • ((1 : ℝ), (0 : ℂ))))
        (fderiv ℝ g (0, ⟨-13 / 10, a⟩) (1, 0)) 0 := by
      have hd' : HasFDerivAt g (fderiv ℝ g (0, ⟨-13 / 10, a⟩))
          (((0 : ℝ), (⟨-13 / 10, a⟩ : ℂ)) + (0 : ℝ) • ((1 : ℝ), (0 : ℂ))) := by
        simpa using hd a ⟨hle, le_rfl⟩
      exact hd'.comp_hasDerivAt 0 hγ1
    have h2 : HasDerivAt
        (fun ε : ℝ => g (((0 : ℝ), (⟨-13 / 10, -a⟩ : ℂ)) + ε • ((-1 : ℝ), (0 : ℂ))))
        (fderiv ℝ g (0, ⟨-13 / 10, -a⟩) (-1, 0)) 0 := by
      have hd' : HasFDerivAt g (fderiv ℝ g (0, ⟨-13 / 10, -a⟩))
          (((0 : ℝ), (⟨-13 / 10, -a⟩ : ℂ)) + (0 : ℝ) • ((-1 : ℝ), (0 : ℂ))) := by
        simpa using hd (-a) ⟨le_rfl, hle⟩
      exact hd'.comp_hasDerivAt 0 hγ2
    have hfun : (fun ε : ℝ => g (((0 : ℝ), (⟨-13 / 10, a⟩ : ℂ)) + ε • ((1 : ℝ), (0 : ℂ)))) =
        fun ε : ℝ => g (((0 : ℝ), (⟨-13 / 10, -a⟩ : ℂ)) + ε • ((-1 : ℝ), (0 : ℂ))) := by
      funext ε
      have e1 : ((0 : ℝ), (⟨-13 / 10, a⟩ : ℂ)) + ε • ((1 : ℝ), (0 : ℂ)) = (ε, ⟨-13 / 10, a⟩) :=
        Prod.ext (by simp) (by simp)
      have e2 : ((0 : ℝ), (⟨-13 / 10, -a⟩ : ℂ)) + ε • ((-1 : ℝ), (0 : ℂ)) =
          (-ε, ⟨-13 / 10, -a⟩) := Prod.ext (by simp) (by simp)
      rw [e1, e2, ← hD ε, hgD]
    rw [hfun] at h1
    have h3 := h1.unique h2
    have e : ((-1 : ℝ), (0 : ℂ)) = -((1 : ℝ), (0 : ℂ)) := by simp
    rw [h3, e, map_neg]
  -- the intermediate value theorem
  have hA := hlam (-a) ⟨le_rfl, hle⟩
  rcases lt_or_gt_of_ne hA with h | h
  · have h' : 0 < fderiv ℝ g (0, ⟨-13 / 10, a⟩) (1, 0) := by
      rw [hflip]
      linarith
    obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc hle hcont ⟨h.le, h'.le⟩
    exact hlam y hy hy0
  · have h' : fderiv ℝ g (0, ⟨-13 / 10, a⟩) (1, 0) < 0 := by
      rw [hflip]
      linarith
    obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' hle hcont ⟨h'.le, h.le⟩
    exact hlam y hy hy0

/-- If the node and the edge `1` of a decomposed surface with one node, one disk-leaf, no leaf
and two edges contain the image under the fold of the strip about the segment between the
midpoints of the bands at the slots `2` and `1`, then in every atlas of the surface some edge has
both ends at the node and its band is half-twisted.  Otherwise the height in the chart of the
node would be a smooth function near the node and its edges, vanishing on them with nonzero
derivative, and the fold would carry it to a function invariant under the screw motion; but the
screw motion reverses the height along the segment. -/
private theorem exists_twist_of_isAtlas {leaf : Fin 0 → Set (ℝ × ℂ)}
    {diskLeaf : Fin 1 → Set (ℝ × ℂ)} {node : Fin 1 → Set (ℝ × ℂ)} {edge : Fin 2 → Set (ℝ × ℂ)}
    (hstrip' : ∀ x y : ℝ, |x + 13 / 10| ≤ 1 / 10 → |y| ≤ 5 / 2 →
      moebiusFold (0, ⟨x, y⟩) ∈ node 0 ∪ edge 1)
    {ends : Fin 0 ⊕ Fin 1 ⊕ Fin 1 × Fin 3 ≃ Fin 2 × Bool}
    {twist : Fin 2 → Bool} {χ : Fin 0 ⊕ Fin 1 ⊕ Fin 1 → ℝ × ℂ → ℝ × ℂ}
    (h : IsAtlas (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (∅ : Set (ℝ × ℂ)) leaf diskLeaf node edge ends twist χ) :
    ∃ e, (∀ b, endConstituent (ends.symm (e, b)) = Sum.inr (Sum.inr 0)) ∧ twist e = true := by
  by_contra hcon
  have htw : ∀ e, (∀ b, endConstituent (ends.symm (e, b)) = Sum.inr (Sum.inr 0)) →
      twist e = false := by
    intro e he
    by_contra ht
    exact hcon ⟨e, he, by simpa using ht⟩
  obtain ⟨hsm, hor, -, -, hnode, hedge, hlaw, -⟩ := h
  -- points identified by the chart of the node have the same height
  have hfst : ∀ p ∈ nodeDomain, ∀ p' ∈ nodeDomain,
      χ (Sum.inr (Sum.inr 0)) p = χ (Sum.inr (Sum.inr 0)) p' → p.1 = p'.1 := by
    intro p hp p' hp' heq
    rcases (hlaw (Sum.inr (Sum.inr 0)) (Sum.inr (Sum.inr 0)) p p' hp hp').1 heq with
      ⟨-, rfl⟩ | ⟨x, y, hxy, he, hx, hy, q, hq, rfl, rfl⟩
    · rfl
    · have hb : ∀ b, endConstituent (ends.symm ((ends x).1, b)) = Sum.inr (Sum.inr 0) := by
        intro b
        have hne : (ends x).2 ≠ (ends y).2 := fun h2 => hxy (ends.injective (Prod.ext he h2))
        by_cases hbx : b = (ends x).2
        · rw [hbx, Prod.mk.eta, Equiv.symm_apply_apply]
          exact hx
        · have hby : b = (ends y).2 :=
            (by decide : ∀ a b c : Bool, a ≠ b → b ≠ c → a = c) _ _ _ hbx hne
          rw [hby, he, Prod.mk.eta, Equiv.symm_apply_apply]
          exact hy
      rw [htw _ hb]
      simp [slotRot, stdFlip]
  have hψsm : ContDiffOn ℝ ∞ (χ (Sum.inr (Sum.inr 0))) nodeDomain :=
    contMDiffOn_iff_contDiffOn.1 (hsm (Sum.inr (Sum.inr 0)))
  obtain ⟨η, hη, hηsm⟩ := exists_height isOpen_nodeDomain hψsm
    (fun p hp => bijective_fderiv_of_preservesAt (hor (Sum.inr (Sum.inr 0)) p hp).2) hfst
  -- the strip about the segment lies at height `0` of the chart of the node
  have hstrip : ∀ x y : ℝ, |x + 13 / 10| ≤ 1 / 10 → |y| ≤ 5 / 2 →
      ∃ p ∈ nodeDomain, p.1 = 0 ∧ χ (Sum.inr (Sum.inr 0)) p = moebiusFold (0, ⟨x, y⟩) := by
    intro x y hx hy
    rcases hstrip' x y hx hy with hz | hz
    · rw [hnode 0] at hz
      obtain ⟨p, hp, hpz⟩ := hz
      exact ⟨p, Or.inl ⟨by rw [hp.1]; simp, lt_of_le_of_lt hp.2.1 (by norm_num)⟩, hp.1, hpz⟩
    · obtain ⟨x', hx'1, hx'2⟩ := exists_node_end_of_ends ends 1
      have he := hedge x'
      rw [hx'1, hx'2] at he
      rw [he] at hz
      obtain ⟨_, ⟨q, hq, rfl⟩, hpz⟩ := hz
      have hmem := slotRot_image_stdBand_subset_chartDomain x' (Set.mem_image_of_mem _ hq)
      rw [hx'2] at hmem
      exact ⟨_, hmem, hq.1, hpz⟩
  obtain ⟨h3pos, h3⟩ := sqrt_three'
  have ha0 : (0 : ℝ) ≤ 13 * Real.sqrt 3 / 10 := by positivity
  have ha1 : 13 * Real.sqrt 3 / 10 < 5 / 2 := by nlinarith
  have hregion : ∀ y ∈ Set.Icc (-(13 * Real.sqrt 3 / 10)) (13 * Real.sqrt 3 / 10),
      ((0 : ℝ), (⟨-13 / 10, y⟩ : ℂ)) ∈ moebiusRegion := by
    intro y hy
    refine ⟨by simp, ?_, ?_, ?_⟩
    · show (-21 / 5 : ℝ) < -13 / 10
      norm_num
    · show (-13 / 10 : ℝ) < 47 / 5
      norm_num
    · show |y| < 21 / 5
      rw [abs_lt]
      constructor <;> linarith [hy.1, hy.2]
  have hylt : ∀ y ∈ Set.Icc (-(13 * Real.sqrt 3 / 10)) (13 * Real.sqrt 3 / 10), |y| ≤ 5 / 2 :=
    fun y hy => abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
  refine not_height (g := η ∘ moebiusFold) (D := moebiusDeck 2) ha0 ha1 ?_ ?_ ?_ ?_ ?_
  · intro ε
    rw [moebiusDeck_two]
    refine Prod.ext rfl (Complex.ext ?_ ?_)
    · show (-13 / 5 : ℝ) - -13 / 10 = -13 / 10
      norm_num
    · show 13 * Real.sqrt 3 / 10 - 13 * Real.sqrt 3 / 5 = -(13 * Real.sqrt 3 / 10)
      ring
  · intro p
    show η (moebiusFold (moebiusDeck 2 p)) = η (moebiusFold p)
    rw [moebiusFold_moebiusDeck]
  · intro y hy
    obtain ⟨p, hp, -, hpz⟩ := hstrip (-13 / 10) y (by norm_num) (hylt y hy)
    have h1 : ContDiffAt ℝ ∞ η (moebiusFold (0, ⟨-13 / 10, y⟩)) := hpz ▸ hηsm p hp
    exact (h1.comp _ contDiff_moebiusFold.contDiffAt).of_le (by simp)
  · intro x y hx hy
    obtain ⟨p, hp, hp0, hpz⟩ := hstrip x y hx hy
    show η (moebiusFold (0, ⟨x, y⟩)) = 0
    rw [← hpz, hη p hp, hp0]
  · intro y hy hzero
    obtain ⟨p, hp, -, hpz⟩ := hstrip (-13 / 10) y (by norm_num) (hylt y hy)
    have hηd : DifferentiableAt ℝ η (χ (Sum.inr (Sum.inr 0)) p) :=
      (hηsm p hp).differentiableAt (by simp)
    have hψd : DifferentiableAt ℝ (χ (Sum.inr (Sum.inr 0))) p :=
      (hψsm.contDiffAt (isOpen_nodeDomain.mem_nhds hp)).differentiableAt (by simp)
    have hFd : DifferentiableAt ℝ moebiusFold (0, ⟨-13 / 10, y⟩) :=
      contDiff_moebiusFold.differentiable (by simp) _
    have e1 : fderiv ℝ (η ∘ χ (Sum.inr (Sum.inr 0))) p = ContinuousLinearMap.fst ℝ ℝ ℂ := by
      have hev : η ∘ χ (Sum.inr (Sum.inr 0)) =ᶠ[nhds p] Prod.fst := by
        filter_upwards [isOpen_nodeDomain.mem_nhds hp] with p' hp'
        exact hη p' hp'
      rw [hev.fderiv_eq]
      exact fderiv_fst
    have e2 : fderiv ℝ (η ∘ χ (Sum.inr (Sum.inr 0))) p =
        (fderiv ℝ η (χ (Sum.inr (Sum.inr 0)) p)).comp (fderiv ℝ (χ (Sum.inr (Sum.inr 0))) p) :=
      fderiv_comp p hηd hψd
    have e3 : fderiv ℝ (η ∘ moebiusFold) (0, ⟨-13 / 10, y⟩) =
        (fderiv ℝ η (moebiusFold (0, ⟨-13 / 10, y⟩))).comp
          (fderiv ℝ moebiusFold (0, ⟨-13 / 10, y⟩)) :=
      fderiv_comp _ (hpz ▸ hηd) hFd
    obtain ⟨u, hu⟩ := (bijective_fderiv_of_preservesAt
      (preservesAt_moebiusFold (moebiusRadius_pos (hregion y hy)))).2
      (fderiv ℝ (χ (Sum.inr (Sum.inr 0))) p (1, 0))
    have h5 : fderiv ℝ (η ∘ moebiusFold) (0, ⟨-13 / 10, y⟩) u = 1 := by
      rw [e3, ContinuousLinearMap.comp_apply, hu, ← hpz]
      have h6 := congrArg (fun L : ℝ × ℂ →L[ℝ] ℝ => L ((1 : ℝ), (0 : ℂ))) (e2.symm.trans e1)
      simpa using h6
    rw [hzero] at h5
    simp at h5

/-- In every atlas of the folded clasper, some edge has both ends at the node and its band is
half-twisted: no atlas describes this surface with untwisted bands. -/
theorem moebiusLoop_twist {ends : Fin 0 ⊕ Fin 1 ⊕ Fin 1 × Fin 3 ≃ Fin 2 × Bool}
    {twist : Fin 2 → Bool} {χ : Fin 0 ⊕ Fin 1 ⊕ Fin 1 → ℝ × ℂ → ℝ × ℂ}
    (h : IsAtlas (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (∅ : Set (ℝ × ℂ)) moebiusLoop.leaf moebiusLoop.diskLeaf moebiusLoop.node moebiusLoop.edge
      ends twist χ) :
    ∃ e, (∀ b, endConstituent (ends.symm (e, b)) = Sum.inr (Sum.inr 0)) ∧ twist e = true :=
  exists_twist_of_isAtlas (fun _ _ hx hy => moebiusFold_strip_mem hx hy) h

end Clasper
