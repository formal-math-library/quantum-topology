/-
A loop in a plane and a coupon without legs in the image of a square under a Möbius map, as a
family of diagrams.
-/
import Canon.Lemmas.RibbonGraph.Deformation
import Canon.Lemmas.RibbonGraph.RoundAnnulus
import Canon.Lemmas.RibbonGraph.SmoothStep

/-!
# A loop and a coupon without legs

For a time `τ ∈ [0, 1]` the diagram `CGP.UnitValue.loopDiagram` has a circle, which at the time
`0` is horizontal below the middle of the cube and at the time `1` stands in the plane of first
coordinate `1/2`, and above it the square `CGP.UnitValue.squareAt τ`, straight at the time `0`
and at the time `1` the image of a square under the map `ζ ↦ 2 ζ / (1 - ζ / 16)` of the complex
line.  These diagrams form a deformation.

## Main definitions and results

* `CGP.UnitValue.loopAt`, `CGP.UnitValue.loopFrame`, `CGP.UnitValue.squareAt`: the data.
* `CGP.UnitValue.loopDiagram`: the diagram at a time.
* `CGP.UnitValue.isDeformableTo_loopDiagram`: the two ends can be deformed into each other.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace CGP.UnitValue

/-! ### The circle -/

/-- The first of the two vectors that span the plane of the circle at the time `τ`. -/
def planeOne (τ : ℝ) : ℝ × ℝ × ℝ :=
  (Real.cos (τ * (Real.pi / 2)), Real.sin (τ * (Real.pi / 2)) ^ 2,
    -(Real.cos (τ * (Real.pi / 2)) * Real.sin (τ * (Real.pi / 2))))

/-- The second of the two vectors that span the plane of the circle at the time `τ`. -/
def planeTwo (τ : ℝ) : ℝ × ℝ × ℝ :=
  (0, Real.cos (τ * (Real.pi / 2)), Real.sin (τ * (Real.pi / 2)))

/-- The normal of the plane of the circle at the time `τ`. -/
def loopFrame (τ : ℝ) : ℝ × ℝ × ℝ :=
  (Real.sin (τ * (Real.pi / 2)),
    -(Real.sin (τ * (Real.pi / 2)) * Real.cos (τ * (Real.pi / 2))),
    Real.cos (τ * (Real.pi / 2)) ^ 2)

/-- The circle at the time `τ`, of radius `1/4` around `(1/2, 1/2, 1/4 + τ/4)`. -/
def loopAt (τ s : ℝ) : ℝ × ℝ × ℝ :=
  ((1 / 2, 1 / 2, 1 / 4 + τ / 4) : ℝ × ℝ × ℝ) +
    (1 / 4 : ℝ) •
      (Real.cos (2 * Real.pi * s) • planeOne τ + Real.sin (2 * Real.pi * s) • planeTwo τ)

theorem contDiff_loopAt : ContDiff ℝ ∞ fun z : ℝ × ℝ => loopAt z.1 z.2 := by
  simp only [loopAt, planeOne, planeTwo]
  fun_prop

theorem contDiff_loopFrame : ContDiff ℝ ∞ fun z : ℝ × ℝ => loopFrame z.1 := by
  unfold loopFrame
  fun_prop

theorem contDiff_loopAt_right (τ : ℝ) : ContDiff ℝ ∞ (loopAt τ) := by
  unfold loopAt
  fun_prop

theorem periodic_loopAt (τ : ℝ) : Function.Periodic (loopAt τ) 1 := by
  intro s
  simp only [loopAt, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem hasDerivAt_loopAt (τ s : ℝ) :
    HasDerivAt (loopAt τ) ((2 * Real.pi * (1 / 4 : ℝ)) •
      (-Real.sin (2 * Real.pi * s) • planeOne τ + Real.cos (2 * Real.pi * s) • planeTwo τ)) s := by
  have hl : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
  have h := (((hl.cos.smul_const (planeOne τ)).add
    (hl.sin.smul_const (planeTwo τ))).const_smul (1 / 4 : ℝ)).const_add
      ((1 / 2, 1 / 2, 1 / 4 + τ / 4) : ℝ × ℝ × ℝ)
  refine h.congr_deriv ?_
  module

/-- A positive multiple of the velocity and the normal are independent. -/
theorem linearIndependent_loopFrame (τ s : ℝ) :
    LinearIndependent ℝ ![deriv (loopAt τ) s, loopFrame τ] := by
  rw [(hasDerivAt_loopAt τ s).deriv, LinearIndependent.pair_iff]
  intro a b h
  have hk : 0 < 2 * Real.pi * (1 / 4 : ℝ) := by positivity
  set k := 2 * Real.pi * (1 / 4 : ℝ)
  set c := Real.cos (τ * (Real.pi / 2))
  set e := Real.sin (τ * (Real.pi / 2))
  set C := Real.cos (2 * Real.pi * s)
  set S := Real.sin (2 * Real.pi * s)
  have h1 : c ^ 2 + e ^ 2 = 1 := by rw [add_comm]; exact Real.sin_sq_add_cos_sq _
  have h2 : S ^ 2 + C ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  simp only [planeOne, planeTwo, loopFrame, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk,
    Prod.mk_eq_zero] at h
  obtain ⟨x1, x2, x3⟩ := h
  have hb : b = 0 := by
    linear_combination e * x1 - e * c * x2 + c ^ 2 * x3 +
      (-(a * k * S * e * c) - b * (c ^ 2 + 1)) * h1
  subst hb
  refine ⟨?_, rfl⟩
  have hS : a * k * S = 0 := by
    linear_combination -c * x1 - e ^ 2 * x2 + c * e * x3 - a * k * S * (1 + e ^ 2) * h1
  have hC : a * k * C = 0 := by
    linear_combination c * x2 + e * x3 - a * k * C * h1
  have hak : a * k = 0 := by linear_combination S * hS + C * hC - a * k * h2
  exact (mul_eq_zero.1 hak).resolve_right hk.ne'

/-- The circle of a time has no double point but its ends. -/
theorem loopAt_injective (τ : ℝ) {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (h : loopAt τ s = loopAt τ s') :
    s = s' ∨ |s - s'| = 1 := by
  have hk : (1 / 4 : ℝ) ≠ 0 := by norm_num
  set c := Real.cos (τ * (Real.pi / 2)) with hc
  set e := Real.sin (τ * (Real.pi / 2)) with he
  have h1 : c ^ 2 + e ^ 2 = 1 := by rw [add_comm]; exact Real.sin_sq_add_cos_sq _
  have h0 := smul_right_injective (ℝ × ℝ × ℝ) hk (add_left_cancel h)
  simp only [planeOne, planeTwo, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq,
    ← hc, ← he] at h0
  obtain ⟨x1, x2, x3⟩ := h0
  have hC : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * s') := by
    linear_combination c * x1 + e ^ 2 * x2 - c * e * x3 -
      (Real.cos (2 * Real.pi * s) - Real.cos (2 * Real.pi * s')) * (1 + e ^ 2) * h1
  have hS : Real.sin (2 * Real.pi * s) = Real.sin (2 * Real.pi * s') := by
    linear_combination c * x2 + e * x3 -
      (Real.sin (2 * Real.pi * s) - Real.sin (2 * Real.pi * s')) * h1
  obtain ⟨k, hk'⟩ := roundStrand_eq_iff.1
    (show roundStrand s = roundStrand s' by simp [roundStrand, hC, hS])
  have h2 : |k| ≤ 1 := by
    have : |s - s'| ≤ 1 := abs_le.2 ⟨by linarith [hs.1, hs'.2], by linarith [hs.2, hs'.1]⟩
    rw [hk'] at this
    exact_mod_cast this
  obtain rfl | rfl | rfl : k = -1 ∨ k = 0 ∨ k = 1 := by have := abs_le.1 h2; omega
  · exact Or.inr (by rw [hk']; norm_num)
  · exact Or.inl (by simpa [sub_eq_zero] using hk')
  · exact Or.inr (by rw [hk']; norm_num)

/-- The circle stays in the cube, below the height `1/2 + τ/4`. -/
theorem loopAt_bounds {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    loopAt τ s ∈ openCube ∧ (loopAt τ s).2.2 ≤ 1 / 2 + τ / 4 := by
  set c := Real.cos (τ * (Real.pi / 2)) with hc
  set e := Real.sin (τ * (Real.pi / 2)) with he
  set C := Real.cos (2 * Real.pi * s) with hC
  set S := Real.sin (2 * Real.pi * s) with hS
  have h1 : c ^ 2 + e ^ 2 = 1 := by rw [hc, he, add_comm]; exact Real.sin_sq_add_cos_sq _
  have h2 : S ^ 2 + C ^ 2 = 1 := by rw [hC, hS]; exact Real.sin_sq_add_cos_sq _
  have hsum : (C * c) ^ 2 + (C * e ^ 2 + S * c) ^ 2 + (C * -(c * e) + S * e) ^ 2 = 1 := by
    linear_combination h2 + (C ^ 2 + C ^ 2 * e ^ 2 + S ^ 2) * h1
  have hb : ∀ x y z : ℝ, x ^ 2 + y ^ 2 + z ^ 2 = 1 → |x| ≤ 1 := fun x y z h =>
    abs_le.2 ⟨by nlinarith [sq_nonneg y, sq_nonneg z], by nlinarith [sq_nonneg y, sq_nonneg z]⟩
  obtain ⟨a1, a2⟩ := abs_le.1 (hb _ _ _ hsum)
  obtain ⟨b1, b2⟩ := abs_le.1 (hb (C * e ^ 2 + S * c) (C * c) (C * -(c * e) + S * e)
    (by linarith))
  obtain ⟨d1, d2⟩ := abs_le.1 (hb (C * -(c * e) + S * e) (C * c) (C * e ^ 2 + S * c)
    (by linarith))
  have hz : 0 < 1 / 4 + τ / 4 + (1 / 4 : ℝ) * (C * -(c * e) + S * e) := by
    rcases hτ.1.lt_or_eq with h | h
    · nlinarith [hτ.2]
    · subst h
      simp [he]
  have he' : loopAt τ s = (1 / 2 + (1 / 4 : ℝ) * (C * c + S * 0),
      1 / 2 + (1 / 4 : ℝ) * (C * e ^ 2 + S * c),
      1 / 4 + τ / 4 + (1 / 4 : ℝ) * (C * -(c * e) + S * e)) := rfl
  simp only [he', openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo]
  refine ⟨⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hz, ?_⟩, ?_⟩ <;> nlinarith [hτ.1, hτ.2]

/-! ### The square -/

/-- The denominator of the Möbius map at `ζ = z + i x`, for the parameter `lam`. -/
def moebiusDen (lam x z : ℝ) : ℝ :=
  lam ^ 2 * x ^ 2 + (1 - lam * z) ^ 2 + smoothStep 6 7 z

/-- The real part of `2 ζ / (1 - lam ζ)` at `ζ = z + i x`. -/
def moebiusRe (lam x z : ℝ) : ℝ :=
  2 * (z - lam * (x ^ 2 + z ^ 2)) / moebiusDen lam x z

/-- The imaginary part of `2 ζ / (1 - lam ζ)` at `ζ = z + i x`. -/
def moebiusIm (lam x z : ℝ) : ℝ :=
  2 * x / moebiusDen lam x z

/-- The square of the coupon at the time `τ`: the square `[-1, 1] × [2, 3]` carried by the
Möbius map of the parameter `τ / 16` and placed in the plane of first coordinate `1/2`. -/
def squareAt (τ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, 1 / 2 + (1 / 8 - 7 / 64 * τ) * moebiusIm (τ / 16) (2 * q.1 - 1) (2 + q.2),
    1 / 3 + 5 / 12 * τ + (1 / 12 - 13 / 192 * τ) * moebiusRe (τ / 16) (2 * q.1 - 1) (2 + q.2))

theorem moebiusDen_pos {lam : ℝ} (hl : lam ∈ Icc (0 : ℝ) (1 / 16)) (x z : ℝ) :
    0 < moebiusDen lam x z := by
  unfold moebiusDen
  have h := smoothStep_nonneg 6 7 z
  rcases lt_or_ge z 7 with hz | hz
  · have : 0 < 1 - lam * z := by
      rcases le_or_gt z 0 with hz0 | hz0
      · nlinarith [hl.1]
      · nlinarith [hl.2]
    positivity
  · rw [smoothStep_of_ge (by norm_num) hz]
    positivity

theorem moebiusDen_eq {lam x z : ℝ} (hz : z ≤ 6) :
    moebiusDen lam x z = lam ^ 2 * x ^ 2 + (1 - lam * z) ^ 2 := by
  rw [moebiusDen, smoothStep_of_le (by norm_num) hz, add_zero]

theorem contDiffOn_squareAt :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × ℝ => squareAt z.1 z.2) (Icc (0 : ℝ) 1 ×ˢ univ) := by
  have hd : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ =>
      moebiusDen (z.1 / 16) (2 * z.2.1 - 1) (2 + z.2.2) := by
    unfold moebiusDen
    have := contDiff_smoothStep 6 7
    fun_prop
  have hne : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set (ℝ × ℝ)),
      moebiusDen (z.1 / 16) (2 * z.2.1 - 1) (2 + z.2.2) ≠ 0 := fun z hz =>
    (moebiusDen_pos ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩ _ _).ne'
  refine contDiffOn_const.prodMk ((contDiffOn_const.add ?_).prodMk ?_)
  · exact (ContDiff.contDiffOn (by fun_prop)).mul ((ContDiff.contDiffOn (by fun_prop)).div
      hd.contDiffOn hne)
  · exact (ContDiff.contDiffOn (by fun_prop)).add ((ContDiff.contDiffOn (by fun_prop)).mul
      ((ContDiff.contDiffOn (by fun_prop)).div hd.contDiffOn hne))

theorem contDiff_squareAt {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) : ContDiff ℝ ∞ (squareAt τ) :=
  contDiffOn_univ.1 <| contDiffOn_squareAt.comp
    (contDiff_const.prodMk contDiff_id).contDiffOn fun _ _ => ⟨hτ, mem_univ _⟩

/-- The real part of the derivative `2 / (1 - lam ζ) ^ 2` of the Möbius map. -/
def moebiusSlope (lam x z : ℝ) : ℝ :=
  2 * ((1 - lam * z) ^ 2 - lam ^ 2 * x ^ 2) / (lam ^ 2 * x ^ 2 + (1 - lam * z) ^ 2) ^ 2

/-- The imaginary part of the derivative `2 / (1 - lam ζ) ^ 2` of the Möbius map. -/
def moebiusTurn (lam x z : ℝ) : ℝ :=
  4 * lam * x * (1 - lam * z) / (lam ^ 2 * x ^ 2 + (1 - lam * z) ^ 2) ^ 2

/-- Along a vertical line the Möbius map has the derivative `2 / (1 - lam ζ) ^ 2`. -/
theorem hasDerivAt_moebius_z {lam : ℝ} (hl : lam ∈ Icc (0 : ℝ) (1 / 16)) {x z : ℝ} (hz : z < 6) :
    HasDerivAt (fun t => moebiusRe lam x t) (moebiusSlope lam x z) z ∧
      HasDerivAt (fun t => moebiusIm lam x t) (moebiusTurn lam x z) z := by
  have hne : lam ^ 2 * x ^ 2 + (1 - lam * z) ^ 2 ≠ 0 := by
    rw [← moebiusDen_eq hz.le]
    exact (moebiusDen_pos hl x z).ne'
  have hd : HasDerivAt (fun t => moebiusDen lam x t) (-(2 * lam * (1 - lam * z))) z := by
    have h : HasDerivAt (fun t : ℝ => lam ^ 2 * x ^ 2 + (1 - lam * t) ^ 2)
        (-(2 * lam * (1 - lam * z))) z := by
      refine ((((hasDerivAt_id z).const_mul lam).const_sub 1).pow 2).const_add
        (lam ^ 2 * x ^ 2) |>.congr_deriv ?_
      simp
      ring
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hz] with t ht using moebiusDen_eq (le_of_lt ht)
  have hn : HasDerivAt (fun t : ℝ => 2 * (t - lam * (x ^ 2 + t ^ 2))) (2 * (1 - lam * (2 * z)))
      z := by
    refine (((hasDerivAt_id z).sub
      ((((hasDerivAt_id z).pow 2).const_add (x ^ 2)).const_mul lam)).const_mul 2).congr_deriv ?_
    simp
  constructor
  · refine (hn.fun_div hd (moebiusDen_pos hl x z).ne').congr_deriv ?_
    rw [moebiusSlope, moebiusDen_eq hz.le]
    field_simp
    ring
  · refine ((hasDerivAt_const z (2 * x)).fun_div hd (moebiusDen_pos hl x z).ne').congr_deriv ?_
    rw [moebiusTurn, moebiusDen_eq hz.le]
    field_simp
    ring

/-- Along a horizontal line the derivative is multiplied by `i`. -/
theorem hasDerivAt_moebius_x {lam : ℝ} (hl : lam ∈ Icc (0 : ℝ) (1 / 16)) {x z : ℝ} (hz : z < 6) :
    HasDerivAt (fun t => moebiusRe lam t z) (-moebiusTurn lam x z) x ∧
      HasDerivAt (fun t => moebiusIm lam t z) (moebiusSlope lam x z) x := by
  have hne : lam ^ 2 * x ^ 2 + (1 - lam * z) ^ 2 ≠ 0 := by
    rw [← moebiusDen_eq hz.le]
    exact (moebiusDen_pos hl x z).ne'
  have hd : HasDerivAt (fun t => moebiusDen lam t z) (2 * lam ^ 2 * x) x := by
    refine ((((hasDerivAt_id x).pow 2).const_mul (lam ^ 2)).add_const _ |>.add_const _
      ).congr_deriv ?_
    simp
    ring
  have hn : HasDerivAt (fun t : ℝ => 2 * (z - lam * (t ^ 2 + z ^ 2))) (-(4 * lam * x)) x := by
    refine (((((hasDerivAt_id x).pow 2).add_const (z ^ 2)).const_mul lam).const_sub z
      |>.const_mul 2).congr_deriv ?_
    simp
    ring
  constructor
  · refine (hn.fun_div hd (moebiusDen_pos hl x z).ne').congr_deriv ?_
    rw [moebiusTurn, moebiusDen_eq hz.le]
    field_simp
    ring
  · refine (((hasDerivAt_id x).const_mul 2).fun_div hd (moebiusDen_pos hl x z).ne').congr_deriv ?_
    rw [moebiusSlope, moebiusDen_eq hz.le]
    simp only [id]
    field_simp
    ring

theorem fderiv_squareAt {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ} (hq : q.2 < 4) :
    fderiv ℝ (squareAt τ) q (1, 0) =
        ((0 : ℝ), 2 * (1 / 8 - 7 / 64 * τ) * moebiusSlope (τ / 16) (2 * q.1 - 1) (2 + q.2),
          -(2 * (1 / 12 - 13 / 192 * τ) * moebiusTurn (τ / 16) (2 * q.1 - 1) (2 + q.2))) ∧
      fderiv ℝ (squareAt τ) q (0, 1) =
        ((0 : ℝ), (1 / 8 - 7 / 64 * τ) * moebiusTurn (τ / 16) (2 * q.1 - 1) (2 + q.2),
          (1 / 12 - 13 / 192 * τ) * moebiusSlope (τ / 16) (2 * q.1 - 1) (2 + q.2)) := by
  have hl : τ / 16 ∈ Icc (0 : ℝ) (1 / 16) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hf := ((contDiff_squareAt hτ).differentiable (by simp) q).hasFDerivAt
  have hz : 2 + q.2 < 6 := by linarith
  obtain ⟨hz1, hz2⟩ := hasDerivAt_moebius_z hl (x := 2 * q.1 - 1) hz
  obtain ⟨hx1, hx2⟩ := hasDerivAt_moebius_x hl (x := 2 * q.1 - 1) hz
  constructor
  · have hin : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 q.1 := by
      simpa using ((hasDerivAt_id q.1).const_mul (2 : ℝ)).sub_const 1
    have h1 : HasDerivAt (fun t : ℝ => squareAt τ (t, q.2)) (fderiv ℝ (squareAt τ) q (1, 0))
        q.1 :=
      hf.comp_hasDerivAt_of_eq q.1 ((hasDerivAt_id q.1).prodMk (hasDerivAt_const _ q.2)) rfl
    refine h1.unique (((hasDerivAt_const q.1 _).prodMk
      ((((hx2.comp q.1 hin).const_mul _).const_add _).prodMk
        (((hx1.comp q.1 hin).const_mul _).const_add _))).congr_deriv ?_)
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only <;> ring
  · have hin : HasDerivAt (fun t : ℝ => 2 + t) 1 q.2 := (hasDerivAt_id q.2).const_add 2
    have h1 : HasDerivAt (fun t : ℝ => squareAt τ (q.1, t)) (fderiv ℝ (squareAt τ) q (0, 1))
        q.2 :=
      hf.comp_hasDerivAt_of_eq q.2 ((hasDerivAt_const _ q.1).prodMk (hasDerivAt_id q.2)) rfl
    refine h1.unique (((hasDerivAt_const q.2 _).prodMk
      ((((hz2.comp q.2 hin).const_mul _).const_add _).prodMk
        (((hz1.comp q.2 hin).const_mul _).const_add _))).congr_deriv ?_)
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only <;> ring

/-- The slope of the Möbius map is positive on the square. -/
theorem moebiusSlope_pos {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    0 < moebiusSlope (τ / 16) (2 * q.1 - 1) (2 + q.2) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
  change 0 ≤ q.1 at h1
  change q.1 ≤ 1 at h2
  have ha : 13 / 16 ≤ 1 - τ / 16 * (2 + q.2) := by
    change q.2 ≤ 1 at h4
    nlinarith [hτ.1, hτ.2]
  have hb : (τ / 16) ^ 2 * (2 * q.1 - 1) ^ 2 ≤ (1 / 16) ^ 2 * 1 :=
    mul_le_mul (pow_le_pow_left₀ (by linarith [hτ.1]) (by linarith [hτ.2]) 2) (by nlinarith)
      (sq_nonneg _) (by norm_num)
  refine div_pos (by nlinarith) (pow_pos ?_ 2)
  nlinarith [mul_nonneg (sq_nonneg (τ / 16)) (sq_nonneg (2 * q.1 - 1))]

theorem injective_fderiv_squareAt {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) : Function.Injective (fderiv ℝ (squareAt τ) q) := by
  obtain ⟨e1, e2⟩ := fderiv_squareAt hτ (q := q) (lt_of_le_of_lt hq.2.2 (by norm_num))
  have hR := moebiusSlope_pos hτ hq
  set R := moebiusSlope (τ / 16) (2 * q.1 - 1) (2 + q.2)
  set J := moebiusTurn (τ / 16) (2 * q.1 - 1) (2 + q.2)
  have hα : 0 < 1 / 8 - 7 / 64 * τ := by linarith [hτ.2]
  have hγ : 0 < 1 / 12 - 13 / 192 * τ := by linarith [hτ.2]
  refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
  have h : u = u.1 • ((1 : ℝ), (0 : ℝ)) + u.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [h, map_add, map_smul, map_smul, e1, e2] at hu
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk_eq_zero] at hu
  obtain ⟨-, h2, h3⟩ := hu
  have i1 : 2 * u.1 * R + u.2 * J = 0 :=
    (mul_eq_zero.1 (show (1 / 8 - 7 / 64 * τ) * (2 * u.1 * R + u.2 * J) = 0 by
      linear_combination h2)).resolve_left hα.ne'
  have i2 : -(2 * u.1 * J) + u.2 * R = 0 :=
    (mul_eq_zero.1 (show (1 / 12 - 13 / 192 * τ) * (-(2 * u.1 * J) + u.2 * R) = 0 by
      linear_combination h3)).resolve_left hγ.ne'
  have hpos : 0 < R ^ 2 + J ^ 2 := by positivity
  have j1 : u.1 = 0 :=
    (mul_eq_zero.1 (show (2 * (R ^ 2 + J ^ 2)) * u.1 = 0 by
      linear_combination R * i1 - J * i2)).resolve_left (by positivity)
  have j2 : u.2 = 0 :=
    (mul_eq_zero.1 (show (R ^ 2 + J ^ 2) * u.2 = 0 by
      linear_combination J * i1 + R * i2)).resolve_left hpos.ne'
  exact Prod.ext j1 j2

theorem injOn_squareAt {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) : InjOn (squareAt τ) unitSquare := by
  intro q hq q' hq' h
  have hl : τ / 16 ∈ Icc (0 : ℝ) (1 / 16) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  simp only [squareAt, Prod.mk.injEq, true_and] at h
  set lam := τ / 16
  obtain ⟨h2, h3⟩ := h
  have i1 := mul_left_cancel₀ (show (1 / 8 - 7 / 64 * τ) ≠ 0 by linarith [hτ.2])
    (add_left_cancel h2)
  have i2 := mul_left_cancel₀ (show (1 / 12 - 13 / 192 * τ) ≠ 0 by linarith [hτ.2])
    (add_left_cancel h3)
  -- the denominator is a function of the value
  have key : ∀ x z : ℝ, z ≤ 6 → moebiusDen lam x z *
      ((1 + lam * (moebiusRe lam x z / 2)) ^ 2 + lam ^ 2 * (moebiusIm lam x z / 2) ^ 2) = 1 := by
    intro x z hz
    have hne := moebiusDen_pos hl x z
    rw [moebiusDen_eq hz] at hne ⊢
    simp only [moebiusRe, moebiusIm, moebiusDen_eq hz]
    field_simp
    ring
  have hz6 : ∀ p ∈ unitSquare, 2 + p.2 ≤ 6 := fun p hp => by
    have : p.2 ≤ 1 := hp.2.2
    linarith
  have k1 := key (2 * q.1 - 1) _ (hz6 q hq)
  have k2 := key (2 * q'.1 - 1) _ (hz6 q' hq')
  rw [i1, i2] at k1
  have hden : moebiusDen lam (2 * q.1 - 1) (2 + q.2) =
      moebiusDen lam (2 * q'.1 - 1) (2 + q'.2) :=
    mul_right_cancel₀ (right_ne_zero_of_mul_eq_one k1) (k1.trans k2.symm)
  have hp := moebiusDen_pos hl (2 * q'.1 - 1) (2 + q'.2)
  simp only [moebiusIm, hden] at i1
  simp only [moebiusRe, hden] at i2
  have hx : q.1 = q'.1 := by
    have := (div_left_inj' hp.ne').1 i1
    linarith
  have hy := (div_left_inj' hp.ne').1 i2
  rw [hx] at hy hden
  rw [moebiusDen_eq (hz6 q hq), moebiusDen_eq (hz6 q' hq')] at hden
  have hfac : lam * (q.2 - q'.2) = 0 := by linear_combination -hden - (lam / 2) * hy
  refine Prod.ext hx ?_
  rcases mul_eq_zero.1 hfac with h0 | h0
  · rw [h0] at hy
    linarith
  · linarith

/-- The square stays in the cube, above the height `1/2 + τ/4`. -/
theorem squareAt_bounds {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    squareAt τ q ∈ openCube ∧ 1 / 2 + τ / 4 < (squareAt τ q).2.2 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
  change 0 ≤ q.1 at h1; change q.1 ≤ 1 at h2; change 0 ≤ q.2 at h3; change q.2 ≤ 1 at h4
  set x := 2 * q.1 - 1 with hx
  set z := 2 + q.2 with hz
  set lam := τ / 16 with hlam
  have hl0 : 0 ≤ lam := by linarith [hτ.1]
  have hl1 : lam ≤ 1 / 16 := by linarith [hτ.2]
  have ha : 1 - 3 * lam ≤ 1 - lam * z := by nlinarith
  have ha5 : 13 / 16 ≤ 1 - lam * z := by linarith
  have ha1 : 1 - lam * z ≤ 1 := by nlinarith
  have hx2 : x ^ 2 ≤ 1 := by nlinarith
  have hden : moebiusDen lam x z = lam ^ 2 * x ^ 2 + (1 - lam * z) ^ 2 :=
    moebiusDen_eq (by linarith)
  have hdpos : 0 < moebiusDen lam x z := moebiusDen_pos ⟨hl0, hl1⟩ x z
  have hRlow : 11 / 4 ≤ moebiusRe lam x z * (1 - 0) := by
    rw [sub_zero, mul_one, moebiusRe, le_div_iff₀ hdpos, hden]
    have e1 : lam * (x ^ 2 + z ^ 2) ≤ (1 + z ^ 2) / 16 := by
      have : lam * (x ^ 2 + z ^ 2) ≤ 1 / 16 * (1 + z ^ 2) :=
        mul_le_mul hl1 (by linarith) (by positivity) (by norm_num)
      linarith
    have e2 : lam ^ 2 * x ^ 2 + (1 - lam * z) ^ 2 ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_left hx2 (sq_nonneg lam)]
    nlinarith
  have hRhigh : moebiusRe lam x z * (1 - 3 * lam) ≤ 6 := by
    have e : moebiusRe lam x z ≤ 2 * z / (1 - lam * z) := by
      rw [moebiusRe, hden, div_le_div_iff₀ (by rw [← hden]; exact hdpos) (by linarith)]
      nlinarith [mul_nonneg hl0 (sq_nonneg x), mul_nonneg (mul_nonneg hl0 hl0) (sq_nonneg x)]
    calc moebiusRe lam x z * (1 - 3 * lam) ≤ 2 * z / (1 - lam * z) * (1 - lam * z) :=
          mul_le_mul e ha (by linarith) (by positivity)
      _ ≤ 6 := by rw [div_mul_cancel₀ _ (by linarith : (1 - lam * z) ≠ 0)]; linarith
  have hI : |moebiusIm lam x z| * (1 - 3 * lam) ^ 2 ≤ 2 := by
    rw [moebiusIm, abs_div, abs_of_pos hdpos, div_mul_eq_mul_div, div_le_iff₀ hdpos]
    have : |2 * x| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    refine mul_le_mul this ?_ (sq_nonneg _) (by norm_num)
    rw [hden]
    nlinarith [mul_nonneg (sq_nonneg lam) (sq_nonneg x)]
  have hγ : 0 < 1 / 12 - 13 / 192 * τ := by linarith [hτ.2]
  have hlow : 1 / 2 + τ / 4 < (squareAt τ q).2.2 := by
    show _ < 1 / 3 + 5 / 12 * τ + (1 / 12 - 13 / 192 * τ) * moebiusRe lam x z
    nlinarith [mul_le_mul_of_nonneg_left hRlow hγ.le]
  have hhigh : (squareAt τ q).2.2 < 1 := by
    show 1 / 3 + 5 / 12 * τ + (1 / 12 - 13 / 192 * τ) * moebiusRe lam x z < 1
    have h := mul_le_mul_of_nonneg_left hRhigh hγ.le
    have hp : (0 : ℝ) < 1 - 3 * lam := by linarith
    refine lt_of_mul_lt_mul_right (a := 1 - 3 * lam) ?_ hp.le
    rw [hlam] at h ⊢
    nlinarith [hτ.1, hτ.2, mul_nonneg hτ.1 (sub_nonneg.2 hτ.2)]
  have hside : |(1 / 8 - 7 / 64 * τ) * moebiusIm lam x z| < 1 / 2 := by
    have hα : 0 < 1 / 8 - 7 / 64 * τ := by linarith [hτ.2]
    rw [abs_mul, abs_of_pos hα]
    have h := mul_le_mul_of_nonneg_left hI hα.le
    have hp : (0 : ℝ) < (1 - 3 * lam) ^ 2 := pow_pos (by linarith) 2
    refine lt_of_mul_lt_mul_right (a := (1 - 3 * lam) ^ 2) ?_ hp.le
    rw [hlam] at h ⊢
    nlinarith [hτ.1, hτ.2, sq_nonneg τ]
  obtain ⟨s1, s2⟩ := abs_lt.1 hside
  refine ⟨?_, hlow⟩
  simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_, hhigh⟩
  · show (0 : ℝ) < 1 / 2
    norm_num
  · show (1 / 2 : ℝ) < 1
    norm_num
  · show 0 < 1 / 2 + (1 / 8 - 7 / 64 * τ) * moebiusIm lam x z
    linarith
  · show 1 / 2 + (1 / 8 - 7 / 64 * τ) * moebiusIm lam x z < 1
    linarith
  · linarith [hτ.1]

/-! ### The diagrams -/

/-- The graph of an annulus and a coupon without legs. -/
def loopGraph : RibbonGraphB where
  ribbons := 1
  coupons := 1
  dir := fun _ => true
  annular := fun _ => true
  legs := fun _ _ => []
  legs_nodup := fun _ _ => List.nodup_nil
  legs_disjoint := fun _ _ _ _ _ => by simp
  annular_not_leg := fun _ _ _ _ _ => by simp

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The colouring of the loop by `V` and of the coupon by `f`. -/
def loopColouring (V : C) (f : 𝟙_ C ⟶ 𝟙_ C) : loopGraph.Colouring C :=
  ⟨fun _ => V, fun _ => f⟩

/-- The circle and the square of the time `τ`, as a diagram. -/
def loopDiagram (V : C) (f : 𝟙_ C ⟶ 𝟙_ C) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    Diagram (Boundary.empty : Boundary C) Boundary.empty where
  graph := loopGraph
  colouring := loopColouring V f
  strand := fun _ => loopAt τ
  framing := fun _ _ => loopFrame τ
  plaque := fun _ => squareAt τ
  boundary_covered := by
    intro top a ha
    cases top <;> simp [Boundary.empty] at ha
  plaque_upward := fun _ q hq => by
    rw [(fderiv_squareAt hτ (lt_of_le_of_lt hq.2.2 (by norm_num))).2]
    exact mul_pos (by linarith [hτ.2]) (moebiusSlope_pos hτ hq)
  strand_contDiff := fun _ => contDiff_loopAt_right τ
  framing_contDiff := fun _ => contDiff_const
  plaque_contDiff := fun _ => contDiff_squareAt hτ
  framing_independent := fun _ s _ => linearIndependent_loopFrame τ s
  plaque_immersion := fun _ _ hq => injective_fderiv_squareAt hτ hq
  annular_periodic := fun _ _ => ⟨periodic_loopAt τ, fun _ => rfl⟩
  strand_injective := fun ρ ρ' s s' hs hs' h =>
    ⟨Subsingleton.elim (α := Fin 1) ρ ρ',
      (loopAt_injective τ hs hs' h).imp_right fun h => ⟨rfl, h⟩⟩
  plaque_injective := fun c c' _ _ hq hq' h =>
    ⟨Subsingleton.elim (α := Fin 1) c c', injOn_squareAt hτ hq hq' h⟩
  strand_plaque := fun _ _ s q _ hq h => by
    have h1 := (loopAt_bounds hτ s).2
    have h2 := (squareAt_bounds hτ hq).2
    exact absurd (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h) (ne_of_lt (lt_of_le_of_lt h1 h2))
  legs_attached := fun _ _ =>
    ⟨[], List.sortedLT_iff_pairwise.2 List.Pairwise.nil, by simp, List.Forall₂.nil⟩
  strand_mem_openCube := fun _ s _ _ => (loopAt_bounds hτ s).1
  plaque_mem_openCube := fun _ _ hq => (squareAt_bounds hτ hq).1
  free_end := by
    rintro ⟨ρ, e⟩ hb
    exact absurd hb.1 (by simp [loopGraph])

/-- The diagram of the time `0` can be deformed into that of the time `1`. -/
theorem isDeformableTo_loopDiagram (V : C) (f : 𝟙_ C ⟶ 𝟙_ C) :
    (loopDiagram V f (left_mem_Icc.2 zero_le_one)).IsDeformableTo
      (loopDiagram V f (right_mem_Icc.2 zero_le_one)) := by
  let F : Diagram.Family (Boundary.empty : Boundary C) Boundary.empty (Icc (0 : ℝ) 1) :=
    { graph := loopGraph
      colouring := loopColouring V f
      strand := fun _ z => loopAt z.1 z.2
      framing := fun _ z => loopFrame z.1
      plaque := fun _ z => squareAt z.1 z.2
      strand_contDiffOn := fun _ => contDiff_loopAt.contDiffOn
      framing_contDiffOn := fun _ => contDiff_loopFrame.contDiffOn
      plaque_contDiffOn := fun _ => contDiffOn_squareAt
      exists_diagram := fun t ht => ⟨loopDiagram V f ht, rfl⟩ }
  have h := F.isDeformableTo
  rwa [← F.eq_diagram (D := loopDiagram V f (left_mem_Icc.2 zero_le_one)) _ rfl,
    ← F.eq_diagram (D := loopDiagram V f (right_mem_Icc.2 zero_le_one)) _ rfl] at h

end CGP.UnitValue
