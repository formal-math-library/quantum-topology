/-
Auxiliary heights for the isotopy of the cores at a node, and the signs that keep them apart.
-/
import Canon.Bridge.Proofs.Clasper.Polar.Core

/-!
# Auxiliary heights at a node

Three turned copies of a polar graph with radius `R` and height `H` are disjoint when the
differences of the values at `φ` and at `φ - 2π/3` of `R` and of `H` do not vanish together.  The
auxiliary height of this file serves as a middle stage between the standard core and other
graphs: its difference has the sign of that of the standard core where the radii agree, and
vanishes at two angles only.

## Main definitions and results

* `Clasper.Polar.auxHeight`: the height, equal to that of the core near the band.
* `Clasper.Polar.auxHeight_sub`: its difference.
* `Clasper.Polar.core_sign`, `Clasper.Polar.coreRadius_lt_of_aux_eq`: the signs.
-/

open Set Function Real
open scoped ContDiff Topology

noncomputable section

namespace Clasper.Polar

/-- The cosine of the angle measured from `π / 2 + arccos (1 / 3)`. -/
def auxCos (φ : ℝ) : ℝ := -(2 * √2 / 3) * cos φ + 1 / 3 * sin φ

/-- The sine of the angle measured from `π / 2 + arccos (1 / 3)`. -/
def auxSin (φ : ℝ) : ℝ := -(2 * √2 / 3) * sin φ - 1 / 3 * cos φ

/-- The auxiliary height before it is made equal to that of the core near the band. -/
def auxFlat (φ : ℝ) : ℝ :=
  -(1 / (5 * √3)) * ((√3 / 2 * auxCos φ + 1 / 2 * auxSin φ) +
    3 / 7 * (√3 / 2 * (2 * auxCos φ ^ 2 - 1) - auxSin φ * auxCos φ))

/-- A weight that is `1` at the band and vanishes away from it. -/
def bandWeight (φ : ℝ) : ℝ := Real.smoothTransition ((cos φ - 11 / 20) * (20 / 7))

/-- The correction of the height at one band. -/
def bandFix (φ : ℝ) : ℝ := bandWeight φ * (coreHeight φ - auxFlat φ)

/-- The auxiliary height: `auxFlat` with the correction of the band at `0` added at this band and
turned by a third at the two other ones.  At the band at `0` it is the height of the core
(`auxHeight_eq_coreHeight`).  At the two other bands it is not: there the correction only keeps the
difference of the values at `φ` and at `φ - 2π/3` as it is for `auxFlat`
(`auxHeight_sub_eq_auxFlat_sub`), which is what the three turned copies need. -/
def auxHeight (φ : ℝ) : ℝ :=
  auxFlat φ + (bandFix φ + bandFix (φ + 2 * π / 3) + bandFix (φ - 2 * π / 3))

theorem cos_sub_third (φ : ℝ) : cos (φ - 2 * π / 3) = -(1 / 2) * cos φ + √3 / 2 * sin φ := by
  rw [show φ - 2 * π / 3 = φ + π / 3 - π by ring, cos_sub_pi, cos_add, cos_pi_div_three,
    sin_pi_div_three]
  ring

theorem sin_sub_third (φ : ℝ) : sin (φ - 2 * π / 3) = -(1 / 2) * sin φ - √3 / 2 * cos φ := by
  rw [show φ - 2 * π / 3 = φ + π / 3 - π by ring, sin_sub_pi, sin_add, cos_pi_div_three,
    sin_pi_div_three]
  ring

theorem cos_add_third (φ : ℝ) : cos (φ + 2 * π / 3) = -(1 / 2) * cos φ - √3 / 2 * sin φ := by
  rw [show φ + 2 * π / 3 = φ - π / 3 + π by ring, cos_add_pi, cos_sub, cos_pi_div_three,
    sin_pi_div_three]
  ring

theorem auxCos_sq_add (φ : ℝ) : auxCos φ ^ 2 + auxSin φ ^ 2 = 1 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  rw [auxCos, auxSin]
  linear_combination (4 / 9 * (cos φ ^ 2 + sin φ ^ 2)) * h2 + Real.sin_sq_add_cos_sq φ

/-- The three corrections together do not change when they are turned by a third, so they do not
change the difference of the height. -/
theorem auxHeight_sub_eq_auxFlat_sub (φ : ℝ) :
    auxHeight φ - auxHeight (φ - 2 * π / 3) = auxFlat φ - auxFlat (φ - 2 * π / 3) := by
  have hp : Periodic bandFix (2 * π) := fun x => by
    simp only [bandFix, bandWeight, auxFlat, auxCos, auxSin, cos_add_two_pi, sin_add_two_pi,
      periodic_coreHeight x]
  have e : bandFix (φ - 2 * π / 3 - 2 * π / 3) = bandFix (φ + 2 * π / 3) := by
    rw [← hp (φ - 2 * π / 3 - 2 * π / 3)]
    congr 1
    ring
  simp only [auxHeight, sub_add_cancel, e]
  ring

/-- The difference of the auxiliary height. -/
theorem auxHeight_sub (φ : ℝ) :
    auxHeight φ - auxHeight (φ - 2 * π / 3) =
      -(auxCos φ + 3 / 7 * (2 * auxCos φ ^ 2 - 1)) / 5 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3' : √3 ≠ 0 := by positivity
  have hc : auxCos (φ - 2 * π / 3) = -(1 / 2) * auxCos φ + √3 / 2 * auxSin φ := by
    simp only [auxCos, auxSin, cos_sub_third, sin_sub_third]; ring
  have hs : auxSin (φ - 2 * π / 3) = -(1 / 2) * auxSin φ - √3 / 2 * auxCos φ := by
    simp only [auxCos, auxSin, cos_sub_third, sin_sub_third]; ring
  have h1 := auxCos_sq_add φ
  simp only [auxHeight_sub_eq_auxFlat_sub, auxFlat, hc, hs]
  field_simp
  grobner

theorem periodic_auxHeight : Periodic auxHeight (2 * π) := fun φ => by
  have hp : Periodic bandFix (2 * π) := fun x => by
    simp only [bandFix, bandWeight, auxFlat, auxCos, auxSin, cos_add_two_pi, sin_add_two_pi,
      periodic_coreHeight x]
  simp only [auxHeight, add_right_comm φ (2 * π), ← sub_add_eq_add_sub, hp _]
  simp only [auxFlat, auxCos, auxSin, cos_add_two_pi, sin_add_two_pi]

theorem contDiff_auxHeight : ContDiff ℝ ∞ auxHeight := by
  have hf : ContDiff ℝ ∞ auxFlat := by
    unfold auxFlat auxCos auxSin
    fun_prop
  have hb : ContDiff ℝ ∞ bandFix :=
    (Real.smoothTransition.contDiff.comp ((contDiff_cos.sub contDiff_const).mul
      contDiff_const)).mul (contDiff_coreHeight.sub hf)
  exact hf.add ((hb.add (hb.comp (contDiff_id.add contDiff_const))).add
    (hb.comp (contDiff_id.sub contDiff_const)))

/-! ### Near the band -/

theorem bandFix_eq_zero {φ : ℝ} (h : cos φ ≤ 11 / 20) : bandFix φ = 0 := by
  rw [bandFix, bandWeight, Real.smoothTransition.zero_of_nonpos (by nlinarith), zero_mul]

/-- Two of the three angles are not both near the band. -/
theorem cos_add_cos_le_one (φ : ℝ) :
    cos φ + cos (φ + 2 * π / 3) ≤ 1 ∧ cos φ + cos (φ - 2 * π / 3) ≤ 1 ∧
      cos (φ + 2 * π / 3) + cos (φ - 2 * π / 3) ≤ 1 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 := Real.sin_sq_add_cos_sq φ
  rw [cos_add_third, cos_sub_third]
  refine ⟨?_, ?_, by linarith [neg_one_le_cos φ]⟩
  · nlinarith [sq_nonneg (√3 * cos φ + sin φ), sq_nonneg (cos φ / 2 - √3 / 2 * sin φ - 1)]
  · nlinarith [sq_nonneg (√3 * cos φ - sin φ), sq_nonneg (cos φ / 2 + √3 / 2 * sin φ - 1)]

/-- At the band the auxiliary height is that of the core. -/
theorem auxHeight_eq_coreHeight {φ : ℝ} (h : 9 / 10 ≤ cos φ) : auxHeight φ = coreHeight φ := by
  obtain ⟨h1, h2, -⟩ := cos_add_cos_le_one φ
  rw [auxHeight, bandFix_eq_zero (φ := φ + 2 * π / 3) (by linarith),
    bandFix_eq_zero (φ := φ - 2 * π / 3) (by linarith), bandFix, bandWeight,
    Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem abs_auxFlat_le (φ : ℝ) : |auxFlat φ| ≤ 1 / 4 := by
  have h1 := auxCos_sq_add φ
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : (17 : ℝ) / 10 < √3 := by nlinarith [Real.sqrt_nonneg 3]
  have hs' : √3 < (7 : ℝ) / 4 := by nlinarith [Real.sqrt_nonneg 3]
  set c := auxCos φ
  set s := auxSin φ
  have ha : |√3 / 2 * c + 1 / 2 * s| ≤ 1 := abs_le.2
    ⟨by nlinarith [sq_nonneg (1 / 2 * c - √3 / 2 * s), sq_nonneg (√3 / 2 * c + 1 / 2 * s + 1)],
      by nlinarith [sq_nonneg (1 / 2 * c - √3 / 2 * s), sq_nonneg (√3 / 2 * c + 1 / 2 * s - 1)]⟩
  have h4 : (√3 / 2 * (2 * c ^ 2 - 1) - s * c) ^ 2 +
      (1 / 2 * (2 * c ^ 2 - 1) + √3 * (s * c)) ^ 2 = 1 := by
    linear_combination 4 * c ^ 2 * h1 + ((2 * c ^ 2 - 1) ^ 2 / 4 + s ^ 2 * c ^ 2) * h3
  have hb : |√3 / 2 * (2 * c ^ 2 - 1) - s * c| ≤ 1 :=
    abs_le.2 ((sq_le_one_iff_abs_le_one _).1 (by
      linarith [sq_nonneg (1 / 2 * (2 * c ^ 2 - 1) + √3 * (s * c))]) |> abs_le.1)
  rw [abs_le] at ha hb
  rw [auxFlat, neg_mul, abs_neg, one_div_mul_eq_div, abs_div, abs_of_pos (a := 5 * √3)
    (by positivity), div_le_iff₀ (by positivity), abs_le]
  constructor <;> nlinarith

theorem abs_auxHeight_lt (φ : ℝ) : |auxHeight φ| < 1 := by
  have hg : ∀ x, |bandFix x| ≤ 1 / 2 := fun x => by
    have hw := Real.smoothTransition.nonneg ((cos x - 11 / 20) * (20 / 7))
    have hw' := Real.smoothTransition.le_one ((cos x - 11 / 20) * (20 / 7))
    rw [bandFix, bandWeight, abs_mul, abs_of_nonneg hw]
    exact (mul_le_of_le_one_left (abs_nonneg _) hw').trans ((abs_sub _ _).trans
      (by linarith [abs_coreHeight_le x, abs_auxFlat_le x]))
  obtain ⟨h1, h2, h3⟩ := cos_add_cos_le_one φ
  have hsum : |bandFix φ + bandFix (φ + 2 * π / 3) + bandFix (φ - 2 * π / 3)| ≤ 1 / 2 := by
    by_cases ha : cos φ ≤ 11 / 20
    · rw [bandFix_eq_zero ha]
      by_cases hb : cos (φ + 2 * π / 3) ≤ 11 / 20
      · simpa [bandFix_eq_zero hb] using hg _
      · simpa [bandFix_eq_zero (φ := φ - 2 * π / 3) (by linarith)] using hg _
    · simpa [bandFix_eq_zero (φ := φ + 2 * π / 3) (by linarith),
        bandFix_eq_zero (φ := φ - 2 * π / 3) (by linarith)] using hg _
  exact (abs_add_le _ _).trans_lt (by linarith [abs_auxFlat_le φ])

/-! ### The signs -/

theorem coreRadius_lt {x y : ℝ} (h : cos x < cos y) : coreRadius x < coreRadius y := by
  have hx := sqrt_sq_eq x
  have hy := sqrt_sq_eq y
  have := Real.sqrt_nonneg (cos x ^ 2 + 3)
  have := Real.sqrt_nonneg (cos y ^ 2 + 3)
  have hx1 : |cos x| < √(cos x ^ 2 + 3) := (Real.lt_sqrt (abs_nonneg _)).2
      (by rw [sq_abs]; linarith)
  have hy1 : |cos y| < √(cos y ^ 2 + 3) := (Real.lt_sqrt (abs_nonneg _)).2
      (by rw [sq_abs]; linarith)
  rw [abs_lt] at hx1 hy1
  rw [coreRadius, coreRadius]
  by_contra hle
  nlinarith [mul_pos (sub_pos.2 h) (show 0 < √(cos x ^ 2 + 3) + √(cos y ^ 2 + 3) + cos x + cos y by
    linarith), mul_nonneg (show 0 ≤ √(cos x ^ 2 + 3) - √(cos y ^ 2 + 3) - (cos y - cos x) by
    linarith [not_lt.1 hle]) (show 0 ≤ √(cos x ^ 2 + 3) + √(cos y ^ 2 + 3) by linarith)]

/-- Where the auxiliary difference vanishes the core is nearer at the first angle. -/
theorem coreRadius_lt_of_aux_eq {φ : ℝ} (h : auxHeight φ = auxHeight (φ - 2 * π / 3)) :
    coreRadius φ < coreRadius (φ - 2 * π / 3) := by
  have h0 : auxCos φ + 3 / 7 * (2 * auxCos φ ^ 2 - 1) = 0 := by
    have := auxHeight_sub φ
    rw [sub_eq_zero.2 h] at this
    linarith
  have hc : auxCos φ = 1 / 3 := by
    have hm : (auxCos φ - 1 / 3) * (auxCos φ + 3 / 2) = 0 := by linear_combination 7 / 6 * h0
    rcases mul_eq_zero.1 hm with h' | h'
    · linarith
    · nlinarith [auxCos_sq_add φ, sq_nonneg (auxSin φ)]
  refine coreRadius_lt ?_
  rw [cos_sub_third]
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsc := Real.sin_sq_add_cos_sq φ
  have hs : sin φ = 1 + 2 * √2 * cos φ := by rw [auxCos] at hc; linarith
  have hq : cos φ * (9 * cos φ + 4 * √2) = 0 := by
    rw [hs] at hsc
    linear_combination hsc - 4 * cos φ ^ 2 * h2
  suffices √3 * cos φ < sin φ by nlinarith [Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num)]
  rcases mul_eq_zero.1 hq with h' | h'
  · rw [hs, h']; norm_num
  · have h6 : 7 < 4 * (√3 * √2) := by
      nlinarith [mul_nonneg (Real.sqrt_nonneg 3) (Real.sqrt_nonneg 2)]
    rw [hs, show cos φ = -(4 * √2 / 9) by linarith]
    nlinarith

/-- The sign of the difference of the heights of the core where the radii agree. -/
theorem core_sign {φ : ℝ} (h : coreRadius φ = coreRadius (φ - 2 * π / 3)) :
    0 < coreHeight φ - coreHeight (φ - 2 * π / 3) ∧
      0 < auxHeight φ - auxHeight (φ - 2 * π / 3) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 := Real.sqrt_pos.2 (show (0 : ℝ) < 3 by norm_num)
  have hcos : cos φ = cos (φ - 2 * π / 3) := by
    rcases lt_trichotomy (cos φ) (cos (φ - 2 * π / 3)) with h' | h' | h'
    · exact absurd h (coreRadius_lt h').ne
    · exact h'
    · exact absurd h (coreRadius_lt h').ne'
  rw [cos_sub_third] at hcos
  have hsin : sin φ = √3 * cos φ := by linear_combination -2 * √3 / 3 * hcos - sin φ / 3 * h3
  have hsc := Real.sin_sq_add_cos_sq φ
  have hc4 : cos φ ^ 2 = 1 / 4 := by
    rw [hsin] at hsc
    nlinarith
  refine ⟨?_, ?_⟩
  · have key : ∀ x, coreHeight x =
        -(3 * (coreRadius x * cos x - 1) ^ 2 - (coreRadius x * sin x) ^ 2) *
          (coreRadius x * sin x) / 32 := fun x => by
      rw [coreHeight, coreSurface, norm_coreRadius_sub_one]
      simp [pow_succ, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      ring
    have hR := coreRadius_sq φ
    rw [key φ, key (φ - 2 * π / 3), ← h, cos_sub_third, sin_sub_third, hsin]
    have e : (1 : ℝ) / 2 = 2 * cos φ ^ 2 := by linarith
    have e1 : -(1 / 2) * cos φ + √3 / 2 * (√3 * cos φ) = cos φ := by
      linear_combination cos φ / 2 * h3
    have e2 : -(1 / 2) * (√3 * cos φ) - √3 / 2 * cos φ = -(√3 * cos φ) := by ring
    rw [e1, e2]
    have e3 : -(3 * (coreRadius φ * cos φ - 1) ^ 2 - (coreRadius φ * (√3 * cos φ)) ^ 2) *
        (coreRadius φ * (√3 * cos φ)) = 9 * √3 / 2 := by
      linear_combination (coreRadius φ ^ 3 * √3 * cos φ ^ 3) * h3 +
        (6 * coreRadius φ ^ 2 * √3) * hc4 + (3 / 2 * √3) * hR
    rw [show ∀ a : ℝ, -(3 * (coreRadius φ * cos φ - 1) ^ 2 - (coreRadius φ * -a) ^ 2) *
        (coreRadius φ * -a) = -(-(3 * (coreRadius φ * cos φ - 1) ^ 2 - (coreRadius φ * a) ^ 2) *
        (coreRadius φ * a)) from fun a => by ring, e3]
    linarith
  · rw [auxHeight_sub, auxCos, hsin]
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
    have : (141 : ℝ) / 100 < √2 := by nlinarith [Real.sqrt_nonneg 2]
    have : √2 < (142 : ℝ) / 100 := by nlinarith [Real.sqrt_nonneg 2]
    have : (173 : ℝ) / 100 < √3 := by nlinarith [Real.sqrt_nonneg 3]
    have : √3 < (174 : ℝ) / 100 := by nlinarith [Real.sqrt_nonneg 3]
    have hc : cos φ = 1 / 2 ∨ cos φ = -(1 / 2) := by
      have : (cos φ - 1 / 2) * (cos φ + 1 / 2) = 0 := by linear_combination hc4
      rcases mul_eq_zero.1 this with h' | h'
      · left; linarith
      · right; linarith
    rcases hc with hc | hc <;> rw [hc] <;> nlinarith

end Clasper.Polar
