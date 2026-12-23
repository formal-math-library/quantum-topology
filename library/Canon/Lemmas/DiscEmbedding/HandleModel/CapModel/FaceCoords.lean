/-
Radii and angles along the face of the twisted child.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.Face
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.RowPlumbing

/-!
# Radii and angles along the face

In the quadrant chart the face at an angle of the child is given by two radii and two angles: the
imaginary coordinates are the radii times sines, and the real ones are cosine parts, except along
a half of the band, where the place along the row takes the part of one of them.

## Main definitions

* `DiscEmbedding.CapModel.boxRadius`: the first radius at a height of the box.
* `DiscEmbedding.CapModel.loopRadii`, `DiscEmbedding.CapModel.faceAngles`,
  `DiscEmbedding.CapModel.faceFibre`: radii, angles and imaginary coordinates.
* `DiscEmbedding.CapModel.loopFront`: the real coordinates over given imaginary ones.
* `DiscEmbedding.CapModel.loopTwist`, `DiscEmbedding.CapModel.chartFibre`: linear frames.
-/

open Set Real

namespace DiscEmbedding

namespace CapModel

open StageHandle

noncomputable section

/-- The first radius at a height of the box; the second is that at the opposite height. -/
def boxRadius (Y : ℝ) : ℝ := Real.sqrt (orbitSq (Y * (1 - boxWidth ^ 2), (boxWidth : ℂ)))

/-- A radius pushed up. -/
def pushRadius (s r : ℝ) : ℝ := (1 + s * max 0 (1 - r)) * r

/-- The two radii at an angle of the child, the back pushed up by `s`. -/
def loopRadii (s a : ℝ) : ℝ × ℝ :=
  if |a| ≤ arctan 4 then
    (pushRadius s (boxRadius (a / arctan 4)), pushRadius s (boxRadius (-(a / arctan 4))))
  else if 0 < a then (bandGrowth (-|bandLevel a|), pushRadius s (bandScale (bandLevel a)))
  else (pushRadius s (bandScale (bandLevel a)), bandGrowth (-|bandLevel a|))

/-- The parts of the two angles from the angle across the band. -/
def loopBends (a : ℝ) : ℝ × ℝ :=
  (if a < -arctan 4 then 2 * smoothTransition (bandLevel a + 1 / 2) - 1 else 1,
    if arctan 4 < a then 1 - 2 * smoothTransition (bandLevel a + 1 / 2) else 1)

/-- The lag of the section of the box behind the phase of the fibre. -/
def loopLag (a ψ : ℝ) : ℝ :=
  if |a| ≤ arctan 4 then
    arctan ((1 - boxWeight (a / arctan 4)) * boxRadius (-(a / arctan 4)) * sin ψ /
      (boxWeight (a / arctan 4) * boxRadius (a / arctan 4) +
        (1 - boxWeight (a / arctan 4)) * boxRadius (-(a / arctan 4)) * cos ψ))
  else if 0 < a then 0 else ψ

/-- The angles over the square coordinates. -/
def faceAngles (n : ℤ) (a : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  ((loopBends a).1 * -arctan (4 * v.1) - n * loopLag a (arctan v.2),
    n * (loopBends a).2 * -arctan (4 * v.1) + arctan v.2 - loopLag a (arctan v.2))

/-- The imaginary coordinates of the face, in units of the scale. -/
def faceFibre (n : ℤ) (s a : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (-((loopRadii s a).1 * sin (faceAngles n a v).1), (loopRadii s a).2 * sin (faceAngles n a v).2)

/-- The position along the left half of the band over the part of the radius along it. -/
def bandRe (l z : ℝ) : ℝ := (1 - bandShift l) * (-4 + z) + bandShift l * (2 * l / 3)

/-- The real coordinates over imaginary coordinates `B`, at scale `e`. -/
def loopFront (t L e s a : ℝ) (B : ℝ × ℝ) : ℝ × ℝ :=
  (if arctan 4 < a then
      rowCoord t L e (bandRe (-|bandLevel a|) (Real.sqrt ((loopRadii s a).1 ^ 2 - B.1 ^ 2)))
    else e * Real.sqrt ((loopRadii s a).1 ^ 2 - B.1 ^ 2),
    if a < -arctan 4 then
      L - rowCoord t L e (-bandRe (-|bandLevel a|) (Real.sqrt ((loopRadii s a).2 ^ 2 - B.2 ^ 2)))
    else e * Real.sqrt ((loopRadii s a).2 ^ 2 - B.2 ^ 2))

/-- The frame of the socket at the direction `θ` of a corner. -/
def loopTwist (n : ℤ) (θ : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (sin θ * v.1 + n * cos θ * v.2, -(n * cos θ * v.1) + sin θ * v.2)

/-- Imaginary coordinates in the chart, the fibre reflected by `r`. -/
def chartFibre (r : Bool) (B : ℝ × ℝ) : ℂ := ⟨B.1, if r then B.2 else -B.2⟩

theorem chartFibre_injective (r : Bool) : Function.Injective (chartFibre r) := fun B B' h => by
  cases r <;> simp [chartFibre, Complex.ext_iff] at h <;> exact Prod.ext h.1 h.2

/-! ### The radius in the box -/

theorem boxRadius_pos (Y : ℝ) : 0 < boxRadius Y := by
  refine Real.sqrt_pos.2 ((orbitSq_bounds _).1.lt_of_ne fun e => ?_)
  have h := (orbitSq_bounds (Y * (1 - boxWidth ^ 2), (boxWidth : ℂ))).2.2.2
  rw [← e, zero_mul, Complex.norm_real, Real.norm_of_nonneg boxWidth_pos.le] at h
  norm_num [boxWidth] at h

theorem boxRadius_strictMono : StrictMono boxRadius := fun a b h =>
  Real.sqrt_lt_sqrt (orbitSq_bounds _).1 (orbitSq_strictMono boxWidth_ne_zero
    (mul_lt_mul_of_pos_right h (by norm_num [boxWidth])))

theorem bandRadius_eq_boxRadius (l : ℝ) : bandRadius l = boxRadius (bandHeight l) := rfl

theorem boxRadius_mul_neg (Y : ℝ) : boxRadius Y * boxRadius (-Y) = boxWidth := by
  set q := Y * (1 - boxWidth ^ 2)
  have h1 : orbitSq (-Y * (1 - boxWidth ^ 2), (boxWidth : ℂ)) =
      orbitSq (q, (boxWidth : ℂ)) - q := by
    simp only [orbitSq, q, neg_mul, neg_sq]
    ring
  rw [boxRadius, boxRadius, ← Real.sqrt_mul (orbitSq_bounds _).1, h1, (orbitSq_bounds _).2.2.2,
    Complex.norm_real, Real.norm_of_nonneg boxWidth_pos.le, Real.sqrt_sq boxWidth_pos.le]

theorem boxRadius_one : boxRadius 1 = 1 := by
  simpa [bandRadius_eq_boxRadius, bandHeight_neg_three] using bandRadius_neg_three

theorem boxRadius_neg_one : boxRadius (-1) = boxWidth := by
  have := boxRadius_mul_neg 1
  rwa [boxRadius_one, one_mul] at this

theorem boxRadius_mem {Y : ℝ} (h : |Y| ≤ 1) : boxRadius Y ∈ Icc boxWidth 1 :=
  ⟨boxRadius_neg_one ▸ boxRadius_strictMono.monotone (abs_le.1 h).1,
    boxRadius_one ▸ boxRadius_strictMono.monotone (abs_le.1 h).2⟩

end

end CapModel

end DiscEmbedding
