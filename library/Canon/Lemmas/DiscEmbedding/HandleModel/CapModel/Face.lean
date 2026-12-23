/-
The attaching region of the twisted child in the plumbed disc.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.KinkEmbedding

/-!
# The face of the twisted child

Over the circle of the twisted child, read by the angle `a`, the attaching region lies in the box
for `|a| ≤ arctan 4`, at the height of the angle, and on the band beyond, at the place along the
band of the angle.  Across, the fibre square of the child gives the angle across the band and the
phase of the fibre.

## Main definitions

* `DiscEmbedding.CapModel.loopPoint`, `DiscEmbedding.CapModel.faceSquare`: the parameters.
* `DiscEmbedding.CapModel.bandLevel`: the place along the band.
* `DiscEmbedding.CapModel.faceBox`, `DiscEmbedding.CapModel.faceBand`: the two halves of the face.

## Main results

* `DiscEmbedding.CapModel.kinkPlace_face_box`, `DiscEmbedding.CapModel.kinkPlace_face_band`: the
  places of the face.
-/

open Set Metric

namespace DiscEmbedding

namespace CapModel

open StageHandle SaddleBlock

noncomputable section

/-- The point of the circle of the child at the angle `a`. -/
def loopPoint (a : ℝ) : ℂ := Complex.I * Complex.exp ((-a : ℝ) * Complex.I)

/-- The place along the band of an angle beyond the box. -/
def bandLevel (a : ℝ) : ℝ :=
  if 0 < a then -(3 * (Real.pi - a)) / (Real.pi - Real.arctan 4)
  else 3 * (Real.pi + a) / (Real.pi - Real.arctan 4)

/-- The square coordinates of a fibre of the child over a point of its circle. -/
def faceSquare (n : ℤ) (c b : ℂ) : ℝ × ℝ := square (kinkFibre (kinkShift n c) b)

/-- The face in the box at a height, over the square coordinates. -/
def faceBox (n : ℤ) (Y : ℝ) (v : ℝ × ℝ) : ℂ × ℂ :=
  boxTurn n (Complex.exp ((-Real.arctan (4 * v.1) : ℝ) * Complex.I) *
      (boxPoint Y (1, (n : ℝ) * v.2)).1,
    Complex.exp ((-Real.arctan (4 * v.1) : ℝ) * Complex.I) * (boxPoint Y (1, (n : ℝ) * v.2)).2)

/-- The face on the band at a place, over the square coordinates. -/
def faceBand (n : ℤ) (l : ℝ) (v : ℝ × ℝ) : ℂ × ℂ :=
  bandMap n ((l, -Real.arctan (4 * v.1)), round (1, v.2))

variable {n : ℤ} {a : ℝ} {b : ℂ}

theorem norm_loopPoint (a : ℝ) : ‖loopPoint a‖ = 1 := by
  rw [loopPoint, norm_mul, Complex.norm_I, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem neg_I_mul_loopPoint (a : ℝ) :
    -Complex.I * loopPoint a = Complex.exp ((-a : ℝ) * Complex.I) := by
  rw [loopPoint, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]

theorem abs_faceSquare_le (n : ℤ) (c : ℂ) (hb : ‖b‖ ≤ 1) :
    |(faceSquare n c b).1| ≤ 1 ∧ |(faceSquare n c b).2| ≤ 1 :=
  abs_square_le ((norm_kinkFibre _ _).trans_le hb)

/-- The surface point and the fibre of a point of the face. -/
theorem exists_faceStage (n : ℤ) {c : ℂ} (hc : ‖c‖ = 1) (hb : ‖b‖ ≤ 1) :
    ∃ p ∈ surface, SaddleBlock.swap p ∈ stripA ∧ p.1 = (faceSquare n c b).1 ∧
      stripPhase (SaddleBlock.swap p) = -Complex.I * c ∧
      twistedStage n (p, round (1, (faceSquare n c b).2)) = kinkCore n (c, b) := by
  set b' := kinkFibre (kinkShift n c) b with hb'
  have hb2 : ‖b'‖ ≤ 1 := (norm_kinkFibre _ _).trans_le hb
  obtain ⟨p, hp, e, he, h⟩ := exists_stageCore_eq true (z := (c, b')) hc hb2
  obtain ⟨-, e1, e2, e3, e4⟩ :=
    norm_fst_eq_one_of_mem_stageCore true (z := (c, b')) hp he hc.le hb2 h.symm
  have hpt := bijOn_toHandle.injOn (stagePoint_mem (z := (p, e)) hp he)
    (childPoint_mem true (z := (c, b')) hc.le hb2) h
  have he' : e = round (1, (square b').2) := by
    rw [← round_square e]
    congr 1
    exact Prod.ext e1 e2
  have hsec : stripSection (SaddleBlock.swap p) = sectionPoint c := by
    have h1 := congrArg (fun P => SaddleBlock.swap P.1) hpt
    simp only [stagePoint, childPoint_true, e1, holeLevel, swap_move] at h1
    rw [stripSection, h1]
    apply Complex.ext <;> simp [SaddleBlock.swap]
  refine ⟨p, hp, e3, by simpa [faceSquare, ← hb', sheet, SaddleBlock.swap, turn] using e4, ?_, ?_⟩
  · rw [← (sectionPhase_of_eq (p := SaddleBlock.swap p) e3 hsec).2, hc, inv_one, one_smul]
  · show toHandle (twist n (stagePoint (p, round (1, (square b').2)))) =
      toHandle (twist n (childPoint true (c, b')))
    rw [← he', hpt]

theorem exp_angle_inj {s t : ℝ} (hs : s ∈ Ioc (-Real.pi) Real.pi) (ht : |t| < Real.pi)
    (h : Complex.exp ((s : ℂ) * Complex.I) = Complex.exp ((t : ℂ) * Complex.I)) : s = t := by
  have := congrArg Complex.arg h
  rwa [Complex.arg_exp_mul_I, Complex.arg_exp_mul_I,
    (toIocMod_eq_self _).2 ⟨hs.1, by linarith [hs.2]⟩,
    (toIocMod_eq_self _).2 ⟨(abs_lt.1 ht).1, by linarith [(abs_lt.1 ht).2]⟩] at this

/-- **The face in the box.** -/
theorem kinkPlace_face_box (hn : n = 1 ∨ n = -1) (ha : |a| ≤ Real.arctan 4) (hb : ‖b‖ ≤ 1) :
    kinkPlace n (kinkCore n (loopPoint a, b)) =
      boxPlace (faceBox n (a / Real.arctan 4) (faceSquare n (loopPoint a) b)) := by
  obtain ⟨p, hp, hs, hx, hα, htw⟩ := exists_faceStage n (norm_loopPoint a) hb
  obtain ⟨x1, -⟩ := abs_faceSquare_le n (loopPoint a) hb
  rw [neg_I_mul_loopPoint] at hα
  have h4 := arctan_four_pos
  set y := Real.tan a / 4 with hy
  have hat : Real.arctan (4 * y) = a := by
    rw [hy, show 4 * (Real.tan a / 4) = Real.tan a by ring,
      Real.arctan_tan (by linarith [(abs_le.1 ha).1, Real.arctan_lt_pi_div_two 4])
        (by linarith [(abs_le.1 ha).2, Real.arctan_lt_pi_div_two 4])]
  have hy1 : |y| ≤ 1 := by
    obtain ⟨a1, a2⟩ := abs_le.1 ha
    rw [abs_le]
    constructor <;> by_contra hlt <;> rw [not_le] at hlt
    · have := Real.arctan_strictMono (show 4 * y < -4 by linarith)
      rw [hat, Real.arctan_neg] at this
      linarith
    · have := Real.arctan_strictMono (show (4 : ℝ) < 4 * y by linarith)
      rw [hat] at this
      linarith
  have hq : ((y, p.1, 0) : ℝ × ℝ × ℝ) ∈ stripA :=
    ⟨by simpa [hx] using x1, by rw [depth, tail_eq_zero hy1]; norm_num⟩
  have hpy : SaddleBlock.swap p = (y, p.1, 0) := eq_of_stripPhase_eq hs hq rfl (by
    rw [hα, stripPhase_eq_exp hy1 (by simpa [hx] using x1), hat])
  have hpe : p = (p.1, y, 0) := by
    have := congrArg SaddleBlock.swap hpy
    rw [SaddleBlock.swap_swap] at this
    rw [this]
    simp [SaddleBlock.swap]
  have hA : p ∈ stripA := by
    rw [hpe]
    exact ⟨hy1, by rw [depth, tail_eq_zero (by simpa [hx] using x1)]; norm_num⟩
  have hph : stripPhase p = Complex.exp ((-Real.arctan (4 * p.1) : ℝ) * Complex.I) := by
    conv_lhs => rw [hpe]
    exact stripPhase_eq_exp (by simpa [hx] using x1) hy1
  obtain ⟨-, x2⟩ := abs_faceSquare_le n (loopPoint a) hb
  rw [← htw, kinkPlace_twistedStage hn hp (by rw [norm_round]; exact max_le (by simp) x2),
    stagePlace, if_pos hA]
  have hY : boxHeight p.2.1 = a / Real.arctan 4 := by
    rw [show p.2.1 = y from congrArg (fun q => q.2.1) hpe, boxHeight, hat]
  simp only [boxStage, faceBox, square_round, hY, hph, ← hx, stageLevel]
  ring_nf

/-- **The face on the band.** -/
theorem kinkPlace_face_band (hn : n = 1 ∨ n = -1) (ha : Real.arctan 4 < |a|) (hπ : |a| ≤ Real.pi)
    (hb : ‖b‖ ≤ 1) :
    kinkPlace n (kinkCore n (loopPoint a, b)) =
      faceBand n (bandLevel a) (faceSquare n (loopPoint a) b) := by
  obtain ⟨p, hp, hs, hx, hα, htw⟩ := exists_faceStage n (norm_loopPoint a) hb
  obtain ⟨x1, x2⟩ := abs_faceSquare_le n (loopPoint a) hb
  rw [neg_I_mul_loopPoint] at hα
  have h4 := arctan_four_pos
  obtain ⟨π1, π2⟩ := abs_le.1 hπ
  have hA : p ∉ stripA := fun hA => by
    obtain ⟨hpe, hy, hx'⟩ : p.2.2 = 0 ∧ |p.2.1| ≤ 1 ∧ |p.1| ≤ 1 := by
      have h1 := z_mem_of_stripA hA
      have h2 := z_mem_of_stripA hs
      simp only [SaddleBlock.swap] at h2
      exact ⟨le_antisymm h1.2 (by linarith [h2.2]), hA.1, by simpa [hx] using x1⟩
    have hsw : SaddleBlock.swap p = (p.2.1, p.1, 0) := by simp [SaddleBlock.swap, hpe]
    rw [hsw, stripPhase_eq_exp hy hx'] at hα
    have hlt : |(-a)| ≤ Real.pi := by rwa [abs_neg]
    have hb' : |Real.arctan (4 * p.2.1)| ≤ Real.arctan 4 := by
      obtain ⟨y1, y2⟩ := abs_le.1 hy
      rw [abs_le, ← Real.arctan_neg]
      exact ⟨Real.arctan_mono (by linarith), Real.arctan_mono (by linarith)⟩
    have hlt4 := Real.arctan_lt_pi_div_two 4
    rcases eq_or_ne a Real.pi with rfl | hne
    · have h2 : Complex.exp ((Real.pi : ℂ) * Complex.I) =
          Complex.exp (((-Real.arctan (4 * p.2.1) : ℝ) : ℂ) * Complex.I) := by
        rw [hα]
        push_cast
        rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
        norm_num
      have := exp_angle_inj ⟨by linarith, le_rfl⟩ (by rw [abs_neg]; linarith) h2
      linarith [(abs_le.1 hb').1]
    · have := exp_angle_inj ⟨by linarith [lt_of_le_of_ne π2 hne], by linarith⟩
        (by rw [abs_neg]; linarith) hα.symm
      rw [abs_le] at hb'
      rcases abs_cases a with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at ha <;> linarith
  rw [← htw, kinkPlace_twistedStage hn hp (by rw [norm_round]; exact max_le (by simp) x2),
    stagePlace, if_neg hA, faceBand]
  refine congrArg (fun q => bandMap n (q, round (1, (faceSquare n (loopPoint a) b).2))) ?_
  refine Prod.ext ?_ (by rw [bandCoord, hx])
  simp only [bandCoord, hα, bandLevel]
  have hd : 0 < Real.pi - Real.arctan 4 := by linarith [Real.arctan_lt_pi_div_two 4]
  have harg : ∀ t : ℝ, t ∈ Ioc (-Real.pi) Real.pi →
      (Complex.exp ((t : ℂ) * Complex.I)).arg = t := fun t ht => by
    rw [Complex.arg_exp_mul_I, (toIocMod_eq_self _).2 ⟨ht.1, by linarith [ht.2]⟩]
  have hneg : -Complex.exp (((-a : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((Real.pi - a : ℝ) : ℂ) * Complex.I) ∧
      -Complex.exp (((-a : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((-Real.pi - a : ℝ) : ℂ) * Complex.I) := by
    constructor <;>
      simp [sub_eq_add_neg, add_mul, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I]
  split_ifs with h0
  · rw [abs_of_pos h0] at ha
    rw [hneg.1, harg _ ⟨by linarith, by linarith⟩]
    ring
  · rw [abs_of_nonpos (not_lt.1 h0)] at ha
    rw [hneg.2, harg _ ⟨by linarith, by linarith⟩]
    ring

end

end CapModel

end DiscEmbedding
