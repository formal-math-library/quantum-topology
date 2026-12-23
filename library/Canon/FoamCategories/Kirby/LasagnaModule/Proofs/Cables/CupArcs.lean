/-
The moving arc that takes a pair of neighbouring parallels to the pair of a born annulus.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Relations.Layers
import Canon.Lasagna.SphereProduct.Proofs.Shapes.BornPictures
import Canon.Lasagna.SphereProduct.Proofs.Shapes.LayerDiagrams

/-!
# The moving arc of a cup

Until the time `1/2` the parallels of an alternating cable make room for a pair at the places `j`,
`j + 1`, on the real axis.  Afterwards they go to the strands of a cable with directions sorted,
each at a height of its own, while the segment between the two new places, lifted higher, is bent
into the arc of an annulus born along the component.

## Main definitions and results

* `FoamCat.KirbyColour.cupPath`, `FoamCat.KirbyColour.cupArcAt`: the paths and the moving arc.
* `FoamCat.KirbyColour.isBornMotion_cup`: they are a motion with a moving arc.
-/

open scoped Manifold ContDiff
open Set
open Lasagna (copyRadius Strand bornArc)

noncomputable section

namespace FoamCat.KirbyColour

variable {n : ℕ} {m : Fin n → ℕ} {i : Fin n} {j : ℕ} {k : (Fin n → ℕ) × (Fin n → ℕ)} {H : ℝ}

/-- The number of the new parallel directed like the component. -/
def posNumber (j : ℕ) : ℕ := j + j % 2

/-- The number of the new parallel directed against the component. -/
def negNumber (j : ℕ) : ℕ := j + 1 - j % 2

/-- The two new numbers. -/
theorem posNumber_cases (j : ℕ) :
    (posNumber j = j ∧ negNumber j = j + 1) ∨ (posNumber j = j + 1 ∧ negNumber j = j) := by
  unfold posNumber negNumber
  omega

/-- Their directions. -/
theorem parallelSign_posNumber (j : ℕ) :
    parallelSign (posNumber j) = 1 ∧ parallelSign (negNumber j) = -1 := by
  constructor
  · exact Even.neg_one_pow (by unfold posNumber; exact Nat.even_iff.2 (by omega))
  · exact Odd.neg_one_pow (by unfold negNumber; exact Nat.odd_iff.2 (by omega))

/-- The height of a parallel on its way. -/
def cupLift (H : ℝ) (a : Parallel m) : ℝ :=
  H * ((Fintype.equivFin (Parallel m) a : ℕ) + 1) / (Fintype.card (Parallel m) + 1)

/-- The stage at which the parallels have made room. -/
def roomStage (s : ℝ) : ℝ := Real.smoothTransition (3 * s)

/-- The stage at which the parallels are at the strands. -/
def moveStage (s : ℝ) : ℝ := Real.smoothTransition (6 * s - 4)

/-- The stage at which the segment is bent. -/
def bendStage (s : ℝ) : ℝ := Real.smoothTransition (6 * s - 5)

/-- The stage at which the segment is lifted. -/
def liftStage (s : ℝ) : ℝ :=
  Real.smoothTransition (6 * s - 3) * Real.smoothTransition (6 - 6 * s)

/-- The path of an old parallel. -/
def cupPath (i : Fin n) (j : ℕ) (H : ℝ) (f : Parallel m ≃ Strand k) (a : Parallel m) (s : ℝ) : ℂ :=
  (((1 - moveStage s) * (copyRadius a.2 + (copyRadius (newNumber i j a) - copyRadius a.2) *
      roomStage s) + moveStage s * (f a).point.re : ℝ) : ℂ) +
    ((cupLift H a * (moveStage s * (1 - moveStage s)) : ℝ) : ℂ) * Complex.I

/-- The segment between the new places, from the positive one. -/
def cupSegment (j : ℕ) (t : ℝ) : ℝ :=
  (1 - t) * copyRadius (posNumber j) + t * copyRadius (negNumber j)

/-- The moving arc. -/
def cupArcAt (k : (Fin n → ℕ) × (Fin n → ℕ)) (i : Fin n) (j : ℕ) (H s t : ℝ) : ℂ :=
  (((1 - moveStage s) * cupSegment j t + moveStage s * (bornArc k i t).re : ℝ) : ℂ) +
    ((bendStage s * (bornArc k i t).im + H * liftStage s * (1 + t) : ℝ) : ℂ) * Complex.I

theorem contDiff_stages : ContDiff ℝ ∞ roomStage ∧ ContDiff ℝ ∞ moveStage ∧
    ContDiff ℝ ∞ bendStage ∧ ContDiff ℝ ∞ liftStage :=
  ⟨Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id),
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const),
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const),
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))⟩

/-- Until the time `2/3` the parallels keep to the axis. -/
theorem moveStage_of_le {s : ℝ} (hs : s ≤ 2 / 3) : moveStage s = 0 ∧ bendStage s = 0 :=
  ⟨Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)⟩

/-- From the time `5/6` on they stand at the strands. -/
theorem moveStage_of_ge {s : ℝ} (hs : 5 / 6 ≤ s) : moveStage s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- From the time `1/3` on they have made room. -/
theorem roomStage_of_ge {s : ℝ} (hs : 1 / 3 ≤ s) : roomStage s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- Between the times `2/3` and `5/6` the segment is lifted fully and not bent. -/
theorem liftStage_of_mem {s : ℝ} (hs : s ∈ Icc (2 / 3 : ℝ) (5 / 6)) :
    liftStage s = 1 ∧ bendStage s = 0 := by
  refine ⟨?_, Real.smoothTransition.zero_of_nonpos (by linarith [hs.2])⟩
  rw [liftStage, Real.smoothTransition.one_of_one_le (by linarith [hs.1]),
    Real.smoothTransition.one_of_one_le (by linarith [hs.2]), mul_one]

theorem re_cupArcAt (s t : ℝ) : (cupArcAt k i j H s t).re =
    (1 - moveStage s) * cupSegment j t + moveStage s * (bornArc k i t).re := by
  simp [cupArcAt]

theorem im_cupArcAt (s t : ℝ) : (cupArcAt k i j H s t).im =
    bendStage s * (bornArc k i t).im + H * liftStage s * (1 + t) := by
  simp [cupArcAt]

/-- The ends of the times of the arc. -/
theorem cupArcAt_ends (t : ℝ) : cupArcAt k i j H (1 / 2) t = (cupSegment j t : ℂ) ∧
    cupArcAt k i j H 1 t = bornArc k i t := by
  constructor <;> refine Complex.ext ?_ ?_ <;> simp only [re_cupArcAt, im_cupArcAt] <;>
    norm_num [moveStage, bendStage, liftStage, Real.smoothTransition.zero_of_nonpos,
      Real.smoothTransition.one_of_one_le]

variable {f : Parallel m ≃ Strand k}

theorem re_cupPath (a : Parallel m) (s : ℝ) : (cupPath i j H f a s).re =
    (1 - moveStage s) * (copyRadius a.2 + (copyRadius (newNumber i j a) - copyRadius a.2) *
      roomStage s) + moveStage s * (f a).point.re := by
  simp [cupPath]

theorem im_cupPath (a : Parallel m) (s : ℝ) :
    (cupPath i j H f a s).im = cupLift H a * (moveStage s * (1 - moveStage s)) := by
  simp [cupPath]

/-- The ends of the paths. -/
theorem cupPath_ends (a : Parallel m) : cupPath i j H f a 0 = (copyRadius a.2 : ℂ) ∧
    cupPath i j H f a (1 / 2) = (copyRadius (newNumber i j a) : ℂ) ∧
      cupPath i j H f a 1 = (f a).point := by
  refine ⟨?_, ?_, ?_⟩ <;> refine Complex.ext ?_ ?_ <;> simp only [re_cupPath, im_cupPath] <;>
    norm_num [moveStage, roomStage, Real.smoothTransition.zero_of_nonpos,
      Real.smoothTransition.one_of_one_le, Lasagna.Shape.point_im]

/-- Every height is positive, at most `H`. -/
theorem cupLift_mem (hH : 0 < H) (a : Parallel m) : cupLift H a ∈ Ioc 0 H := by
  have h := (Fintype.equivFin (Parallel m) a).isLt
  have h' : ((Fintype.equivFin (Parallel m) a : ℕ) : ℝ) + 1 ≤ Fintype.card (Parallel m) := by
    exact_mod_cast h
  refine ⟨div_pos (mul_pos hH (by positivity)) (by positivity), ?_⟩
  rw [cupLift, div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (by linarith) hH.le

/-- Different parallels have different heights. -/
theorem cupLift_injective (hH : 0 < H) : Function.Injective (cupLift (m := m) H) := fun a b e => by
  rw [cupLift, cupLift, div_left_inj' (by positivity), mul_right_inj' hH.ne', add_left_inj,
    Nat.cast_inj] at e
  exact (Fintype.equivFin (Parallel m)).injective (Fin.ext e)

variable (hH : 0 < H)
  (hf : ∀ a, (f a).1 = a.1 ∧ (f a).direction = parallelSign a.2)

include hH hf

/-- The parallels do not meet on their way. -/
theorem isMotion_cupPath :
    Lasagna.Shape.IsMotion (fun a : Parallel m => a.1) (fun a => parallelSign a.2)
      (cupPath i j H f) := by
  obtain ⟨h1, h2, -, -⟩ := contDiff_stages
  refine ⟨fun a => ?_, fun a => parallelSign_mul_self _, fun a b s _ hc e => ?_⟩
  · exact (Complex.ofRealCLM.contDiff.comp (((contDiff_const.sub h2).mul
      (contDiff_const.add (contDiff_const.mul h1))).add (h2.mul contDiff_const))).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
        (h2.mul (contDiff_const.sub h2)))).mul contDiff_const)
  have er := congrArg Complex.re e
  have ei := congrArg Complex.im e
  simp only [re_cupPath, im_cupPath] at er ei
  by_cases h0 : moveStage s = 0
  · rw [h0] at er
    simp only [sub_zero, one_mul, zero_mul, add_zero] at er
    rcases lt_trichotomy (a.2 : ℕ) b.2 with h | h | h
    · exact absurd er (lerp_lt (copyRadius_strictMono h)
        (copyRadius_strictMono (newNumber_lt j hc h)) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)).ne
    · exact parallel_ext hc h
    · exact absurd er.symm (lerp_lt (copyRadius_strictMono h)
        (copyRadius_strictMono (newNumber_lt j hc.symm h)) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)).ne
  by_cases h1 : moveStage s = 1
  · rw [h1] at er
    simp only [sub_self, zero_mul, one_mul, zero_add] at er
    refine f.injective (Strand.point_injective (((hf a).1.trans hc).trans (hf b).1.symm)
      (Complex.ext er ?_))
    rw [Lasagna.Shape.point_im, Lasagna.Shape.point_im]
  · exact cupLift_injective hH (mul_right_cancel₀
      (mul_ne_zero h0 (sub_ne_zero.2 (Ne.symm h1))) ei)

/-- **The moving arc of a cup** is a motion with a moving arc. -/
theorem isBornMotion_cup :
    Lasagna.Shape.IsBornMotion (fun a : Parallel m => a.1) (fun a => parallelSign a.2)
      (cupPath i j H f) i (cupArcAt k i j H) (1 / 2) := by
  obtain ⟨-, h2, h3, h4⟩ := contDiff_stages
  have him : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (bornArc k i t).im := fun t ht => by
    by_contra h
    rcases Lasagna.Shape.bornArc_eq_end k i ht (not_le.1 h).le with rfl | rfl <;>
      simp [Lasagna.bornArc_ends, Lasagna.Shape.point_im] at h
  have hlift' : ∀ s ∈ Ioo (1 / 2 : ℝ) 1, 0 < H * liftStage s := fun s hs =>
    mul_pos hH (mul_pos (Real.smoothTransition.pos_of_pos (by linarith [hs.1]))
      (Real.smoothTransition.pos_of_pos (by linarith [hs.2])))
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, cupSegment j t ∈ Icc (copyRadius j) (copyRadius (j + 1)) :=
    fun t ht => by
      have h := copyRadius_strictMono (Nat.lt_succ_self j)
      rcases posNumber_cases j with ⟨e, e'⟩ | ⟨e, e'⟩ <;>
        constructor <;> simp only [cupSegment, e, e'] <;> nlinarith [ht.1, ht.2]
  have hne : copyRadius (negNumber j) - copyRadius (posNumber j) ≠ 0 := by
    rcases posNumber_cases j with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e', sub_ne_zero]
    exacts [(copyRadius_strictMono (Nat.lt_succ_self j)).ne',
      (copyRadius_strictMono (Nat.lt_succ_self j)).ne]
  refine ⟨isMotion_cupPath hH hf, ?_, fun a ha s hs t ht e => ?_, fun s hs t ht e => ?_,
    fun s hs h0 => ?_⟩
  · have hre' := (Complex.reCLM.contDiff.comp (Lasagna.contDiff_bornArc k i)).comp
      (contDiff_snd (𝕜 := ℝ) (E := ℝ) (n := ∞))
    have him' := (Complex.imCLM.contDiff.comp (Lasagna.contDiff_bornArc k i)).comp
      (contDiff_snd (𝕜 := ℝ) (E := ℝ) (n := ∞))
    have hL : ContDiff ℝ ∞ fun q : ℝ × ℝ => cupSegment j q.2 :=
      ((contDiff_const.sub contDiff_snd).mul contDiff_const).add (contDiff_snd.mul contDiff_const)
    exact (Complex.ofRealCLM.contDiff.comp (((contDiff_const.sub (h2.comp contDiff_fst)).mul
      hL).add ((h2.comp contDiff_fst).mul hre'))).add ((Complex.ofRealCLM.contDiff.comp
        (((h3.comp contDiff_fst).mul him').add ((contDiff_const.mul (h4.comp contDiff_fst)).mul
          (contDiff_const.add contDiff_snd)))).mul contDiff_const)
  · have er := congrArg Complex.re e
    have ei := congrArg Complex.im e
    rw [re_cupArcAt, re_cupPath, roomStage_of_ge (by linarith [hs.1])] at er
    rw [im_cupArcAt, im_cupPath] at ei
    rcases le_or_gt s (2 / 3) with h | h
    · obtain ⟨hμ, hν⟩ := moveStage_of_le h
      rw [hμ] at er
      obtain ⟨hl, hr⟩ := hseg t ht
      rw [show cupSegment j t = copyRadius (newNumber i j a) by linarith] at hl hr
      have := copyRadius_strictMono.le_iff_le.1 hl
      have := copyRadius_strictMono.le_iff_le.1 hr
      have := newNumber_ne j (i := i) (a := a) ha
      omega
    rcases le_or_gt s (5 / 6) with h' | h'
    · obtain ⟨hl, hν⟩ := liftStage_of_mem ⟨h.le, h'⟩
      rw [hl, hν] at ei
      have hc := cupLift_mem hH a
      have h0 := Real.smoothTransition.nonneg (6 * s - 4)
      have h1 := Real.smoothTransition.le_one (6 * s - 4)
      simp only [moveStage] at ei
      nlinarith [mul_le_mul hc.2 (show Real.smoothTransition (6 * s - 4) *
        (1 - Real.smoothTransition (6 * s - 4)) ≤ 1 / 4 by
          nlinarith [sq_nonneg (Real.smoothTransition (6 * s - 4) - 1 / 2)])
        (mul_nonneg h0 (by linarith)) hH.le, mul_nonneg hH.le ht.1]
    · rw [moveStage_of_ge h'.le] at er ei
      rcases hs.2.lt_or_eq with h1 | rfl
      · have hb : 0 ≤ bendStage s * (bornArc k i t).im :=
          mul_nonneg (Real.smoothTransition.nonneg _) (him t ht)
        nlinarith [hlift' s ⟨by linarith, h1⟩, ht.1]
      · rw [(cupArcAt_ends t).2, (cupPath_ends a).2.2] at e
        exact Lasagna.Shape.bornArc_ne_point k i (f a) ((hf a).1.trans ha) ht e
  · have er := congrArg Complex.re e
    have ei := congrArg Complex.im e
    rw [re_cupArcAt, re_cupArcAt] at er
    rw [im_cupArcAt, im_cupArcAt] at ei
    rcases le_or_gt s (2 / 3) with h | h
    · rw [(moveStage_of_le h).1] at er
      simp only [cupSegment] at er
      exact hne (mul_left_cancel₀ (show (2 * t - 1 : ℝ) ≠ 0 by linarith [ht.2]) (by linarith))
    rcases le_or_gt s (5 / 6) with h' | h'
    · obtain ⟨hl, hν⟩ := liftStage_of_mem ⟨h.le, h'⟩
      rw [hl, hν] at ei
      nlinarith [ht.2]
    · rw [moveStage_of_ge h'.le] at er
      have := (Lasagna.bornArc_re k i ⟨ht.1, by linarith [ht.2]⟩).1 ht.2
      have := (Lasagna.bornArc_re k i (s := 1 - t)
        ⟨by linarith [ht.2], by linarith [ht.1]⟩).2 (by linarith [ht.2])
      linarith
  · have hB : HasDerivAt (bornArc k i) (deriv (bornArc k i) (1 / 2)) (1 / 2) :=
      (((Lasagna.contDiff_bornArc k i).differentiable (by simp)) _).hasDerivAt
    have hR : HasDerivAt (fun t => (1 - moveStage s) * cupSegment j t +
        moveStage s * (bornArc k i t).re)
        ((1 - moveStage s) * (copyRadius (negNumber j) - copyRadius (posNumber j)) +
          moveStage s * (deriv (bornArc k i) (1 / 2)).re) (1 / 2) := by
      refine (HasDerivAt.const_mul _ ?_).add
        ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ hB).const_mul _)
      have := (((hasDerivAt_id (1 / 2 : ℝ)).const_sub 1).mul_const (copyRadius (posNumber j))).add
        ((hasDerivAt_id (1 / 2 : ℝ)).mul_const (copyRadius (negNumber j)))
      exact this.congr_deriv (by ring)
    have hI : HasDerivAt (fun t => bendStage s * (bornArc k i t).im + H * liftStage s * (1 + t))
        (bendStage s * (deriv (bornArc k i) (1 / 2)).im + H * liftStage s) (1 / 2) := by
      refine (((Complex.imCLM.hasFDerivAt.comp_hasDerivAt _ hB).const_mul _).add
        (((hasDerivAt_id (1 / 2 : ℝ)).const_add 1).const_mul _)).congr_deriv ?_
      simp
    have h1 := (hR.ofReal_comp.add (hI.ofReal_comp.mul_const Complex.I)).deriv
    rw [show (fun t => ((_ : ℝ) : ℂ)) + (fun t => ((_ : ℝ) : ℂ) * Complex.I) = cupArcAt k i j H s
      from rfl, h0] at h1
    have er := congrArg Complex.re h1
    have ei := congrArg Complex.im h1
    simp only [Complex.zero_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul, sub_self, add_zero] at er
    simp only [Complex.zero_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      mul_zero, Complex.ofReal_re, Complex.I_im, mul_one, add_zero, zero_add] at ei
    rcases le_or_gt s (2 / 3) with h | h
    · rw [(moveStage_of_le h).1] at er
      exact hne (by linarith)
    rcases le_or_gt s (5 / 6) with h' | h'
    · obtain ⟨hl, hν⟩ := liftStage_of_mem ⟨h.le, h'⟩
      rw [hl, hν] at ei
      linarith
    · rw [moveStage_of_ge h'.le] at er
      linarith [Lasagna.deriv_bornArc_half_re k i]

end FoamCat.KirbyColour

end
