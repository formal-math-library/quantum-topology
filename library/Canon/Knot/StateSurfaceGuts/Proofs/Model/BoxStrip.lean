/-
The strips at the crossings in the projection plane of a diagram.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.StripLeaf
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Walls.Cans

/-!
# The strips in the plane of a diagram

Over the surface of cans of height `3` with bands of height `1 / 4` the leaves of a box stand on
the image of `[-1, 1] × [-a, a]` under `(p, t) ↦ (p, stripPos p t)`, read in the chart of the box
through `u = (p + q) / 2`, `v = (q - p) / 2`. These strips lie in the diamond of the box and touch
the state curves in the corner segments only.

## Main definitions

* `SkeinStructure.Guts.BoxLeaf.bandProfile`, `SkeinStructure.Guts.BoxLeaf.crossingWidth`.
* `SkeinStructure.StateSurface.BoxSystem.boxSpace`: box coordinates in space.
* `SkeinStructure.StateSurface.BoxSystem.stripPlane`: strip coordinates in the plane.

## Main results

* `SkeinStructure.StateSurface.BoxSystem.stripPlane_mem_stateCurves_iff`
* `SkeinStructure.StateSurface.BoxSystem.injOn_stripPlane`
-/

open Real Set

noncomputable section

namespace SkeinStructure.Guts.BoxLeaf

open SkeinStructure.StateSurface

/-- The height of the bands of the drawing. -/
def bandProfile (p : ℝ) : ℝ := 1 / 4 * profile p

/-- The width of the range in which the leaves cross the tube. -/
def crossingWidth : ℝ := 1 / 4 * profile (1 / 2)

/-- The bands of the drawing are as the leaves ask. -/
theorem isHeight_bandProfile : IsHeight bandProfile crossingWidth where
  continuous := continuous_const.mul contDiff_profile.continuous
  nonneg p := mul_nonneg (by norm_num) (profile_nonneg p)
  le_quarter p := mul_le_of_le_one_right (by norm_num) (profile_le_one p)
  pos := mul_pos (by norm_num) (profile_pos (by norm_num [abs_lt]))
  le_self p hp := by
    refine mul_le_mul_of_nonneg_left (profile_le_of_abs_le (hp.trans ?_)) (by norm_num)
    have := profile_le_one (1 / 2)
    rw [crossingWidth, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith

/-- The strips stay strictly inside the band of diagonals `|q| < 1`. -/
theorem abs_stripPos_lt_one {h : ℝ → ℝ} {c p t : ℝ} (hh : IsHeight h c)
    (hp : p ∈ Icc (-1 : ℝ) 1) (ht : |t| ≤ 7 / 2) : |stripPos h p t| < 1 := by
  have hp6 : |p| ≤ 6 / 5 := (abs_le.2 hp).trans (by norm_num)
  obtain ⟨h1, h2⟩ := tilt_mem_of_le hp6 ht
  have hL := hh.halfLength_le hp
  have hL0 := halfLength_pos (hh.ne_zero p)
  have hs := abs_le.1 (abs_sin_le_one (tilt p t))
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  simp only [stripPos, outer]
  have hb : |halfLength (h p) p * sin (tilt p t)| ≤ 5 / 4 := by
    rw [abs_mul, abs_of_pos hL0]
    calc halfLength (h p) p * |sin (tilt p t)| ≤ 5 / 4 * 1 :=
          mul_le_mul hL (abs_sin_le_one _) (abs_nonneg _) (by norm_num)
      _ = 5 / 4 := mul_one _
  obtain ⟨b1, b2⟩ := abs_le.1 hb
  rw [abs_lt]
  rcases le_or_gt (1 / 2) p with hp1 | hp1
  · have : 0 < halfLength (h p) p * sin (tilt p t) :=
      mul_pos hL0 (sin_pos_of_pos_of_lt_pi (by simp only [tilt, speed]; nlinarith [pi_gt_three])
        (by linarith [pi_pos]))
    constructor <;> linarith [hp.2]
  · rcases le_or_gt p (-(1 / 2)) with hp2 | hp2
    · have : halfLength (h p) p * sin (tilt p t) < 0 :=
        mul_neg_of_pos_of_neg hL0 (sin_neg_of_neg_of_neg_pi_lt
          (by simp only [tilt, speed]; nlinarith [pi_gt_three]) (by linarith [pi_pos]))
      constructor <;> linarith [hp.1]
    · constructor <;> linarith

end SkeinStructure.Guts.BoxLeaf

namespace SkeinStructure.StateSurface.BoxSystem

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts.BoxLeaf

variable {n : ℕ} {D : PlaneDiagram n} (X : BoxSystem D)

/-- The coordinates `(p, q)` of a box in the plane. -/
def boxPlane (x : D.crossings) (P : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  X.box x ((P.1 + P.2) / 2, (P.2 - P.1) / 2)

/-- The coordinates `(p, q, z)` over a box. -/
def boxSpace (x : D.crossings) (P : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  lift (X.boxPlane x (P.1, P.2.1)) P.2.2

/-- The strip coordinates `(p, t)` in the plane. -/
def stripPlane (x : D.crossings) (P : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  X.boxPlane x (P.1, stripPos bandProfile P.1 P.2)

/-- The chart of a box in the coordinates `(p, q)` is injective on `|p|, |q| ≤ 2`. -/
theorem injOn_boxPlane (x : D.crossings) :
    InjOn (X.boxPlane x) {P | |P.1| ≤ 2 ∧ |P.2| ≤ 2} := by
  rintro ⟨p, q⟩ ⟨hp, hq⟩ ⟨p', q'⟩ ⟨hp', hq'⟩ e
  simp only [abs_le] at hp hq hp' hq'
  have e' := X.injOn_box x
    (show ((p + q) / 2, (q - p) / 2) ∈ wide from
      ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
    (show ((p' + q') / 2, (q' - p') / 2) ∈ wide from
      ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩) e
  simp only [Prod.mk.injEq] at e'
  exact Prod.ext (by linarith [e'.1, e'.2]) (by linarith [e'.1, e'.2])

/-- The strip coordinates are coordinates. -/
theorem injOn_stripPlane (x : D.crossings) :
    InjOn (X.stripPlane x) (Icc (-1) 1 ×ˢ Icc (-(7 / 2)) (7 / 2)) := by
  rintro ⟨p, t⟩ ⟨hp, ht⟩ ⟨p', t'⟩ ⟨hp', ht'⟩ e
  have hb : ∀ {p t : ℝ}, p ∈ Icc (-1 : ℝ) 1 → t ∈ Icc (-(7 / 2) : ℝ) (7 / 2) →
      |p| ≤ 2 ∧ |stripPos bandProfile p t| ≤ 2 := fun hp ht =>
    ⟨(abs_le.2 hp).trans one_le_two,
      (abs_stripPos_lt_one isHeight_bandProfile hp (abs_le.2 ht)).le.trans one_le_two⟩
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (X.injOn_boxPlane x (hb hp ht) (hb hp' ht') e)
  simp only at e1 e2
  subst e1
  exact Prod.ext rfl (stripPos_inj isHeight_bandProfile ((abs_le.2 hp).trans (by norm_num))
    (abs_le.2 ht) (abs_le.2 ht') e2)

/-- The strip coordinates are continuous. -/
theorem continuous_stripPlane (x : D.crossings) : Continuous (X.stripPlane x) := by
  have := isHeight_bandProfile.continuous
  unfold stripPlane boxPlane stripPos halfLength tilt
  exact (X.continuous_box x).comp (by fun_prop)

/-- A strip lies in the diamond of its box. -/
theorem abs_add_abs_le_of_strip {p t : ℝ} (hp : p ∈ Icc (-1 : ℝ) 1) (ht : |t| ≤ 7 / 2) :
    |(p + stripPos bandProfile p t) / 2| + |(stripPos bandProfile p t - p) / 2| ≤ 1 ∧
      (|(p + stripPos bandProfile p t) / 2| + |(stripPos bandProfile p t - p) / 2| = 1 ↔
        |p| = 1) := by
  have hq := abs_lt.1 (abs_stripPos_lt_one isHeight_bandProfile hp ht)
  set q := stripPos bandProfile p t
  have e : |(p + q) / 2| + |(q - p) / 2| = max |p| |q| := by
    rcases le_total 0 (p + q) with h1 | h1 <;> rcases le_total 0 (q - p) with h2 | h2 <;>
      simp only [abs_of_nonneg, abs_of_nonpos, h1, h2, div_nonneg_iff, div_nonpos_iff, and_true,
        Nat.ofNat_nonneg, true_or, or_true] <;>
      rcases le_total 0 p with h3 | h3 <;> rcases le_total 0 q with h4 | h4 <;>
      simp only [abs_of_nonneg, abs_of_nonpos, h3, h4] <;>
      first
        | rw [max_eq_left (by linarith)]; linarith
        | rw [max_eq_right (by linarith)]; linarith
  rw [e]
  have hp' := abs_le.2 hp
  have hq' : |q| < 1 := abs_lt.2 hq
  refine ⟨max_le hp' hq'.le, fun h => ?_, fun h => ?_⟩
  · rcases max_cases |p| |q| with ⟨e', -⟩ | ⟨e', -⟩ <;> linarith
  · rw [h, max_eq_left hq'.le]

/-- A strip meets the state curves on the corner segments only. -/
theorem stripPlane_mem_stateCurves_iff (x : D.crossings) {p t : ℝ} (hp : p ∈ Icc (-1 : ℝ) 1)
    (ht : |t| ≤ 7 / 2) : X.stripPlane x (p, t) ∈ X.stateCurves ↔ |p| = 1 := by
  obtain ⟨h1, h2⟩ := abs_add_abs_le_of_strip hp ht
  refine ⟨fun h => h2.1 (StateDiscs.abs_add_abs_eq_one_of_mem x h1 h), fun h => Or.inr ?_⟩
  have hq := abs_lt.1 (abs_stripPos_lt_one isHeight_bandProfile hp ht)
  refine mem_iUnion.2 ⟨x, _, ⟨p, (1 - stripPos bandProfile p t / p) / 2, ?_, ?_, rfl⟩, ?_⟩
  · exact (eq_or_eq_neg_of_abs_eq h).imp id id
  · rcases eq_or_eq_neg_of_abs_eq h with rfl | rfl <;> constructor <;> linarith
  · simp only [stripPlane, boxPlane]
    congr 1
    rcases eq_or_eq_neg_of_abs_eq h with rfl | rfl <;> ext <;> simp <;> ring

/-- The point of the band with the coordinates `(p, λ p, λ h p)`. -/
theorem boxSpace_mem_band (x : D.crossings) {p u : ℝ} (hp : p ∈ Icc (-1 : ℝ) 1)
    (hu : u ∈ Icc (-1 : ℝ) 1) : X.boxSpace x (p, u * p, u * bandProfile p) ∈
      band (X.box x) (fun s => 1 / 4 * profile s) (fun s => -(1 / 4 * profile s)) := by
  refine ⟨p, hp, (1 - u) / 2, ⟨by linarith [hu.2], by linarith [hu.1]⟩, ?_⟩
  simp only [boxSpace, boxPlane, bandProfile, profile_neg]
  congr 2
  · ext <;> simp only <;> ring
  · ring

/-- Every point of a band has such coordinates. -/
theorem exists_boxSpace_of_mem_band (x : D.crossings) {P : EuclideanSpace ℝ (Fin 3)}
    (h : P ∈ band (X.box x) (fun s => 1 / 4 * profile s) (fun s => -(1 / 4 * profile s))) :
    ∃ p ∈ Icc (-1 : ℝ) 1, ∃ u ∈ Icc (-1 : ℝ) 1,
      P = X.boxSpace x (p, u * p, u * bandProfile p) := by
  obtain ⟨s, hs, w, hw, rfl⟩ := h
  refine ⟨s, hs, 1 - 2 * w, ⟨by linarith [hw.2], by linarith [hw.1]⟩, ?_⟩
  simp only [boxSpace, boxPlane, bandProfile, profile_neg]
  congr 2
  · ext <;> simp only <;> ring
  · ring

end SkeinStructure.StateSurface.BoxSystem

end
