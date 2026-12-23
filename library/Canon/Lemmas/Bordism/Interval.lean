/-
The unit interval with the collars of its two end points, and two intervals, straight and
crossed.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Bordism.CylinderOrientation
import Canon.Lemmas.Manifold.Orientation.Interval
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.SumCollar
import Mathlib.Topology.Connected.Clopen
import Canon.Lemmas.Bordism.Interval.Basic

/-!
# The interval, and two intervals, as bordisms between points

## The interval

The segment `[0, 1] = Set.Icc (0 : ℝ) 1`, with its standard orientation, has the two end points
`0` and `1`.  A collar of each is obtained from the collars of the cylinder `[0, 1] × ℝ⁰` over
the point `ℝ⁰ = EuclideanSpace ℝ (Fin 0)` by forgetting the point:

* the collar `(t, *) ↦ t / (1 + 2 t)` of `0`, with image `[0, 1/2)`;
* the collar `(t, *) ↦ 1 - t / (1 + 2 t)` of `1`, with image `(1/2, 1]`.

This file proves what makes the interval an oriented bordism from a point to a point: the two
collars are injective local diffeomorphisms with disjoint images, the boundary of the segment
consists of their values at `t = 0`, and, for the product orientation of `[0, ∞) × ℝ⁰`, the first
collar preserves orientation and the second reverses it when the point is positive, and the
other way round when the point is negative.  It also gives the flip `s ↦ 1 - s` of the segment,
a diffeomorphism which exchanges the two collars and reverses the orientation, and a squeeze of
the segment, a diffeomorphism which fixes `[0, 1/8]` and carries the image `[0, 1/2)` of the
first collar into `[0, 1/4)`: the squeezed collar is again a collar of the end point `0`, equal
to the first near the boundary, and no continuous map of the segment carries the one to the
other while fixing the collar of `1`.  Nothing here depends on the definition of a bordism, so
that the statements can be used to test it.

## Two intervals, straight and crossed

The disjoint union `[0, 1] ⊔ [0, 1]` of two intervals is a bordism from two points to two
points in two essentially different ways.  In the straight one each interval joins the `i`-th
incoming point to the `i`-th outgoing point.  In the crossed one the first interval ends at the
second outgoing point and the second interval at the first.  The two have the same underlying
manifold, the same orientation and the same incoming collar; only the outgoing collar differs,
by the exchange of the two outgoing points.

This part proves what makes both of them oriented bordisms (the collars are injective local
diffeomorphisms with disjoint images covering the boundary, the incoming one preserves and the
outgoing one reverses orientation), that the exchange of the two intervals carries the straight
outgoing collar to the crossed one, and that no continuous map of `[0, 1] ⊔ [0, 1]` to itself
respects both the incoming and the outgoing ends.  Nothing here depends on the definition of a
bordism, so that the statements can be used to test it.

## Main definitions

* `BordismB.intervalInCollar`, `BordismB.intervalOutCollar`: the collars of the end points `0` and
  `1` of the interval.
* `BordismB.intervalFlip`: the flip `s ↦ 1 - s` of the interval, as a diffeomorphism.
* `BordismB.intervalSqueeze`, `BordismB.intervalSqueezedCollar`: the squeeze of the interval, the
  restriction of a chosen diffeomorphism `BordismB.lineSqueeze` of the line, and the squeezed
  collar of the end point `0`.
* `BordismB.twoIntervalsInCollar`, `BordismB.twoIntervalsOutCollar`: the collars of the two
  incoming and of the two outgoing end points of the straight pair of intervals.
* `BordismB.crossedIntervalsOutCollar`: the outgoing collar of the crossed pair.
-/

open scoped ContDiff Topology Manifold
open Set Manifold

noncomputable section

/-! ### The interval -/

namespace BordismB

/-- The collar of the end point `1` of the interval `[0, 1]`: the point with half-line coordinate
`t` goes to `1 - t / (1 + 2 t)`. -/
def intervalOutCollar (p : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 0)) : Icc (0 : ℝ) 1 :=
  (cylinderOutCollar (EuclideanSpace ℝ (Fin 0)) p).1

/-- The real coordinate of a point of the collar of the end point `0` of the interval. -/
theorem coe_intervalInCollar (p : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 0)) :
    (intervalInCollar p : ℝ) = collarProfile (halfLineCoord p.1) :=
  cylinderInCollar_fst p

/-- The real coordinate of a point of the collar of the end point `1` of the interval. -/
theorem coe_intervalOutCollar (p : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 0)) :
    (intervalOutCollar p : ℝ) = 1 - collarProfile (halfLineCoord p.1) :=
  cylinderOutCollar_fst p

/-- For the negative point, the collar of the end point `0` of the interval reverses
orientation. -/
theorem reverses_intervalInCollar_neg :
    (halfLine.prod (-Manifold.Orientation.euclidean 0)).Reverses (Manifold.Orientation.icc 0 1)
      (fun p : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 0) =>
        (cylinderInCollar (EuclideanSpace ℝ (Fin 0)) p).1) := by
  rw [Manifold.Orientation.prod_neg]
  exact Manifold.Orientation.preserves_neg_neg_iff.2 preserves_intervalInCollar

/-- For the negative point, the collar of the end point `1` of the interval preserves
orientation. -/
theorem preserves_intervalOutCollar_neg :
    (halfLine.prod (-Manifold.Orientation.euclidean 0)).Preserves (Manifold.Orientation.icc 0 1)
      (fun p : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 0) =>
        (cylinderOutCollar (EuclideanSpace ℝ (Fin 0)) p).1) := by
  rw [Manifold.Orientation.prod_neg, Manifold.Orientation.neg_preserves_iff]
  exact reverses_intervalOutCollar

/-- The image of the collar of the end point `0` of the interval is `[0, 1/2)`. -/
theorem range_intervalInCollar :
    range intervalInCollar = {z : Icc (0 : ℝ) 1 | (z : ℝ) < 1 / 2} := by
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    exact cylinderInCollar_fst_lt p
  · intro hz
    have hmem : ((z, (0 : EuclideanSpace ℝ (Fin 0))) : Icc (0 : ℝ) 1 × EuclideanSpace ℝ (Fin 0)) ∈
        range (cylinderInCollar (EuclideanSpace ℝ (Fin 0))) := by
      rw [range_cylinderInCollar]
      exact hz
    obtain ⟨p, hp⟩ := hmem
    exact ⟨p, congrArg Prod.fst hp⟩

/-- The image of the collar of the end point `1` of the interval is `(1/2, 1]`. -/
theorem range_intervalOutCollar :
    range intervalOutCollar = {z : Icc (0 : ℝ) 1 | 1 / 2 < (z : ℝ)} := by
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    exact cylinderOutCollar_fst_gt p
  · intro hz
    have hmem : ((z, (0 : EuclideanSpace ℝ (Fin 0))) : Icc (0 : ℝ) 1 × EuclideanSpace ℝ (Fin 0)) ∈
        range (cylinderOutCollar (EuclideanSpace ℝ (Fin 0))) := by
      rw [range_cylinderOutCollar]
      exact hz
    obtain ⟨p, hp⟩ := hmem
    exact ⟨p, congrArg Prod.fst hp⟩

/-- The flip of the interval carries the collar of the end point `0` to that of `1`. -/
theorem intervalFlip_inCollar (p : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 0)) :
    intervalFlip (intervalInCollar p) = intervalOutCollar p := by
  apply Subtype.ext
  rw [coe_intervalFlip, coe_intervalInCollar, coe_intervalOutCollar]

/-- The flip of the interval carries the collar of the end point `1` to that of `0`. -/
theorem intervalFlip_outCollar (p : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 0)) :
    intervalFlip (intervalOutCollar p) = intervalInCollar p := by
  apply Subtype.ext
  rw [coe_intervalFlip, coe_intervalInCollar, coe_intervalOutCollar]
  ring

/-- The flip `s ↦ 1 - s` of the interval reverses its standard orientation. -/
theorem reverses_intervalFlip :
    (Manifold.Orientation.icc 0 1).Reverses (Manifold.Orientation.icc 0 1) intervalFlip := by
  have hd : ∀ z, MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) intervalFlip z := fun z =>
    intervalFlip.mdifferentiable (by simp) z
  have hin : ∀ p, (Manifold.Orientation.icc 0 1).PreservesAt (-Manifold.Orientation.icc 0 1)
      intervalFlip (intervalInCollar p) := by
    intro p
    have h1 : (halfLine.prod (Manifold.Orientation.euclidean 0)).PreservesAt
        (-Manifold.Orientation.icc 0 1) (intervalFlip ∘ intervalInCollar) p := by
      have he : (intervalFlip ∘ intervalInCollar : _ → Icc (0 : ℝ) 1) = intervalOutCollar :=
        funext intervalFlip_inCollar
      rw [he]
      exact reverses_intervalOutCollar p
    exact Manifold.Orientation.PreservesAt.of_comp_right (preserves_intervalInCollar p) h1
      (hd _) ((isLocalDiffeomorph_intervalInCollar p).mdifferentiableAt (by simp))
  have hout : ∀ p, (Manifold.Orientation.icc 0 1).PreservesAt (-Manifold.Orientation.icc 0 1)
      intervalFlip (intervalOutCollar p) := by
    intro p
    have h1 : (halfLine.prod (-Manifold.Orientation.euclidean 0)).PreservesAt
        (-Manifold.Orientation.icc 0 1) (intervalFlip ∘ intervalOutCollar) p := by
      have he : (intervalFlip ∘ intervalOutCollar : _ → Icc (0 : ℝ) 1) = intervalInCollar :=
        funext intervalFlip_outCollar
      rw [he]
      exact reverses_intervalInCollar_neg p
    exact Manifold.Orientation.PreservesAt.of_comp_right (preserves_intervalOutCollar_neg p) h1
      (hd _) ((isLocalDiffeomorph_intervalOutCollar p).mdifferentiableAt (by simp))
  intro z
  rcases lt_trichotomy (z : ℝ) (1 / 2) with hz | hz | hz
  · have : z ∈ range intervalInCollar := by rw [range_intervalInCollar]; exact hz
    obtain ⟨p, rfl⟩ := this
    exact hin p
  · refine Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt
      (n := ∞) (by simp) (intervalFlip.isLocalDiffeomorph z) ?_
    have h0 : (⟨0, by simp⟩ : Icc (0 : ℝ) 1) < z := by
      rw [← Subtype.coe_lt_coe, hz]
      norm_num
    have hne : (Iio z).Nonempty := ⟨⟨0, by simp⟩, h0⟩
    have hz' : z ∈ closure (Iio z) := by
      rw [closure_Iio' hne]
      exact self_mem_Iic
    refine closure_mono ?_ hz'
    intro x hx
    have hx' : x ∈ range intervalInCollar := by
      rw [range_intervalInCollar]
      have hlt : (x : ℝ) < z := hx
      rw [hz] at hlt
      exact hlt
    obtain ⟨p, rfl⟩ := hx'
    exact hin p
  · have : z ∈ range intervalOutCollar := by rw [range_intervalOutCollar]; exact hz
    obtain ⟨p, rfl⟩ := this
    exact hout p

/-- Some increasing diffeomorphism of the line is the identity on `(-∞, 1/8]` and the affine
map `s ↦ (3 s - 1) / 2` on `[1/2, ∞)`. -/
theorem exists_lineSqueeze :
    ∃ Φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ, StrictMono Φ ∧ (∀ t, 0 < deriv Φ t) ∧
      (∀ t, t ≤ 1 / 8 → Φ t = t) ∧ ∀ t, 1 / 2 ≤ t → Φ t = (3 * t - 1) / 2 := by
  obtain ⟨Φ, h1, h2, h3, h4, -, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine
    (a := 1 / 8) (b := 1 / 2) (α₀ := 1) (β₀ := 0) (α₁ := 3 / 2) (β₁ := -1 / 2)
    (by norm_num) one_pos (by norm_num) (by norm_num)
  refine ⟨Φ, h1, h2, fun t ht => ?_, fun t ht => ?_⟩
  · rw [h3 t ht]
    ring
  · rw [h4 t ht]
    ring

/-- A squeeze of the line: an increasing diffeomorphism which is the identity on `(-∞, 1/8]`
and the affine map `s ↦ (3 s - 1) / 2` on `[1/2, ∞)`.  Some such diffeomorphism is chosen; only
the properties `BordismB.strictMono_lineSqueeze`, `BordismB.deriv_lineSqueeze_pos`,
`BordismB.lineSqueeze_of_le` and `BordismB.lineSqueeze_of_ge` are used. -/
def lineSqueeze : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ := exists_lineSqueeze.choose

/-- The squeeze of the line is strictly increasing. -/
theorem strictMono_lineSqueeze : StrictMono lineSqueeze := exists_lineSqueeze.choose_spec.1

/-- The derivative of the squeeze of the line is positive. -/
theorem deriv_lineSqueeze_pos (t : ℝ) : 0 < deriv lineSqueeze t :=
  exists_lineSqueeze.choose_spec.2.1 t

/-- The squeeze of the line is the identity on `(-∞, 1/8]`. -/
theorem lineSqueeze_of_le {t : ℝ} (ht : t ≤ 1 / 8) : lineSqueeze t = t :=
  exists_lineSqueeze.choose_spec.2.2.1 t ht

/-- The squeeze of the line is `s ↦ (3 s - 1) / 2` on `[1/2, ∞)`. -/
theorem lineSqueeze_of_ge {t : ℝ} (ht : 1 / 2 ≤ t) : lineSqueeze t = (3 * t - 1) / 2 :=
  exists_lineSqueeze.choose_spec.2.2.2 t ht

/-- The squeeze of the line maps the segment `[0, 1]` into itself. -/
theorem lineSqueeze_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : lineSqueeze t ∈ Icc (0 : ℝ) 1 := by
  have h0 : lineSqueeze 0 = 0 := lineSqueeze_of_le (by norm_num)
  have h1 : lineSqueeze 1 = 1 := by rw [lineSqueeze_of_ge (by norm_num)]; norm_num
  exact ⟨h0 ▸ strictMono_lineSqueeze.monotone ht.1, h1 ▸ strictMono_lineSqueeze.monotone ht.2⟩

/-- The inverse of the squeeze of the line maps the segment `[0, 1]` into itself. -/
theorem lineSqueeze_symm_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    lineSqueeze.symm t ∈ Icc (0 : ℝ) 1 := by
  have h0 : lineSqueeze 0 = 0 := lineSqueeze_of_le (by norm_num)
  have h1 : lineSqueeze 1 = 1 := by rw [lineSqueeze_of_ge (by norm_num)]; norm_num
  constructor
  · rw [← strictMono_lineSqueeze.le_iff_le, h0, lineSqueeze.apply_symm_apply]
    exact ht.1
  · rw [← strictMono_lineSqueeze.le_iff_le, h1, lineSqueeze.apply_symm_apply]
    exact ht.2

/-- The squeeze of the interval `[0, 1]`: a diffeomorphism which is the identity on `[0, 1/8]`
and the map `s ↦ (3 s - 1) / 2` on `[1/2, 1]`, so that it carries `[0, 1/2)` into `[0, 1/4)`. -/
def intervalSqueeze : Icc (0 : ℝ) 1 ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Icc (0 : ℝ) 1 where
  toFun z := ⟨lineSqueeze z, lineSqueeze_mem_Icc z.2⟩
  invFun z := ⟨lineSqueeze.symm z, lineSqueeze_symm_mem_Icc z.2⟩
  left_inv z := Subtype.ext (lineSqueeze.symm_apply_apply _)
  right_inv z := Subtype.ext (lineSqueeze.apply_symm_apply _)
  contMDiff_toFun := by
    rw [contMDiff_iff_comp_subtypeVal_Icc]
    exact ⟨(lineSqueeze.continuous.comp continuous_subtype_val).subtype_mk _,
      lineSqueeze.contMDiff.comp contMDiff_subtypeVal_Icc⟩
  contMDiff_invFun := by
    rw [contMDiff_iff_comp_subtypeVal_Icc]
    exact ⟨(lineSqueeze.symm.continuous.comp continuous_subtype_val).subtype_mk _,
      lineSqueeze.symm.contMDiff.comp contMDiff_subtypeVal_Icc⟩

/-- The real coordinate of the squeeze of a point of the interval. -/
theorem coe_intervalSqueeze (z : Icc (0 : ℝ) 1) : (intervalSqueeze z : ℝ) = lineSqueeze z := rfl

/-- The squeeze of the interval fixes the points of `[0, 1/8]`. -/
theorem intervalSqueeze_of_le {z : Icc (0 : ℝ) 1} (hz : (z : ℝ) ≤ 1 / 8) :
    intervalSqueeze z = z :=
  Subtype.ext (lineSqueeze_of_le hz)

/-- The squeeze of the interval is `s ↦ (3 s - 1) / 2` on `[1/2, 1]`. -/
theorem coe_intervalSqueeze_of_ge {z : Icc (0 : ℝ) 1} (hz : 1 / 2 ≤ (z : ℝ)) :
    (intervalSqueeze z : ℝ) = (3 * z - 1) / 2 :=
  lineSqueeze_of_ge hz

/-- The squeeze of the interval carries `[0, 1/2)` into `[0, 1/4)`. -/
theorem coe_intervalSqueeze_lt {z : Icc (0 : ℝ) 1} (hz : (z : ℝ) < 1 / 2) :
    (intervalSqueeze z : ℝ) < 1 / 4 := by
  have h := strictMono_lineSqueeze hz
  rw [lineSqueeze_of_ge le_rfl] at h
  rw [coe_intervalSqueeze]
  linarith

/-- The squeezed collar of the end point `0` of the interval `[0, 1]`: the collar
`(t, *) ↦ t / (1 + 2 t)` followed by the squeeze of the interval.  Its image lies in `[0, 1/4)`,
and it agrees with the collar itself where `t ≤ 1/6`. -/
def intervalSqueezedCollar (p : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 0)) :
    Icc (0 : ℝ) 1 :=
  intervalSqueeze (intervalInCollar p)

/-- The real coordinate of a point of the squeezed collar of the interval. -/
theorem coe_intervalSqueezedCollar (p : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 0)) :
    (intervalSqueezedCollar p : ℝ) = lineSqueeze (collarProfile (halfLineCoord p.1)) := by
  rw [intervalSqueezedCollar, coe_intervalSqueeze, coe_intervalInCollar]

/-- The squeezed collar of the interval agrees with the collar of the end point `0` where the
half-line coordinate is at most `1/6`. -/
theorem intervalSqueezedCollar_of_le {p : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 0)}
    (hp : halfLineCoord p.1 ≤ 1 / 6) : intervalSqueezedCollar p = intervalInCollar p := by
  apply intervalSqueeze_of_le
  rw [coe_intervalInCollar, collarProfile, div_le_iff₀ (by linarith [halfLineCoord_nonneg p.1])]
  linarith

/-- The points of the squeezed collar of the interval lie in `[0, 1/4)`. -/
theorem coe_intervalSqueezedCollar_lt (p : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 0)) :
    (intervalSqueezedCollar p : ℝ) < 1 / 4 :=
  coe_intervalSqueeze_lt (cylinderInCollar_fst_lt p)

/-- The squeezed collar of the interval is a local diffeomorphism. -/
theorem isLocalDiffeomorph_intervalSqueezedCollar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 0)) (𝓡∂ 1) ∞ intervalSqueezedCollar := fun p =>
  IsLocalDiffeomorphAt.comp (𝓡∂ 1) (Icc (0 : ℝ) 1)
    (isLocalDiffeomorph_intervalInCollar p) (intervalSqueeze.isLocalDiffeomorph _)

/-- The squeezed collar of the interval is injective. -/
theorem injective_intervalSqueezedCollar : Function.Injective intervalSqueezedCollar :=
  intervalSqueeze.injective.comp injective_intervalInCollar

/-- The images of the squeezed collar and of the collar of the end point `1` of the interval
are disjoint: one lies in `[0, 1/4)`, the other in `(1/2, 1]`. -/
theorem disjoint_range_intervalSqueezedCollar :
    Disjoint (range intervalSqueezedCollar) (range intervalOutCollar) := by
  rw [Set.disjoint_left]
  rintro z ⟨p, rfl⟩ ⟨q, hq⟩
  have h1 := coe_intervalSqueezedCollar_lt p
  have h2 : 1 / 2 < (intervalOutCollar q : ℝ) := cylinderOutCollar_fst_gt q
  rw [hq] at h2
  linarith

/-- The boundary of the interval consists of the values at `t = 0` of the squeezed collar and
of the collar of the end point `1`. -/
theorem boundary_interval_squeezed :
    (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) =
      intervalSqueezedCollar '' {p | p.1.1 0 = 0} ∪ intervalOutCollar '' {p | p.1.1 0 = 0} := by
  rw [boundary_interval]
  congr 1
  apply Set.image_congr
  intro p hp
  have hp' : halfLineCoord p.1 = 0 := hp
  exact (intervalSqueezedCollar_of_le (by rw [hp']; norm_num)).symm

/-- For the positive point, the squeezed collar of the interval preserves orientation. -/
theorem preserves_intervalSqueezedCollar :
    (halfLine.prod (Manifold.Orientation.euclidean 0)).Preserves (Manifold.Orientation.icc 0 1)
      intervalSqueezedCollar := by
  intro p
  have hf : ∀ t : EuclideanHalfSpace 1,
      ((intervalSqueeze (projIcc (0 : ℝ) 1 zero_le_one (collarProfile (halfLineCoord t))) :
        Icc (0 : ℝ) 1) : ℝ) = (lineSqueeze ∘ collarProfile) (halfLineCoord t) := by
    intro t
    rw [coe_intervalSqueeze, coe_projIcc_collarProfile]
    rfl
  obtain ⟨d, hd, hφ⟩ := exists_hasDerivAt_collarProfile (halfLineCoord_nonneg p.1)
  have hΦ : HasDerivAt lineSqueeze (deriv lineSqueeze (collarProfile (halfLineCoord p.1)))
      (collarProfile (halfLineCoord p.1)) :=
    ((lineSqueeze.contMDiff.contDiff.differentiable (by simp)).differentiableAt).hasDerivAt
  have hcomp := hΦ.comp (halfLineCoord p.1) hφ
  exact Manifold.Orientation.PreservesAt.comp
    (g := fun t : EuclideanHalfSpace 1 =>
      intervalSqueeze (projIcc (0 : ℝ) 1 zero_le_one (collarProfile (halfLineCoord t))))
    (f := Prod.fst)
    (Manifold.Orientation.preservesAt_icc_of_hasDerivAt_pos hf hcomp
      (mul_pos (deriv_lineSqueeze_pos _) hd))
    (halfLine.preservesAt_fst_prod_euclidean_zero p)
    (mdifferentiableAt_halfLine_icc hf hcomp) mdifferentiableAt_fst

/-- No continuous map of the interval carries the whole collar of the end point `0` to the
squeezed collar and the whole collar of the end point `1` to itself: at the point `1/2`, where
the images of the two collars meet, it would take the value `1/4` from the left and the value
`1/2` from the right. -/
theorem not_exists_continuous_intervalSqueezedCollar :
    ¬ ∃ χ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1, Continuous χ ∧
      (∀ p, χ (intervalInCollar p) = intervalSqueezedCollar p) ∧
      ∀ q, χ (intervalOutCollar q) = intervalOutCollar q := by
  rintro ⟨χ, hχ, hin, hout⟩
  let z : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have h0 : (⟨0, by simp⟩ : Icc (0 : ℝ) 1) < z := by
    rw [← Subtype.coe_lt_coe]
    norm_num [z]
  have h1 : z < (⟨1, by simp⟩ : Icc (0 : ℝ) 1) := by
    rw [← Subtype.coe_lt_coe]
    norm_num [z]
  -- on the left of `1/2` the map is the squeeze, on the right it is the identity
  have hleft : ∀ x ∈ Iio z, χ x = intervalSqueeze x := by
    intro x hx
    have hx' : x ∈ range intervalInCollar := by
      rw [range_intervalInCollar]
      exact hx
    obtain ⟨p, rfl⟩ := hx'
    exact hin p
  have hright : ∀ x ∈ Ioi z, χ x = x := by
    intro x hx
    have hx' : x ∈ range intervalOutCollar := by
      rw [range_intervalOutCollar]
      exact hx
    obtain ⟨q, rfl⟩ := hx'
    exact hout q
  have hzl : z ∈ closure (Iio z) := by
    have hne : (Iio z).Nonempty := ⟨⟨0, by simp⟩, h0⟩
    rw [closure_Iio' hne]
    exact self_mem_Iic
  have hzr : z ∈ closure (Ioi z) := by
    have hne : (Ioi z).Nonempty := ⟨⟨1, by simp⟩, h1⟩
    rw [closure_Ioi' hne]
    exact self_mem_Ici
  have e1 : χ z = intervalSqueeze z :=
    (isClosed_eq hχ intervalSqueeze.continuous).closure_subset_iff.2 hleft hzl
  have e2 : χ z = z := (isClosed_eq hχ continuous_id).closure_subset_iff.2 hright hzr
  have e3 : (intervalSqueeze z : ℝ) = (3 * (z : ℝ) - 1) / 2 :=
    coe_intervalSqueeze_of_ge (le_of_eq rfl)
  rw [← e1, e2] at e3
  norm_num [z] at e3

end BordismB

/-! ### Two intervals -/

namespace BordismB

/-- The collar of the two incoming end points of two disjoint intervals: the `i`-th point is the
end point `0` of the `i`-th interval. -/
def twoIntervalsInCollar :
    EuclideanHalfSpace 1 × (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) →
      Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1 :=
  Manifold.sumCollar intervalInCollar intervalInCollar

/-- The collar of the two outgoing end points of two disjoint intervals, straight: the `i`-th
point is the end point `1` of the `i`-th interval. -/
def twoIntervalsOutCollar :
    EuclideanHalfSpace 1 × (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) →
      Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1 :=
  Manifold.sumCollar intervalOutCollar intervalOutCollar

/-- The collar of the two outgoing end points of two disjoint intervals, crossed: the first
point is the end point `1` of the second interval, and the second point that of the first. -/
def crossedIntervalsOutCollar :
    EuclideanHalfSpace 1 × (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)) →
      Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1 :=
  twoIntervalsOutCollar ∘ Prod.map id Sum.swap

/-! ### The straight pair -/

/-- The incoming collar of two intervals is a local diffeomorphism. -/
theorem isLocalDiffeomorph_twoIntervalsInCollar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 0)) (𝓡∂ 1) ∞ twoIntervalsInCollar :=
  Manifold.isLocalDiffeomorph_sumCollar isLocalDiffeomorph_intervalInCollar
    isLocalDiffeomorph_intervalInCollar

/-- The straight outgoing collar of two intervals is a local diffeomorphism. -/
theorem isLocalDiffeomorph_twoIntervalsOutCollar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 0)) (𝓡∂ 1) ∞ twoIntervalsOutCollar :=
  Manifold.isLocalDiffeomorph_sumCollar isLocalDiffeomorph_intervalOutCollar
    isLocalDiffeomorph_intervalOutCollar

/-- The incoming collar of two intervals is injective. -/
theorem injective_twoIntervalsInCollar : Function.Injective twoIntervalsInCollar :=
  Manifold.injective_sumCollar injective_intervalInCollar injective_intervalInCollar

/-- The straight outgoing collar of two intervals is injective. -/
theorem injective_twoIntervalsOutCollar : Function.Injective twoIntervalsOutCollar :=
  Manifold.injective_sumCollar injective_intervalOutCollar injective_intervalOutCollar

/-- For two positive points, the incoming collar of two intervals preserves orientation. -/
theorem preserves_twoIntervalsInCollar :
    (halfLine.prod ((Manifold.Orientation.euclidean 0).sum
        (Manifold.Orientation.euclidean 0))).Preserves
      ((Manifold.Orientation.icc 0 1).sum (Manifold.Orientation.icc 0 1)) twoIntervalsInCollar :=
  Manifold.Orientation.preserves_sumCollar preserves_intervalInCollar preserves_intervalInCollar

/-- For two positive points, the straight outgoing collar of two intervals reverses
orientation. -/
theorem reverses_twoIntervalsOutCollar :
    (halfLine.prod ((Manifold.Orientation.euclidean 0).sum
        (Manifold.Orientation.euclidean 0))).Reverses
      ((Manifold.Orientation.icc 0 1).sum (Manifold.Orientation.icc 0 1)) twoIntervalsOutCollar :=
  Manifold.Orientation.reverses_sumCollar reverses_intervalOutCollar reverses_intervalOutCollar

/-- The incoming and the straight outgoing collar of two intervals have disjoint images. -/
theorem disjoint_range_twoIntervalsCollars :
    Disjoint (range twoIntervalsInCollar) (range twoIntervalsOutCollar) :=
  Manifold.disjoint_range_sumCollar _ _ disjoint_range_intervalCollars
    disjoint_range_intervalCollars

/-- The boundary of two intervals consists of the values of the incoming and of the straight
outgoing collar at `t = 0`. -/
theorem boundary_twoIntervals :
    (𝓡∂ 1).boundary (Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1) =
      twoIntervalsInCollar '' {p | p.1.1 0 = 0} ∪ twoIntervalsOutCollar '' {p | p.1.1 0 = 0} := by
  have h1 := Manifold.image_sumCollar intervalInCollar intervalInCollar {t | t.1 0 = 0}
  have h2 := Manifold.image_sumCollar intervalOutCollar intervalOutCollar {t | t.1 0 = 0}
  simp only [Set.mem_ofPred_eq] at h1 h2
  have hb : (𝓡∂ 1).boundary (Icc (0 : ℝ) 1) =
      intervalInCollar '' {p | p.1.1 0 = 0} ∪ intervalOutCollar '' {p | p.1.1 0 = 0} :=
    boundary_interval
  unfold twoIntervalsInCollar twoIntervalsOutCollar
  rw [ModelWithCorners.boundary_disjointUnion, hb, h1, h2, Set.image_union, Set.image_union]
  exact Set.union_union_union_comm _ _ _ _

/-! ### The crossed pair -/

/-- The crossed outgoing collar is the straight one followed by the exchange of the two
intervals. -/
theorem swap_twoIntervalsOutCollar
    (p : EuclideanHalfSpace 1 × (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0))) :
    Sum.swap (twoIntervalsOutCollar p) = crossedIntervalsOutCollar p := by
  obtain ⟨t, x | x⟩ := p <;> rfl

/-- The exchange of the two outgoing points, times the identity of the half line, is a local
diffeomorphism. -/
theorem isLocalDiffeomorph_prodMap_id_swap :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 0)) ((𝓡∂ 1).prod (𝓡 0)) ∞
      (Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1)
        (Sum.swap : EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0) →
          EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0))) :=
  ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).prodCongr
    (Diffeomorph.sumComm (𝓡 0) (EuclideanSpace ℝ (Fin 0)) ∞
      (EuclideanSpace ℝ (Fin 0)))).isLocalDiffeomorph

/-- The crossed outgoing collar of two intervals is a local diffeomorphism. -/
theorem isLocalDiffeomorph_crossedIntervalsOutCollar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 0)) (𝓡∂ 1) ∞ crossedIntervalsOutCollar := fun p =>
  (isLocalDiffeomorph_prodMap_id_swap p).comp _ _ (isLocalDiffeomorph_twoIntervalsOutCollar _)

/-- The crossed outgoing collar of two intervals is injective. -/
theorem injective_crossedIntervalsOutCollar : Function.Injective crossedIntervalsOutCollar :=
  injective_twoIntervalsOutCollar.comp
    (Function.injective_id.prodMap Sum.swap_leftInverse.injective)

/-- The crossed outgoing collar has the same image as the straight one. -/
theorem range_crossedIntervalsOutCollar :
    range crossedIntervalsOutCollar = range twoIntervalsOutCollar :=
  (Function.surjective_id.prodMap Sum.swap_leftInverse.surjective).range_comp
    twoIntervalsOutCollar

/-- The incoming and the crossed outgoing collar of two intervals have disjoint images. -/
theorem disjoint_range_crossedIntervalsCollars :
    Disjoint (range twoIntervalsInCollar) (range crossedIntervalsOutCollar) := by
  rw [range_crossedIntervalsOutCollar]
  exact disjoint_range_twoIntervalsCollars

/-- The boundary of two intervals consists of the values of the incoming and of the crossed
outgoing collar at `t = 0`. -/
theorem boundary_crossedIntervals :
    (𝓡∂ 1).boundary (Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1) =
      twoIntervalsInCollar '' {p | p.1.1 0 = 0} ∪
        crossedIntervalsOutCollar '' {p | p.1.1 0 = 0} := by
  have h : crossedIntervalsOutCollar '' {p | p.1.1 0 = 0} =
      twoIntervalsOutCollar '' {p | p.1.1 0 = 0} := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨Prod.map id Sum.swap p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨Prod.map id Sum.swap p, hp, by
        show twoIntervalsOutCollar (Prod.map id Sum.swap (Prod.map id Sum.swap p)) = _
        obtain ⟨t, x | x⟩ := p <;> rfl⟩
  rw [h]
  exact boundary_twoIntervals

/-- For two positive points, the crossed outgoing collar of two intervals reverses
orientation. -/
theorem reverses_crossedIntervalsOutCollar :
    (halfLine.prod ((Manifold.Orientation.euclidean 0).sum
        (Manifold.Orientation.euclidean 0))).Reverses
      ((Manifold.Orientation.icc 0 1).sum (Manifold.Orientation.icc 0 1))
      crossedIntervalsOutCollar := by
  intro p
  have h1 : (halfLine.prod ((Manifold.Orientation.euclidean 0).sum
      (Manifold.Orientation.euclidean 0))).Preserves
      (halfLine.prod ((Manifold.Orientation.euclidean 0).sum
        (Manifold.Orientation.euclidean 0)))
      (Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1)
        (Sum.swap : EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0) →
          EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0))) :=
    Manifold.Orientation.Preserves.prodMap (fun x => halfLine.preservesAt_id x)
      (Manifold.Orientation.preserves_sumSwap _ _) mdifferentiable_id
      ((Diffeomorph.sumComm (𝓡 0) (EuclideanSpace ℝ (Fin 0)) ∞
        (EuclideanSpace ℝ (Fin 0))).mdifferentiable (by simp))
  exact Manifold.Orientation.PreservesAt.comp (reverses_twoIntervalsOutCollar _) (h1 p)
    ((isLocalDiffeomorph_twoIntervalsOutCollar _).mdifferentiableAt (by simp))
    ((isLocalDiffeomorph_prodMap_id_swap p).mdifferentiableAt (by simp))

/-- The exchange of the two intervals preserves the orientation of their disjoint union. -/
theorem preserves_swap_twoIntervals :
    ((Manifold.Orientation.icc 0 1).sum (Manifold.Orientation.icc 0 1)).Preserves
      ((Manifold.Orientation.icc 0 1).sum (Manifold.Orientation.icc 0 1))
      (Sum.swap : Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1) :=
  Manifold.Orientation.preserves_sumSwap _ _

/-! ### The straight and the crossed pair are different -/

/-- A continuous map from a preconnected space to a disjoint union takes all its values in one
of the two summands. -/
theorem isLeft_eq_of_continuous {X A B : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    [TopologicalSpace A] [TopologicalSpace B] {g : X → A ⊕ B} (hg : Continuous g) (x y : X) :
    (g x).isLeft = (g y).isLeft := by
  have hc : IsClopen {z : X | (g z).isLeft = (g x).isLeft} := by
    have h1 : IsClopen (g ⁻¹' range (Sum.inl : A → A ⊕ B)) :=
      ⟨isClosed_range_inl.preimage hg, isOpen_range_inl.preimage hg⟩
    have h2 : {z : X | (g z).isLeft = true} = g ⁻¹' range (Sum.inl : A → A ⊕ B) := by
      ext z
      constructor
      · intro hz
        obtain ⟨a, ha⟩ := Sum.isLeft_iff.1 hz
        exact ⟨a, ha.symm⟩
      · rintro ⟨a, ha⟩
        exact Sum.isLeft_iff.2 ⟨a, ha.symm⟩
    cases hx : (g x).isLeft
    · have h3 : {z : X | (g z).isLeft = false} = (g ⁻¹' range (Sum.inl : A → A ⊕ B))ᶜ := by
        rw [← h2]
        ext z
        simp
      rw [h3]
      exact h1.compl
    · rw [h2]
      exact h1
  rcases isClopen_iff.1 hc with h | h
  · exact absurd (show x ∈ {z : X | (g z).isLeft = (g x).isLeft} from rfl) (by rw [h]; simp)
  · exact ((h ▸ mem_univ y : y ∈ {z : X | (g z).isLeft = (g x).isLeft})).symm

/-- No continuous map of `[0, 1] ⊔ [0, 1]` to itself carries the incoming end points of the
straight pair of intervals to those of the crossed pair and the outgoing end points of the
straight pair to those of the crossed pair: it would send the two end points of the first
interval to different intervals. -/
theorem not_continuous_straight_crossed
    (ψ : Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 ⊕ Icc (0 : ℝ) 1) (hψ : Continuous ψ)
    (hin : ∀ x, ψ (twoIntervalsInCollar (halfLineMk 0, x)) =
      twoIntervalsInCollar (halfLineMk 0, x))
    (hout : ∀ y, ψ (twoIntervalsOutCollar (halfLineMk 0, y)) =
      crossedIntervalsOutCollar (halfLineMk 0, y)) : False := by
  have h1 := hin (Sum.inl 0)
  have h2 := hout (Sum.inl 0)
  have h := isLeft_eq_of_continuous (hψ.comp continuous_inl)
    (intervalInCollar (halfLineMk 0, 0)) (intervalOutCollar (halfLineMk 0, 0))
  have e1 : ψ (Sum.inl (intervalInCollar (halfLineMk 0, 0))) =
      Sum.inl (intervalInCollar (halfLineMk 0, 0)) := h1
  have e2 : ψ (Sum.inl (intervalOutCollar (halfLineMk 0, 0))) =
      Sum.inr (intervalOutCollar (halfLineMk 0, 0)) := h2
  simp only [Function.comp_apply, e1, e2] at h
  exact absurd h (by simp)

end BordismB
