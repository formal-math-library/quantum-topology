/-
The chart which opens a right angle into a half plane, times a manifold.
-/
import Canon.Lemmas.BordismPresentation.Signature.AngleMap
import Canon.Lemmas.Manifold.HalfLine
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Opening the right angle of a crease

A point `(t, (s, y))` with `s ≤ 0` has the coordinates `(h, (-a, y))`, `(a, h)` being the
unfolding of `(-s, t)`; here `t, h ≥ 0` are half-line coordinates.

## Main definitions

* `BordismPresentation.Signature.unfoldChart`, `BordismPresentation.Signature.foldChart`.

## Main results

* `foldChart_unfoldChart`, `unfoldChart_foldChart`: they are mutually inverse.
* `isLocalDiffeomorphAt_unfoldChart`: the chart is a local diffeomorphism where `s < 0`.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.Signature

open _root_.Manifold

variable {Y : Type}

/-- The chart which opens the right angle `t ≥ 0`, `s ≤ 0`. -/
def unfoldChart (q : EuclideanHalfSpace 1 × (ℝ × Y)) : EuclideanHalfSpace 1 × (ℝ × Y) :=
  (halfLineMk (cornerUnfold (-q.2.1, halfLineCoord q.1)).2,
    (-(cornerUnfold (-q.2.1, halfLineCoord q.1)).1, q.2.2))

/-- The inverse chart, which closes the half plane to a right angle. -/
def foldChart (z : EuclideanHalfSpace 1 × (ℝ × Y)) : EuclideanHalfSpace 1 × (ℝ × Y) :=
  (halfLineMk (cornerMap (-z.2.1, halfLineCoord z.1)).2,
    (-(cornerMap (-z.2.1, halfLineCoord z.1)).1, z.2.2))

/-- The inverse chart takes values in the angle. -/
theorem foldChart_nonpos (z : EuclideanHalfSpace 1 × (ℝ × Y)) : (foldChart z).2.1 ≤ 0 :=
  neg_nonpos.2 (cornerMap_nonneg (halfLineCoord_nonneg _)).1

/-- The chart composed with its inverse. -/
theorem unfoldChart_foldChart (z : EuclideanHalfSpace 1 × (ℝ × Y)) :
    unfoldChart (foldChart z) = z := by
  have h : (-(foldChart z).2.1, halfLineCoord (foldChart z).1) =
      cornerMap (-z.2.1, halfLineCoord z.1) := by
    simp [foldChart, max_eq_left (cornerMap_nonneg (z := (-z.2.1, halfLineCoord z.1))
      (halfLineCoord_nonneg _)).2]
  rw [unfoldChart, h, cornerUnfold_cornerMap (z := (-z.2.1, halfLineCoord z.1))
    (halfLineCoord_nonneg _), halfLineMk_coord, neg_neg]
  rfl

/-- On the angle the inverse chart undoes the chart. -/
theorem foldChart_unfoldChart {q : EuclideanHalfSpace 1 × (ℝ × Y)} (hq : q.2.1 ≤ 0) :
    foldChart (unfoldChart q) = q := by
  have h : (-(unfoldChart q).2.1, halfLineCoord (unfoldChart q).1) =
      cornerUnfold (-q.2.1, halfLineCoord q.1) := by
    simp [unfoldChart, max_eq_left (cornerUnfold_snd_nonneg (w := (-q.2.1, halfLineCoord q.1))
      (neg_nonneg.2 hq) (halfLineCoord_nonneg _))]
  rw [foldChart, h, cornerMap_cornerUnfold (w := (-q.2.1, halfLineCoord q.1)) (neg_nonneg.2 hq)
    (halfLineCoord_nonneg _), halfLineMk_coord, neg_neg]
  rfl

/-- Away from the crease, in the cone `4 t ≤ -s`, the chart is the identity. -/
theorem unfoldChart_of_le {q : EuclideanHalfSpace 1 × (ℝ × Y)}
    (hq : 4 * halfLineCoord q.1 ≤ -q.2.1) : unfoldChart q = q := by
  rw [unfoldChart, cornerUnfold_of_le
    (w := (-q.2.1, halfLineCoord q.1)) (by rwa [abs_of_nonneg (halfLineCoord_nonneg _)]),
    halfLineMk_coord, neg_neg]

/-- At time zero the chart is the identity on the angle. -/
theorem unfoldChart_of_eq_zero {q : EuclideanHalfSpace 1 × (ℝ × Y)} (hq : q.2.1 ≤ 0)
    (h0 : halfLineCoord q.1 = 0) : unfoldChart q = q :=
  unfoldChart_of_le (by rw [h0, mul_zero]; exact neg_nonneg.2 hq)

/-- Near the middle ray the chart is the quarter turn. -/
theorem unfoldChart_of_le' {q : EuclideanHalfSpace 1 × (ℝ × Y)}
    (hq : 4 * |q.2.1| ≤ halfLineCoord q.1) :
    unfoldChart q = (halfLineMk (-q.2.1), (halfLineCoord q.1, q.2.2)) := by
  rw [unfoldChart, cornerUnfold_of_le' (w := (-q.2.1, halfLineCoord q.1))
    (by rwa [abs_neg]), neg_neg]

/-- A value of the chart at time zero comes from time zero, or from the middle ray, in which case
its other coordinate is nonnegative. -/
theorem unfoldChart_eq_zero {q : EuclideanHalfSpace 1 × (ℝ × Y)} (hq : q.2.1 ≤ 0)
    (h0 : halfLineCoord (unfoldChart q).1 = 0) :
    halfLineCoord q.1 = 0 ∧ (unfoldChart q).2.1 = q.2.1 ∨
      q.2.1 = 0 ∧ 0 ≤ (unfoldChart q).2.1 := by
  rcases le_or_gt (unfoldChart q).2.1 0 with ha | ha
  · have h := foldChart_unfoldChart hq
    rw [foldChart, h0, cornerMap_of_le (z := (-(unfoldChart q).2.1, (0 : ℝ)))
      (by simpa using neg_nonneg.2 ha)] at h
    left
    constructor
    · rw [← h]
      simp
    · rw [← congrArg (fun r => r.2.1) h]
      simp
  · right
    refine ⟨?_, ha.le⟩
    have h := foldChart_unfoldChart hq
    rw [foldChart, h0, cornerMap_of_le_neg (z := (-(unfoldChart q).2.1, (0 : ℝ)))
      (by simpa using neg_nonpos.2 ha.le)] at h
    rw [← h]
    simp

variable [TopologicalSpace Y]

/-- The inverse chart is continuous. -/
theorem continuous_foldChart : Continuous (foldChart (Y := Y)) := by
  have h : Continuous fun z : EuclideanHalfSpace 1 × (ℝ × Y) =>
      cornerMap (-z.2.1, halfLineCoord z.1) :=
    continuousOn_cornerMap.comp_continuous
      ((continuous_fst.comp continuous_snd).neg.prodMk
        (continuous_halfLineCoord.comp continuous_fst)) fun z => halfLineCoord_nonneg _
  exact (continuous_halfLineMk.comp h.snd).prodMk
    (h.fst.neg.prodMk (continuous_snd.comp continuous_snd))

/-- The chart is continuous on the angle. -/
theorem continuousOn_unfoldChart :
    ContinuousOn (unfoldChart (Y := Y)) {q | q.2.1 ≤ 0} := by
  have h : ContinuousOn (fun q : EuclideanHalfSpace 1 × (ℝ × Y) =>
      cornerUnfold (-q.2.1, halfLineCoord q.1)) {q | q.2.1 ≤ 0} :=
    continuousOn_cornerUnfold.comp
      (((continuous_fst.comp continuous_snd).neg.prodMk
        (continuous_halfLineCoord.comp continuous_fst)).continuousOn)
      fun q hq => ⟨neg_nonneg.2 (show q.2.1 ≤ 0 from hq), halfLineCoord_nonneg _⟩
  exact (continuous_halfLineMk.comp_continuousOn h.snd).prodMk
    (h.fst.neg.prodMk (continuous_snd.comp continuous_snd).continuousOn)

variable {EY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY] {HY : Type} [TopologicalSpace HY]
  {K : ModelWithCorners ℝ EY HY} [ChartedSpace HY Y]

/-- The pair of real coordinates which enters the two charts is smooth. -/
theorem contMDiff_negPair :
    ContMDiff ((𝓡∂ 1).prod (𝓘(ℝ).prod K)) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun q : EuclideanHalfSpace 1 × (ℝ × Y) => (-q.2.1, halfLineCoord q.1)) :=
  (((contDiff_neg (𝕜 := ℝ) (F := ℝ)).contMDiff).comp
      (contMDiff_fst.comp contMDiff_snd)).prodMk_space
    (contMDiff_halfLineCoord.comp contMDiff_fst)

/-- The chart is a local diffeomorphism inside the angle. -/
theorem isLocalDiffeomorphAt_unfoldChart {q : EuclideanHalfSpace 1 × (ℝ × Y)}
    (hq : q.2.1 < 0) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓘(ℝ).prod K)) ((𝓡∂ 1).prod (𝓘(ℝ).prod K)) ∞
      unfoldChart q := by
  have hS : IsOpen {q : EuclideanHalfSpace 1 × (ℝ × Y) | q.2.1 < 0} :=
    isOpen_lt (continuous_fst.comp continuous_snd) continuous_const
  have hT : IsOpen {z : EuclideanHalfSpace 1 × (ℝ × Y) | (foldChart z).2.1 < 0} :=
    hS.preimage continuous_foldChart
  refine ⟨{
    toFun := unfoldChart
    invFun := foldChart
    source := {q | q.2.1 < 0}
    target := {z | (foldChart z).2.1 < 0}
    map_source' := fun q hq => ?_
    map_target' := fun z hz => hz
    left_inv' := fun q hq => foldChart_unfoldChart (le_of_lt hq)
    right_inv' := fun z _ => unfoldChart_foldChart z
    open_source := hS
    open_target := hT
    contMDiffOn_toFun := fun q hq => ?_
    contMDiffOn_invFun := fun z hz => ?_ }, hq, fun _ _ => rfl⟩
  · show (foldChart (unfoldChart q)).2.1 < 0
    rw [foldChart_unfoldChart (le_of_lt hq)]
    exact hq
  · have hq' : q.2.1 < 0 := hq
    have hw : ((-q.2.1, halfLineCoord q.1) : ℝ × ℝ) ∈ cornerUnfoldDomain :=
      mem_cornerUnfoldDomain (neg_nonneg.2 hq'.le) (halfLineCoord_nonneg _) fun h =>
        hq'.ne (neg_eq_zero.1 (congrArg Prod.fst h))
    have hu : ContMDiffAt ((𝓡∂ 1).prod (𝓘(ℝ).prod K)) 𝓘(ℝ, ℝ × ℝ) ∞
        (fun q : EuclideanHalfSpace 1 × (ℝ × Y) =>
          cornerUnfold (-q.2.1, halfLineCoord q.1)) q :=
      ((contDiffOn_cornerUnfold.contDiffAt
        (isOpen_cornerUnfoldDomain.mem_nhds hw)).contMDiffAt).comp q contMDiff_negPair.contMDiffAt
    refine (ContMDiffAt.prodMk ?_ (ContMDiffAt.prodMk ?_
      (contMDiff_snd.comp contMDiff_snd).contMDiffAt)).contMDiffWithinAt
    · rw [contMDiffAt_iff_halfLineCoord_comp]
      refine ((contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).contMDiff.contMDiffAt.comp q
        hu).congr_of_eventuallyEq ?_
      filter_upwards [hS.mem_nhds hq] with r hr
      simp [max_eq_left (cornerUnfold_snd_nonneg (w := (-r.2.1, halfLineCoord r.1))
        (neg_nonneg.2 (le_of_lt hr)) (halfLineCoord_nonneg _))]
    · exact ((contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).neg.contMDiff).contMDiffAt.comp q hu
  · have hz' : (foldChart z).2.1 < 0 := hz
    have hw : ((-z.2.1, halfLineCoord z.1) : ℝ × ℝ) ∈ cornerMapDomain :=
      mem_cornerMapDomain (halfLineCoord_nonneg _) fun h => by
        simp [foldChart, h, cornerMap_of_le (z := (0 : ℝ × ℝ)) (by simp)] at hz'
    have hu : ContMDiffAt ((𝓡∂ 1).prod (𝓘(ℝ).prod K)) 𝓘(ℝ, ℝ × ℝ) ∞
        (fun z : EuclideanHalfSpace 1 × (ℝ × Y) =>
          cornerMap (-z.2.1, halfLineCoord z.1)) z :=
      ((contDiffOn_cornerMap.contDiffAt
        (isOpen_cornerMapDomain.mem_nhds hw)).contMDiffAt).comp z contMDiff_negPair.contMDiffAt
    refine (ContMDiffAt.prodMk ?_ (ContMDiffAt.prodMk ?_
      (contMDiff_snd.comp contMDiff_snd).contMDiffAt)).contMDiffWithinAt
    · rw [contMDiffAt_iff_halfLineCoord_comp]
      refine ((contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).contMDiff.contMDiffAt.comp z
        hu).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
      simp [max_eq_left (cornerMap_nonneg (z := (-r.2.1, halfLineCoord r.1))
        (halfLineCoord_nonneg _)).2]
    · exact ((contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).neg.contMDiff).contMDiffAt.comp z hu

end BordismPresentation.Signature

end
