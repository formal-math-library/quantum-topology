import Canon.Lemmas.CobordismLow.Curves
import Canon.Lemmas.CobordismLow.SurfaceImage

/-!
# Running a framed bordism backwards

Reflection of time turns a framed bordism from `X` to `Y` of length `L` into one from the
reflection of `Y` to that of `X`, where reflecting a point reverses the time components of its
basis. From the elbow and the twisted strands at the positive point this gives the coevaluation
elbow and the twisted strands at the negative point.

## Main definitions

* `CobordismLow.Models.reflectPoints`, `CobordismLow.Models.reflect`: reflection in time.
-/

open Set Topology Filter
open scoped ContDiff

noncomputable section

namespace CobordismLow.Models

open FramedSurface

/-- The reflection of the time about `c / 2`. -/
def timeFlip (c : ℝ) : Retractable SurfaceSpace SurfaceSpace where
  toFun q := (q.1, (c - q.2.1, q.2.2))
  invFun q := (q.1, (c - q.2.1, q.2.2))
  source := univ
  target := univ
  isOpen_source := isOpen_univ
  isOpen_target := isOpen_univ
  contDiffOn_toFun := (contDiff_fst.prodMk
    ((contDiff_const.sub (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_snd))).contDiffOn
  contDiffOn_invFun := (contDiff_fst.prodMk
    ((contDiff_const.sub (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_snd))).contDiffOn
  map_source _ _ := trivial
  left_inv q _ := by simp

/-- Every set lies where the reflection of time is used. -/
theorem subset_source (c : ℝ) (s : Set SurfaceSpace) : s ⊆ (timeFlip c).source := fun _ _ ↦ trivial

/-- The differential of the reflection of time reverses the time component. -/
theorem fderiv_timeFlip (c : ℝ) (q w : SurfaceSpace) :
    fderiv ℝ (timeFlip c).toFun q w = (w.1, (-w.2.1, w.2.2)) := by
  have h : HasFDerivAt (timeFlip c).toFun
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × Ambient)).prod
        ((-(ContinuousLinearMap.fst ℝ ℝ Ambient).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × Ambient))).prod
          ((ContinuousLinearMap.snd ℝ ℝ Ambient).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × Ambient))))) q :=
    hasFDerivAt_fst.prodMk ((((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × Ambient) (p := q)).fst
      ).const_sub c).prodMk (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × Ambient) (p := q)).snd)
  rw [h.fderiv]
  rfl

/-- The framed points with the time components of their bases reversed. -/
def reflectPoints (X : FramedPoints) : FramedPoints where
  carrier := X.carrier
  frame x i := ((X.frame x i).1, -(X.frame x i).2)
  linearIndependent x hx := (X.linearIndependent x hx).map'
    ((LinearMap.fst ℝ ℝ ℝ).prod (-LinearMap.snd ℝ ℝ ℝ))
    (LinearMap.ker_eq_bot'.2 fun v hv ↦ by simpa [Prod.ext_iff] using hv)
  frame_eq_zero x hx := by
    funext i
    simp [X.frame_eq_zero x hx]

/-- Reflecting the positive point gives the negative one. -/
theorem reflectPoints_positive : reflectPoints FramedPoints.positive = FramedPoints.negative := by
  refine FramedPoints.ext rfl (funext fun x ↦ funext fun i ↦ ?_)
  by_cases h : x = 0
  · fin_cases i <;>
      simp [reflectPoints, FramedPoints.positive, FramedPoints.negative, FramedPoints.singleton, h]
  · simp [reflectPoints, FramedPoints.positive, FramedPoints.negative, FramedPoints.singleton, h]

/-- Reflecting the empty manifold gives the empty manifold. -/
theorem reflectPoints_empty : reflectPoints FramedPoints.empty = FramedPoints.empty := by
  refine FramedPoints.ext rfl (funext fun x ↦ funext fun i ↦ ?_)
  simp [reflectPoints, FramedPoints.empty]

/-- The reflection of a sheet is the sheet of the reflected points. -/
theorem map_sheet (X : FramedPoints) (c : ℝ) :
    X.sheet.map (timeFlip c) (subset_source _ _) = (reflectPoints X).sheet := by
  refine (eq_map (timeFlip c) (subset_source _ _) ?_ fun x hx ↦ ?_).symm
  · ext q
    exact ⟨fun h ↦ ⟨(timeFlip c).invFun q, h, by simp [timeFlip]⟩,
      by rintro ⟨p, hp, rfl⟩; exact hp⟩
  · funext i
    rw [fderiv_timeFlip]
    simp [FramedPoints.sheet, reflectPoints, timeFlip]

/-- A bordism run backwards in time. -/
def reflect {X Y : FramedPoints} (M : FramedBordism X Y) :
    FramedBordism (reflectPoints Y) (reflectPoints X) where
  length := M.length
  toSurface := M.toSurface.map (timeFlip M.length) (subset_source _ _)
  length_nonneg := M.length_nonneg
  isHeightInvariant a := by
    set G := timeFlip M.length
    have hg : ∀ q : SurfaceSpace, G.invFun (q - (a, ((0 : ℝ), (0 : Ambient)))) =
        (q.1 - a, (G.invFun q).2) := fun q ↦ by simp [G, timeFlip]
    have hmem : ∀ q : SurfaceSpace, q - (a, ((0 : ℝ), (0 : Ambient))) ∈
        (M.toSurface.map G (subset_source _ _)).carrier ↔
          q ∈ (M.toSurface.map G (subset_source _ _)).carrier := fun q ↦ by
      simp only [mem_map_iff, hg, ← M.isHeightInvariant.mem_iff]
      simp [G, timeFlip]
      exact fun _ ↦ by ext <;> simp
    refine FramedSurface.ext (Set.ext hmem) (funext fun q ↦ ?_)
    change (M.toSurface.map G (subset_source _ _)).frame (q - (a, ((0 : ℝ), (0 : Ambient)))) = _
    by_cases hq : q ∈ (M.toSurface.map G (subset_source _ _)).carrier
    · rw [frame_map_of_mem _ _ ((hmem q).2 hq), frame_map_of_mem _ _ hq]
      funext i
      rw [fderiv_timeFlip, fderiv_timeFlip, hg, ← M.isHeightInvariant.frame_eq]
    · rw [(M.toSurface.map G (subset_source _ _)).frame_eq_zero _ hq,
        (M.toSurface.map G (subset_source _ _)).frame_eq_zero _ (mt (hmem q).1 hq)]
  isCompact_slab := by
    convert M.isCompact_slab.image (f := (timeFlip M.length).toFun)
      (by unfold timeFlip; fun_prop) using 1
    ext q
    simp only [mem_inter_iff, mem_map_iff, mem_preimage, heightTime, mem_prod, mem_Icc,
      mem_singleton_iff, mem_image]
    constructor
    · rintro ⟨⟨-, hq⟩, h0, h1, h2⟩
      exact ⟨(timeFlip M.length).invFun q, ⟨hq, h0, by simp [timeFlip]; linarith,
        by simp [timeFlip]; linarith⟩, by simp [timeFlip]⟩
    · rintro ⟨p, ⟨hp, h0, h1, h2⟩, rfl⟩
      refine ⟨⟨by simp [timeFlip], by simpa [timeFlip] using hp⟩, h0, ?_, ?_⟩ <;>
        simp [timeFlip] <;> linarith
  exists_collar := by
    obtain ⟨δ, hδ, hX, hY⟩ := M.exists_collar
    refine ⟨δ, hδ, ?_, ?_⟩
    · rw [← map_sheet Y M.length]
      refine (hY.map _ (subset_source _ _) (subset_source _ _)).mono fun q hq ↦ ?_
      change M.length - δ < M.length - q.2.1
      linarith [show q.2.1 < δ from hq]
    · rw [← map_sheet X M.length]
      refine (hX.map _ (subset_source _ _) (subset_source _ _)).mono fun q hq ↦ ?_
      change M.length - q.2.1 < δ
      linarith [show M.length - δ < q.2.1 from hq]

end CobordismLow.Models
