/-
The based loops in the exterior of a bottom-top tangle, after Cheptea–Habiro–Massuyeau, A
functorial LMO invariant for Lagrangian cobordisms, §2.3.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Path

/-!
# Meridians and longitudes of bottom-top tangles

Loops in the exterior of a bottom-top tangle, based at the middle of the front edge of the face
on which the component ends.  The longitude follows the parallel and comes back along the face in
front of the tangle; the meridian turns once, positively, around the final point.

## Main definitions

* `FiniteTypeFoundations.BottomTopTangle.basePoint`: the base point of a face.
* `FiniteTypeFoundations.BottomTopTangle.longitude`: the longitude of a component.
* `FiniteTypeFoundations.BottomTopTangle.meridian`: the meridian of a component.
-/

open Set TopManifold
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

theorem coe_facePoint (top : Bool) {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    (facePoint top x y : Space) = !₂[x, y, faceHeight top] := by
  refine PiLp.ext fun i => ?_
  cases top <;> fin_cases i <;>
    simp [facePoint, squarePoint, modelTop, modelBottom, vertical, faceHeight,
      projIcc_of_mem _ hx, projIcc_of_mem _ hy]

/-- The depth of a point of a face. -/
theorem facePoint_apply_one (top : Bool) (x : ℝ) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    (facePoint top x y : Space) 1 = y := by
  cases top <;> simp [facePoint, squarePoint, modelTop, modelBottom, vertical, projIcc_of_mem _ hy]

/-- The height of a point of a face. -/
theorem facePoint_apply_two (top : Bool) (x y : ℝ) :
    (facePoint top x y : Space) 2 = faceHeight top := by
  cases top <;> simp [facePoint, squarePoint, modelTop, modelBottom, vertical, faceHeight]

namespace BottomTopTangle

variable {g f : ℕ} (T : BottomTopTangle g f)

/-- A point of a cylinder of disc modulus at least `1` lies in the exterior. -/
theorem tube_mem_exterior (a : ArcIndex g f) (p : TubeDomain) (hp : 1 ≤ ‖(p.2 : ℂ)‖) :
    T.tube a p ∈ T.exterior := by
  simp only [exterior, openTube, mem_compl_iff, mem_iUnion, mem_image]
  rintro ⟨a', p', hp', h⟩
  obtain ⟨-, rfl⟩ := Prod.mk.inj (T.isEmbedding_tube.injective (a₁ := (a', p')) (a₂ := (a, p)) h)
  exact absurd hp (not_le.2 hp')

/-- A point of a face in front of the feet lies in the exterior. -/
theorem param_mem_exterior (top : Bool) {x y : ℝ} (hy : -1 ≤ y) (hya : y ≤ -(1 / 12)) :
    T.param (facePoint top x y) ∈ T.exterior := by
  simp only [exterior, openTube, mem_compl_iff, mem_iUnion, mem_image]
  rintro ⟨a', ⟨t, w⟩, hw, h⟩
  have hw1 : ‖(w : ℂ)‖ < 1 := hw
  have hmem : T.tube a' (t, w) ∈ manifoldBoundary 3 T.carrier := by
    rw [h, ← T.range_param]; exact mem_range_self _
  have key : ∀ e, T.param (endPoint a' e w) = T.param (facePoint top x y) → False := by
    intro e he
    have h2 := congrArg (fun q : modelSurface 0 0 => (q : Space) 1)
      (T.isEmbedding_param.injective he)
    have hr := abs_lt.1 ((Complex.abs_re_le_norm (w : ℂ)).trans_lt hw1)
    have hm : -((w : ℂ).re / 12) ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
    simp only [endPoint, facePoint_apply_one _ _ hm,
      facePoint_apply_one _ _ (⟨hy, by linarith⟩ : y ∈ Icc (-1 : ℝ) 1)] at h2
    linarith
  by_cases h0 : t = 0
  · subst h0; exact key false (by rw [← T.tube_zero, h])
  by_cases h1 : t = 1
  · subst h1; exact key true (by rw [← T.tube_one, h])
  exact T.tube_notMem a' t w h0 h1 hmem

/-- The base point of the face of the component `a`: the middle of its front edge. -/
def basePoint (a : ArcIndex g f) : T.exterior :=
  ⟨T.param (facePoint (ArcIndex.isTop a) 0 (-1)),
    T.param_mem_exterior _ le_rfl (by norm_num)⟩

/-- The point in front of an end of the component `a` from which its parallel starts. -/
def endFront (a : ArcIndex g f) (atEnd : Bool) : T.exterior :=
  ⟨T.param (facePoint (ArcIndex.isTop a) (a.endX atEnd) (-(1 / 12))),
    T.param_mem_exterior _ (by norm_num) le_rfl⟩

theorem endPoint_one (a : ArcIndex g f) (atEnd : Bool) :
    endPoint a atEnd 1 = facePoint (ArcIndex.isTop a) (a.endX atEnd) (-(1 / 12)) := by
  simp [endPoint]

/-- The straight path on the face from the base point to the front of an end. -/
def approach (a : ArcIndex g f) (atEnd : Bool) : Path (T.basePoint a) (T.endFront a atEnd) where
  toFun t :=
    ⟨T.param (facePoint (ArcIndex.isTop a) ((t : ℝ) * a.endX atEnd)
        (-1 + (t : ℝ) * (11 / 12))),
      T.param_mem_exterior _ (by linarith [t.2.1]) (by linarith [t.2.2])⟩
  continuous_toFun := by
    refine (T.param.continuous.comp ?_).subtype_mk _
    exact (continuous_facePoint (ArcIndex.isTop a)).comp (by fun_prop :
      Continuous fun t : I => ((t : ℝ) * a.endX atEnd, -1 + (t : ℝ) * (11 / 12)))
  source' := by simp [basePoint]
  target' := by simp [endFront]; norm_num

/-- The parallel of the component `a`. -/
def parallel (a : ArcIndex g f) : Path (T.endFront a false) (T.endFront a true) where
  toFun t := ⟨T.tube a (TubeDomain.of t 1), T.tube_mem_exterior a _ (by simp [TubeDomain.of])⟩
  continuous_toFun := by
    refine ((T.tube a).continuous.comp ?_).subtype_mk _
    exact Continuous.prodMk continuous_id continuous_const
  source' := by
    apply Subtype.ext
    simp only [TubeDomain.of, endFront]
    rw [T.tube_zero, endPoint_one]
  target' := by
    apply Subtype.ext
    simp only [TubeDomain.of, endFront]
    rw [T.tube_one, endPoint_one]

/-- The circle around the final point of the component `a`, in the positive sense. -/
def endCircle (a : ArcIndex g f) : Path (T.endFront a true) (T.endFront a true) where
  toFun t := ⟨T.tube a (TubeDomain.of 1 (Circle.exp (2 * Real.pi * t))
      (by rw [Circle.norm_coe]; norm_num)),
    T.tube_mem_exterior a _ (Circle.norm_coe _).ge⟩
  continuous_toFun := by
    refine ((T.tube a).continuous.comp ?_).subtype_mk _
    exact Continuous.prodMk continuous_const (Continuous.subtype_mk (by fun_prop) _)
  source' := by
    apply Subtype.ext
    simp only [TubeDomain.of, endFront]
    rw [T.tube_one]
    simp [endPoint_one]
  target' := by
    apply Subtype.ext
    simp only [TubeDomain.of, endFront]
    rw [T.tube_one]
    simp [endPoint_one]

/-- The **oriented longitude** of the component `a`, based on its face: to the front of the
initial point, along the parallel, and back from the front of the final point.

See more: chm-functorial-lmo-invariant p.13
Convention: it closes the parallel along the face in front of the end points, homologous there to the small arc in the `x` direction of the source. -/
def longitude (a : ArcIndex g f) : Path (T.basePoint a) (T.basePoint a) :=
  ((T.approach a false).trans (T.parallel a)).trans (T.approach a true).symm

/-- The **oriented meridian** of the component `a`, based on its face: to the front of the final
point, once around it in the sense linking the component positively, and back.

See more: chm-functorial-lmo-invariant p.13 -/
def meridian (a : ArcIndex g f) : Path (T.basePoint a) (T.basePoint a) :=
  ((T.approach a true).trans (T.endCircle a)).trans (T.approach a true).symm

end BottomTopTangle

end FiniteTypeFoundations
