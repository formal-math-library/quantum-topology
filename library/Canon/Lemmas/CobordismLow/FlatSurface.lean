import Canon.Lemmas.CobordismLow.Axis
import Canon.Lemmas.CobordismLow.Rotation
import Canon.Lemmas.CobordismLow.Submanifold
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Flat framed surfaces

Affine planes in the space of surfaces with framings that vary from point to point: the plane over
the origin of the positions with a framing turned by an angle, a vertical strip at one time, and
a plane lying over one point of heights and times. They serve as examples and counterexamples for
the framed bordisms.

## Main definitions

* `CobordismLow.Fixtures.flatSurface`: an affine plane with a framing.
* `CobordismLow.Fixtures.turnedPlane`: the plane over the origin with a turned framing.
* `CobordismLow.Fixtures.lineSurface`: the product of the line of heights with a line of positions.
* `CobordismLow.Fixtures.fibrePlane`: a plane of positions over one point of heights and times.
-/

open Set Topology Filter
open scoped ContDiff

noncomputable section

namespace CobordismLow.Fixtures

/-- The affine plane through `p` parametrised by `e`, with retraction `l`. -/
def flatSet (p : SurfaceSpace) (e : (Fin 2 → ℝ) →L[ℝ] SurfaceSpace)
    (l : SurfaceSpace →L[ℝ] (Fin 2 → ℝ)) : Set SurfaceSpace :=
  {q | e (l (q - p)) = q - p}

/-- The global chart of an affine plane. -/
def flatChart (p : SurfaceSpace) (e : (Fin 2 → ℝ) →L[ℝ] SurfaceSpace)
    (l : SurfaceSpace →L[ℝ] (Fin 2 → ℝ)) (h : ∀ x, l (e x) = x) :
    SubmanifoldChart 2 (flatSet p e l) where
  domain := univ
  source := univ
  param x := e x + p
  coord q := l (q - p)
  isOpen_domain := isOpen_univ
  isOpen_source := isOpen_univ
  contDiffOn_param := (e.contDiff.add contDiff_const).contDiffOn
  contDiffOn_coord := (l.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn
  param_mem x _ := ⟨by simp [flatSet, h], trivial⟩
  coord_mem _ _ := trivial
  coord_param x _ := by simp [h]
  param_coord q hq := by
    rw [show e (l (q - p)) = q - p from hq.1, sub_add_cancel]

/-- An affine plane framed by a smooth family of bases of its parameters. -/
def flatSurface (p : SurfaceSpace) (e : (Fin 2 → ℝ) →L[ℝ] SurfaceSpace)
    (l : SurfaceSpace →L[ℝ] (Fin 2 → ℝ)) (h : ∀ x, l (e x) = x)
    (A : SurfaceSpace → Fin 2 → Fin 2 → ℝ) (hA : ContDiff ℝ ∞ A)
    (hAi : ∀ q, LinearIndependent ℝ (A q)) : FramedSurface where
  carrier := flatSet p e l
  frame := (flatSet p e l).indicator fun q i ↦ e (A q i)
  isSubmanifold _ _ := ⟨flatChart p e l h, trivial⟩
  contDiffOn_frame := by
    refine (contDiff_pi.2 fun i ↦
      e.contDiff.comp ((contDiff_apply ℝ _ i).comp hA)).contDiffOn.congr ?_
    exact fun q hq ↦ indicator_of_mem hq _
  isTangentFrame q hq := by
    rw [indicator_of_mem hq]
    convert (flatChart p e l h).isTangentFrame_fderiv_param ⟨hq, trivial⟩ (hAi q) using 2 with i
    simp [flatChart, e.fderiv]
  frame_eq_zero _ hq := indicator_of_notMem hq _

/-- The points of a flat surface are those of its plane. -/
@[simp]
theorem mem_flatSurface {p e l h A hA hAi} {q : SurfaceSpace} :
    q ∈ (flatSurface p e l h A hA hAi).carrier ↔ e (l (q - p)) = q - p :=
  Iff.rfl

/-- On its plane a flat surface has the given framing. -/
theorem frame_flatSurface {p e l h A hA hAi} {q : SurfaceSpace}
    (hq : q ∈ (flatSurface p e l h A hA hAi).carrier) (i : Fin 2) :
    (flatSurface p e l h A hA hAi).frame q i = e (A q i) :=
  congrFun (indicator_of_mem (s := flatSet p e l) hq fun q i ↦ e (A q i)) i

/-- The coordinates height and time of the plane over the origin. -/
def planeCoord : SurfaceSpace →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi
    ![ContinuousLinearMap.fst ℝ ℝ (ℝ × Ambient),
      (ContinuousLinearMap.fst ℝ ℝ Ambient).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Ambient))]

/-- The inclusion of the plane of heights and times over the origin of the positions. -/
def planeMap : (Fin 2 → ℝ) →L[ℝ] SurfaceSpace :=
  (ContinuousLinearMap.proj 0).prod ((ContinuousLinearMap.proj 1).prod 0)

/-- The inclusion of the plane at given parameters. -/
@[simp]
theorem planeMap_apply (x : Fin 2 → ℝ) : planeMap x = (x 0, (x 1, 0)) := rfl

/-- The coordinates of a point in the plane of heights and times. -/
@[simp]
theorem planeCoord_apply (q : SurfaceSpace) : planeCoord q = ![q.1, q.2.1] := by
  ext i
  fin_cases i <;> rfl

/-- The plane over the origin of the positions, with the standard basis turned by the angle
`θ` of the height and the time. -/
def turnedPlane (θ : ℝ × ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) : FramedSurface :=
  flatSurface 0 planeMap planeCoord (fun x ↦ by ext i; fin_cases i <;> simp)
    (fun q ↦ rotation2 (θ (heightTime q)))
    (contDiff_rotation2.comp (hθ.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))))
    fun _ ↦ linearIndependent_rotation2 _

/-- The turned plane consists of the points over the origin of the positions. -/
@[simp]
theorem mem_turnedPlane {θ hθ} {q : SurfaceSpace} :
    q ∈ (turnedPlane θ hθ).carrier ↔ q.2.2 = 0 := by
  obtain ⟨s, t, u⟩ := q
  simp [turnedPlane, Prod.ext_iff, eq_comm]

/-- The first vector of the turned plane. -/
theorem frame_turnedPlane_zero {θ hθ} {q : SurfaceSpace} (hq : q.2.2 = 0) :
    (turnedPlane θ hθ).frame q 0 = (Real.cos (θ (q.1, q.2.1)), (Real.sin (θ (q.1, q.2.1)), 0)) :=
  (frame_flatSurface (mem_turnedPlane (hθ := hθ).2 hq) 0).trans (by simp [rotation2, heightTime])

/-- The second vector of the turned plane. -/
theorem frame_turnedPlane_one {θ hθ} {q : SurfaceSpace} (hq : q.2.2 = 0) :
    (turnedPlane θ hθ).frame q 1 =
      (-Real.sin (θ (q.1, q.2.1)), (Real.cos (θ (q.1, q.2.1)), 0)) :=
  (frame_flatSurface (mem_turnedPlane (hθ := hθ).2 hq) 1).trans (by simp [rotation2, heightTime])

/-- Two turned planes have the same framing where the angles are equal. -/
theorem frame_turnedPlane_congr {θ θ' : ℝ × ℝ → ℝ} {hθ hθ'} {q : SurfaceSpace}
    (h : θ (q.1, q.2.1) = θ' (q.1, q.2.1)) :
    (turnedPlane θ hθ).frame q = (turnedPlane θ' hθ').frame q := by
  by_cases hq : q.2.2 = 0
  · funext i
    fin_cases i
    · simp only [Fin.zero_eta]
      rw [frame_turnedPlane_zero hq, frame_turnedPlane_zero hq, h]
    · simp only [Fin.mk_one]
      rw [frame_turnedPlane_one hq, frame_turnedPlane_one hq, h]
  · rw [(turnedPlane θ hθ).frame_eq_zero _ fun h' ↦ hq (mem_turnedPlane.1 h'),
      (turnedPlane θ' hθ').frame_eq_zero _ fun h' ↦ hq (mem_turnedPlane.1 h')]

/-- A turned plane is compact over compact parts of the plane of heights and times. -/
theorem isCompact_turnedPlane_inter {θ : ℝ × ℝ → ℝ} {hθ} {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    IsCompact ((turnedPlane θ hθ).carrier ∩ heightTime ⁻¹' K) := by
  convert hK.image (continuous_fst.prodMk (continuous_snd.prodMk continuous_const) :
    Continuous fun x : ℝ × ℝ ↦ ((x.1, (x.2, 0)) : SurfaceSpace)) using 1
  ext ⟨a, b, u⟩
  simp [heightTime, eq_comm]
  aesop

/-- A smooth bump on the line, zero outside `(1, 3)` and equal to one at two. -/
def bump (t : ℝ) : ℝ := Real.smoothTransition (t - 1) * Real.smoothTransition (3 - t)

/-- The bump is smooth. -/
theorem contDiff_bump : ContDiff ℝ ∞ bump :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

/-- The bump vanishes outside `(1, 3)`. -/
theorem bump_eq_zero {t : ℝ} (h : t ≤ 1 ∨ 3 ≤ t) : bump t = 0 := by
  rcases h with h | h
  · simp [bump, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h)]
  · simp [bump, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h)]

/-- The bump is one at two. -/
theorem bump_two : bump 2 = 1 := by
  norm_num [bump, Real.smoothTransition.one]

/-- A smooth step on the line, zero up to zero and one from one on. -/
def step (s : ℝ) : ℝ := Real.smoothTransition s

/-- The angle of a framing turned up to `a` in a band of times, between the heights zero and
one. -/
def riseAngle (a : ℝ) (x : ℝ × ℝ) : ℝ := a * (step x.1 * bump x.2)

/-- The angle of a framing turned up to `a` in a square only. -/
def loopAngle (a : ℝ) (x : ℝ × ℝ) : ℝ := a * (bump x.1 * bump x.2)

/-- The rising angle is smooth. -/
theorem contDiff_riseAngle (a : ℝ) : ContDiff ℝ ∞ (riseAngle a) :=
  contDiff_const.mul ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
    (contDiff_bump.comp contDiff_snd))

/-- The angle in a square is smooth. -/
theorem contDiff_loopAngle (a : ℝ) : ContDiff ℝ ∞ (loopAngle a) :=
  contDiff_const.mul ((contDiff_bump.comp contDiff_fst).mul (contDiff_bump.comp contDiff_snd))

/-- The angle in a band of times is smooth. -/
theorem contDiff_bandAngle (a : ℝ) : ContDiff ℝ ∞ fun x : ℝ × ℝ ↦ a * bump x.2 :=
  contDiff_const.mul (contDiff_bump.comp contDiff_snd)

/-- The product of the line of heights with the first axis of positions at the time `c`, framed
by the height and that axis. -/
def lineSurface (c : ℝ) : FramedSurface :=
  flatSurface (0, (c, 0))
    ((ContinuousLinearMap.proj 0).prod
      ((0 : (Fin 2 → ℝ) →L[ℝ] ℝ).prod ((ContinuousLinearMap.proj 1).smulRight (axis 0))))
    (ContinuousLinearMap.pi
      ![ContinuousLinearMap.fst ℝ ℝ (ℝ × Ambient),
        ((axisCoord 0).comp (ContinuousLinearMap.snd ℝ ℝ Ambient)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × Ambient))])
    (fun x ↦ by ext i; fin_cases i <;> simp [axisCoord_axis])
    (fun _ ↦ rotation2 0) contDiff_const fun _ ↦ linearIndependent_rotation2 _

/-- The points of the line surface. -/
theorem mem_lineSurface {c : ℝ} {q : SurfaceSpace} :
    q ∈ (lineSurface c).carrier ↔ q.2.1 = c ∧ axisCoord 0 q.2.2 • axis 0 = q.2.2 := by
  obtain ⟨s, t, u⟩ := q
  simp [lineSurface, Prod.ext_iff, sub_eq_zero, eq_comm]

/-- The line surface does not change under a translation in height. -/
theorem isHeightInvariant_lineSurface (c : ℝ) : (lineSurface c).IsHeightInvariant := by
  intro a
  have h : ∀ q : SurfaceSpace, q - (a, ((0 : ℝ), (0 : Ambient))) ∈ (lineSurface c).carrier ↔
      q ∈ (lineSurface c).carrier := fun q ↦ by simp [mem_lineSurface]
  refine FramedSurface.ext (Set.ext h) (funext fun q ↦ ?_)
  change (lineSurface c).frame (q - (a, (0, 0))) = (lineSurface c).frame q
  by_cases hq : q ∈ (lineSurface c).carrier
  · funext i
    exact (frame_flatSurface ((h q).2 hq) i).trans (frame_flatSurface hq i).symm
  · rw [(lineSurface c).frame_eq_zero _ hq, (lineSurface c).frame_eq_zero _ fun h' ↦
        hq ((h q).1 h')]

/-- The plane of the first two axes of positions over the height zero and the time `c`, framed
by those axes, or with the second reversed. -/
def fibrePlane (c σ : ℝ) (hσ : σ ≠ 0) : FramedSurface :=
  flatSurface (0, (c, 0))
    ((0 : (Fin 2 → ℝ) →L[ℝ] ℝ).prod ((0 : (Fin 2 → ℝ) →L[ℝ] ℝ).prod
      ((ContinuousLinearMap.proj 0).smulRight (axis 0) +
        (ContinuousLinearMap.proj 1).smulRight (axis 1))))
    (ContinuousLinearMap.pi
      ![((axisCoord 0).comp (ContinuousLinearMap.snd ℝ ℝ Ambient)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × Ambient)),
        ((axisCoord 1).comp (ContinuousLinearMap.snd ℝ ℝ Ambient)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × Ambient))])
    (fun x ↦ by ext i; fin_cases i <;> simp [axisCoord_axis])
    (fun _ ↦ ![![1, 0], ![0, σ]]) contDiff_const
    fun _ ↦ LinearIndependent.pair_iff.2 fun a b h ↦ by
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp at h0 h1
      exact ⟨h0, h1.resolve_right hσ⟩

end CobordismLow.Fixtures
