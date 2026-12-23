/-
Maps of the solid torus given by periodic maps of the solid cylinder.
-/
import Canon.Lemmas.ComplementaryLemmas.HopfExterior.SolidTorus
import Canon.Lemmas.Triangulation.TriangulatedCircle

/-!
# Maps of the solid torus given by periodic maps

A smooth map of `ℝ × ℂ` with period `2π` in the first variable gives a smooth map of the solid
torus, whose differential is the differential of the periodic map.

## Main definitions and results

* `ComplementaryLemmas.HopfExterior.wrap`: the map of the solid torus.
* `ComplementaryLemmas.HopfExterior.wrap_angle`: its values.
* `ComplementaryLemmas.HopfExterior.contMDiff_wrap`, `ComplementaryLemmas.HopfExterior.mfderiv_wrap`: it is
  smooth, and its differential.
-/

open Set Metric Topology Manifold.FlatTorus Function
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas.HopfExterior

/-- An angle of a point of the circle `ℝ / ℤ`, in turns: the coordinate of the preferred chart at
this point. -/
def liftAngle (q : Manifold.FlatTorus 1) : ℝ := extChartAt (𝓡 1) q q 0

/-- The point with the chosen angle. -/
theorem angle_liftAngle (q : Manifold.FlatTorus 1) : angle (liftAngle q) = q :=
  (angle_apply_zero _).trans (proj_extChartAt q (mem_extChartAt_source q))

variable {W : Type*}

/-- The map of the solid torus given by a map of the solid cylinder with period `2π`. -/
def wrap (F : ℝ × ℂ → W) (x : SolidTorus) : W := F (2 * Real.pi * liftAngle x.1, x.2)

/-- A map with period `2π` has the same values at points whose angles differ by full turns. -/
theorem periodic_eq {F : ℝ × ℂ → W} (hF : ∀ t w, F (t + 2 * Real.pi, w) = F (t, w)) {s t : ℝ}
    (h : angle s = angle t) (w : ℂ) : F (2 * Real.pi * s, w) = F (2 * Real.pi * t, w) := by
  obtain ⟨n, hn⟩ := angle_eq_angle_iff.1 h
  have hp : Periodic (fun t => F (t, w)) (2 * Real.pi) := fun t => hF t w
  have h1 := hp.int_mul n (2 * Real.pi * s)
  have h2 : 2 * Real.pi * s + n * (2 * Real.pi) = 2 * Real.pi * t := by rw [← hn]; ring
  simp only [h2] at h1
  exact h1.symm

/-- The value of the map at the point with the angle `θ`. -/
theorem wrap_angle {F : ℝ × ℂ → W} (hF : ∀ t w, F (t + 2 * Real.pi, w) = F (t, w)) (θ : ℝ)
    (d : Disc) : wrap F (angle θ, d) = F (2 * Real.pi * θ, d) :=
  periodic_eq hF (angle_liftAngle _) _

/-- The solid torus near a point as a part of the solid cylinder. -/
def unwrapAt (q : Manifold.FlatTorus 1) (x : SolidTorus) : ℝ × ℂ :=
  (2 * Real.pi * extChartAt (𝓡 1) q x.1 0, x.2)

/-- Near a point of the solid torus the map is the periodic map in the coordinates of the solid
cylinder. -/
theorem wrap_eventuallyEq {F : ℝ × ℂ → W} (hF : ∀ t w, F (t + 2 * Real.pi, w) = F (t, w))
    (x : SolidTorus) : wrap F =ᶠ[𝓝 x] F ∘ unwrapAt x.1 := by
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
    (extChartAt_source_mem_nhds (I := 𝓡 1) x.1)] with y hy
  refine periodic_eq hF ((angle_liftAngle _).trans ?_) _
  exact ((angle_apply_zero _).trans (proj_extChartAt x.1 hy)).symm

/-- The coordinates of the solid cylinder are smooth near the point. -/
theorem contMDiffAt_unwrapAt (x : SolidTorus) :
    ContMDiffAt solidModel (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞ (unwrapAt x.1) x := by
  have h1 : ContMDiffAt solidModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞
      (fun y : SolidTorus => extChartAt (𝓡 1) x.1 y.1) x :=
    (contMDiffAt_extChartAt (x := x.1)).comp x contMDiffAt_fst
  have h2 : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 1) => 2 * Real.pi * v 0 := by fun_prop
  exact (h2.contMDiff.contMDiffAt.comp x h1).prodMk
    (contMDiff_coe_disc.contMDiffAt.comp x contMDiffAt_snd)

/-- The differential of the coordinates of the solid cylinder. -/
theorem mfderiv_unwrapAt (x : SolidTorus) (v : TangentSpace solidModel x) :
    mfderiv solidModel (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (unwrapAt x.1) x v =
      ((2 * Real.pi * (v.1 : EuclideanSpace ℝ (Fin 1)) 0, v.2) : ℝ × ℂ) := by
  have h0 : HasMFDerivAt (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) (extChartAt (𝓡 1) x.1) x.1
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) := by
    have h := (mdifferentiableAt_extChartAt (I := 𝓡 1) (mem_chart_source _ x.1)).hasMFDerivAt
    rwa [mfderiv_extChartAt_self] at h
  let A : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := (2 * Real.pi) • EuclideanSpace.proj (0 : Fin 1)
  have h1 := (A.hasFDerivAt (x := extChartAt (𝓡 1) x.1 x.1)).hasMFDerivAt.comp x
    (h0.comp x (hasMFDerivAt_fst (I := 𝓡 1) (I' := discModel) x))
  have h2 := (hasMFDerivAt_coe_disc x.2).comp x (hasMFDerivAt_snd (I := 𝓡 1) (I' := discModel) x)
  exact congrArg (fun L => L v) (h1.prodMk h2).mfderiv

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace W] [ChartedSpace H W]

/-- The map of the solid torus given by a smooth periodic map is smooth. -/
theorem contMDiff_wrap {F : ℝ × ℂ → W} (hF : ∀ t w, F (t + 2 * Real.pi, w) = F (t, w))
    (hs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) I ∞ F) : ContMDiff solidModel I ∞ (wrap F) := fun x =>
  (hs.contMDiffAt.comp x (contMDiffAt_unwrapAt x)).congr_of_eventuallyEq (wrap_eventuallyEq hF x)

/-- The differential of the map of the solid torus given by a smooth periodic map. -/
theorem mfderiv_wrap {F : ℝ × ℂ → W} (hF : ∀ t w, F (t + 2 * Real.pi, w) = F (t, w))
    (hs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) I ∞ F) (x : SolidTorus)
    (v : TangentSpace solidModel x) :
    mfderiv solidModel I (wrap F) x v =
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) I F (2 * Real.pi * liftAngle x.1, x.2)
        ((2 * Real.pi * (v.1 : EuclideanSpace ℝ (Fin 1)) 0, v.2) : ℝ × ℂ) := by
  have h := mfderiv_comp x ((hs.mdifferentiable (by simp)) (unwrapAt x.1 x))
    ((contMDiffAt_unwrapAt x).mdifferentiableAt (by simp))
  have h1 := congrArg (fun L => L v) ((wrap_eventuallyEq hF x).mfderiv_eq.trans h)
  exact h1.trans (congrArg (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) I F (unwrapAt x.1 x))
    (mfderiv_unwrapAt x v))

end ComplementaryLemmas.HopfExterior
