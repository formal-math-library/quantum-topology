/-
A connection on the three-sphere, filled in the four-ball, with a given Chern–Simons class.
-/
import Canon.Geometry.Manifold.ChernSimons.Functional.Witnesses.ClosedBall
import Canon.Lemmas.ChernSimons.Filling
import Canon.Lemmas.ChernSimons.FormUnique.Period
import Canon.Lemmas.ChernSimons.FormUnique.TorusExtension
import Canon.Lemmas.Gauge.ConnectionPullback
import Canon.Lemmas.Gauge.TrivialisedProduct
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Fillings in the four-ball

A loop in a Lie group with the velocity `v` defines on `ℝ⁴` the connection `-(x₀ dx₁ + x₂ dx₃) v` of
the product bundle.  Along a map `f` into `ℝ⁴` it gives a connection of the product bundle, and for
the ball of radius `r` one which fills that of the sphere.

## Main definitions

* `ChernSimons.FormUnique.Loop.formAlong`: the connection along a map.
* `ChernSimons.FormUnique.Loop.ballFilling`: the filling.

## Main results

* `ChernSimons.FormUnique.Loop.characteristicNumber_ballFilling`: its characteristic number.
-/

open Manifold MeasureTheory MulOpposite
open CircleLevel.TorusBundle (Space)
open scoped Manifold ContDiff Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace ChernSimons.FormUnique.Loop

open TrivialisedFields

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [IsTopologicalGroup G] (σ : Loop I G)
  {EM HM : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  (IM : ModelWithCorners ℝ EM HM) {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  {f : M → Space}

/-- The map of the product bundle to the bundle of the loop over a map. -/
def bundleMap (f : M → Space) (q : (product G M).E) : σ.Total :=
  σ.toTotal (f q.1, q.2)

/-- The map of the bundles is smooth. -/
theorem contMDiff_bundleMap (hf : ContMDiff IM (𝓡 4) ∞ f) :
    ContMDiff (IM.prod I) (model I) ∞ (σ.bundleMap f) :=
  σ.isLocalDiffeomorph_toTotal.contMDiff.comp ((hf.comp contMDiff_fst).prodMk contMDiff_snd)

/-- The connection of the loop along a map. -/
def formAlong (f : M → Space) (q : (product G M).E) :
    TangentSpace (IM.prod I) q →L[ℝ] GroupLieAlgebra I G :=
  σ.connection (σ.bundleMap f q) ∘L mfderiv (IM.prod I) (model I) (σ.bundleMap f) q

variable [IsManifold IM ∞ M]

/-- The connection along a smooth map is one. -/
theorem isConnection_formAlong (hf : ContMDiff IM (𝓡 4) ∞ f) :
    (product G M).IsConnection I (IM.prod I) (isSmooth_product I G IM) (σ.formAlong IM f) :=
  PrincipalBundle.isConnection_comp_mfderiv (Q := σ.bundle) (isSmooth_product I G IM)
    (σ.contMDiff_bundleMap IM hf) (fun _ _ => rfl) σ.isConnection

/-- The unit sphere of `ℝ⁴`. -/
abbrev Sphere : Type := Metric.sphere (0 : Space) 1

/-- The sphere of radius `r`. -/
def sphereMap (r : ℝ) (x : Sphere) : Space := r • (x : Space)

/-- The ball of radius `r`. -/
def ballMap (r : ℝ) (x : ClosedBall 4) : Space := r • x.val

/-- The ball of radius `r` is smooth. -/
theorem contMDiff_ballMap (r : ℝ) : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ (ballMap r) :=
  (contDiff_const_smul r).contMDiff.comp ClosedBall.contMDiff_val

/-- The sphere of radius `r` is smooth. -/
theorem contMDiff_sphereMap (r : ℝ) : ContMDiff (𝓡 3) (𝓡 4) ∞ (sphereMap r) :=
  (contMDiff_ballMap r).comp (ClosedBall.contMDiff_sphereInclusion 3)

/-- The connection of the sphere of radius `r`. -/
def sphereConnection (r : ℝ) :
    (product G Sphere).connections I ((𝓡 3).prod I) (isSmooth_product I G (𝓡 3)) :=
  ⟨σ.formAlong (𝓡 3) (sphereMap r), σ.isConnection_formAlong (𝓡 3) (contMDiff_sphereMap r)⟩

/-- The connection of the ball of radius `r` fills that of the sphere. -/
def ballFilling (r : ℝ) :
    PrincipalBundle.BoundingExtension.{0, 0} I (sphereOrientation 3) (σ.sphereConnection r) where
  X := ClosedBall 4
  orientation := ClosedBall.orientation 4
  incl := ClosedBall.sphereInclusion 3
  contMDiff_incl := ClosedBall.contMDiff_sphereInclusion 3
  isBoundary := ClosedBall.isBoundary_sphereInclusion 3
  bundle := product G (ClosedBall 4)
  isSmooth := isSmooth_product I G (𝓡∂ 4)
  lift q := (ClosedBall.sphereInclusion 3 q.1, q.2)
  contMDiff_lift := ((ClosedBall.contMDiff_sphereInclusion 3).comp contMDiff_fst).prodMk
    contMDiff_snd
  proj_lift _ := rfl
  lift_smul _ _ := rfl
  connection := ⟨σ.formAlong (𝓡∂ 4) (ballMap r),
    σ.isConnection_formAlong (𝓡∂ 4) (contMDiff_ballMap r)⟩
  connection_lift p w := congrArg (σ.connection _) (mfderiv_comp_apply p
    ((σ.contMDiff_bundleMap (𝓡∂ 4) (contMDiff_ballMap r)).mdifferentiableAt (by simp))
    ((((ClosedBall.contMDiff_sphereInclusion 3).comp contMDiff_fst).prodMk
      contMDiff_snd).mdifferentiableAt (by simp)) w).symm

open CurvatureSquare

variable [FiniteDimensional ℝ E] {κ : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}

/-- The square of the curvature of the connection along a map. -/
theorem curvatureSquareForm_formAlong {H₄ : Type} [TopologicalSpace H₄]
    {J : ModelWithCorners ℝ Space H₄} {X : Type} [TopologicalSpace X] [ChartedSpace H₄ X]
    [IsManifold J ∞ X] (hs : κ.IsSymm)
    (hκ : ∀ (g : G) (a b : GroupLieAlgebra I G),
      κ (LieGroup.adjoint I G g a) (LieGroup.adjoint I G g b) = κ a b)
    {f : X → Space} (hf : ContMDiff J (𝓡 4) ∞ f) :
    (product G X).curvatureSquareForm I J (J.prod I) κ (hP := isSmooth_product I G J)
        ⟨σ.formAlong J f, σ.isConnection_formAlong J hf⟩ =
      pullback J (𝓡 4) f (LieGroup.invariantForms.chernWeilForm I (𝓡 4) (p := 2)
        (invariantForm κ hs hκ) (lineForm σ)) := by
  have ht : ContMDiff J (J.prod I) ∞ fun x : X => ((x, 1) : (product G X).E) :=
    contMDiff_id.prodMk contMDiff_const
  have hd : ∀ p, _ := fun p =>
    LieGroup.differentiableWithinAt_formInChart σ.isConnection.contMDiff p
  have h1 := LieGroup.chernWeilForm_comp_mfderiv (σ.contMDiff_bundleMap J hf) (p := 2)
    (invariantForm κ hs hκ) hd
  have h2 := LieGroup.chernWeilForm_comp_mfderiv σ.contMDiff_section (p := 2)
    (invariantForm κ hs hκ) hd
  rw [show (fun x => σ.connection (σ.toTotal (x, 1)) ∘L mfderiv (𝓡 4) (model I)
    (fun y : Space => σ.toTotal (y, 1)) x) = lineForm σ from funext fun x =>
      ContinuousLinearMap.ext fun w => (σ.connection_section x w).trans (lineForm_apply σ x w).symm]
    at h2
  rw [PrincipalBundle.curvatureSquareForm_eq_pullback hs hκ _ ht fun _ => rfl, h2]
  refine (congrArg (pullback J (J.prod I) _) h1).trans ?_
  rw [← pullback_comp ((σ.contMDiff_bundleMap J hf).mdifferentiable (by simp))
    (ht.mdifferentiable (by simp)), ← pullback_comp (σ.contMDiff_section.mdifferentiable (by simp))
    (hf.mdifferentiable (by simp))]
  rfl

/-- The volume of the four-ball. -/
theorem volume_ball_four : volume.real (Metric.ball (0 : Space) 1) = π ^ 2 / 2 := by
  rw [Measure.real, InnerProductSpace.volume_ball_of_dim_even (k := 2) (by simp)]
  simp [show 0 ≤ π ^ 2 / 2 by positivity]

/-- **The characteristic number of the filling.** -/
theorem characteristicNumber_ballFilling (hs : κ.IsSymm)
    (hκ : ∀ (g : G) (a b : GroupLieAlgebra I G),
      κ (LieGroup.adjoint I G g a) (LieGroup.adjoint I G g b) = κ a b) (r : ℝ) :
    PrincipalBundle.characteristicNumber (𝓡∂ 4) (σ.ballFilling r).orientation
      ((σ.ballFilling r).bundle.curvatureSquareForm I (𝓡∂ 4) ((𝓡∂ 4).prod I) κ
        (σ.ballFilling r).connection) = r ^ 4 * κ σ.velocity σ.velocity / 8 := by
  have h := σ.curvatureSquareForm_formAlong hs hκ (contMDiff_ballMap r)
  let W := LieGroup.invariantForms.chernWeilForm I (𝓡 4) (p := 2) (invariantForm κ hs hκ)
    (lineForm σ)
  let c : Space [⋀^Fin 4]→L[ℝ] ℝ := r ^ 4 • W 0
  have hW : ∀ (y : Space) (v : Fin 4 → Space), W y v = κ σ.velocity σ.velocity *
      (2 * (Matrix.of fun i j => v j i).det) :=
    chernWeilForm_lineForm σ (invariantForm κ hs hκ)
  have hc : pullback (𝓡∂ 4) (𝓡 4) (ballMap r) W =
      pullback (𝓡∂ 4) (𝓡 4) ClosedBall.val fun _ => c := by
    refine funext fun x => ContinuousAlternatingMap.ext fun v => ?_
    let D : Fin 4 → Space := fun i => mfderiv (𝓡∂ 4) (𝓡 4) ClosedBall.val x (v i)
    let L : Space →L[ℝ] Space := r • .id ℝ Space
    have hd : (fun i => mfderiv (𝓡∂ 4) (𝓡 4) (ballMap r) x (v i)) = fun i => r • D i :=
      funext fun i => (mfderiv_comp_apply (g := L) x L.mdifferentiableAt
        (ClosedBall.contMDiff_val.mdifferentiableAt (by simp)) (v i)).trans
          (congrArg (fun A : Space →L[ℝ] Space => A (D i)) L.mfderiv_eq)
    refine (pullback_apply _ _ _ _).trans (Eq.trans ?_ (pullback_apply _ _ _ _).symm)
    refine (congrArg (W (ballMap r x)) hd).trans ((hW _ _).trans ?_)
    refine Eq.trans ?_ (congrArg (r ^ 4 * ·) (hW 0 D)).symm
    have hdet : (Matrix.of fun i j => (r • D j) i) = r • Matrix.of fun i j => D j i := rfl
    rw [hdet, Matrix.det_smul]
    simp
    ring
  have hstd : c (fun i => EuclideanSpace.single i 1) = r ^ 4 * (κ σ.velocity σ.velocity * 2) := by
    show r ^ 4 * W 0 _ = _
    rw [hW, show (Matrix.of fun i j => (EuclideanSpace.single j (1 : ℝ) : Space) i) = 1 from
      Matrix.ext fun i j => by simp [Matrix.one_apply], Matrix.det_one, mul_one]
  have h2 := ClosedBall.integral_pullback_const (n := 3) c
  rw [PrincipalBundle.characteristicNumber]
  refine (congrArg (fun η => Manifold.integral (𝓡∂ 4) (ClosedBall.orientation 4) η / (8 * π ^ 2))
    (h.trans hc)).trans ((congrArg (· / (8 * π ^ 2)) h2).trans ?_)
  rw [hstd, volume_ball_four]
  field_simp

end ChernSimons.FormUnique.Loop
