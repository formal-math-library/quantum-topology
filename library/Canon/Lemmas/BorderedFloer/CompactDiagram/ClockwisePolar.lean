/-
Clockwise polar coordinates of the plane.
-/
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.SphereCone
import Canon.Lemmas.PlanarDomain.Orientation
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Clockwise polar coordinates

The punctured plane is a half-infinite cylinder by its polar coordinates.  With the angle taken
clockwise these preserve the orientation that is opposite to that of the cylinder.

## Main definitions

* `BorderedFloer.clockPoint`: the point with given coordinates.
* `BorderedFloer.clockPolar`: the coordinates of a point.

## Main results

* `BorderedFloer.isLocalDiffeomorphAt_clockPolar`, `BorderedFloer.preservesAt_clockPolar`.
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace BorderedFloer

/-- The point of the plane with given distance and clockwise angle. -/
def clockPoint (p : EuclideanHalfSpace 1 × Circle) : ℂ :=
  (halfLineCoord p.1 : ℂ) * (p.2⁻¹ : Circle)

/-- The distance and the clockwise angle of a point of the plane. -/
def clockPolar (u : ℂ) : EuclideanHalfSpace 1 × Circle :=
  (halfLineMk ‖u‖, (Circle.exp u.arg)⁻¹)

/-- A point is recovered from its coordinates. -/
theorem clockPoint_clockPolar (u : ℂ) : clockPoint (clockPolar u) = u := by
  rw [clockPoint, clockPolar, inv_inv, halfLineCoord_mk_of_nonneg (norm_nonneg u), Circle.coe_exp,
    Complex.norm_mul_exp_arg_mul_I]

/-- The distance of a point from zero is its first coordinate. -/
theorem norm_clockPoint (p : EuclideanHalfSpace 1 × Circle) :
    ‖clockPoint p‖ = halfLineCoord p.1 := by
  rw [clockPoint, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (halfLineCoord_nonneg _)]

/-- At positive distance the coordinates are recovered from the point. -/
theorem clockPolar_clockPoint {p : EuclideanHalfSpace 1 × Circle} (hp : 0 < halfLineCoord p.1) :
    clockPolar (clockPoint p) = p := by
  refine Prod.ext ?_ ?_
  · rw [clockPolar, norm_clockPoint, halfLineMk_coord]
  · show (Circle.exp (clockPoint p).arg)⁻¹ = p.2
    rw [clockPoint, Complex.arg_real_mul _ hp, Circle.exp_arg, inv_inv]

/-- The point depends smoothly on the coordinates. -/
theorem contMDiff_clockPoint :
    ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ clockPoint := by
  have h1 : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      fun p : EuclideanHalfSpace 1 × Circle => (halfLineCoord p.1 : ℂ) :=
    Complex.ofRealCLM.contDiff.contMDiff.comp (contMDiff_halfLineCoord.comp contMDiff_fst)
  have h2 : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞
      fun p : EuclideanHalfSpace 1 × Circle => ((p.2⁻¹ : Circle) : ℂ) :=
    PlanarDomain.contMDiff_coe_circle.comp ((contMDiff_inv (𝓡 1) ∞).comp contMDiff_snd)
  exact (contDiff_mul (𝔸 := ℂ) (𝕜 := ℝ)).contMDiff.comp (h1.prodMk_space h2)

/-- Away from zero the coordinates depend smoothly on the point. -/
theorem contMDiffOn_clockPolar :
    ContMDiffOn 𝓘(ℝ, ℂ) ((𝓡∂ 1).prod (𝓡 1)) ∞ clockPolar {0}ᶜ := by
  refine ContMDiffOn.prodMk ?_ ?_
  · rw [contMDiffOn_iff_halfLineCoord_comp]
    refine ContMDiffOn.congr (f := fun u : ℂ => ‖u‖) (fun u hu =>
      (contDiffAt_norm ℝ hu).contMDiffAt.contMDiffWithinAt) fun u _ => ?_
    exact halfLineCoord_mk_of_nonneg (norm_nonneg u)
  · have := finrank_real_complex_fact'
    have h1 : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 1) ∞ (fun u : ℂ => Circle.exp u.arg) {0}ᶜ := by
      refine (SphereCone.contMDiffOn_radial (E := ℂ) (n := 1) ⟨1, by simp⟩).congr fun u hu => ?_
      refine Circle.ext ?_
      refine Eq.trans ?_ (SphereCone.coe_radial _ hu).symm
      rw [Circle.coe_exp, Complex.real_smul, Complex.ofReal_inv, eq_inv_mul_iff_mul_eq₀
        (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hu)), Complex.norm_mul_exp_arg_mul_I]
    exact (contMDiff_inv (𝓡 1) ∞).comp_contMDiffOn h1

/-- Clockwise polar coordinates are a local diffeomorphism of the punctured plane. -/
theorem isLocalDiffeomorphAt_clockPolar {u : ℂ} (hu : u ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) ((𝓡∂ 1).prod (𝓡 1)) ∞ clockPolar u := by
  refine ⟨⟨⟨clockPolar, clockPoint, {0}ᶜ, {p | 0 < halfLineCoord p.1}, fun v hv => ?_,
    fun p hp => ?_, fun v _ => clockPoint_clockPolar v, fun p hp => clockPolar_clockPoint hp⟩,
    isOpen_compl_singleton, ?_, contMDiffOn_clockPolar, contMDiff_clockPoint.contMDiffOn⟩, hu,
    fun v _ => rfl⟩
  · show 0 < halfLineCoord (halfLineMk ‖v‖)
    rw [halfLineCoord_mk_of_nonneg (norm_nonneg v)]
    exact norm_pos_iff.2 hv
  · show clockPoint p ≠ 0
    rw [← norm_pos_iff, norm_clockPoint]
    exact hp
  · exact isOpen_lt continuous_const (continuous_halfLineCoord.comp continuous_fst)

/-- Clockwise polar coordinates reverse the orientation of the cylinder. -/
theorem preservesAt_clockPolar {u : ℂ} (hu : u ≠ 0) :
    PlanarDomain.planeOrientation.PreservesAt
      (-(BordismB.halfLine.prod Surface.circleOrientation)) clockPolar u := by
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective (clockPolar u).2
  set s := (clockPolar u).1
  have hs : 0 < halfLineCoord s := by
    show 0 < halfLineCoord (halfLineMk ‖u‖)
    rw [halfLineCoord_mk_of_nonneg (norm_nonneg u)]
    exact norm_pos_iff.2 hu
  have hq : clockPolar u = (s, Circle.exp θ) := Prod.ext rfl hθ.symm
  have hpoint : clockPoint (s, Circle.exp θ) = u := by rw [← hq, clockPoint_clockPolar]
  let G : ℝ × ℝ → ℂ := fun q => (q.1 : ℂ) * Complex.exp (-(q.2 * Complex.I))
  have hG : HasFDerivAt G
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Complex.exp (-(θ * Complex.I))) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (-(halfLineCoord s * Complex.exp (-(θ * Complex.I)) * Complex.I)))
      (halfLineCoord s, θ) := by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => (q.1 : ℂ)) _ (halfLineCoord s, θ) :=
      Complex.ofRealCLM.hasFDerivAt.comp _ hasFDerivAt_fst
    have h2 : HasFDerivAt (fun q : ℝ × ℝ => (q.2 : ℂ)) _ (halfLineCoord s, θ) :=
      Complex.ofRealCLM.hasFDerivAt.comp _ hasFDerivAt_snd
    refine (h1.mul (h2.mul_const Complex.I).neg.cexp).congr_fderiv ?_
    ext <;> simp
    ring
  have hK := PlanarDomain.preservesAt_neg_of_im_neg (K := clockPoint) (G := G) s θ
    (contMDiff_clockPoint.mdifferentiableAt (by simp)) (fun q => by
      rw [clockPoint, ← Circle.exp_neg, Circle.coe_exp]
      simp [G]) hG (by
      have h3 : (starRingEnd ℂ) (Complex.exp (-(θ * Complex.I))) * Complex.exp (-(θ * Complex.I)) =
          1 := by
        rw [← Complex.exp_conj, ← Complex.exp_add]
        simp
      rw [show (starRingEnd ℂ) (Complex.exp (-(θ * Complex.I))) *
        -(halfLineCoord s * Complex.exp (-(θ * Complex.I)) * Complex.I) =
        -(((starRingEnd ℂ) (Complex.exp (-(θ * Complex.I))) * Complex.exp (-(θ * Complex.I))) *
          (halfLineCoord s * Complex.I)) by ring, h3]
      simpa using hs)
  have h1 := (Orientation.preservesAt_id (-(BordismB.halfLine.prod Surface.circleOrientation))
    (s, Circle.exp θ)).congr_of_eventuallyEq (g := clockPolar ∘ clockPoint) (by
      filter_upwards [(isOpen_lt continuous_const (continuous_halfLineCoord.comp
        continuous_fst)).mem_nhds hs] with q hq using (clockPolar_clockPoint hq).symm)
  have h2 := (Orientation.PreservesAt.of_neg_right hK).of_comp_right h1
    (((contMDiffOn_clockPolar.contMDiffAt (isOpen_compl_singleton.mem_nhds
      (by rw [hpoint]; exact hu))).mdifferentiableAt (by simp)))
    (contMDiff_clockPoint.mdifferentiableAt (by simp))
  rwa [hpoint] at h2

end BorderedFloer

end
