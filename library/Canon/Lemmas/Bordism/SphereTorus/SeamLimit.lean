/-
The collapse of the torus onto the sphere: points approaching the north pole in a direction.
-/
import Canon.Lemmas.Bordism.SphereTorus.PlaneRay
import Canon.Lemmas.Bordism.SphereTorus.Poles
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Approaching the north pole in a direction

Let a curve of the sphere leave the north pole in the direction `σ`, read in the stereographic
coordinates.  The points of the torus which the collapse sends to this curve converge, as the
curve tends to the pole, to the point of the circle `t = 0` of the torus with `s = σ / 2π`.  So
the collapse determines how the circle of directions at the pole sits in the torus.
-/

open scoped Manifold ContDiff Topology
open Manifold

noncomputable section

namespace BordismB.SphereTorus

open MarkedSurface

/-- Real numbers converge in the circle `ℝ / ℤ` when the points `(cos 2πx, sin 2πx)` of the plane
converge. -/
theorem tendsto_coe_addCircle_of_cos_of_sin {α : Type*} {l : Filter α} {x : α → ℝ} {x₀ : ℝ}
    (hcos : Filter.Tendsto (fun r => Real.cos (2 * Real.pi * x r)) l
      (𝓝 (Real.cos (2 * Real.pi * x₀))))
    (hsin : Filter.Tendsto (fun r => Real.sin (2 * Real.pi * x r)) l
      (𝓝 (Real.sin (2 * Real.pi * x₀)))) :
    Filter.Tendsto (fun r => (x r : AddCircle (1 : ℝ))) l (𝓝 (x₀ : AddCircle (1 : ℝ))) := by
  have hval : ∀ t : ℝ, ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
      (t : AddCircle (1 : ℝ)) : Circle) : ℂ) =
      (Real.cos (2 * Real.pi * t) : ℂ) + (Real.sin (2 * Real.pi * t) : ℂ) * Complex.I := by
    intro t
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, Circle.coe_exp, div_one,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h1 : Filter.Tendsto (fun r => AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
      (x r : AddCircle (1 : ℝ))) l
      (𝓝 (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero (x₀ : AddCircle (1 : ℝ)))) := by
    refine tendsto_subtype_rng.2 ?_
    simp only [hval]
    exact ((Complex.continuous_ofReal.tendsto _).comp hcos).add
      (((Complex.continuous_ofReal.tendsto _).comp hsin).mul_const Complex.I)
  have h2 := ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm.continuous.tendsto
    _).comp h1
  rw [Homeomorph.symm_apply_apply] at h2
  exact h2.congr fun r => Homeomorph.symm_apply_apply _ _

/-- Points of the plane given in polar form `ρ (cos 2πs, sin 2πs)`, `ρ ≥ 0`, which are
`r a (cos σ, sin σ) + o(r)` as `r` tends to `0` from above, with `a > 0`: their directions
converge to the direction `σ` and their distances `ρ` from the origin tend to `0`. -/
theorem tendsto_cos_sin_of_polar {ρ s A B : ℝ → ℝ} {a σ : ℝ} (ha : 0 < a)
    (hρ : ∀ r, 0 ≤ ρ r)
    (hA : ∀ᶠ r in 𝓝[>] (0 : ℝ), ρ r * Real.cos (2 * Real.pi * s r) = A r)
    (hB : ∀ᶠ r in 𝓝[>] (0 : ℝ), ρ r * Real.sin (2 * Real.pi * s r) = B r)
    (hA' : Filter.Tendsto (fun r => r⁻¹ * A r) (𝓝[>] (0 : ℝ)) (𝓝 (a * Real.cos σ)))
    (hB' : Filter.Tendsto (fun r => r⁻¹ * B r) (𝓝[>] (0 : ℝ)) (𝓝 (a * Real.sin σ))) :
    Filter.Tendsto (fun r => Real.cos (2 * Real.pi * s r)) (𝓝[>] (0 : ℝ)) (𝓝 (Real.cos σ)) ∧
      Filter.Tendsto (fun r => Real.sin (2 * Real.pi * s r)) (𝓝[>] (0 : ℝ)) (𝓝 (Real.sin σ)) ∧
      Filter.Tendsto ρ (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := eventually_mem_nhdsWithin
  have hq : Filter.Tendsto (fun r => r⁻¹ * ρ r) (𝓝[>] (0 : ℝ)) (𝓝 a) := by
    have h1 : Filter.Tendsto (fun r => Real.sqrt ((r⁻¹ * A r) ^ 2 + (r⁻¹ * B r) ^ 2))
        (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt ((a * Real.cos σ) ^ 2 + (a * Real.sin σ) ^ 2))) :=
      (Real.continuous_sqrt.tendsto _).comp ((hA'.pow 2).add (hB'.pow 2))
    have h2 : Real.sqrt ((a * Real.cos σ) ^ 2 + (a * Real.sin σ) ^ 2) = a := by
      have h3 : (a * Real.cos σ) ^ 2 + (a * Real.sin σ) ^ 2 = a ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq σ]
      rw [h3, Real.sqrt_sq ha.le]
    rw [h2] at h1
    refine h1.congr' ?_
    filter_upwards [hpos, hA, hB] with r hr hAr hBr
    have h4 : (r⁻¹ * A r) ^ 2 + (r⁻¹ * B r) ^ 2 = (r⁻¹ * ρ r) ^ 2 := by
      rw [← hAr, ← hBr]
      nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * s r)]
    rw [h4, Real.sqrt_sq (mul_nonneg (inv_nonneg.2 hr.le) (hρ r))]
  have hne : ∀ᶠ r in 𝓝[>] (0 : ℝ), r⁻¹ * ρ r ≠ 0 := hq.eventually_ne ha.ne'
  refine ⟨?_, ?_, ?_⟩
  · have h1 : Filter.Tendsto (fun r => r⁻¹ * A r / (r⁻¹ * ρ r)) (𝓝[>] (0 : ℝ))
        (𝓝 (a * Real.cos σ / a)) := hA'.div hq ha.ne'
    rw [mul_div_cancel_left₀ _ ha.ne'] at h1
    refine h1.congr' ?_
    filter_upwards [hne, hA] with r hr hAr
    rw [← hAr, ← mul_assoc, mul_div_cancel_left₀ _ hr]
  · have h1 : Filter.Tendsto (fun r => r⁻¹ * B r / (r⁻¹ * ρ r)) (𝓝[>] (0 : ℝ))
        (𝓝 (a * Real.sin σ / a)) := hB'.div hq ha.ne'
    rw [mul_div_cancel_left₀ _ ha.ne'] at h1
    refine h1.congr' ?_
    filter_upwards [hne, hB] with r hr hBr
    rw [← hBr, ← mul_assoc, mul_div_cancel_left₀ _ hr]
  · have h1 : Filter.Tendsto (fun r : ℝ => r * (r⁻¹ * ρ r)) (𝓝[>] (0 : ℝ)) (𝓝 (0 * a)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id).mul hq
    rw [zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [hpos] with r hr
    rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

/-- The differential of the inclusion of the sphere at two equal points. -/
theorem mvfderiv_val_congr {p q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (h : p = q)
    (X : EuclideanSpace ℝ (Fin 2)) :
    mvfderiv (𝓡 2) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      EuclideanSpace ℝ (Fin 3)) p X =
    mvfderiv (𝓡 2) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      EuclideanSpace ℝ (Fin 3)) q X := by
  subst h
  rfl

/-- The point of the plane with polar coordinates `(1, σ)` in the standard basis. -/
theorem polar_one_eq (σ : ℝ) :
    polar 1 σ = Real.cos σ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      Real.sin σ • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [polar]

/-- Let `P` be a smooth map of the plane into the sphere with `P 0` the north pole, whose
differential at the origin sends the direction `θ` to a positive multiple of the image of the
direction `σ` under the differential of the stereographic coordinates.  If points `y r` of the
torus, for small `r > 0`, are sent by the collapse to the points `P (r cos θ, r sin θ)` and
converge as `r` tends to `0`, then their limit is the point of the circle `t = 0` with
`s = σ / 2π`. -/
theorem eq_polarTorus_of_tendsto_of_collapse_eq
    {P : EuclideanSpace ℝ (Fin 2) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hP : ContMDiff (𝓡 2) (𝓡 2) ∞ P) (hP0 : P 0 = north) {θ σ a : ℝ} (ha : 0 < a)
    (hσ : (mfderiv (𝓡 2) (𝓡 2) P 0 (polar 1 θ) : EuclideanSpace ℝ (Fin 2)) =
      a • (mfderiv (𝓡 2) (𝓡 2) northChart 0 (polar 1 σ) : EuclideanSpace ℝ (Fin 2)))
    {y : ℝ → FlatTorus 2} {y₀ : FlatTorus 2}
    (hy : Filter.Tendsto y (𝓝[>] (0 : ℝ)) (𝓝 y₀))
    (hc : ∀ᶠ r in 𝓝[>] (0 : ℝ), collapse (y r) = P (polar r θ)) :
    y₀ = polarTorus (0, σ) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  -- the map `P` read in `ℝ³` and its derivative at the origin in the direction `θ`
  have hFc : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 2) => (P w : EuclideanSpace ℝ (Fin 3)) :=
    contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp hP)
  have hFd : DifferentiableAt ℝ
      (fun w : EuclideanSpace ℝ (Fin 2) => (P w : EuclideanSpace ℝ (Fin 3))) 0 :=
    hFc.differentiable (by simp) 0
  have hG : fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 2) => (P w : EuclideanSpace ℝ (Fin 3))) 0
      (polar 1 θ) = a • (Real.cos σ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        Real.sin σ • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) := by
    have h1 := Manifold.fderiv_coe_sphere_comp_apply 2
      ((hP 0).mdifferentiableAt (by simp)) (polar 1 θ)
    have h2 := Manifold.fderiv_coe_sphere_comp_apply 2
      ((contMDiff_northChart 0).mdifferentiableAt (by simp)) (polar 1 σ)
    have e1 : ∀ (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3))
        {X Y : EuclideanSpace ℝ (Fin 2)}, X = a • Y → L X = a • L Y :=
      fun L X Y h => by rw [h, map_smul]
    have h3 := e1 (mvfderiv (𝓡 2) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      EuclideanSpace ℝ (Fin 3)) (P 0)) hσ
    have h4 := mvfderiv_val_congr (hP0.trans northChart_zero.symm)
      (mfderiv (𝓡 2) (𝓡 2) northChart 0 (polar 1 σ))
    have h5 : fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 2) =>
        (northChart w : EuclideanSpace ℝ (Fin 3))) 0 (polar 1 σ) =
        Real.cos σ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          Real.sin σ • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
      rw [polar_one_eq, map_add, map_smul, map_smul, fderiv_coe_northChart_zero_single,
        fderiv_coe_northChart_zero_single]
      rfl
    rw [← h5, h2]
    exact h1.trans (h3.trans (congrArg (fun Z : EuclideanSpace ℝ (Fin 3) => a • Z) h4))
  have hline : HasDerivAt
      (fun r : ℝ => (P (polar r θ) : EuclideanSpace ℝ (Fin 3)))
      (a • (Real.cos σ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        Real.sin σ • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) 0 := by
    have h1 := hFd.hasFDerivAt.hasLineDerivAt (polar 1 θ)
    rw [hG] at h1
    have h2 : (fun r : ℝ => (P (polar r θ) : EuclideanSpace ℝ (Fin 3))) =
        fun t : ℝ => (P (0 + t • polar 1 θ) : EuclideanSpace ℝ (Fin 3)) := by
      funext t
      rw [zero_add, polar_eq_smul]
    rw [h2]
    exact h1
  have hP0' : (P (polar 0 θ) : EuclideanSpace ℝ (Fin 3)) = EuclideanSpace.single (2 : Fin 3) 1 := by
    rw [polar_eq_smul, zero_smul, hP0]
    rfl
  -- the coordinates of the curve
  have hcoord : ∀ i : Fin 3, HasDerivAt
      (fun r : ℝ => (P (polar r θ) : EuclideanSpace ℝ (Fin 3)) i)
      ((a • (Real.cos σ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        Real.sin σ • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) : EuclideanSpace ℝ (Fin 3)) i) 0 :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
  have hA' : Filter.Tendsto (fun r : ℝ => r⁻¹ * (P (polar r θ) : EuclideanSpace ℝ (Fin 3)) 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (a * Real.cos σ)) := by
    have h := (hcoord 0).tendsto_slope_zero_right
    simp only [zero_add, hP0', smul_eq_mul] at h
    simpa using h
  have hB' : Filter.Tendsto (fun r : ℝ => r⁻¹ * (P (polar r θ) : EuclideanSpace ℝ (Fin 3)) 1)
      (𝓝[>] (0 : ℝ)) (𝓝 (a * Real.sin σ)) := by
    have h := (hcoord 1).tendsto_slope_zero_right
    simp only [zero_add, hP0', smul_eq_mul] at h
    simpa using h
  have hZ : Filter.Tendsto (fun r : ℝ => (P (polar r θ) : EuclideanSpace ℝ (Fin 3)) 2)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ))
      (hcoord 2).continuousAt.tendsto
    simp only [hP0'] at h
    simpa using h
  -- the coordinates of the points of the torus
  have hρ : ∀ r, 0 ≤ Real.sin (Real.pi * FlatTorus.lift (y r) 0) := by
    intro r
    have hmem := (AddCircle.equivIco (1 : ℝ) 0 (y r 0)).2
    have h0 : (0 : ℝ) ≤ FlatTorus.lift (y r) 0 := hmem.1
    have h1 : FlatTorus.lift (y r) 0 < 0 + 1 := hmem.2
    exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le h0)
      (by nlinarith [Real.pi_pos])
  have hval : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i : Fin 3,
      (sphPt (FlatTorus.lift (y r)) : EuclideanSpace ℝ (Fin 3)) i =
        (P (polar r θ) : EuclideanSpace ℝ (Fin 3)) i := by
    filter_upwards [hc] with r hr i
    exact congrArg (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (p : EuclideanSpace ℝ (Fin 3)) i) hr
  obtain ⟨hcos, hsin, hρ0⟩ := tendsto_cos_sin_of_polar ha hρ
    (hval.mono fun r hr => hr 0) (hval.mono fun r hr => hr 1) hA' hB'
  have hZ' : Filter.Tendsto (fun r : ℝ => Real.cos (Real.pi * FlatTorus.lift (y r) 0))
      (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    hZ.congr' (hval.mono fun r hr => (hr 2).symm)
  -- convergence in the torus
  have hlim : Filter.Tendsto (fun r : ℝ => FlatTorus.proj (FlatTorus.lift (y r)))
      (𝓝[>] (0 : ℝ)) (𝓝 (FlatTorus.proj !₂[(0 : ℝ), σ / (2 * Real.pi)])) := by
    have hx0 : (!₂[(0 : ℝ), σ / (2 * Real.pi)] : EuclideanSpace ℝ (Fin 2)) 0 = 0 := rfl
    have hx1 : 2 * Real.pi * (!₂[(0 : ℝ), σ / (2 * Real.pi)] : EuclideanSpace ℝ (Fin 2)) 1 = σ :=
      mul_div_cancel₀ σ (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    refine tendsto_pi_nhds.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · refine tendsto_coe_addCircle_of_cos_of_sin
        (x₀ := (!₂[(0 : ℝ), σ / (2 * Real.pi)] : EuclideanSpace ℝ (Fin 2)) 0) ?_ ?_
      · rw [hx0, mul_zero, Real.cos_zero]
        have h1 : Filter.Tendsto
            (fun r : ℝ => 2 * Real.cos (Real.pi * FlatTorus.lift (y r) 0) ^ 2 - 1)
            (𝓝[>] (0 : ℝ)) (𝓝 (2 * 1 ^ 2 - 1)) := ((hZ'.pow 2).const_mul 2).sub_const 1
        have h2 : (2 : ℝ) * 1 ^ 2 - 1 = 1 := by norm_num
        rw [h2] at h1
        exact h1.congr fun r => by rw [mul_assoc, Real.cos_two_mul]
      · rw [hx0, mul_zero, Real.sin_zero]
        have h1 : Filter.Tendsto
            (fun r : ℝ => 2 * Real.sin (Real.pi * FlatTorus.lift (y r) 0) *
              Real.cos (Real.pi * FlatTorus.lift (y r) 0))
            (𝓝[>] (0 : ℝ)) (𝓝 (2 * 0 * 1)) := (hρ0.const_mul 2).mul hZ'
        have h2 : (2 : ℝ) * 0 * 1 = 0 := by norm_num
        rw [h2] at h1
        exact h1.congr fun r => by rw [mul_assoc 2 Real.pi, Real.sin_two_mul]
    · refine tendsto_coe_addCircle_of_cos_of_sin
        (x₀ := (!₂[(0 : ℝ), σ / (2 * Real.pi)] : EuclideanSpace ℝ (Fin 2)) 1) ?_ ?_
      · rw [hx1]
        exact hcos
      · rw [hx1]
        exact hsin
  have hy' : Filter.Tendsto (fun r : ℝ => FlatTorus.proj (FlatTorus.lift (y r)))
      (𝓝[>] (0 : ℝ)) (𝓝 y₀) := hy.congr fun r => (FlatTorus.proj_lift (y r)).symm
  have hfinal := tendsto_nhds_unique hy' hlim
  rw [hfinal]
  simp [polarTorus]

end BordismB.SphereTorus
