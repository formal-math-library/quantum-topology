/-
A function on the sphere with values in SU(2) whose logarithmic derivative is not continuous.
-/
import Canon.Lemmas.ComplementaryLemmas.SphereMonopole
import Canon.Lemmas.ComplementaryLemmas.SurfaceRestriction.Connection

/-!
# A logarithmic derivative with a jump

On the unit sphere of Euclidean three-space take the function `u` with values in `SU(2)` that sends
`(x₀, x₁, x₂)` to the unit quaternion `|x₀| i + x₁ j + x₂ k`.  It is continuous, but the form
`u⁻¹ du` jumps at the circle `x₀ = 0`.  So this form is no connection on the trivial bundle.

## Main results

* `ComplementaryLemmas.SurfaceRestriction.foldMatrix_mem`: the function has its values in `SU(2)`.
* `ComplementaryLemmas.SurfaceRestriction.not_exists_connection_foldMatrix`: the form is no connection.
* `ComplementaryLemmas.SurfaceRestriction.localForm_foldMatrix_ne`: the same for the restriction of the
  zero form along a map.
-/

open Set Filter Gauge Matrix SU2Rep ComplementaryLemmas.Donaldson
open scoped Manifold ContDiff Topology EuclideanSpace Matrix.Norms.L2Operator RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace ComplementaryLemmas.SurfaceRestriction

/-- The unit quaternion `|x₀| i + x₁ j + x₂ k` of a point of the sphere, as a matrix. -/
def foldMatrix (x : RoundSphere) : Matrix (Fin 2) (Fin 2) ℂ :=
  su2Mat |(x : EuclideanSpace ℝ (Fin (2 + 1))) 0| ((x : EuclideanSpace ℝ (Fin (2 + 1))) 1)
    ((x : EuclideanSpace ℝ (Fin (2 + 1))) 2)

/-- The function has its values in `SU(2)`. -/
theorem foldMatrix_mem (x : RoundSphere) : foldMatrix x ∈ specialUnitaryGroup (Fin 2) ℂ := by
  refine su2Mat_mem_specialUnitaryGroup ?_
  have h : ⟪(x : EuclideanSpace ℝ (Fin (2 + 1))), (x : EuclideanSpace ℝ (Fin (2 + 1)))⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x, one_pow]
  rw [abs_mul_abs_self]
  rwa [PiLp.inner_apply, Fin.sum_univ_three] at h

/-- A great circle of the sphere, as a curve in Euclidean space. -/
def greatCircle (t : ℝ) : EuclideanSpace ℝ (Fin (2 + 1)) :=
  !₂[Real.sin t, Real.cos t, 0]

/-- The great circle is a smooth curve. -/
theorem contDiff_greatCircle : ContDiff ℝ ∞ greatCircle := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact Real.contDiff_sin
  · exact Real.contDiff_cos
  · exact contDiff_const

/-- The great circle lies on the sphere. -/
theorem greatCircle_mem (t : ℝ) :
    greatCircle t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [greatCircle]

/-- A great circle of the sphere, as a curve in the sphere. -/
def circleCurve (t : ℝ) : RoundSphere := ⟨greatCircle t, greatCircle_mem t⟩

/-- The great circle is a smooth curve in the sphere. -/
theorem contMDiff_circleCurve : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ circleCurve :=
  contDiff_greatCircle.contMDiff.codRestrict_sphere greatCircle_mem

/-- The function is smooth away from the circle `x₀ = 0`. -/
theorem mdifferentiableAt_foldMatrix {x : RoundSphere}
    (hx : (x : EuclideanSpace ℝ (Fin (2 + 1))) 0 ≠ 0) :
    MDifferentiableAt (𝓡 2) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) foldMatrix x := by
  have h1 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1)))
      (Subtype.val : RoundSphere → EuclideanSpace ℝ (Fin (2 + 1))) x :=
    (contMDiff_coe_sphere (n := 2) (E := EuclideanSpace ℝ (Fin (2 + 1)))
      (m := ∞) x).mdifferentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin (2 + 1)) =>
      vectorMatrix !₂[|y 0|, y 1, y 2]) (x : EuclideanSpace ℝ (Fin (2 + 1))) := by
    refine vectorMatrix.differentiableAt.comp _ (differentiableAt_euclidean.2 fun i => ?_)
    fin_cases i
    · exact (differentiableAt_abs hx).comp (x : EuclideanSpace ℝ (Fin (2 + 1)))
        (EuclideanSpace.proj (𝕜 := ℝ) 0).differentiableAt
    · exact (EuclideanSpace.proj (𝕜 := ℝ) 1).differentiableAt
    · exact (EuclideanSpace.proj (𝕜 := ℝ) 2).differentiableAt
  exact h2.mdifferentiableAt.comp x h1

/-- The values of the function on the great circle. -/
theorem foldMatrix_circleCurve (t : ℝ) :
    foldMatrix (circleCurve t) = su2Mat |Real.sin t| (Real.cos t) 0 :=
  rfl

/-- The logarithmic derivative along the great circle, on either side of the circle `x₀ = 0`. -/
theorem star_mul_mfderiv_circleCurve {ε t : ℝ} (hε : ε * ε = 1)
    (ht : ∀ᶠ s in 𝓝 t, |Real.sin s| = ε * Real.sin s) (h0 : Real.sin t ≠ 0) :
    star (foldMatrix (circleCurve t)) * NormedSpace.fromTangentSpace (foldMatrix (circleCurve t))
      (mfderiv (𝓡 2) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) foldMatrix (circleCurve t)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) circleCurve t (1 : ℝ))) = su2Mat 0 0 ε := by
  have h1 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) foldMatrix (circleCurve t) :=
    mdifferentiableAt_foldMatrix h0
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) circleCurve t :=
    contMDiff_circleCurve.mdifferentiableAt (by simp)
  have h3 := mfderiv_comp t h1 h2
  have h4 : HasDerivAt (foldMatrix ∘ circleCurve) (su2Mat (ε * Real.cos t) (-Real.sin t) 0) t := by
    have h5 (a b : ℝ) : su2Mat a b 0 = a • su2Mat 1 0 0 + b • su2Mat 0 1 0 := by
      rw [smul_su2Mat, smul_su2Mat, su2Mat_add]
      simp
    rw [h5]
    refine (((Real.hasDerivAt_sin t).const_mul ε).smul_const (su2Mat 1 0 0) |>.add
      ((Real.hasDerivAt_cos t).smul_const (su2Mat 0 1 0))).congr_of_eventuallyEq ?_
    filter_upwards [ht] with s hs
    exact (congrArg (fun r => su2Mat r (Real.cos s) 0) hs).trans (h5 _ _)
  have h6 : NormedSpace.fromTangentSpace (foldMatrix (circleCurve t))
      (mfderiv (𝓡 2) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) foldMatrix (circleCurve t)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) circleCurve t (1 : ℝ))) =
      su2Mat (ε * Real.cos t) (-Real.sin t) 0 := by
    refine (congrArg (fun L : ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ => L 1) h3).symm.trans ?_
    rw [mfderiv_eq_fderiv]
    exact h4.deriv
  have h7 : star (foldMatrix (circleCurve t)) = su2Mat (-(ε * Real.sin t)) (-Real.cos t) (-0) :=
    ((mem_su2_iff.1 (su2Mat_mem _ _ _)).1.trans (su2Mat_neg _ _ _)).trans
      (congrArg (fun r => su2Mat (-r) (-Real.cos t) (-0)) ht.self_of_nhds)
  have h8 : Real.sin t * Real.sin t + Real.cos t * Real.cos t = 1 := by
    rw [← sq, ← sq, Real.sin_sq_add_cos_sq]
  have h9 : -(-(ε * Real.sin t) * (ε * Real.cos t) + -Real.cos t * -Real.sin t + -0 * 0) = 0 := by
    linear_combination Real.sin t * Real.cos t * hε
  have h10 : -(ε * Real.sin t) * -Real.sin t - -Real.cos t * (ε * Real.cos t) = ε := by
    linear_combination ε * h8
  rw [h6, h7, su2Mat_mul, h9, h10]
  simp

/-- **The logarithmic derivative is no connection**: it jumps at the circle `x₀ = 0`. -/
theorem not_exists_connection_foldMatrix :
    ¬ ∃ a : Connection (𝓡 2) RoundSphere (specialUnitaryGroup (Fin 2) ℂ),
      ∀ (x : RoundSphere) (v : TangentSpace (𝓡 2) x), a.toFun x ![v] =
        star (foldMatrix x) * NormedSpace.fromTangentSpace (foldMatrix x)
          (mfderiv (𝓡 2) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) foldMatrix x v) := by
  rintro ⟨a, ha⟩
  let η : ℝ → ℝ [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    Manifold.pullback 𝓘(ℝ, ℝ) (𝓡 2) circleCurve a.toFun
  have h1 : Continuous η :=
    ((Manifold.isSmoothForm_self_iff η).1 (a.smooth'.pullback contMDiff_circleCurve)).continuous
  have h2 : Continuous fun t => η t ![1] :=
    (ContinuousAlternatingMap.apply ℝ ℝ (Matrix (Fin 2) (Fin 2) ℂ) ![1]).continuous.comp h1
  have h3 (t : ℝ) : η t ![1] =
      star (foldMatrix (circleCurve t)) * NormedSpace.fromTangentSpace (foldMatrix (circleCurve t))
      (mfderiv (𝓡 2) 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) foldMatrix (circleCurve t)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) circleCurve t (1 : ℝ))) := by
    rw [← ha]
    show a.toFun (circleCurve t) _ = _
    congr 1
    funext i
    fin_cases i
    rfl
  have h4 : ∀ᶠ t in 𝓝[>] (0 : ℝ), η t ![1] = su2Mat 0 0 1 := by
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
    have hs := Real.sin_pos_of_mem_Ioo ht
    refine (h3 t).trans (star_mul_mfderiv_circleCurve (one_mul 1) ?_ hs.ne')
    filter_upwards [Real.continuous_sin.continuousAt.eventually (lt_mem_nhds hs)] with s hs'
    rw [abs_of_pos hs', one_mul]
  have h5 : ∀ᶠ t in 𝓝[<] (0 : ℝ), η t ![1] = su2Mat 0 0 (-1) := by
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.2 Real.pi_pos)] with t ht
    have hs := Real.sin_neg_of_neg_of_neg_pi_lt ht.2 ht.1
    refine (h3 t).trans (star_mul_mfderiv_circleCurve (by norm_num) ?_ hs.ne)
    filter_upwards [Real.continuous_sin.continuousAt.eventually (gt_mem_nhds hs)] with s hs'
    rw [abs_of_neg hs', neg_one_mul]
  have h6 := tendsto_nhds_unique ((h2.tendsto 0).mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (h4.mono fun _ h => h.symm))
  have h7 := tendsto_nhds_unique ((h2.tendsto 0).mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (h5.mono fun _ h => h.symm))
  have h8 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => (X 0 1).im) (h6.symm.trans h7)
  norm_num [su2Mat] at h8

/-- The restriction of the zero form along a map, computed with this function, is no connection. -/
theorem localForm_foldMatrix_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {A : (y : M) → TangentSpace I y [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
    {f : RoundSphere → M} (hA : ∀ x, A (f x) = 0)
    (a : Connection (𝓡 2) RoundSphere (specialUnitaryGroup (Fin 2) ℂ)) :
    a.toFun ≠ localForm (𝓡 2) I f foldMatrix A := by
  refine fun h => not_exists_connection_foldMatrix ⟨a, fun x v => ?_⟩
  rw [h, localForm_apply, hA]
  show star (foldMatrix x) * (0 * foldMatrix x) + _ = _
  rw [zero_mul, mul_zero, zero_add]
  rfl

end ComplementaryLemmas.SurfaceRestriction
