import Canon.Geometry.Manifold.ChernSimons.FlatValues.Widening.McExtDeriv

open scoped Quaternion Manifold ContDiff
open ThreeSphere

namespace ChernSimons.FlatValuesS3

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The squared norm of `v ∈ ℝ⁴` read as a quaternion is `‖v‖²`. -/
theorem normSq_toQuat (v : E4) : Quaternion.normSq (toQuat v) = ‖v‖ ^ 2 := by
  rw [Quaternion.normSq_def', EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  rfl

/-- `v̄ v = ‖v‖²` in `ℍ`, for `v ∈ ℝ⁴` read as a quaternion. -/
theorem star_toQuat_mul_self (v : E4) :
    star (toQuat v) * toQuat v = ((‖v‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
  rw [Quaternion.star_mul_self]
  congr 1
  rw [Quaternion.normSq_def', EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  rfl

/-- `v v̄ = ‖v‖²` in `ℍ`. -/
theorem toQuat_mul_star_self (v : E4) :
    toQuat v * star (toQuat v) = ((‖v‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
  rw [Quaternion.self_mul_star, ← Quaternion.star_mul_self, star_toQuat_mul_self]

/-- A point of `S³` is a unit quaternion: `x̄ x = 1`. -/
theorem star_mul_self_sphere (x : S3) : star (toQuat (x : E4)) * toQuat (x : E4) = 1 := by
  rw [star_toQuat_mul_self, norm_eq_of_mem_sphere x]
  simp

/-- A point of `S³` is a unit quaternion: `x x̄ = 1`. -/
theorem mul_star_self_sphere (x : S3) : toQuat (x : E4) * star (toQuat (x : E4)) = 1 := by
  rw [toQuat_mul_star_self, norm_eq_of_mem_sphere x]
  simp

/-- Differentiating `ḡ g = 1`: `ḡ · D_u g + (D_u g)‾ · g = 0`. -/
theorem star_fderiv_add {g : E3 → ℍ[ℝ]} (hg : ContDiff ℝ ∞ g) (h1 : ∀ y, star (g y) * g y = 1)
    (y₀ u : E3) : star (g y₀) * fderiv ℝ g y₀ u + star (fderiv ℝ g y₀ u) * g y₀ = 0 := by
  have hg1 : HasFDerivAt g (fderiv ℝ g y₀) y₀ :=
    ((hg.differentiable (by simp)) y₀).hasFDerivAt
  have hs : HasFDerivAt (fun y ↦ star (g y)) (starQ ∘L fderiv ℝ g y₀) y₀ :=
    starQ.hasFDerivAt.comp y₀ hg1
  have hm : HasFDerivAt (fun y ↦ star (g y) * g y)
      (star (g y₀) • fderiv ℝ g y₀ + MulOpposite.op (g y₀) • starQ ∘L fderiv ℝ g y₀) y₀ :=
    hs.mul' hg1
  have hc : HasFDerivAt (fun y ↦ star (g y) * g y) (0 : E3 →L[ℝ] ℍ[ℝ]) y₀ := by
    rw [show (fun y ↦ star (g y) * g y) = fun _ ↦ (1 : ℍ[ℝ]) from funext h1]
    exact hasFDerivAt_const _ _
  have := congrArg (fun L : E3 →L[ℝ] ℍ[ℝ] ↦ L u) (hm.unique hc)
  simpa [starQ] using this

/-- The algebra of the Maurer–Cartan equation: for a unit `a` and `p, q` with
`āp + p̄a = 0`, `āq + q̄a = 0`: `p̄q − q̄p + ⁅āp, āq⁆ = 0`. -/
theorem mc_algebra (a p q : ℍ[ℝ]) (ha : a * star a = 1) (hp : star a * p + star p * a = 0)
    (hq : star a * q + star q * a = 0) :
    star p * q - star q * p + ⁅star a * p, star a * q⁆ = 0 := by
  have hp1 : star p * a = -(star a * p) := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hp)
  have hq1 : star q * a = -(star a * q) := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hq)
  have hp' : star p = -(star a * p * star a) := by
    calc star p = star p * a * star a := by rw [mul_assoc, ha, mul_one]
    _ = -(star a * p * star a) := by rw [hp1, neg_mul]
  have hq' : star q = -(star a * q * star a) := by
    calc star q = star q * a * star a := by rw [mul_assoc, ha, mul_one]
    _ = -(star a * q * star a) := by rw [hq1, neg_mul]
  rw [hp', hq', Ring.lie_def]
  noncomm_ring

/-- The bracket term of the curvature is bilinear:
`Σ_{a,c} α_a β_c ⁅e_a, e_c⁆ = ⁅Σ α_a e_a, Σ β_c e_c⁆`. -/
theorem bracket_sum_basis {𝔤 ι : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [Fintype ι]
    (e : Module.Basis ι ℝ 𝔤) (α β : ι → ℝ) (k : ι) :
    ∑ a, ∑ c, α a * β c * e.repr ⁅e a, e c⁆ k =
      e.repr ⁅∑ a, α a • e a, ∑ c, β c • e c⁆ k := by
  rw [sum_lie]
  simp only [smul_lie, lie_sum, lie_smul, map_sum, map_smul, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring

/-- The chart of `S³` at `x` has all of `ℝ³` as target. -/
theorem mem_extChartAt_target (x : S3) (y : E3) : y ∈ (extChartAt (𝓡 3) x).target := by
  rw [extChartAt_target, ModelWithCorners.range_eq_univ]
  refine ⟨?_, Set.mem_univ _⟩
  show y ∈ (stereographic' 3 (-x)).target
  rw [stereographic'_target]
  exact Set.mem_univ _

/-- In the chart at `x`, the Maurer–Cartan field is `ḡ dg` for `g = toQuat ∘ G x`. -/
theorem mcField_chart (x : S3) (y w : E3) :
    mcField ((extChartAt (𝓡 3) x).symm y) (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x).symm y w) =
      mcLocal (toQuat ∘ G x) y w := by
  have h1 : MDifferentiableAt (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x).symm y := by
    have := mdifferentiableWithinAt_extChartAt_symm (I := 𝓡 3) (mem_extChartAt_target x y)
    rwa [ModelWithCorners.range_eq_univ, mdifferentiableWithinAt_univ] at this
  have h3 := mfderiv_comp y (mdiff_val ((extChartAt (𝓡 3) x).symm y)) h1
  have h4 : mfderiv (𝓡 3) 𝓘(ℝ, E4) (Subtype.val ∘ (extChartAt (𝓡 3) x).symm) y =
      fderiv ℝ (G x) y :=
    mfderiv_eq_fderiv
  have hJ : (J ((extChartAt (𝓡 3) x).symm y)).comp
      (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x).symm y) = fderiv ℝ (G x) y := by
    rw [← h4, h3]
    rfl
  have hGd : HasFDerivAt (G x) (fderiv ℝ (G x) y) y :=
    (((G_contDiff x).differentiable (by simp)) y).hasFDerivAt
  have hg : fderiv ℝ (toQuat ∘ G x) y = toQuat ∘L fderiv ℝ (G x) y :=
    (toQuat.hasFDerivAt.comp y hGd).fderiv
  change quatCoords (star (toQuat (G x y)) *
      toQuat (J ((extChartAt (𝓡 3) x).symm y)
        (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x).symm y w))) =
    quatCoords (star (toQuat (G x y)) * fderiv ℝ (toQuat ∘ G x) y w)
  rw [hg]
  exact congrArg (fun z ↦ quatCoords (star (toQuat (G x y)) * toQuat z))
    (DFunLike.congr_fun hJ w)

/-- The Maurer–Cartan field has curvature `0` at every point of `S³`. -/
theorem mcField_curvature (x : S3) (u v : TangentSpace (𝓡 3) x) :
    fieldCurvature quatGaugeTrace.basis mcField x u v = 0 := by
  have hg : ContDiff ℝ ∞ (toQuat ∘ G x) := toQuat.contDiff.comp (G_contDiff x)
  have hunit : ∀ y, star ((toQuat ∘ G x) y) * (toQuat ∘ G x) y = 1 := fun y ↦
    star_mul_self_sphere ((extChartAt (𝓡 3) x).symm y)
  have hGd : HasFDerivAt (G x) (fderiv ℝ (G x) (extChartAt (𝓡 3) x x))
      (extChartAt (𝓡 3) x x) :=
    (((G_contDiff x).differentiable (by simp)) _).hasFDerivAt
  have hDg : ∀ w : TangentSpace (𝓡 3) x,
      toQuat (J x w) = fderiv ℝ (toQuat ∘ G x) (extChartAt (𝓡 3) x x) w := by
    intro w
    rw [(toQuat.hasFDerivAt.comp _ hGd).fderiv, J_eq]
    rfl
  have hgx : toQuat (x : E4) = (toQuat ∘ G x) (extChartAt (𝓡 3) x x) := by
    show _ = toQuat (G x (extChartAt (𝓡 3) x x))
    rw [G_chart x x (mem_chart_source E3 x)]
  have hfun : (fun y : E3 ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3))
      (Fin 4 → ℝ) (0 : Fin 1) (mcField ((extChartAt (𝓡 3) x).symm y) ∘L
        mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x).symm y)) =
      fun y ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E3 (Fin 4 → ℝ) (0 : Fin 1)
        (mcLocal (toQuat ∘ G x) y) := by
    funext y
    congr 1
    exact ContinuousLinearMap.ext fun w ↦ mcField_chart x y w
  have hd : dForm mcField x u v =
      quatCoords (star (fderiv ℝ (toQuat ∘ G x) (extChartAt (𝓡 3) x x) u) *
        fderiv ℝ (toQuat ∘ G x) (extChartAt (𝓡 3) x x) v -
        star (fderiv ℝ (toQuat ∘ G x) (extChartAt (𝓡 3) x x) v) *
        fderiv ℝ (toQuat ∘ G x) (extChartAt (𝓡 3) x x) u) := by
    show extDeriv (fun y : E3 ↦ ContinuousAlternatingMap.ofSubsingleton ℝ
      (EuclideanSpace ℝ (Fin 3)) (Fin 4 → ℝ) (0 : Fin 1) (mcField ((extChartAt (𝓡 3) x).symm y) ∘L
        mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x).symm y)) (extChartAt (𝓡 3) x x) ![u, v] = _
    rw [hfun]
    exact extDeriv_mcLocal hg _ u v
  have hb : ∀ k, ∑ a, ∑ c, mcField x u a * mcField x v c *
      quatGaugeTrace.basis.repr ⁅quatGaugeTrace.basis a, quatGaugeTrace.basis c⁆ k =
      quatCoords ⁅star ((toQuat ∘ G x) (extChartAt (𝓡 3) x x)) *
          fderiv ℝ (toQuat ∘ G x) (extChartAt (𝓡 3) x x) u,
        star ((toQuat ∘ G x) (extChartAt (𝓡 3) x x)) *
          fderiv ℝ (toQuat ∘ G x) (extChartAt (𝓡 3) x x) v⁆ k := by
    intro k
    rw [bracket_sum_basis, sum_mcField, sum_mcField, hDg u, hDg v, hgx]
    rfl
  have hp := star_fderiv_add hg hunit (extChartAt (𝓡 3) x x) u
  have hq := star_fderiv_add hg hunit (extChartAt (𝓡 3) x x) v
  have key := mc_algebra ((toQuat ∘ G x) (extChartAt (𝓡 3) x x)) _ _
    (mul_star_self_sphere ((extChartAt (𝓡 3) x).symm (extChartAt (𝓡 3) x x))) hp hq
  funext k
  show dForm mcField x u v k + _ = 0
  rw [hb k, hd, ← Pi.add_apply, ← map_add, key, map_zero]
  rfl

/-- The Maurer–Cartan field on `S³` is flat, in the sense of `ChernSimons.IsFlatField`, for the
generators of `quatGaugeTrace`, `1, i, j, k` over `√2`. -/
theorem isFlatField_mcField : IsFlatField quatGaugeTrace.basis mcField :=
  ⟨contMDiff_mcField, mcField_curvature⟩

/-- The Maurer–Cartan field vanishes at no point of `S³` (so its flatness is not that of the zero
field): `x̄ · dι_x` is injective. -/
theorem mcField_ne_zero (x : S3) : mcField x ≠ 0 := by
  intro h
  have hJ0 : ∀ u : TangentSpace (𝓡 3) x, J x u = 0 := by
    intro u
    have h1 : mcField x u = 0 := by rw [h]; rfl
    have h2 : star (toQuat (x : E4)) * toQuat (J x u) = 0 := by
      rw [← sum_mcField, h1]
      simp
    have h3 : toQuat (J x u) = 0 := by
      have := congrArg (toQuat (x : E4) * ·) h2
      simpa [← mul_assoc, mul_star_self_sphere] using this
    have h4 : ‖J x u‖ ^ 2 = 0 := by rw [← normSq_toQuat, h3, map_zero]
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h4)
  have h5 := J_injective x ((hJ0 (EuclideanSpace.single 0 1)).trans (J x).map_zero.symm)
  have h6 := congrArg (fun w : E3 ↦ w 0) h5
  simp at h6

end ChernSimons.FlatValuesS3
