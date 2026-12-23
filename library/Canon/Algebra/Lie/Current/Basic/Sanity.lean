import Canon.Algebra.Lie.Current.Basic
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Set Metric MeasureTheory Filter Topology
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

/-- The closed unit ball `D³ ⊆ ℝ³` (the case `d = 2`). -/
local notation "B³" => closedBall (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1

namespace LieGroup

/-- `1 + (1 - ‖x‖²)² ≠ 0`. -/
theorem one_add_sq_ne_zero (x : EuclideanSpace ℝ (Fin (2 + 1))) :
    (1 + (1 - ‖x‖ ^ 2) ^ 2 : ℝ) ≠ 0 := by positivity

/-- `1 + |t| ≠ 0`. -/
theorem one_add_abs_ne_zero (t : ℝ) : (1 + |t| : ℝ) ≠ 0 := by positivity

/-- The bump `x ↦ 1 + (1 - ‖x‖²)²`, a map `ℝ³ → ℝˣ`: `2` at the origin, `1` on the unit sphere. -/
def bump (x : EuclideanSpace ℝ (Fin (2 + 1))) : ℝˣ :=
  Units.mk0 (1 + (1 - ‖x‖ ^ 2) ^ 2) (one_add_sq_ne_zero x)

/-- The bump is smooth into `ℝˣ`. -/
theorem contMDiff_bump : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) 𝓘(ℝ, ℝ) ∞ bump :=
  ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val (contMDiff_iff_contDiff.mpr
    (contDiff_const.add ((contDiff_const.sub (contDiff_norm_sq (𝕜 := ℝ))).pow 2)))

/-- The north pole `e₀` of `S² = ∂D³`, as a point of the ball. -/
def northPole : B³ := ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The north pole lies on the boundary sphere. -/
theorem norm_northPole : ‖(northPole : EuclideanSpace ℝ (Fin (2 + 1)))‖ = 1 := by
  simp [northPole]

/-- `1 + (1 - ‖x‖²)² ≠ 0` on `ℝ¹`. -/
theorem one_add_sq_ne_zero_interval (x : EuclideanSpace ℝ (Fin (0 + 1))) :
    (1 + (1 - ‖x‖ ^ 2) ^ 2 : ℝ) ≠ 0 := by positivity

/-- The bump `x ↦ 1 + (1 - x²)²` on `ℝ¹`, into `ℝˣ`: `2` at `0`, `1` at `±1`. -/
def bumpInterval (x : EuclideanSpace ℝ (Fin (0 + 1))) : ℝˣ :=
  Units.mk0 (1 + (1 - ‖x‖ ^ 2) ^ 2) (one_add_sq_ne_zero_interval x)

/-- The bump on `ℝ¹` is smooth into `ℝˣ`. -/
theorem contMDiff_bumpInterval :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (0 + 1))) 𝓘(ℝ, ℝ) ∞ bumpInterval :=
  ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val (contMDiff_iff_contDiff.mpr
    (contDiff_const.add ((contDiff_const.sub (contDiff_norm_sq (𝕜 := ℝ))).pow 2)))

section LieGroupPlumbing

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

theorem mdifferentiable_conj_mul (a b : G) :
    MDifferentiable I I (fun h : G => a * h * b) :=
  (((contMDiff_const.mul contMDiff_id).mul contMDiff_const :
    ContMDiff I I ∞ (fun h : G => a * h * b))).mdifferentiable (by simp)

theorem mdifferentiable_translate_left (a : G) : MDifferentiable I I (fun h : G => a * h) :=
  ((contMDiff_const.mul contMDiff_id : ContMDiff I I ∞ (fun h : G => a * h))).mdifferentiable
    (by simp)

omit [Group G] [LieGroup I ∞ G] in
theorem mfderiv_congr_point {f : G → G} {y z : G} (h : y = z) :
    (mfderiv I I f y : E →L[ℝ] E) = mfderiv I I f z := by
  subst h; rfl

theorem adjoint_mul_comp (a b : G) :
    adjoint I G (a * b) = adjoint I G a ∘L adjoint I G b := by
  unfold adjoint
  have h := mfderiv_comp (1 : G) (mdifferentiable_conj_mul (I := I) a a⁻¹ _)
    (mdifferentiable_conj_mul (I := I) b b⁻¹ 1)
  rw [show ((fun h : G => a * h * a⁻¹) ∘ fun h : G => b * h * b⁻¹) =
    fun h : G => a * b * h * (a * b)⁻¹ from funext fun h => by
      simp only [Function.comp_apply, mul_inv_rev, mul_assoc]] at h
  rw [h, mfderiv_congr_point (show b * 1 * b⁻¹ = 1 by simp)]
  rfl

theorem adjoint_one_id : adjoint I G 1 = ContinuousLinearMap.id ℝ _ := by
  unfold adjoint
  rw [show (fun h : G => 1 * h * 1⁻¹) = id from funext fun h => by simp, mfderiv_id]

theorem mdifferentiable_translate_right (b : G) : MDifferentiable I I (fun h : G => h * b) :=
  ((contMDiff_id.mul contMDiff_const : ContMDiff I I ∞ (fun h : G => h * b))).mdifferentiable
    (by simp)

/-- `Ad_{b⁻¹} ∘ dL_{a⁻¹} = dL_{(ab)⁻¹} ∘ dR_b` at `a`. -/
theorem adjoint_comp_mfderiv_mul_left (a b : G) :
    adjoint I G b⁻¹ ∘L (mfderiv I I (fun h : G => a⁻¹ * h) a : E →L[ℝ] E) =
      (mfderiv I I (fun h : G => (a * b)⁻¹ * h) (a * b) : E →L[ℝ] E) ∘L
        (mfderiv I I (fun h : G => h * b) a : E →L[ℝ] E) := by
  unfold adjoint
  have h₁ := mfderiv_comp a (mdifferentiable_conj_mul (I := I) b⁻¹ b⁻¹⁻¹ _)
    (mdifferentiable_translate_left (I := I) a⁻¹ a)
  have h₂ := mfderiv_comp a (mdifferentiable_translate_left (I := I) (a * b)⁻¹ _)
    (mdifferentiable_translate_right (I := I) b a)
  have e : ((fun h : G => b⁻¹ * h * b⁻¹⁻¹) ∘ fun h : G => a⁻¹ * h) =
      ((fun h : G => (a * b)⁻¹ * h) ∘ fun h : G => h * b) :=
    funext fun h => by simp only [Function.comp_apply, mul_inv_rev, inv_inv, mul_assoc]
  rw [e, h₂, mfderiv_congr_point (show a⁻¹ * a = 1 by simp)] at h₁
  exact h₁.symm

/-- `dL_{(ab)⁻¹} ∘ dL_a = dL_{b⁻¹}` at `b`. -/
theorem mfderiv_mul_left_comp_mul_left (a b : G) :
    (mfderiv I I (fun h : G => (a * b)⁻¹ * h) (a * b) : E →L[ℝ] E) ∘L
        (mfderiv I I (fun h : G => a * h) b : E →L[ℝ] E) =
      mfderiv I I (fun h : G => b⁻¹ * h) b := by
  have h := mfderiv_comp b (mdifferentiable_translate_left (I := I) (a * b)⁻¹ _)
    (mdifferentiable_translate_left (I := I) a b)
  rw [show ((fun h : G => (a * b)⁻¹ * h) ∘ fun h : G => a * h) = fun h : G => b⁻¹ * h from
    funext fun h => by simp only [Function.comp_apply, mul_inv_rev, mul_assoc,
      inv_mul_cancel_left]] at h
  exact h.symm

theorem gaugeAct_key (a b : G) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : V →L[ℝ] GroupLieAlgebra I G) (D₁ D₂ : V →L[ℝ] E) :
    adjoint I G b⁻¹ ∘L (adjoint I G a⁻¹ ∘L A +
        ((mfderiv I I (fun h : G => a⁻¹ * h) a : E →L[ℝ] E) ∘L D₁ : V →L[ℝ] GroupLieAlgebra I G)) +
      ((mfderiv I I (fun h : G => b⁻¹ * h) b : E →L[ℝ] E) ∘L D₂ : V →L[ℝ] GroupLieAlgebra I G) =
    adjoint I G (a * b)⁻¹ ∘L A +
      ((mfderiv I I (fun h : G => (a * b)⁻¹ * h) (a * b) : E →L[ℝ] E) ∘L
        ((mfderiv I I (fun h : G => h * b) a : E →L[ℝ] E) ∘L D₁ +
          (mfderiv I I (fun h : G => a * h) b : E →L[ℝ] E) ∘L D₂) :
        V →L[ℝ] GroupLieAlgebra I G) := by
  set Ab : E →L[ℝ] E := adjoint I G b⁻¹
  set Aa : E →L[ℝ] E := adjoint I G a⁻¹
  set Aab : E →L[ℝ] E := adjoint I G (a * b)⁻¹
  set La : E →L[ℝ] E := mfderiv I I (fun h : G => a⁻¹ * h) a
  set Lb : E →L[ℝ] E := mfderiv I I (fun h : G => b⁻¹ * h) b
  set Lab : E →L[ℝ] E := mfderiv I I (fun h : G => (a * b)⁻¹ * h) (a * b)
  set Rb : E →L[ℝ] E := mfderiv I I (fun h : G => h * b) a
  set La' : E →L[ℝ] E := mfderiv I I (fun h : G => a * h) b
  set A' : V →L[ℝ] E := A
  have k1 : Aab = Ab ∘L Aa :=
    (congrArg (adjoint I G) (mul_inv_rev a b)).trans (adjoint_mul_comp _ _)
  have k2 : Ab ∘L La = Lab ∘L Rb := adjoint_comp_mfderiv_mul_left a b
  have k3 : Lab ∘L La' = Lb := mfderiv_mul_left_comp_mul_left a b
  change Ab ∘L (Aa ∘L A' + La ∘L D₁) + Lb ∘L D₂ = Aab ∘L A' + Lab ∘L (Rb ∘L D₁ + La' ∘L D₂)
  rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_add, k1, ← k3,
    ← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc, k2, add_assoc]
  rfl

theorem uniqueMDiffWithinAt_ball (d : ℕ) (x : closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    UniqueMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)))
      (closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) x :=
  uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr <|
    uniqueDiffOn_convex (convex_closedBall 0 1)
      ⟨(0 : EuclideanSpace ℝ (Fin (d + 1))),
        mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds 0 one_pos)⟩ x.1 x.2

omit [LieGroup I ∞ G] in
/-- The derivative within `D` of `g` extended by `1` is that of a smooth representative of `g`. -/
theorem mfderivWithin_extend_eq (d : ℕ) (g : closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → G)
    (g' : EuclideanSpace ℝ (Fin (d + 1)) → G)
    (e : ∀ y : closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, g' y = g y)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) I (Function.extend Subtype.val g 1)
      (closedBall 0 1) x =
    mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) I g' (closedBall 0 1) x :=
  mfderivWithin_congr_of_mem (fun y hy => by
    rw [Subtype.val_injective.extend_apply g 1 ⟨y, hy⟩, ← e ⟨y, hy⟩]) x.2

theorem mfderivWithin_mul_ball (d : ℕ) (f g : EuclideanSpace ℝ (Fin (d + 1)) → G)
    (hf : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) I ∞ f (closedBall 0 1))
    (hg : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) I ∞ g (closedBall 0 1))
    (x : closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) I (fun y => f y * g y)
      (closedBall 0 1) x =
    (mfderiv I I (fun h : G => h * g x) (f x) : E →L[ℝ] E) ∘L
        (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) I f (closedBall 0 1) x :
          EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] E) +
      (mfderiv I I (fun h : G => f x * h) (g x) : E →L[ℝ] E) ∘L
        (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) I g (closedBall 0 1) x :
          EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] E) := by
  have hf' := (hf x x.2).mdifferentiableWithinAt (by simp)
  have hg' := (hg x x.2).mdifferentiableWithinAt (by simp)
  have hm : MDifferentiableAt (I.prod I) I (fun p : G × G => p.1 * p.2) (f x, g x) :=
    (contMDiff_mul I ∞).mdifferentiable (by simp) _
  have := mfderiv_comp_mfderivWithin (x : EuclideanSpace ℝ (Fin (d + 1))) hm (hf'.prodMk hg')
    (uniqueMDiffWithinAt_ball d x)
  simp only [Function.comp_def] at this
  rw [this, mfderivWithin_prodMk hf' hg' (uniqueMDiffWithinAt_ball d x),
    mfderiv_prod_eq_add_comp hm]
  ext v
  rfl

end LieGroupPlumbing

theorem vecCons_comp_swap {L : Type*} {n : ℕ} (a b : L) (r : Fin n → L) :
    Matrix.vecCons a (Matrix.vecCons b r) ∘ Equiv.swap 0 1 =
      Matrix.vecCons b (Matrix.vecCons a r) := by
  funext i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i
  · simp
  · simp
  · simp [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (Fin.succ_succ_ne_one j)]

theorem swap_zero_one_mk {n : ℕ} (i : ℕ) (h : i < n + 3) (h2 : 2 ≤ i) :
    Equiv.swap (⟨0, by omega⟩ : Fin (n + 3)) ⟨1, by omega⟩ ⟨i, h⟩ = ⟨i, h⟩ :=
  Equiv.swap_apply_of_ne_of_ne (by simp only [ne_eq, Fin.mk.injEq]; omega)
    (by simp only [ne_eq, Fin.mk.injEq]; omega)

/-- `ℝ³`, written as the model space `ℝ^{2k+3}` at `k = 0`. -/
abbrev R3 : Type := EuclideanSpace ℝ (Fin (2 * 0 + 3))

theorem tangentCoordChange_R3 (x y z : R3) :
    tangentCoordChange 𝓘(ℝ, R3) x y z = ContinuousLinearMap.id ℝ R3 := by
  rw [tangentCoordChange_def, extChartAt_model_space_eq_id, extChartAt_model_space_eq_id]
  simp [modelWithCornersSelf_coe, range_id, fderivWithin_univ]

/-- The standard volume form `det` on `ℝ³`. -/
def detForm : R3 [⋀^Fin (2 * 0 + 3)]→L[ℝ] ℝ where
  toAlternatingMap := (EuclideanSpace.basisFun (Fin (2 * 0 + 3)) ℝ).toBasis.det
  cont := by
    show Continuous fun m => (EuclideanSpace.basisFun (Fin (2 * 0 + 3)) ℝ).toBasis.det m
    simp only [Module.Basis.det_apply]
    exact Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j =>
      (LinearMap.continuous_of_finiteDimensional
        ((EuclideanSpace.basisFun (Fin (2 * 0 + 3)) ℝ).toBasis.coord i)).comp (continuous_apply j))

theorem detForm_frame : detForm (fun i => EuclideanSpace.single i 1) = 1 := by
  have : (fun i : Fin (2 * 0 + 3) => EuclideanSpace.single i (1 : ℝ)) =
      ⇑(EuclideanSpace.basisFun (Fin (2 * 0 + 3)) ℝ).toBasis := by
    funext i; simp
  rw [this]
  exact Module.Basis.det_self _

/-- The standard orientation of `ℝ³`. -/
def orientR3 : HQFT.ManifoldOrientation 𝓘(ℝ, R3) R3 where
  sign _ := 1
  eventually_coherent _ := Filter.Eventually.of_forall fun _ => by
    rw [tangentCoordChange_R3]
    simp

/-- Lebesgue measure and `det` on `ℝ³`. -/
def volR3 : ChernSimons.OrientedVolumeN (2 * 0 + 3) 𝓘(ℝ, R3) R3 orientR3 where
  μ := volume
  ν _ := detForm
  pos _ := by
    show (0 : ℝ) < ((1 : ℤˣ) : ℤ) * detForm fun i => EuclideanSpace.single i 1
    rw [detForm_frame]
    norm_num
  map_chart x := by
    simp only [tangentCoordChange_R3, ContinuousLinearMap.id_apply, extChartAt_model_space_eq_id,
      chartAt_self_eq, OpenPartialHomeomorph.refl_source, PartialEquiv.refl_target,
      Measure.restrict_univ, PartialEquiv.refl_coe, Measure.map_id]
    conv_lhs => rw [← withDensity_one (μ := (volume : Measure R3))]
    congr 1
    funext y
    show (1 : ENNReal) = ENNReal.ofReal |detForm fun i => EuclideanSpace.single i 1|
    rw [detForm_frame]
    simp
  continuousOn_chart x := by
    simp only [tangentCoordChange_R3, ContinuousLinearMap.id_apply]
    exact continuousOn_const

theorem adjoint_units_real (g : ℝˣ) :
    adjoint 𝓘(ℝ, ℝ) ℝˣ g = ContinuousLinearMap.id ℝ (GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) := by
  unfold adjoint
  rw [show (fun h : ℝˣ => g * h * g⁻¹) = id from funext fun h => by
    rw [mul_comm g h, mul_inv_cancel_right]; rfl, mfderiv_id]

/-- The invariant cubic form `J(a, b, c) = abc` on `Lie(ℝˣ) = ℝ`. -/
def cubeForm : invariantForms 𝓘(ℝ, ℝ) ℝˣ (0 + 3) :=
  ⟨MultilinearMap.mkPiAlgebra ℝ (Fin (0 + 3)) ℝ,
    fun σ x => Equiv.prod_comp σ (fun i => @id ℝ (x i)),
    fun g x => by simp only [adjoint_units_real]; rfl⟩

theorem cubeForm_apply (a b c : ℝ) (f : Fin 0 → GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) :
    cubeForm.1 (Matrix.vecCons (α := GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) a
      (Matrix.vecCons b (Matrix.vecCons c f))) = a * b * c := by
  show ∏ i : Fin 3, Matrix.vecCons a (Matrix.vecCons b (Matrix.vecCons c f)) i = _
  simp [Fin.prod_univ_three, mul_assoc]

/-- The unit cube `[0, 1]³ ⊆ ℝ³`. -/
def unitCube : Set R3 := WithLp.ofLp ⁻¹' Icc 0 1

theorem measurableSet_unitCube : MeasurableSet unitCube :=
  (PiLp.volume_preserving_ofLp (Fin (2 * 0 + 3))).measurable measurableSet_Icc

theorem volume_unitCube : volume unitCube = 1 := by
  rw [unitCube, (PiLp.volume_preserving_ofLp (Fin (2 * 0 + 3))).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp

/-- The `𝔤`-valued 1-form `A = 1_{[0,1]³} dp₂` on `ℝ³`. -/
def cubeA (p : R3) : TangentSpace 𝓘(ℝ, R3) p →L[ℝ] GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ :=
  by classical exact if p ∈ unitCube then EuclideanSpace.proj (2 : Fin (2 * 0 + 3)) else 0

theorem integral_one_sub_sq : ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 = 1 / 3 := by
  rw [intervalIntegral.integral_comp_sub_left (fun t => t ^ 2) 1, integral_pow]
  norm_num

theorem sum_perm_three (f : Fin (2 * 0 + 3) → Fin (2 * 0 + 3) → ℝ) :
    ∑ σ : Equiv.Perm (Fin (2 * 0 + 3)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      (f 0 (σ 0) * f 1 (σ 1) * f 2 (σ 2)) = (Matrix.of f).det := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, Fin.prod_univ_three]
  simp [Matrix.transpose_apply, mul_assoc]

theorem sum_perm_cube : ∑ σ : Equiv.Perm (Fin (2 * 0 + 3)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
    ((EuclideanSpace.proj 0 + EuclideanSpace.proj 1 : R3 →L[ℝ] ℝ)
        (EuclideanSpace.single (σ ⟨0, by norm_num⟩) 1) *
      (EuclideanSpace.proj 0 - EuclideanSpace.proj 1 : R3 →L[ℝ] ℝ)
        (EuclideanSpace.single (σ ⟨1, by norm_num⟩) 1) *
      (EuclideanSpace.proj 2 : R3 →L[ℝ] ℝ) (EuclideanSpace.single (σ ⟨2, by norm_num⟩) 1)) =
    -2 := by
  refine (sum_perm_three fun i j => ![(EuclideanSpace.proj 0 + EuclideanSpace.proj 1 :
    R3 →L[ℝ] ℝ), EuclideanSpace.proj 0 - EuclideanSpace.proj 1, EuclideanSpace.proj 2] i
      (EuclideanSpace.single j 1)).trans ?_
  refine (Matrix.det_fin_three _).trans ?_
  simp
  norm_num

section Generic

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {F HM : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ F HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- The bracket of `𝔤^M` is pointwise in the source's order: `⁅x, y⁆(p) = ⁅x(p), y(p)⁆`. -/
theorem currentAlgebra_bracket_apply [FiniteDimensional ℝ E] [CompleteSpace E]
    [LieGroup I (minSmoothness ℝ 3) G] (x y : currentAlgebra (IM := IM) (M := M) I G) (p : M) :
    (⁅x, y⁆ : currentAlgebra (IM := IM) (M := M) I G).1 p = ⁅x.1 p, y.1 p⁆ :=
  rfl

/-- Evaluation at `p ∈ M` is a Lie algebra map `ev_p : 𝔤^M → 𝔤 = GroupLieAlgebra I G`. -/
def currentAlgebraEval [FiniteDimensional ℝ E] [CompleteSpace E]
    [LieGroup I (minSmoothness ℝ 3) G] (p : M) :
    currentAlgebra (IM := IM) (M := M) I G →ₗ⁅ℝ⁆ GroupLieAlgebra I G where
  toFun x := x.1 p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {x y} := currentAlgebra_bracket_apply x y p

/-- Degenerate case: on a point `M = ℝ⁰` every map is smooth, so `𝔤^M` is all of `M → 𝔤`. -/
theorem currentAlgebra_point_eq_top [FiniteDimensional ℝ E] [CompleteSpace E]
    [LieGroup I (minSmoothness ℝ 3) G] :
    currentAlgebra (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 0))) (M := EuclideanSpace ℝ (Fin 0)) I G =
      ⊤ := by
  refine eq_top_iff.mpr fun f _ => ?_
  have h : (@id (EuclideanSpace ℝ (Fin 0) → E) f) = fun _ => f 0 :=
    funext fun y => congrArg f (Subsingleton.elim y 0)
  show ContMDiff _ _ _ (@id (EuclideanSpace ℝ (Fin 0) → E) f)
  rw [h]
  exact contMDiff_const

/-- The current group `G^M = C^∞(M, G)`, Mathlib's `ContMDiffMap.group`, has the pointwise product
and inverse of the source. -/
theorem currentGroup_mul_inv_apply [LieGroup I ∞ G] (f g : C^∞⟮IM, M; I, G⟯) (p : M) :
    (f * g) p = f p * g p ∧ f⁻¹ p = (f p)⁻¹ :=
  ⟨rfl, rfl⟩

end Generic

/-- `t ↦ |t|` is continuous but not smooth, so it is not in the current algebra `𝔤^ℝ` of
`𝔤 = Lie(ℝˣ) = ℝ`. -/
theorem abs_not_mem_currentAlgebra :
    (abs : ℝ → ℝ) ∉ currentAlgebra (IM := 𝓘(ℝ, ℝ)) (M := ℝ) 𝓘(ℝ, ℝ) ℝˣ := fun h =>
  not_differentiableAt_abs_zero ((contMDiff_iff_contDiff.mp h).differentiable (by simp) 0)

/-- The non-constant smooth map `id : ℝ → ℝ = Lie(ℝˣ)` lies in the current algebra `𝔤^ℝ`. -/
theorem id_mem_currentAlgebra :
    (id : ℝ → ℝ) ∈ currentAlgebra (IM := 𝓘(ℝ, ℝ)) (M := ℝ) 𝓘(ℝ, ℝ) ℝˣ :=
  contMDiff_id

/-- `x ↦ 1 + |x₀|` on `D³` is continuous but not smooth at the centre, so not in `G_D`. -/
theorem absBall_not_mem_ballMapGroup :
    (fun x : B³ => Units.mk0 (1 + |(x : EuclideanSpace ℝ (Fin (2 + 1))) 0|)
      (one_add_abs_ne_zero _)) ∉ ballMapGroup 𝓘(ℝ, ℝ) ℝˣ 2 := by
  rintro ⟨g', hg', hg'eq⟩
  have h2 : ContDiffOn ℝ ∞ (Units.val ∘ g') (closedBall 0 1) :=
    contMDiffOn_iff_contDiffOn.mp (Units.contMDiff_val.comp_contMDiffOn hg')
  have h3 : DifferentiableAt ℝ (Units.val ∘ g') 0 :=
    (h2.contDiffAt (closedBall_mem_nhds 0 one_pos)).differentiableAt (by simp)
  have h4 : (fun x : EuclideanSpace ℝ (Fin (2 + 1)) => 1 + |x 0|) =ᶠ[𝓝 0] (Units.val ∘ g') := by
    filter_upwards [closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin (2 + 1))) one_pos] with x hx
    have e : g' x = _ := hg'eq ⟨x, hx⟩
    simp [e]
  have h5 : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin (2 + 1)) => 1 + |x 0|)
      ((0 : ℝ) • EuclideanSpace.single 0 1) := by
    rw [zero_smul]
    exact h3.congr_of_eventuallyEq h4
  have h6 := (h5.comp (0 : ℝ) (differentiableAt_id.smul_const
    (EuclideanSpace.single (0 : Fin (2 + 1)) (1 : ℝ)))).sub_const 1
  exact not_differentiableAt_abs_zero (by simpa [Function.comp_def] using h6)

/-- The bump restricted to `D³` is in the gauge group: smooth on the ball and `1` on `S²` (it is `2`
at the centre, so it is not the identity). -/
theorem bump_mem_gaugeGroup : (fun x : B³ => bump x) ∈ gaugeGroup 𝓘(ℝ, ℝ) ℝˣ 2 :=
  ⟨⟨bump, contMDiff_bump.contMDiffOn, fun _ => rfl⟩, fun x hx => Units.ext (by simp [bump, hx])⟩

/-- The constant map `2` is in `G_D` but not in the gauge group: it is not `1` on `S²`. -/
theorem constTwo_mem_ballMapGroup_not_mem_gaugeGroup :
    (fun _ : B³ => Units.mk0 (2 : ℝ) two_ne_zero) ∈ ballMapGroup 𝓘(ℝ, ℝ) ℝˣ 2 ∧
      (fun _ : B³ => Units.mk0 (2 : ℝ) two_ne_zero) ∉ gaugeGroup 𝓘(ℝ, ℝ) ℝˣ 2 := by
  refine ⟨⟨fun _ => Units.mk0 2 two_ne_zero, contMDiffOn_const, fun _ => rfl⟩, ?_⟩
  rintro ⟨-, h⟩
  have := congrArg Units.val (h northPole norm_northPole)
  norm_num at this

/-- The case `d = 0`, `D = [-1, 1]`, `S⁰ = {±1}`: the bump `1 + (1 - x²)²` is in the gauge group
(it is `1` at `±1`) and is not constant (it is `2` at `0`). -/
theorem bumpInterval_mem_gaugeGroup :
    (fun x : closedBall (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 => bumpInterval x) ∈
        gaugeGroup 𝓘(ℝ, ℝ) ℝˣ 0 ∧ (bumpInterval 0 : ℝ) = 2 :=
  ⟨⟨⟨bumpInterval, contMDiff_bumpInterval.contMDiffOn, fun _ => rfl⟩,
    fun x hx => Units.ext (by simp [bumpInterval, hx])⟩, by norm_num [bumpInterval]⟩

section Generic

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

/-- The gauge group `𝒢` is a normal subgroup of `G_D`. -/
theorem gaugeGroup_normal (d : ℕ) :
    ((gaugeGroup I G d).subgroupOf (ballMapGroup I G d)).Normal :=
  ⟨fun n hn g => by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    obtain ⟨-, h1⟩ := hn
    refine ⟨(g * n * g⁻¹).2, fun x hx => ?_⟩
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Pi.mul_apply, Pi.inv_apply, h1 x hx, mul_one,
      mul_inv_cancel]⟩

end Generic

section Generic

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

/-- A constant gauge transformation `c` acts by `Ad_{c⁻¹}` alone: `A^c = Ad_{c⁻¹} A`. -/
theorem gaugeAct_const (d : ℕ) (c : G)
    (A : closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 →
      EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] GroupLieAlgebra I G)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    gaugeAct I G d (fun _ => c) A x = adjoint I G c⁻¹ ∘L A x := by
  have h : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) I
      (Function.extend Subtype.val
        (fun _ : closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => c) 1)
      (closedBall 0 1) x = 0 := by
    rw [mfderivWithin_congr_of_mem (f := fun _ => c)
      (fun y hy => Subtype.val_injective.extend_apply _ _ ⟨y, hy⟩) x.2, mfderivWithin_const]
    exact rfl
  simp only [gaugeAct, h]
  exact (congrArg (adjoint I G c⁻¹ ∘L A x + ·) (ContinuousLinearMap.comp_zero _)).trans
    (add_zero _)

/-- The identity gauge transformation acts trivially: `A^1 = A`. -/
theorem gaugeAct_one (d : ℕ)
    (A : closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 →
      EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] GroupLieAlgebra I G) :
    gaugeAct I G d 1 A = A := by
  funext x
  refine (gaugeAct_const d 1 A x).trans ?_
  rw [inv_one, adjoint_one_id]
  exact ContinuousLinearMap.id_comp _

/-- The gauge action is a right action of `G_D`: `(A^{g₁})^{g₂} = A^{g₁g₂}`. -/
theorem gaugeAct_gaugeAct (d : ℕ) (g₁ g₂ : closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → G)
    (h₁ : g₁ ∈ ballMapGroup I G d) (h₂ : g₂ ∈ ballMapGroup I G d)
    (A : closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 →
      EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] GroupLieAlgebra I G)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    gaugeAct I G d g₂ (gaugeAct I G d g₁ A) x = gaugeAct I G d (g₁ * g₂) A x := by
  obtain ⟨f₁, s₁, e₁⟩ := h₁
  obtain ⟨f₂, s₂, e₂⟩ := h₂
  have e : ∀ y : closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      (fun z => f₁ z * f₂ z) y = (g₁ * g₂) y := fun y => by
    simp only [Pi.mul_apply, e₁, e₂]
  have hm := mfderivWithin_mul_ball d f₁ f₂ s₁ s₂ x
  rw [e₁ x, e₂ x] at hm
  simp only [gaugeAct]
  rw [mfderivWithin_extend_eq d g₁ f₁ e₁ x, mfderivWithin_extend_eq d g₂ f₂ e₂ x,
    mfderivWithin_extend_eq d (g₁ * g₂) (fun z => f₁ z * f₂ z) e x, hm]
  exact gaugeAct_key (g₁ x) (g₂ x) (A x) _ _

end Generic

section Generic

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [CompleteSpace E] [LieGroup I ∞ G] [LieGroup I (minSmoothness ℝ 3) G]
  {k : ℕ} {HN : Type*} [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (2 * k + 3))) HN} {N : Type*}
  [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N] [MeasurableSpace N]
  {o : HQFT.ManifoldOrientation IN N}

/-- The descent cocycle vanishes when `x` is constant (`dx = 0`). -/
theorem descentCocycle_const_left (J : invariantForms I G (k + 3)) (c : ℝ)
    (V : ChernSimons.OrientedVolumeN (2 * k + 3) IN N o)
    (x y : currentAlgebra (IM := IN) (M := N) I G) (v : GroupLieAlgebra I G)
    (hx : ∀ p, x.1 p = v) (A : ∀ p : N, TangentSpace IN p →L[ℝ] GroupLieAlgebra I G) :
    descentCocycle J c V x y A = 0 := by
  have h0 : ∀ (p : N) (w : EuclideanSpace ℝ (Fin (2 * k + 3))),
      mfderiv IN 𝓘(ℝ, E) (@id (N → E) x.1) p w = (0 : GroupLieAlgebra I G) := by
    intro p w
    rw [show @id (N → E) x.1 = fun _ => @id E v from funext hx, mfderiv_const]
    exact rfl
  have hJ : ∀ w : Fin (k + 2) → GroupLieAlgebra I G,
      J.1 (Matrix.vecCons (0 : GroupLieAlgebra I G) w) = 0 :=
    fun w => J.1.map_coord_zero 0 (by simp)
  simp only [descentCocycle, h0, hJ, mul_zero, Finset.sum_const_zero,
    intervalIntegral.integral_zero, zero_div, integral_zero]

/-- The descent cocycle is alternating: `a(y, x; A) = -a(x, y; A)`. -/
theorem descentCocycle_swap (J : invariantForms I G (k + 3)) (c : ℝ)
    (V : ChernSimons.OrientedVolumeN (2 * k + 3) IN N o)
    (x y : currentAlgebra (IM := IN) (M := N) I G)
    (A : ∀ p : N, TangentSpace IN p →L[ℝ] GroupLieAlgebra I G) :
    descentCocycle J c V y x A = -descentCocycle J c V x y A := by
  unfold descentCocycle
  rw [← mul_neg, ← integral_neg]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only
  rw [← neg_div, ← intervalIntegral.integral_neg]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [← mul_neg, ← Finset.sum_neg_distrib,
    ← Equiv.sum_comp (Equiv.mulRight (Equiv.swap (⟨0, by omega⟩ : Fin (2 * k + 3)) ⟨1, by omega⟩))]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  have key : ∀ (a b : GroupLieAlgebra I G) (r : Fin (k + 1) → GroupLieAlgebra I G),
      J.1 (Matrix.vecCons b (Matrix.vecCons a r)) = J.1 (Matrix.vecCons a (Matrix.vecCons b r)) :=
    fun a b r => (congrArg J.1 (vecCons_comp_swap a b r)).symm.trans (J.2.1 _ _)
  simp (disch := omega) only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right, swap_zero_one_mk, Equiv.Perm.sign_mul,
    Equiv.Perm.sign_swap (show (⟨0, by omega⟩ : Fin (2 * k + 3)) ≠ ⟨1, by omega⟩ by simp)]
  refine (congrArg (_ * ·) (key _ _ _)).trans ?_
  push_cast
  ring

end Generic

/-- A linear map `ℝ³ → ℝ` as a current. -/
def linCurrent (l : R3 →L[ℝ] ℝ) : currentAlgebra (IM := 𝓘(ℝ, R3)) (M := R3) 𝓘(ℝ, ℝ) ℝˣ :=
  ⟨⇑l, l.contDiff.contMDiff⟩

theorem mfderiv_linCurrent (l : R3 →L[ℝ] ℝ) (p : R3) :
    mfderiv 𝓘(ℝ, R3) 𝓘(ℝ, ℝ) (@id (R3 → ℝ) (linCurrent l).1) p = l := by
  rw [mfderiv_eq_fderiv]
  exact l.fderiv

/-- A nonzero value: on `ℝ³` (`k = 0`, `J(a, b, c) = abc` on `Lie(ℝˣ) = ℝ`, `c = 1`), with
`x = p₀ + p₁`, `y = p₀ - p₁` and `A = 1_{[0,1]³} dp₂`,
`a(x, y; A) = ∫₀¹ (1 - t)² dt · det(dx, dy, A) · vol [0, 1]³ = (1/3)(-2)(1) = -2/3`. -/
theorem descentCocycle_cube :
    descentCocycle cubeForm 1 volR3
      (linCurrent (EuclideanSpace.proj 0 + EuclideanSpace.proj 1))
      (linCurrent (EuclideanSpace.proj 0 - EuclideanSpace.proj 1)) cubeA = -2 / 3 := by
  have hval : ∫ p, unitCube.indicator (fun _ => (-2 / 3 : ℝ)) p ∂volR3.μ = -2 / 3 := by
    rw [show volR3.μ = volume from rfl, integral_indicator_const _ measurableSet_unitCube,
      measureReal_def, volume_unitCube]
    simp
  unfold descentCocycle
  rw [one_mul]
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)) hval
  show _ / detForm (fun i => EuclideanSpace.single i 1) = _
  rw [detForm_frame, div_one]
  simp only [mfderiv_linCurrent]
  refine Eq.trans (intervalIntegral.integral_congr (g := fun t => (1 - t) ^ 2 *
      unitCube.indicator (fun _ => (-2 : ℝ)) p) fun t _ => ?_) ?_
  · refine congrArg ((1 - t) ^ 2 * ·) ?_
    refine Eq.trans (Finset.sum_congr rfl fun σ _ =>
      congrArg (((Equiv.Perm.sign σ : ℤ) : ℝ) * ·) (cubeForm_apply _ _ _ _)) ?_
    by_cases hp : p ∈ unitCube
    · simp only [cubeA, hp, ↓reduceIte, Set.indicator_of_mem hp]
      exact sum_perm_cube
    · simp only [cubeA, hp, ↓reduceIte, Set.indicator_of_notMem hp]
      exact Finset.sum_eq_zero fun σ _ => mul_eq_zero_of_right _ (mul_eq_zero_of_right _ rfl)
  · rw [intervalIntegral.integral_mul_const, integral_one_sub_sq]
    by_cases hp : p ∈ unitCube
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
      norm_num
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, mul_zero]

end LieGroup

