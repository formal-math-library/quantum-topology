import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.Classify
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.Shrink
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold.Orientation.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The polar tube about the unit circle of `ℂ × ℂ`

The map `(a, θ) ↦ (exp a₂ • θ, a₀ + i a₁)` is a diffeomorphism of the model tube about a circle
onto `(ℂ \ 0) × ℂ`.  It carries the reflection of the model in the second coordinate to the
conjugation of the second plane and the turn of the model to multiplication of the second plane
by `z / ‖z‖`.  Composed with any local diffeomorphism into an oriented four-manifold it is, up to
that reflection, positive.
-/

open Set Function
open HandleCalculus.Wall
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace DiscEmbedding

attribute [local instance] finrank_real_complex_fact'

/-- The point of the circle in the direction of a complex number, and `1` at the origin. -/
def circleDirection (z : ℂ) : Circle := Circle.exp z.arg

theorem coe_circleDirection {z : ℂ} (h : z ≠ 0) : (circleDirection z : ℂ) = (‖z‖⁻¹ : ℝ) • z := by
  have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h)
  rw [circleDirection, Circle.coe_exp, Complex.real_smul, Complex.ofReal_inv, eq_inv_mul_iff_mul_eq₀ hn]
  exact Complex.norm_mul_exp_arg_mul_I z

/-- The direction is smooth off the origin. -/
theorem contMDiffAt_circleDirection {z : ℂ} (hz : z ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 1) ∞ circleDirection z := by
  let U : TopologicalSpace.Opens ℂ := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  refine (contMDiffAt_subtype_iff (U := U) (x := ⟨z, hz⟩)).1 (ContMDiff.contMDiffAt ?_)
  have hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun u : U => (‖(u : ℂ)‖⁻¹ : ℝ) • (u : ℂ) := fun u =>
    (contMDiffAt_subtype_iff (f := fun w : ℂ => (‖w‖⁻¹ : ℝ) • w)).2
      ((((contDiffAt_norm ℝ u.2).inv (norm_ne_zero_iff.2 u.2)).smul contDiffAt_id).contMDiffAt)
  have hmem : ∀ u : U, (‖(u : ℂ)‖⁻¹ : ℝ) • (u : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := fun u =>
    mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm u.2)
  exact (hf.codRestrict_sphere hmem).congr fun u => Subtype.ext (coe_circleDirection u.2)

theorem circleDirection_exp_smul (t : ℝ) (θ : Circle) :
    circleDirection (Real.exp t • (θ : ℂ)) = θ := by
  have h : Real.exp t • (θ : ℂ) ≠ 0 :=
    smul_ne_zero (Real.exp_pos t).ne' θ.coe_ne_zero
  refine Subtype.ext ?_
  rw [coe_circleDirection h, norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos t), inv_smul_smul₀ (Real.exp_pos t).ne']

/-- The polar tube. -/
def polarTube (p : CircleModel) : ℂ × ℂ :=
  (Real.exp (p.1 2) • (p.2 : ℂ), Complex.equivRealProdCLM.symm (p.1 0, p.1 1))

/-- The inverse of the polar tube. -/
def polarTubeInv (q : ℂ × ℂ) : CircleModel :=
  (!₂[q.2.re, q.2.im, Real.log ‖q.1‖], circleDirection q.1)

theorem polarTube_fst_ne_zero (p : CircleModel) : (polarTube p).1 ≠ 0 :=
  smul_ne_zero (Real.exp_pos _).ne' p.2.coe_ne_zero

theorem polarTubeInv_polarTube (p : CircleModel) : polarTubeInv (polarTube p) = p := by
  refine Prod.ext ?_ (circleDirection_exp_smul _ _)
  ext i
  fin_cases i <;> simp [polarTube, polarTubeInv, Complex.equivRealProdCLM_symm_apply,
    Circle.norm_coe]

theorem polarTube_polarTubeInv {q : ℂ × ℂ} (h : q.1 ≠ 0) : polarTube (polarTubeInv q) = q := by
  refine Prod.ext ?_ ?_
  · simp [polarTube, polarTubeInv, coe_circleDirection h, Real.exp_log (norm_pos_iff.2 h),
      ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h))]
  · simp [polarTube, polarTubeInv, Complex.equivRealProdCLM_symm_apply]

theorem injective_polarTube : Injective polarTube :=
  LeftInverse.injective polarTubeInv_polarTube

theorem contMDiff_polarTube : ContMDiff ((𝓡 3).prod (𝓡 1)) 𝓘(ℝ, ℂ × ℂ) ∞ polarTube := by
  have hc : ∀ i : Fin 3, ContMDiff ((𝓡 3).prod (𝓡 1)) 𝓘(ℝ) ∞ fun p : CircleModel => p.1 i :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contMDiff.comp contMDiff_fst
  refine (((Real.contDiff_exp.contMDiff).comp (hc 2)).smul
    (contMDiff_coe_sphere.comp contMDiff_snd)).prodMk_space ?_
  exact Complex.equivRealProdCLM.symm.contDiff.contMDiff.comp ((hc 0).prodMk_space (hc 1))

theorem contMDiffAt_polarTubeInv {q : ℂ × ℂ} (h : q.1 ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) ((𝓡 3).prod (𝓡 1)) ∞ polarTubeInv q := by
  refine ContMDiffAt.prodMk ?_ ((contMDiffAt_circleDirection h).comp q
    contDiff_fst.contMDiff.contMDiffAt)
  refine ContDiffAt.contMDiffAt (contDiffAt_piLp' (p := 2) fun i => ?_)
  fin_cases i
  · exact (Complex.reCLM.contDiff.comp contDiff_snd).contDiffAt
  · exact (Complex.imCLM.contDiff.comp contDiff_snd).contDiffAt
  · exact ((contDiffAt_norm ℝ h).comp q contDiffAt_fst).log (norm_ne_zero_iff.2 h)

/-- The polar tube as a partial diffeomorphism. -/
def polarTubePartial : PartialDiffeomorph ((𝓡 3).prod (𝓡 1)) 𝓘(ℝ, ℂ × ℂ) CircleModel (ℂ × ℂ) ∞ where
  toFun := polarTube
  invFun := polarTubeInv
  source := univ
  target := {q | q.1 ≠ 0}
  map_source' p _ := polarTube_fst_ne_zero p
  map_target' _ _ := mem_univ _
  left_inv' p _ := polarTubeInv_polarTube p
  right_inv' _ h := polarTube_polarTubeInv h
  open_source := isOpen_univ
  open_target := isOpen_ne.preimage continuous_fst
  contMDiffOn_toFun := contMDiff_polarTube.contMDiffOn
  contMDiffOn_invFun := fun _ h => (contMDiffAt_polarTubeInv h).contMDiffWithinAt

theorem isLocalDiffeomorph_polarTube :
    IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) 𝓘(ℝ, ℂ × ℂ) ∞ polarTube :=
  fun p => ⟨polarTubePartial, mem_univ p, fun _ _ => rfl⟩

/-- The core of the polar tube is the unit circle. -/
theorem polarTube_core (θ : Circle) : polarTube (0, θ) = ((θ : ℂ), 0) := by
  simp [polarTube, Complex.equivRealProdCLM_symm_apply]

/-- The reflection of the normal space in the second coordinate. -/
def mirrorNormal : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (ℝ ∙ (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3)))ᗮ.reflection

theorem mirrorNormal_apply (a : EuclideanSpace ℝ (Fin 3)) :
    mirrorNormal a = !₂[a 0, -(a 1), a 2] := by
  rw [mirrorNormal, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  ext i
  fin_cases i <;> simp [EuclideanSpace.inner_single_left]
  ring

/-- The reflection of the model tube in the second coordinate, or the identity. -/
def mirrorModel (b : Bool) (p : CircleModel) : CircleModel :=
  if b then (mirrorNormal p.1, p.2) else p

/-- The conjugation of the second plane, or the identity. -/
def conjSnd (b : Bool) : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ :=
  if b then (ContinuousLinearEquiv.refl ℝ ℂ).prodCongr Complex.conjCLE
  else ContinuousLinearEquiv.refl ℝ (ℂ × ℂ)

theorem polarTube_mirrorModel (b : Bool) (p : CircleModel) :
    polarTube (mirrorModel b p) = conjSnd b (polarTube p) := by
  cases b
  · rfl
  · simp [mirrorModel, conjSnd, polarTube, mirrorNormal_apply,
      Complex.equivRealProdCLM_symm_apply]

theorem mirrorModel_mirrorModel (b : Bool) (p : CircleModel) :
    mirrorModel b (mirrorModel b p) = p := by
  cases b
  · rfl
  · simp [mirrorModel, mirrorNormal]

theorem mirrorModel_core (b : Bool) (θ : Circle) : mirrorModel b (0, θ) = (0, θ) := by
  cases b
  · rfl
  · simp [mirrorModel]

theorem mirrorModel_squash (b : Bool) (r : ℝ) (p : CircleModel) :
    mirrorModel b (squash r p.1, p.2) = (squash r (mirrorModel b p).1, (mirrorModel b p).2) := by
  cases b
  · rfl
  · simp [mirrorModel, squash, mirrorNormal.norm_map, map_smul]

theorem axialTwist_squash (r : ℝ) (θ : Circle) (a : EuclideanSpace ℝ (Fin 3)) :
    axialTwist θ (squash r a) = squash r (axialTwist θ a) := by
  have h : ‖axialTwist θ a‖ = ‖a‖ := by rw [axialTwist_apply, BordismB.norm_axialRotation]
  simp only [squash, h, map_smul]

/-- The turn of the model tube multiplies the second plane by the direction of the first
coordinate. -/
theorem polarTube_twist (p : CircleModel) :
    polarTube (axialTwist p.2 p.1, p.2) =
      ((polarTube p).1, (circleDirection (polarTube p).1 : ℂ) * (polarTube p).2) := by
  have h2 : (axialTwist p.2 p.1 : EuclideanSpace ℝ (Fin 3)) 2 = p.1 2 := by
    simp [axialTwist_apply, BordismB.axialRotation]
  have hd : circleDirection (polarTube p).1 = p.2 := circleDirection_exp_smul _ _
  rw [hd]
  refine Prod.ext (by simp [polarTube, h2]) ?_
  simp [polarTube, axialTwist_apply, BordismB.axialRotation, Complex.equivRealProdCLM_symm_apply,
    Complex.ext_iff]
  ring

/-- A local diffeomorphism of the model tube is, up to the reflection, positive. -/
theorem exists_preserves_mirrorModel {Z : ClosedFour} {T : CircleModel → Z.carrier}
    (hT : IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) ∞ T) :
    ∃ b, ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation).Preserves
      Z.orientation (T ∘ mirrorModel b) := by
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg
    ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation) Z.orientation
    (by simp : (1 : WithTop ℕ∞) ≤ ∞) (U := univ) isPreconnected_univ (fun p _ => hT p) with h | h
  · exact ⟨false, fun p => h p trivial⟩
  · refine ⟨true, fun p => ?_⟩
    have hm : LinearMap.det (mirrorNormal.toContinuousLinearEquiv.toLinearEquiv :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) < 0 := by
      refine (Submodule.det_reflection _).trans_lt ?_
      rw [Submodule.orthogonal_orthogonal, finrank_span_singleton (by simp)]
      norm_num
    have hA : (Manifold.Orientation.euclidean 3).PreservesAt (-Manifold.Orientation.euclidean 3)
        mirrorNormal p.1 :=
      (Manifold.Orientation.euclidean_reverses_continuousLinearEquiv_iff
        mirrorNormal.toContinuousLinearEquiv).2 hm p.1
    have hAd : MDifferentiableAt (𝓡 3) (𝓡 3) mirrorNormal p.1 :=
      (mirrorNormal.toContinuousLinearEquiv.contDiff (n := ∞)).contMDiff.mdifferentiable
        (by simp) _
    have h1 := Manifold.Orientation.PreservesAt.prodMap hA
      (Surface.circleOrientation.preservesAt_id p.2) hAd mdifferentiableAt_id
    rw [Manifold.Orientation.neg_prod] at h1
    have h2 := Manifold.Orientation.preservesAt_neg_neg_iff.2 (h (mirrorNormal p.1, p.2) trivial)
    rw [Manifold.Orientation.neg_neg] at h2
    exact Manifold.Orientation.PreservesAt.comp h2 h1
      ((hT _).contMDiffAt.mdifferentiableAt (by simp)) (hAd.prodMap mdifferentiableAt_id)

end DiscEmbedding
