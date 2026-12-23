/-
The Gluck twist as an oriented diffeomorphism.
-/
import Canon.Lemmas.Bordism.GluckCriterion.TwistScaling
import Canon.Lemmas.Bordism.ThickenedCircle
import Canon.Lemmas.Manifold.SphereConnected

/-!
# The Gluck twist is an oriented diffeomorphism

* `BordismB.exists_gluckTwistDiffeo`: on the closed oriented manifold model of `S² × S¹` there is
  an orientation preserving diffeomorphism which is the Gluck twist in the product coordinates.
* `BordismB.exists_gluckTwist_datum`: the same with the manifold and the identification existential.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

open Manifold.CircleSurgery

/-- The Gluck twist is a diffeomorphism of the model of `S² × S¹` preserving orientation. -/
theorem exists_gluckTwistDiffeo :
    ∃ τ : SphereCircle.manifold.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereCircle.manifold.carrier,
      SphereCircle.manifold.orientation.Preserves SphereCircle.manifold.orientation τ ∧
      ∀ y, SphereCircle.prod (τ y) = gluckTwist (SphereCircle.prod y) := by
  have hsm : ∀ f : Circle → Circle, ContMDiff (𝓡 1) (𝓡 1) ∞ f →
      ContMDiff ((𝓡 2).prod (𝓡 1)) ((𝓡 2).prod (𝓡 1)) ∞
        (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle =>
          ((gluckTwist (p.1, f p.2)).1, p.2)) := fun f hf p => by
    refine ContMDiffAt.prodMk ?_ contMDiffAt_snd
    simp only [← Manifold.TwistFamily.fibreScale_coe_circle]
    exact ContMDiffAt.comp (g := fun q : ℂ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        Manifold.TwistFamily.fibreScale q.1 q.2)
      (f := fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle =>
        ((f q.2 : ℂ), q.1)) p
      (Manifold.TwistFamily.contMDiffAt_fibreScale (Circle.coe_ne_zero (f p.2)))
      (((Manifold.contMDiff_circle_coe.comp hf).comp
        contMDiff_snd).contMDiffAt.prodMk contMDiffAt_fst)
  have hinv : ∀ (θ η : Circle) (s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), θ * η = 1 →
      (gluckTwist ((gluckTwist (s, η)).1, θ)).1 = s := fun θ η s h => by
    have h1 := congrArg Complex.re (congrArg Subtype.val h)
    have h2 := congrArg Complex.im (congrArg Subtype.val h)
    simp only [Circle.coe_mul, Complex.mul_re, Complex.mul_im, Circle.coe_one, Complex.one_re,
      Complex.one_im] at h1 h2
    refine Subtype.ext ?_
    ext i
    fin_cases i <;> simp [gluckTwist, axialRotation]
    · linear_combination (s : EuclideanSpace ℝ (Fin 3)) 0 * h1 -
        (s : EuclideanSpace ℝ (Fin 3)) 1 * h2
    · linear_combination (s : EuclideanSpace ℝ (Fin 3)) 1 * h1 +
        (s : EuclideanSpace ℝ (Fin 3)) 0 * h2
  let Γ : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)
      ≃ₘ^∞⟮(𝓡 2).prod (𝓡 1), (𝓡 2).prod (𝓡 1)⟯
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) :=
    { toFun := gluckTwist
      invFun := fun p => ((gluckTwist (p.1, p.2⁻¹)).1, p.2)
      left_inv := fun p => Prod.ext (hinv p.2⁻¹ p.2 p.1 (inv_mul_cancel p.2)) rfl
      right_inv := fun p => Prod.ext (hinv p.2 p.2⁻¹ p.1 (mul_inv_cancel p.2)) rfl
      contMDiff_toFun := hsm id contMDiff_id
      contMDiff_invFun := hsm (fun θ => θ⁻¹) (contMDiff_inv (n := ∞) (G := Circle) (𝓡 1)) }
  let N : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 2 1, by simp⟩
  have hN : ∀ θ, gluckTwist (N, θ) = (N, θ) := fun θ => by
    refine Prod.ext (Subtype.ext ?_) rfl
    ext i
    fin_cases i <;> simp [gluckTwist, axialRotation, N]
  have h1 : ∀ s, gluckTwist (s, 1) = (s, 1) := fun s => by
    refine Prod.ext (Subtype.ext ?_) rfl
    ext i
    fin_cases i <;> simp [gluckTwist, axialRotation]
  have hΓ : ((Manifold.sphereOrientation 2).prod Surface.circleOrientation).Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) Γ := by
    have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      Manifold.connectedSpace_sphere 2
    have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
    refine Manifold.Orientation.preserves_of_connected Γ.isLocalDiffeomorph (x₀ := (N, 1))
      (Manifold.Orientation.preservesAt_of_det_mfderiv_pos
        (o₂ := (Manifold.sphereOrientation 2).prod Surface.circleOrientation) rfl
        (congr_arg_heq ((Manifold.sphereOrientation 2).prod Surface.circleOrientation).toFun
          (hN 1)).eq (D := ContinuousLinearMap.id ℝ _) (ContinuousLinearMap.ext fun v => ?_) ?_)
    · obtain ⟨a, b⟩ := v
      refine (mfderiv_prod_eq_add_apply (f := Γ) (Γ.contMDiff.mdifferentiableAt (by simp))).trans ?_
      have ea : mfderiv (𝓡 2) ((𝓡 2).prod (𝓡 1)) (fun z => Γ (z, (1 : Circle))) N a = (a, 0) := by
        rw [show (fun z => Γ (z, (1 : Circle))) = fun z => (z, (1 : Circle)) from funext h1,
          mfderiv_prod_left]
        rfl
      have eb : mfderiv (𝓡 1) ((𝓡 2).prod (𝓡 1)) (fun z => Γ (N, z)) (1 : Circle) b = (0, b) := by
        rw [show (fun z => Γ (N, z)) = fun z => (N, z) from funext hN, mfderiv_prod_right]
        rfl
      refine (congrArg₂ (fun x y : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) => x + y)
        ea eb).trans ?_
      simp
      rfl
    · simp
  let τ := (SphereCircle.prod.trans Γ).trans SphereCircle.prod.symm
  have hτe : ∀ y, SphereCircle.prod (τ y) = gluckTwist (SphereCircle.prod y) := fun y =>
    SphereCircle.prod.apply_symm_apply _
  refine ⟨τ, fun y => Manifold.Orientation.PreservesAt.of_comp_left
    (Manifold.Orientation.preserves_iff_forall_preservesAt.1 SphereCircle.preserves_prod _) ?_
    (SphereCircle.prod.contMDiff.mdifferentiableAt (by simp))
    (τ.contMDiff.mdifferentiableAt (by simp)), hτe⟩
  rw [show SphereCircle.prod ∘ τ = Γ ∘ SphereCircle.prod from funext hτe]
  exact Manifold.Orientation.PreservesAt.comp
    (Manifold.Orientation.preserves_iff_forall_preservesAt.1 hΓ _)
    (Manifold.Orientation.preserves_iff_forall_preservesAt.1 SphereCircle.preserves_prod y)
    (Γ.contMDiff.mdifferentiableAt (by simp))
    (SphereCircle.prod.contMDiff.mdifferentiableAt (by simp))

/-- A closed oriented 3-manifold with an oriented identification with `S² × S¹` and an orientation
preserving diffeomorphism which is the Gluck twist under it: the hypotheses of
`BordismB.TQFT.GluckTwistActsTrivially` are met. -/
theorem exists_gluckTwist_datum :
    ∃ (Y : ClosedOrientedManifold 3)
      (e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle)
      (τ : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y.carrier),
      Y.orientation.Preserves Y.orientation τ ∧
        Y.orientation.Preserves ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e ∧
        ∀ y, e (τ y) = gluckTwist (e y) :=
  let ⟨τ, hτ, h⟩ := exists_gluckTwistDiffeo
  ⟨SphereCircle.manifold, SphereCircle.prod, τ, hτ, SphereCircle.preserves_prod, h⟩

end BordismB
