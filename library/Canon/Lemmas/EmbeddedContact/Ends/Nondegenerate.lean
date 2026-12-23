/-
Nondegenerate closed orbits in coordinates.
-/
import Canon.Lemmas.EmbeddedContact.Ends.LinearisedFlow
import Canon.Lemmas.EmbeddedContact.Ends.Winding
import Canon.Lemmas.EmbeddedContact.NondegenerateBelow

/-!
# Nondegenerate orbits

For a contact form with nondegenerate Reeb dynamics the operator of a closed orbit is injective: the
loops in its kernel are the closed orbits of the linearised flow.

## Main results

* `EmbeddedContact.Ends.IsTube.injective_loopOperator`: for orbits of bounded period.
* `EmbeddedContact.Ends.injective_loopOperator`: for the structure of the symplectisation.
-/

open Complex Filter Manifold3 Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Ends

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {X : M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3)} {γ : ℝ → M} {T : ℝ}
  {Ψ : ℝ × ℂ → M} {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ}

/-- The differential of the coordinates has period one. -/
theorem IsTube.modelDeriv_add_one (hK : IsTube X γ T Ψ K) (θ : ℝ) (w : ℂ) :
    modelDeriv Ψ (θ + 1, w) = modelDeriv Ψ (θ, w) := by
  have hτ : HasFDerivAt (fun p : ℝ × ℂ => (p.1 + 1, p.2)) (ContinuousLinearMap.id ℝ (ℝ × ℂ))
      (θ, w) := ((hasFDerivAt_fst.add_const (1 : ℝ)).prodMk hasFDerivAt_snd).congr_fderiv rfl
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (θ, w) _ :=
    ((hK.contMDiff _).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun p : ℝ × ℂ => Ψ (p.1 + 1, p.2)) (θ, w) _ :=
    HasMFDerivAt.comp (θ, w) ((hK.contMDiff _).mdifferentiableAt (by simp)).hasMFDerivAt
      hτ.hasMFDerivAt
  rw [funext fun p : ℝ × ℂ => hK.map_add_one p.1 p.2] at h2
  exact hasMFDerivAt_unique h2 h1

variable [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}

/-- **Nondegenerate orbits.** The operator of a nondegenerate closed orbit is injective. -/
theorem IsTube.injective_loopOperator [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
    (hα : IsContactForm o α) {L : ℝ} (hn : IsNondegenerateBelow α L) (hT : 0 < T) (hTL : T < L)
    (hγ : IsReebTrajectory α γ) (hK : IsTube X γ T Ψ K)
    (hX : ∀ x, X x (1, 0) = (0, FarFloer.Taubes.reebVector α x)) :
    Function.Injective (loopOperator hK.isTubeStructure.isSymmetricLoop) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
  obtain ⟨φ, hφ, hn⟩ := hn
  have hR (x : ℝ) (q : ℝ × ℂ) : FarFloer.Taubes.contactCovector α (Ψ (x, 0))
      (modelDeriv Ψ (x, 0) q) = T * q.1 + FarFloer.Taubes.contactCovector α (Ψ (x, 0))
        (modelDeriv Ψ (x, 0) (0, q.2)) := by
    have h1 := (hK.eventually_modelDeriv_field hX).self_of_nhds x
    rw [hK.isTubeStructure.apply_height] at h1
    have h3 : q = q.1 • (1, 0) + (0, q.2) := by ext <;> simp
    conv_lhs => rw [h3]
    rw [map_add, map_smul, h1, map_add, map_smul, map_smul, contactCovector_apply,
      (isReebVector_reebVector hα _).1]
    simp [mul_comm]
  let r₀ : ℝ := -FarFloer.Taubes.contactCovector α (Ψ (0, 0))
    (modelDeriv Ψ (0, 0) (0, (f : ℝ → ℂ) 0)) / T
  obtain ⟨q, hq0, hqd, hq⟩ := hK.exists_variation_eq hα hφ hγ hX (r₀, (f : ℝ → ℂ) 0)
  have hfd := hasDerivAt_eigenvector hK.isTubeStructure.isSymmetricLoop
    (hf.trans (zero_smul ℝ f).symm)
  have hqf : (fun t => (q t).2) = (f : ℝ → ℂ) := sub_eq_zero.1 <|
    eq_zero_of_apply_eq_zero hK.isTubeStructure.isSymmetricLoop (μ := 0) (t := 0)
      (fun t => ((hqd t).sub (hfd t)).congr_deriv (by simp [mul_sub])) (by simp [hq0])
  have hf1 : (q 1).2 = (f : ℝ → ℂ) 0 := by
    rw [congrFun hqf 1]
    simpa using periodic_loop f 0
  have hΨ : Ψ (0, 0) = γ 0 := by simpa using hK.map_zero 0
  have hΨ1 : Ψ (1, 0) = Ψ (0, 0) := by simpa using hK.map_add_one 0 0
  have hd1 : modelDeriv Ψ (1, 0) = modelDeriv Ψ (0, 0) := by simpa using hK.modelDeriv_add_one 0 0
  have hγ1 : φ T (γ 0) = γ 0 := by
    have h1 : φ T (γ 0) = γ T :=
      congrFun (Reeb.trajectory_eq hα hφ (hφ.2.2 (γ 0)) hγ (t₀ := 0) (hφ.2.1 _)) T
    rw [h1, ← hΨ, ← hΨ1, hK.map_zero, mul_one]
  obtain ⟨hv, hc⟩ := hq 1
  rw [hΨ1, hd1, hR 0 (q 1), hR 0 (r₀, _), hf1] at hc
  have hq1 : q 1 = (r₀, (f : ℝ → ℂ) 0) :=
    Prod.ext (mul_left_cancel₀ hT.ne' (add_right_cancel hc)) hf1
  rw [hd1, hq1, mul_one] at hv
  have hv0 := hn (γ 0) T hT hTL hγ1 _ ?_ hv
  · have hf0 : (f : ℝ → ℂ) 0 = 0 := congrArg Prod.snd
      ((hK.bijective_modelDeriv 0).1 (hv0.trans (_root_.map_zero (modelDeriv Ψ (0, 0))).symm))
    exact Subtype.ext (eq_zero_of_apply_eq_zero hK.isTubeStructure.isSymmetricLoop hfd hf0)
  · rw [← hΨ, ← contactCovector_apply, hR]
    simp only [r₀]
    rw [mul_div_cancel₀ _ hT.ne', neg_add_cancel]

/-- If the Reeb dynamics is nondegenerate, the operators of the closed orbits are injective. -/
theorem injective_loopOperator [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
    (hα : IsContactForm o α) (hn : IsNondegenerateReeb α) (hT : 0 < T)
    (hγ : IsReebTrajectory α γ) (hK : IsTube (FarFloer.Taubes.complexStructure α J) γ T Ψ K) :
    Function.Injective (loopOperator hK.isTubeStructure.isSymmetricLoop) :=
  hK.injective_loopOperator hα (isNondegenerateBelow_of_isNondegenerateReeb hn _) hT
    (lt_add_one T) hγ complexStructure_apply_height

end EmbeddedContact.Ends
