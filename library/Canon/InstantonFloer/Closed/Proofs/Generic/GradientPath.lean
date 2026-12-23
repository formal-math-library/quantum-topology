/-
The gradients of perturbations along a path of connections.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.PathTerms
import Canon.InstantonFloer.Closed.Proofs.Generic.Linearise

/-!
# The gradients along a path of connections

Along a path of connections which is bounded with all its derivatives the gradient of a
perturbation is a bounded path of fields, linear in the perturbation, and a weight which keeps the
distance of the connections from one of them bounded does so for the distance of the gradients.

## Main results

* `FarTopology.InstantonClosed.exists_gradientPath`: the linear map.
* `FarTopology.InstantonClosed.isBddFieldPath_gradient`: all derivatives, with weights.
-/

open Set Module UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

/-- Bounded smooth in every order from the second is bounded smooth in every order. -/
theorem Cylinder.IsBddFieldPath.of_two_le {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {T : End ℝ S} {hT : SolvableOperator T} {p : ℝ → S}
    (h : ∀ n, 2 ≤ n → ∀ j, IsBddSmooth j fun t => hT.embed n (p t)) : IsBddFieldPath hT p :=
  fun n j => by
    have h2 := (h (n + 2) (by omega) j).map (hT.inclusion ^ 2)
    simpa only [hT.inclusion_pow_embed] using h2

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  (P : PerturbationFamily e) {A₀ : Form M} (hA₀ : IsConnection A₀) {A : ℝ → Form M}
  (hA : ∀ t, IsConnection (A t)) (hp : IsBddPairPath e fun t => (0, A t - A₀))

/-- The lifts of a gradient are the derivative of the smooth map in the perturbation. -/
theorem exists_lift_gradient {n : ℕ} (hn : 2 ≤ n) :
    ∃ G : P.Element × Completion (PairFields e) → Completion (PairFields e),
      ContDiff ℝ ∞ G ∧
      (∀ (k : ℕ) (R : ℝ), ∃ C, ∀ p, ‖p‖ ≤ R → ‖iteratedFDeriv ℝ k G p‖ ≤ C) ∧
      ∀ (b : Form M) (hb : IsConnection b) (hb₀ : IsConnection (b - A₀)) (ρ : P.Element),
        fderiv ℝ G (0, (solvableOperator_extendedHessianEnd hA₀).embed n
            (formField e (b - A₀) hb₀)) (ρ, 0) =
          (solvableOperator_extendedHessianEnd hA₀).embed n
            (formField e (P.gradient ρ b) (P.isConnection_gradient ρ hb)) := by
  obtain ⟨G, hGc, hGb, -, hGd⟩ := exists_contDiff_gradientMap P hA₀ hn
  refine ⟨G, hGc, hGb, fun b hb hb₀ ρ => ?_⟩
  have h := hGd 0 ρ (formField e (b - A₀) hb₀) 0
  rw [map_zero, map_zero, add_zero] at h
  rw [h]
  refine congrArg _ (toPair_injective ?_)
  rw [toPair_formField, toPair_formField, toPair_formField, add_sub_cancel]

include hA₀ hp

/-- **The gradients along the path** as bounded paths in the completion. -/
theorem exists_gradientPath : ∃ Γ : P.Element →ₗ[ℝ] ℝ →ᵇ Completion (PairFields e),
    ∀ ρ t, Γ ρ t = (formField e (P.gradient ρ (A t)) (P.isConnection_gradient ρ (hA t)) :
      Completion (PairFields e)) := by
  obtain ⟨G, hGc, hGb, hG⟩ := exists_lift_gradient P hA₀ (le_refl 2)
  set hT := solvableOperator_extendedHessianEnd (e := e) hA₀
  have hsub : ∀ t, IsConnection (A t - A₀) := fun t => (hp.isSmoothPair t).2.2
  set p : ℝ → Completion (PairFields e) := fun t => hT.embed 2 (formField e (A t - A₀) (hsub t))
  have hpb : IsBddSmooth 0 p := hp.isBddFieldPath_fieldPath hA₀ 2 0
  obtain ⟨R, hR⟩ := hpb.exists_bound
  obtain ⟨C, hC⟩ := exists_bound_iteratedFDeriv_fderiv hGb 0 R
  set L := (hT.inclusion ^ 2)
  set g : P.Element → ℝ → Completion (PairFields e) := fun ρ t =>
    L (fderiv ℝ G (0, p t) (ρ, 0))
  have hg : ∀ ρ, ∃ D, ∀ t, ‖g ρ t‖ ≤ D := fun ρ => by
    refine ⟨‖L‖ * (C * ‖ρ‖), fun t => (L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans ?_) (norm_nonneg _))⟩
    have hn : ‖((ρ, 0) : P.Element × Completion (PairFields e))‖ = ‖ρ‖ := by simp
    rw [hn]
    refine mul_le_mul_of_nonneg_right
      (norm_iteratedFDeriv_zero.symm.trans_le (hC _ ?_)) (norm_nonneg _)
    exact norm_prod_le_iff.2 ⟨norm_zero.trans_le ((norm_nonneg _).trans (hR t)), hR t⟩
  choose D hD using hg
  have hgc : ∀ ρ, Continuous (g ρ) := fun ρ =>
    L.continuous.comp (((hGc.continuous_fderiv (by simp)).comp
      (continuous_const.prodMk hpb.continuous)).clm_apply continuous_const)
  refine ⟨{ toFun := fun ρ => BoundedContinuousFunction.ofNormedAddCommGroup (g ρ) (hgc ρ) _ (hD ρ)
            map_add' := fun ρ σ => BoundedContinuousFunction.ext fun t => ?_
            map_smul' := fun c ρ => BoundedContinuousFunction.ext fun t => ?_ }, fun ρ t => ?_⟩
  · show g (ρ + σ) t = g ρ t + g σ t
    simp only [g, ← map_add, Prod.mk_add_mk, add_zero]
  · show g (c • ρ) t = c • g ρ t
    simp only [g, ← map_smul, Prod.smul_mk, smul_zero]
  · show L (fderiv ℝ G (0, p t) (ρ, 0)) = _
    rw [hG (A t) (hA t) (hsub t) ρ]
    exact inclusion_pow_embed_self hT 2 _

/-- **The gradient along the path is a bounded path of fields**, and approaches its value at a
connection as fast as the path approaches the connection. -/
theorem isBddFieldPath_gradient (ρ : P.Element) :
    IsBddFieldPath (solvableOperator_extendedHessianEnd hA₀)
        (fun t => formField e (P.gradient ρ (A t)) (P.isConnection_gradient ρ (hA t))) ∧
      ∀ (c : Form M) (hc : IsConnection c) (φ d : ℝ → ℝ), (∀ t, HasDerivAt φ (d t) t) →
        (∀ j, IsBddSmooth j d) → IsBddPairPath e (fun t => Real.exp (φ t) • (0, A t - c)) →
        IsBddFieldPath (solvableOperator_extendedHessianEnd hA₀) fun t => Real.exp (φ t) •
          (formField e (P.gradient ρ (A t)) (P.isConnection_gradient ρ (hA t)) -
            formField e (P.gradient ρ c) (P.isConnection_gradient ρ hc)) := by
  set hT := solvableOperator_extendedHessianEnd (e := e) hA₀
  have hsub : ∀ t, IsConnection (A t - A₀) := fun t => (hp.isSmoothPair t).2.2
  choose G hGc hGb hG using fun n (hn : 2 ≤ n) => exists_lift_gradient P hA₀ hn
  have key : ∀ n (hn : 2 ≤ n), ∃ Φ : Completion (PairFields e) → Completion (PairFields e),
      ContDiff ℝ ∞ Φ ∧ (∀ (k : ℕ) (R : ℝ), ∃ C, ∀ x, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ k Φ x‖ ≤ C) ∧
      ∀ (b : Form M) (hb : IsConnection b) (hb₀ : IsConnection (b - A₀)),
        Φ (hT.embed n (formField e (b - A₀) hb₀)) =
          hT.embed n (formField e (P.gradient ρ b) (P.isConnection_gradient ρ hb)) :=
    fun n hn => by
    set ev := ContinuousLinearMap.apply ℝ (Completion (PairFields e))
      ((ρ, 0) : P.Element × Completion (PairFields e))
    have h1 : ContDiff ℝ ∞ fun q : P.Element × Completion (PairFields e) =>
        ev (fderiv ℝ (G n hn) q) :=
      ev.contDiff.comp ((hGc n hn).fderiv_right (by simp))
    refine ⟨fun x => ev (fderiv ℝ (G n hn) (0, x)), h1.comp (contDiff_prodMk_right 0),
      exists_bound_iteratedFDeriv_slice h1 (fun k R => ?_) 0, fun b hb hb₀ => hG n hn b hb hb₀ ρ⟩
    obtain ⟨C, hC⟩ := exists_bound_iteratedFDeriv_fderiv (hGb n hn) k R
    refine ⟨‖ev‖ * C, fun q hq => ?_⟩
    refine (ev.norm_iteratedFDeriv_comp_left
      ((hGc n hn).fderiv_right (m := ∞) (by simp)).contDiffAt (by exact_mod_cast le_top)).trans ?_
    exact mul_le_mul_of_nonneg_left (hC q hq) (norm_nonneg _)
  refine ⟨IsBddFieldPath.of_two_le fun n hn j => ?_, fun c hc φ d hφ hd hw =>
    IsBddFieldPath.of_two_le fun n hn j => ?_⟩
  · obtain ⟨Φ, hΦc, hΦb, hΦ⟩ := key n hn
    simp only [← hΦ (A _) (hA _) (hsub _)]
    exact (hp.isBddFieldPath_fieldPath hA₀ n j).comp_contDiff hΦc hΦb
  · obtain ⟨Φ, hΦc, hΦb, hΦ⟩ := key n hn
    have hcs : IsConnection (c - A₀) := by simpa [sub_eq_add_neg] using hc.add (hA₀.smul (-1))
    simp only [map_smul, map_sub, ← hΦ (A _) (hA _) (hsub _), ← hΦ c hc hcs]
    refine isBddSmooth_weight_comp_sub hΦc hΦb hφ hd
      (fun j => hp.isBddFieldPath_fieldPath hA₀ n j) (fun j => ?_) j
    have heq : (fun t => Real.exp (φ t) • (hT.embed n (formField e (A t - A₀) (hsub t)) -
        hT.embed n (formField e (c - A₀) hcs))) = fun t => hT.embed n (hw.fieldPath t) :=
      funext fun t => by
      rw [← map_sub, ← map_smul]
      refine congrArg _ (toPair_injective ?_)
      rw [IsBddPairPath.toPair_fieldPath, map_smul, map_sub, toPair_formField, toPair_formField,
        Prod.mk_sub_mk, sub_sub_sub_cancel_right, sub_zero]
    exact heq ▸ hw.isBddFieldPath_fieldPath hA₀ n j

end FarTopology.InstantonClosed
