/-
The lifts of the Hessians along the segment between two paths depend continuously on its parameter.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.PathTerms
import Canon.InstantonFloer.Closed.Proofs.Gluing.FieldMap

/-!
# Segments of paths

Along the segment between two bounded paths of connections the lift of the Hessian to each order
from the second is a map, Lipschitz on bounded sets, of the paths in that order.  So it depends
continuously on the parameter of the segment, uniformly in the time.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_segmentLifts`: the lifts along segments.
-/

open Set Module UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

/-- Composition with a map which is Lipschitz on balls is continuous on bounded continuous
paths. -/
theorem exists_continuous_comp {Z E F : Type*} [TopologicalSpace Z] [NormedAddCommGroup E]
    [NormedAddCommGroup F] {f : E → F}
    (hf : ∀ R, ∃ K, LipschitzOnWith K f (Metric.closedBall 0 R)) {γ : Z → ℝ →ᵇ E}
    (hγ : Continuous γ) : ∃ Γ : Z → ℝ →ᵇ F, Continuous Γ ∧ ∀ z t, Γ z t = f (γ z t) := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => by
    obtain ⟨K, hK⟩ := hf (‖x‖ + 1)
    exact hK.continuousOn.continuousAt (Metric.closedBall_mem_nhds_of_mem (by simp))
  have hmem : ∀ (R : ℝ) (g : ℝ →ᵇ E), ‖g‖ ≤ R → ∀ t, g t ∈ Metric.closedBall (0 : E) R :=
    fun R g hg t => mem_closedBall_zero_iff.2 ((g.norm_coe_le_norm t).trans hg)
  choose K hK using hf
  let Γ : Z → ℝ →ᵇ F := fun z => BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => f (γ z t)) (hfc.comp (γ z).continuous) (K ‖γ z‖ * ‖γ z‖ + ‖f 0‖) fun t => by
      refine (norm_le_norm_sub_add _ (f 0)).trans (add_le_add ?_ le_rfl)
      refine ((hK _).norm_sub_le (hmem _ _ le_rfl t) (by simp)).trans ?_
      simpa using mul_le_mul_of_nonneg_left ((γ z).norm_coe_le_norm t) (K ‖γ z‖).coe_nonneg
  refine ⟨Γ, continuous_iff_continuousAt.2 fun z₀ => ?_, fun z t => rfl⟩
  set R := ‖γ z₀‖ + 1
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Filter.Eventually.of_forall fun _ =>
    dist_nonneg) ?_ (g := fun z => K R * dist (γ z) (γ z₀)) ?_)
  · filter_upwards [hγ.norm.continuousAt.eventually (eventually_le_nhds (b := R)
      (lt_add_one ‖γ z₀‖))] with z hz
    refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun t => ?_
    exact ((hK R).dist_le_mul _ (hmem _ _ hz t) _ (hmem _ _ (lt_add_one _).le t)).trans
      (mul_le_mul_of_nonneg_left (BoundedContinuousFunction.dist_coe_le_dist t) (K R).coe_nonneg)
  · simpa using ((hγ.dist (continuous_const (y := γ z₀))).const_mul (K R : ℝ)).tendsto z₀

/-- A linear map plus the change of the derivative of a map with bounded derivatives is Lipschitz
on balls, so along segments of bounded paths it is continuous in the parameter. -/
theorem exists_continuous_fderiv_comp {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {Ψ : X → Y} (hΨ : ContDiff ℝ ∞ Ψ)
    (hb : ∀ (k : ℕ) (R : ℝ), ∃ C, ∀ x, ‖x‖ ≤ R → ‖iteratedFDeriv ℝ k Ψ x‖ ≤ C)
    (b : X →L[ℝ] X →L[ℝ] Y) (x₀ : X) (p q : ℝ →ᵇ X) :
    ∃ Γ : ℝ → ℝ →ᵇ (X →L[ℝ] Y), Continuous Γ ∧ ∀ σ t,
      Γ σ t = b ((1 - σ) • p t + σ • q t) +
        (fderiv ℝ Ψ ((1 - σ) • p t + σ • q t) - fderiv ℝ Ψ x₀) :=
  exists_continuous_comp (f := fun x => b x + (fderiv ℝ Ψ x - fderiv ℝ Ψ x₀)) (fun R => by
    obtain ⟨K, -, hK⟩ := exists_lipschitzOnWith_of_bound hΨ hb R
    exact ⟨‖b‖₊ + (K + 0), b.lipschitz.lipschitzOnWith.add
      (hK.sub (LipschitzWith.const _).lipschitzOnWith)⟩)
    (γ := fun σ : ℝ => (1 - σ) • p + σ • q) (by fun_prop)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [ConnectedSpace M] in
/-- The fields of a segment are the segments of the fields. -/
theorem embed_fieldPath_segment {A₀ : Form M} (hA₀ : IsConnection A₀) {A B : ℝ → Form M}
    (hA : IsBddPairPath e fun t => (0, A t - A₀)) (hB : IsBddPairPath e fun t => (0, B t - A₀))
    (σ t : ℝ) (hs : IsConnection ((1 - σ) • A t + σ • B t - A₀)) (n : ℕ) :
    (1 - σ) • (solvableOperator_extendedHessianEnd (e := e) hA₀).embed n (hA.fieldPath t) +
        σ • (solvableOperator_extendedHessianEnd (e := e) hA₀).embed n (hB.fieldPath t) =
      (solvableOperator_extendedHessianEnd (e := e) hA₀).embed n
        (formField e ((1 - σ) • A t + σ • B t - A₀) hs) := by
  rw [← map_smul, ← map_smul, ← map_add]
  refine congrArg _ (toPair_injective ?_)
  rw [map_add, map_smul, map_smul, IsBddPairPath.toPair_fieldPath, IsBddPairPath.toPair_fieldPath,
    show toPair (formField e ((1 - σ) • A t + σ • B t - A₀) hs) =
      (0, (1 - σ) • A t + σ • B t - A₀) from toPair_ofPair _ _]
  refine Prod.ext (by simp) ?_
  simp only [Prod.smul_mk, Prod.mk_add_mk]
  module

/-- **The lifts along a segment** of two bounded paths of connections depend continuously on the
parameter, uniformly in the time. -/
theorem exists_segmentLifts (P : PerturbationFamily e) (π : P.Element) {A₀ : Form M}
    (hA₀ : IsConnection A₀) {A B : ℝ → Form M}
    (hA : IsBddPairPath e fun t => (0, A t - A₀)) (hB : IsBddPairPath e fun t => (0, B t - A₀))
    (hAB : ∀ (σ t : ℝ), IsConnection ((1 - σ) • A t + σ • B t)) {n : ℕ} (hn : 2 ≤ n) :
    ∃ Dn : ℝ → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      Continuous Dn ∧ ∀ σ t (u : PairFields e),
        Dn σ t ((solvableOperator_extendedHessianEnd hA₀).embed n u) =
          (solvableOperator_extendedHessianEnd hA₀).embed n
            ((hessianEnd P π (hAB σ t) - hessianEnd P π hA₀) u) := by
  set hT := solvableOperator_extendedHessianEnd (e := e) hA₀
  obtain ⟨Ψ, hΨc, hΨb, hΨ⟩ := exists_slice_gradientMap P π hA₀ hn
  have h0 : IsConnection (0 : Form M) := fun _ => ⟨contMDiff_const, fun _ => rfl⟩
  obtain ⟨CA, hCA⟩ := (hA.isBddFieldPath_fieldPath hA₀ n 0).exists_bound
  obtain ⟨CB, hCB⟩ := (hB.isBddFieldPath_fieldPath hA₀ n 0).exists_bound
  obtain ⟨Γ, hΓ, hΓv⟩ := exists_continuous_fderiv_comp hΨc hΨb
    (SolvableOperator.scaleMap₂ (isScaleBounded₂_bracketMap (e := e) hA₀ hn))
    (hT.embed n (formField e 0 h0))
    (BoundedContinuousFunction.ofNormedAddCommGroup _
      (hA.isBddFieldPath_fieldPath hA₀ n 0).continuous CA hCA)
    (BoundedContinuousFunction.ofNormedAddCommGroup _
      (hB.isBddFieldPath_fieldPath hA₀ n 0).continuous CB hCB)
  refine ⟨Γ, hΓ, fun σ t u => ?_⟩
  have hs : IsConnection ((1 - σ) • A t + σ • B t - A₀) := by
    simpa [sub_eq_add_neg] using (hAB σ t).add (hA₀.smul (-1))
  refine (DFunLike.congr_fun ((hΓv σ t).trans ((congrArg (fun x =>
    SolvableOperator.scaleMap₂ (isScaleBounded₂_bracketMap (e := e) hA₀ hn) x +
      (fderiv ℝ Ψ x - fderiv ℝ Ψ (hT.embed n (formField e 0 h0))))
    (embed_fieldPath_segment hA₀ hA hB σ t hs n)).trans
      (scaleMap_hessianEnd_sub_eq P π hA₀ hn hΨ (hAB σ t) hs h0).symm)) _).trans ?_
  exact SolvableOperator.scaleMap_embed _ u

end FarTopology.InstantonClosed.Cylinder

end
