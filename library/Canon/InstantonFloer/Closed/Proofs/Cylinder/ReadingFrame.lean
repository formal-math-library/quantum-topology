/-
Moving equations and their readings seen from another first frame.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.FrameConjPath
import Canon.InstantonFloer.Closed.Proofs.Gluing.SwitchModel

/-!
# Readings seen from another frame

The fields of a second frame go to those of the first by an isometry, which carries the fields of
a path, its moving Hessians, the terms of its equations, their gaps at the ends and their lifts to
every order.  So what reads an operator, and the model of a switch square, in the second frame
gives one in the first.

## Main results

* `FarTopology.InstantonClosed.Cylinder.IsMovingOperator.changeFrame`: the equation.
* `FarTopology.InstantonClosed.exists_readingFrame`: the readings.
* `FarTopology.InstantonClosed.IsSwitchModel.exists_changeFrame`: the models.
-/

open Set Filter Topology Module UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

/-- A lift less a weight carried by isomorphisms is one of the carried operator, and the carrying
is linear and bounded. -/
theorem exists_lift_sub_smul_congr {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (i : E →L[ℝ] E) (i' : E' →L[ℝ] E')
    (U : E' ≃L[ℝ] E) (V : E' ≃ₗᵢ[ℝ] E) (hU : ∀ x, i (U x) = V (i' x)) :
    ∃ Φ : (E' →L[ℝ] E') →L[ℝ] E →L[ℝ] E, ∀ {X' X : E' →L[ℝ] E'} {Y : E →L[ℝ] E} {d : ℝ},
      (∀ y, Y (V y) = V (X y)) →
      (∀ x, i' (X' x) = (X - d • ContinuousLinearMap.id ℝ E') (i' x)) → ∀ x,
        i (Φ X' x) = (Y - d • ContinuousLinearMap.id ℝ E) (i x) := by
  refine ⟨(U.arrowCongr U).toContinuousLinearMap, fun {X' X Y d} hY hX x => ?_⟩
  obtain ⟨y, rfl⟩ := U.surjective x
  simp [hU, hX, hY]

/-- A bounded linear map acts on bounded paths. -/
theorem exists_boundedPath_map {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (Φ : E →L[ℝ] E') :
    ∃ Γ : (ℝ →ᵇ E) → ℝ →ᵇ E', ∀ B t, Γ B t = Φ (B t) :=
  ⟨fun B => B.comp Φ Φ.lipschitz, fun _ _ => rfl⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

namespace Cylinder

/-- The fields of a path seen from another frame. -/
theorem pathPairFields_changeFrame (F : ℝ → OrientedFrame o) (u : smoothPaths M) (t : ℝ) :
    pathPairFields e F u t = frameFields e e' (pathPairFields e' F u t) :=
  (frameFields_frameFields e e' (F t) (smoothField (F t) u t)).symm

/-- **The equation seen from another frame** has the moved term. -/
theorem IsMovingOperator.changeFrame {F : ℝ → OrientedFrame o} {K : ℝ → End ℝ (PairFields e')}
    {D : PairPath M → PairPath M} (h : IsMovingOperator e' F K D) :
    IsMovingOperator e F (fun t => (frameFields e e').toLinearEquiv.conj (K t)) D := fun u t => by
  obtain ⟨z, hz, hd⟩ := h u t
  refine ⟨z, hz, fun φ => ?_⟩
  obtain ⟨ψ, rfl⟩ := (frameFields e e').surjective φ
  simp only [pathPairFields_changeFrame (e := e) (e' := e') F u, LinearIsometryEquiv.inner_map_map,
    frameHessian_frameFields, LinearEquiv.conj_apply_apply,
    LinearIsometryEquiv.coe_toLinearEquiv, ← LinearIsometryEquiv.toLinearEquiv_symm,
    LinearIsometryEquiv.symm_apply_apply, ← frameFields_frameFields e e' (F t) z, ← map_sub,
    ← map_add]
  exact hd ψ

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- A resting path rests seen from another frame. -/
theorem IsRestingPath.changeFrame {F : ℝ → OrientedFrame o} {a : ℝ}
    (h : IsRestingPath e' F a) : IsRestingPath e F a := by
  refine ⟨fun i j => ?_, h.left, h.right⟩
  refine (contMDiff_finsetSum (t := Finset.univ) fun k _ => (h.smooth i k).mul
    ((contMDiff_transition e e' k j).comp contMDiff_snd)).congr fun p => ?_
  show e.transition (F p.1) p.2 i j = _
  rw [← transition_mul_transition e e' (F p.1) p.2, Matrix.mul_apply]
  rfl

/-- The gap at an end seen from another frame. -/
theorem isEndGap_changeFrame {F : ℝ → OrientedFrame o} {t μ d : ℝ}
    {X : Completion (PairFields e') →L[ℝ] Completion (PairFields e')}
    (h : IsEndGap toCompletion (movingHessian e' F t)
      (X - d • ContinuousLinearMap.id ℝ (Completion (PairFields e'))) μ) :
    IsEndGap toCompletion (movingHessian e F t)
      (completionConj e e' X - d • ContinuousLinearMap.id ℝ (Completion (PairFields e))) μ := by
  refine h.congr (completionCongr (frameFields e e')) (frameFields e e').symm
    (frameFields e e').symm.surjective (fun φ => by simp) (fun φ => ?_) fun x => by simp
  obtain ⟨v, rfl⟩ := (frameFields e e').surjective φ
  simp [movingHessian, frameHessian_frameFields]

/-- The extension of the moved term is the moved extension. -/
theorem extension_changeFrame {K : End ℝ (PairFields e')}
    {X : Completion (PairFields e') →L[ℝ] Completion (PairFields e')}
    {Y : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hX : ∀ u : PairFields e', X u = (K u : Completion (PairFields e')))
    (hY : ∀ u : PairFields e,
      Y u = ((frameFields e e').toLinearEquiv.conj K u : Completion (PairFields e))) :
    Y = completionConj e e' X := by
  refine ContinuousLinearMap.coeFn_injective (eq_of_forall_coe Y.continuous
    (completionConj e e' X).continuous fun u => ?_)
  obtain ⟨w, rfl⟩ := (frameFields e e').surjective u
  rw [completionConj_apply, ← completionCongr_coe, LinearIsometryEquiv.symm_apply_apply, hX,
    completionCongr_coe, completionCongr_coe, hY, LinearEquiv.conj_apply_apply,
    ← LinearIsometryEquiv.toLinearEquiv_symm]
  simp only [LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.symm_apply_apply]

variable [T2Space M]

end Cylinder

variable [T2Space M]

variable (e e') in
/-- **Readings seen from another frame**: in an order one linear map of the operators carries what
reads an operator in the second frame to what reads it in the first. -/
theorem exists_readingFrame (n : ℕ) :
    ∃ Φ : (Completion (PairFields e') →L[ℝ] Completion (PairFields e')) →L[ℝ]
        Completion (PairFields e) →L[ℝ] Completion (PairFields e),
      ∀ {F : ℝ → OrientedFrame o} {d : ℝ} {D : PairPath M → PairPath M}
        {B' : ℝ →ᵇ (Completion (PairFields e') →L[ℝ] Completion (PairFields e'))},
        IsReadOperator e' F n d D B' →
        ∀ {C : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))},
          (∀ t, C t = Φ (B' t)) → IsReadOperator e F n d D C := by
  obtain ⟨U, -, hUi⟩ := exists_orderCongr e e' n
  obtain ⟨Φ, hΦ⟩ := exists_lift_sub_smul_congr
    ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).inclusion ^ n)
    ((solvableOperator_extendedHessianEnd (e := e') isConnection_trivial).inclusion ^ n)
    U (completionCongr (frameFields e e')) hUi
  refine ⟨Φ, ?_⟩
  rintro F d D B' ⟨a, K, B, hrest, hK, hop, ⟨Bp, Bm, κ, K₀, hκ, hp, hm, hgp, hgm⟩, hrel⟩ C hC
  obtain ⟨B₁, hB₁⟩ := hK.exists_frameConj (e := e)
  have hB₁B : ∀ t, B₁ t = completionConj e e' (B t) := fun t =>
    extension_changeFrame (hK.apply_coe t) (hB₁.apply_coe t)
  have hle : ∀ t X, ‖B₁ t - completionConj e e' X‖ ≤ ‖B t - X‖ := fun t X => by
    rw [hB₁B, ← map_sub]
    exact norm_completionConj_le _
  refine ⟨a, _, B₁, hrest.changeFrame, hB₁, hop.changeFrame,
    ⟨completionConj e e' Bp, completionConj e e' Bm, κ, K₀, hκ,
      fun t ht => (hle t Bp).trans (hp t ht), fun t ht => (hle t Bm).trans (hm t ht),
      isEndGap_changeFrame hgp, isEndGap_changeFrame hgm⟩, fun t x => ?_⟩
  rw [hC t]
  exact hΦ (fun y => by rw [hB₁B, completionConj_apply, LinearIsometryEquiv.symm_apply_apply])
    (hrel t) x

/-- **A model seen from another frame.** -/
theorem IsSwitchModel.exists_changeFrame {n : ℕ} {d : ℝ} {L : ℝ → Pair M → Pair M}
    {Dm Dp : PairPath M → PairPath M} {F : ℝ → OrientedFrame o} {a : ℝ}
    {B : Fin 2 → ℝ →ᵇ (Completion (PairFields e') →L[ℝ] Completion (PairFields e'))}
    {Xm Xp : Fin 2 → Completion (PairFields e') →L[ℝ] Completion (PairFields e')}
    (h : IsSwitchModel e' n d L Dm Dp F a B Xm Xp) :
    ∃ B₁ Ym Yp, IsSwitchModel e n d L Dm Dp F a B₁ Ym Yp := by
  obtain ⟨Φ, hΦ⟩ := exists_readingFrame e e' n
  obtain ⟨Γ, hΓ⟩ := exists_boundedPath_map Φ
  refine ⟨fun j => Γ (B j), fun j => Φ (Xm j), fun j => Φ (Xp j),
    { rest := h.rest.changeFrame
      linearised := hΦ h.linearised (hΓ _)
      complexLinear := hΦ h.complexLinear (hΓ _)
      switched := fun r => hΦ (h.switched r) fun t => by
        simp only [switchTerm_apply, hΓ, map_add, map_smul, map_sub]
      early := hΦ h.early fun t => by
        simp only [switchTerm_apply, BoundedContinuousFunction.const_apply, map_add, map_smul,
          map_sub]
      late := hΦ h.late fun t => by
        simp only [switchTerm_apply, BoundedContinuousFunction.const_apply, map_add, map_smul,
          map_sub]
      tendsto_atBot := fun j => ((Φ.continuous.tendsto _).comp (h.tendsto_atBot j)).congr
        fun t => (hΓ (B j) t).symm
      tendsto_atTop := fun j => ((Φ.continuous.tendsto _).comp (h.tendsto_atTop j)).congr
        fun t => (hΓ (B j) t).symm }⟩

end FarTopology.InstantonClosed

end
