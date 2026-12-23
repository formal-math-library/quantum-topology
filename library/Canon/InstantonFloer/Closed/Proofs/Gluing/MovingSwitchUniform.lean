/-
The models of switch squares of interpolating data along curves of paths with ends.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingTermUnique
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingCurveTerms
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingSwitchModel

/-!
# Models along curves

A moving equation determines its term, so a reading is determined by the operator.  Hence the
models of the switch squares along paths between two critical points all have the same limits, and
their terms are Lipschitz images of the path: along a curve of paths with ends the models tend to
that of the parameter they tend to, uniformly in time.

## Main results

* `FarTopology.InstantonClosed.Cylinder.IsMovingOperator.term_ext`: the term is unique.
* `FarTopology.InstantonClosed.Cylinder.IsReadOperator.eq`: the reading is unique.
* `FarTopology.InstantonClosed.exists_switchModels_curve`: the models along a curve.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {F : ℝ → OrientedFrame o}

/-- **One operator has one term.** -/
theorem Cylinder.IsMovingOperator.term_ext {K K' : ℝ → End ℝ (PairFields e)}
    {D : PairPath M → PairPath M} (h : IsMovingOperator e F K D)
    (h' : IsMovingOperator e F K' D) (t : ℝ) : K t = K' t :=
  LinearMap.ext fun v => by
    obtain ⟨w, rfl⟩ := (frameFields e (F t)).surjective v
    let u : smoothPaths M := ⟨_, const_mem_smoothPaths (isSmoothPair_toPair w)⟩
    have hu : pathPairFields e F u t = frameFields e (F t) w :=
      congrArg (frameFields e (F t)) (toPair_injective (toPair_smoothField u t))
    obtain ⟨z, hz, hd⟩ := h u t
    obtain ⟨z', hz', hd'⟩ := h' u t
    obtain rfl : z = z' := toPair_injective (hz.symm.trans hz')
    have heq := ext_inner_right ℝ fun φ => (hd φ).unique (hd' φ)
    rwa [hu, add_right_inj, sub_right_inj] at heq

variable [T2Space M] {n : ℕ} {d : ℝ} {D : PairPath M → PairPath M}
  {B B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}

/-- **A reading is determined by the operator.** -/
theorem Cylinder.IsReadOperator.eq (h : IsReadOperator e F n d D B)
    (h' : IsReadOperator e F n d D B') : B = B' := by
  obtain ⟨a, K, B₀, -, hB₀, hD, -, hrel⟩ := h
  obtain ⟨a', K', B₀', -, hB₀', hD', -, hrel'⟩ := h'
  refine BoundedContinuousFunction.ext fun t => SolvableOperator.ext_embed (hT := trivialScale e)
    (m := n) fun u => (trivialScale e).injective_inclusion_pow n ?_
  rw [hrel, hrel', inclusion_pow_embed_self, sub_apply, sub_apply, hB₀.apply_coe, hB₀'.apply_coe,
    hD.term_ext hD']

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [CompactSpace M] [T2Space M] [TopologicalSpace M] in
/-- A switched pair of constants determines them. -/
theorem eq_of_switchTerm_const {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b a' b' : H →L[ℝ] H}
    (h : switchTerm (BoundedContinuousFunction.const ℝ a) (BoundedContinuousFunction.const ℝ b) 0 =
      switchTerm (BoundedContinuousFunction.const ℝ a') (BoundedContinuousFunction.const ℝ b') 0) :
    a = a' ∧ b = b' := by
  have h₀ := congr($h 0)
  have h₁ := congr($h (-1))
  simp only [switchTerm_apply, BoundedContinuousFunction.const_apply, sub_zero, sub_neg_eq_add,
    zero_add, Real.smoothTransition.zero, Real.smoothTransition.one, zero_smul, add_zero, one_smul,
    add_sub_cancel] at h₀ h₁
  exact ⟨h₀, h₁⟩

variable [ConnectedSpace M] {e' : OrientedFrame o} {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π') {α β : Form M}

/-- **The models along a curve.**  For every small weight the switch squares along a curve of
paths with ends have models with one path of frames and one pair of limits, and their terms are
continuous in the parameter, uniformly in time. -/
theorem exists_switchModels_curve {A : ℝ → ℝ → Form M} (hA : IsEndCurve e α β A)
    (hα : IsConnection α) (hβ : IsConnection β)
    (hgap : ∀ᶠ d in 𝓝[>] (0 : ℝ), HasMovedGap e P π hα d ∧ HasMovedGap e P' π' hβ d) {σ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) 1)
    (n : ℕ) (hn : 2 ≤ n) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), ∃ (F : ℝ → OrientedFrame o) (a : ℝ)
      (B₀ : Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (B : ℝ → Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (Xm Xp : Fin 2 → Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      IsSwitchModel e n d (fun t => H.operatorAt t (A σ t)) (endOperator P π α)
        (endOperator P' π' β) F a B₀ Xm Xp ∧
      (∀ᶠ τ in 𝓝[Icc (0 : ℝ) 1] σ, IsSwitchModel e n d (fun t => H.operatorAt t (A τ t))
        (endOperator P π α) (endOperator P' π' β) F a (B τ) Xm Xp) ∧
      ∀ j, Tendsto (fun τ => B τ j) (𝓝[Icc (0 : ℝ) 1] σ) (𝓝 (B₀ j)) := by
  obtain ⟨Bn, hBn, hBl⟩ := exists_curveLifts H hA hα hβ hn
  obtain ⟨C, hC, hlip⟩ := exists_norm_deformed_lift_sub_le (e := e) hn
  filter_upwards [hgap] with d hd
  choose B Xm Xp hB using fun z : Icc (0 : ℝ) 1 =>
    exists_isSwitchModel_of_gap H hα hβ hd.1 hd.2 hn (hA.1 z z.2)
  have hXm : ∀ z w, Xm z = Xm w := fun z w => funext <| Fin.forall_fin_two.2
    (eq_of_switchTerm_const ((hB z).early.eq (hB w).early))
  have hXp : ∀ z w, Xp z = Xp w := fun z w => funext <| Fin.forall_fin_two.2
    (eq_of_switchTerm_const ((hB z).late.eq (hB w).late))
  refine ⟨H.frame, 1, B ⟨σ, hσ⟩, fun τ => B (projIcc 0 1 zero_le_one τ), Xm ⟨σ, hσ⟩,
    Xp ⟨σ, hσ⟩, hB ⟨σ, hσ⟩, eventually_nhdsWithin_of_forall fun τ hτ => ?_, fun j => ?_⟩
  · simp only [projIcc_of_mem zero_le_one hτ, hXm ⟨σ, hσ⟩ ⟨τ, hτ⟩, hXp ⟨σ, hσ⟩ ⟨τ, hτ⟩]
    exact hB ⟨τ, hτ⟩
  · have hBt : ∀ z : Icc (0 : ℝ) 1, IsMovingDeformedTerm e n d H.frame
        (fun t => homotopyTerm H t ((hA.1 z z.2).1 t)) (fun _ => ((j : ℕ) : ℝ)) (B z j) :=
      fun z t u => by
        have hD : IsMovingOperator e H.frame (fun t => homotopyTerm H t ((hA.1 z z.2).1 t))
            (pathOperator (fun t => H.operatorAt t (A z t)) fun _ => 0) := by
          convert isMovingOperator_homotopyPathOperator H (hA.1 z z.2).1 (fun _ => 0) using 1
          funext t
          simp [deformedMovingTerm]
        have h₀ := Cylinder.IsReadOperator.apply_embed hD (hB z).linearised t u
        have h₁ := Cylinder.IsReadOperator.apply_embed hD (hB z).complexLinear t u
        fin_cases j
        · simpa using h₀
        · simpa using h₁
    have hj : ((j : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.lt_succ_iff.1 j.2⟩
    refine (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero
      (f := fun z => ‖B z j - B ⟨σ, hσ⟩ j‖) (fun z => norm_nonneg _) (fun z => ?_)
      (?_ : Tendsto (fun z => C * ‖Bn z - Bn ⟨σ, hσ⟩‖) (𝓝 ⟨σ, hσ⟩) (𝓝 0)))).comp
        (((continuous_projIcc (h := zero_le_one)).tendsto' σ ⟨σ, hσ⟩
          (projIcc_of_mem zero_le_one hσ)).mono_left nhdsWithin_le_nhds)
    · refine (BoundedContinuousFunction.norm_le (mul_nonneg hC (norm_nonneg _))).2 fun t => ?_
      rw [BoundedContinuousFunction.coe_sub, Pi.sub_apply]
      refine (hlip (H.frame t) hj (hBt z t) (hBt ⟨σ, hσ⟩ t) (hBl z t) (hBl ⟨σ, hσ⟩ t)).trans
        (mul_le_mul_of_nonneg_left ?_ hC)
      exact (Bn z - Bn ⟨σ, hσ⟩).norm_coe_le_norm t
    · simpa using ((hBn.tendsto ⟨σ, hσ⟩).sub_const (Bn ⟨σ, hσ⟩)).norm.const_mul C

end FarTopology.InstantonClosed

end
