/-
The switch squares of paths which start at an arbitrary connection.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.AdmissibleSwitchTheory
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.ConstantEnd

/-!
# Paths from an arbitrary connection

The end of a connection has gaps around all small weights, also where the Hessian has a kernel.  So
the switch squares of the Hessians have models along every path with ends.  Hence the paths from an
arbitrary connection, for instance the trivial one, to a connection with an injective Hessian are
switchable, uniformly along curves of paths, and spliced with paths between two such connections
they are glued.

## Main results

* `FarTopology.InstantonClosed.eventually_hasMovedGap`: the gaps.
* `FarTopology.InstantonClosed.isSwitchableFamily_hessian`: the squares along curves of paths.
* `FarTopology.InstantonClosed.isGluedPath_hessian`: the squares along spliced paths.
-/

open Set Filter Topology InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder UniformSpace
open SingularInstanton (Border)
open scoped Manifold ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- **Every end has gaps around all small weights.** -/
theorem eventually_hasMovedGap {f : OrientedFrame o} (Q : PerturbationFamily f) (ρ : Q.Element)
    {c : Form M} (hc : IsConnection c) : ∀ᶠ d in 𝓝[>] (0 : ℝ), HasMovedGap e Q ρ hc d := by
  obtain ⟨g₀, hg₀, h₀⟩ := exists_isEndGap_constant Q ρ hc
  obtain ⟨g₁, hg₁, h₁⟩ := exists_movingGap_threshold (e := e) Q ρ hc (σ := 1) (.inl rfl)
  filter_upwards [Ioc_mem_nhdsGT hg₀, Ioc_mem_nhdsGT hg₁] with d hd₀ hd₁ σ hσ
  rcases hσ with rfl | rfl
  · intro G t hG X hX
    have h := isEndGap_movingHessian e f hc hG (h₀ d hd₀).1
    refine (congrArg (fun Y => IsEndGap toCompletion (Cylinder.movingHessian e G t) Y d) ?_).mp h
    refine ContinuousLinearMap.coeFn_injective (eq_of_forall_coe (ContinuousLinearMap.continuous _)
      (ContinuousLinearMap.continuous _) fun u => ?_)
    obtain ⟨v, rfl⟩ := (frameFields e f).surjective u
    rw [sub_apply, hX, zero_smul, add_zero, movedEndMap_frameFields, ← completionCongr_coe,
      movedTerm_apply, smul_apply, ContinuousLinearMap.id_apply, ← completionCongr_coe, ← map_smul,
      ← map_sub]
    refine congrArg _ ?_
    simp only [connectionTerm, hessianEnd, add_apply, sub_apply, neg_apply, smul_apply,
      ContinuousLinearMap.id_apply, IsJetBounded.extension_coe, LinearMap.add_apply,
      LinearMap.sub_apply, Completion.coe_sub, Completion.coe_add]
    abel
  · exact h₁ d hd₁

variable [ConnectedSpace M] {P : PerturbationFamily e} {π : P.Element} {α β γ : Form M}
  {A B : ℝ → Form M} {fα fβ fγ : Border (PairPath M) (PairPath M)}

/-- **The switch model of the Hessians along a path with ends**, in every order and every small
weight. -/
theorem eventually_isSwitchModel_hessian (hα : IsConnection α) (hβ : IsConnection β) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ n, 2 ≤ n → ∀ A, IsEndPath e α β A →
      ∃ B Xm Xp, IsSwitchModel e n d (fun t => hessian P π (A t)) (endOperator P π α)
        (endOperator P π β) (fun _ => e) 1 B Xm Xp := by
  obtain ⟨H, hf, hc⟩ := exists_constantData P π
  filter_upwards [eventually_hasMovedGap P π hα, eventually_hasMovedGap P π hβ] with d hm hp n hn A
    hA
  rw [← show H.frame = fun _ => e from funext hf,
    ← show (fun t => H.operatorAt t (A t)) = fun t => hessian P π (A t) from
      funext fun t => operatorAt_constantData hf hc t (A t)]
  exact exists_isSwitchModel_of_gap H hα hβ hm hp hn hA

/-- The squares of the Hessians along paths with ends have models in every small weight. -/
theorem hasSwitchModels_hessian (hα : IsConnection α) (hβ : IsConnection β)
    (hA : IsEndPath e α β A) :
    HasSwitchModels e (fun t => hessian P π (A t)) (endOperator P π α) (endOperator P π β) :=
  fun n hn => (eventually_isSwitchModel_hessian hα hβ).mono fun _ h => ⟨_, _, h n hn A hA⟩

/-- The linearised operator of every path with ends has a framing of even level. -/
theorem exists_isPathFraming_hessian (hα : IsConnection α) (hβ : IsConnection β)
    (hA : IsEndPath e α β A) : ∃ b, IsPathFraming e (fun t => hessian P π (A t)) b := by
  obtain ⟨H, hf, hc⟩ := exists_constantData P π
  obtain ⟨B, C, κ, hκ, hB, hm, hp, -, -⟩ :=
    exists_homotopyPath_of_ends H α β hA.1 hA.2.1 hA.2.2.1 hA.2.2.2 hα hβ
  obtain ⟨d, hgm, hgp⟩ := ((eventually_hasMovedGap (e := e) P π hα).and
    (eventually_hasMovedGap (e := e) P π hβ)).exists
  obtain ⟨hmaps, hker, hcok⟩ :=
    (isMovingOperator_linearizedOperator H hA.1).exists_finite_orientation H.smooth_frame
      (a := 1) (fun t _ => by rw [hf, hf]) (fun t _ => by rw [hf, hf]) hB hκ hp hm
      (hgp 0 (.inl rfl) H.frame 1 (hf 1) _ fun u => by
        rw [movedTerm_endTerm_coe, zero_smul, add_zero])
      (hgm 0 (.inl rfl) H.frame (-1) (hf _) _ fun u => by
        rw [endTerm_coe_eq_movedEndMap, zero_smul, add_zero])
  obtain ⟨b, he, hb⟩ := exists_even_isFraming (U0 := orientationSubmodule e)
    (T0 := orientationSubmodule e) (Q0 := evalForms M)
    (⟨(0, Classical.arbitrary M), 0, funext fun u => by simp⟩)
    (Cylinder.exists_isFraming
      (isLinearMap_homotopyOperator H hA.1 orientationSubmodule_le_smoothPaths) hmaps hker hcok
      (fun q hq => isLinearMap_evalForms _ hq) fun u _ hq => eq_zero_of_evalForms hq)
  rw [← pathOperator_operatorAt_zero] at hb
  simp only [operatorAt_constantData hf hc] at hb
  exact ⟨b, he, hb⟩

/-- **Paths to a connection with an injective Hessian are switchable**, whatever their start. -/
theorem isSwitchable_hessian (hα : IsConnection α) (hβ : IsConnection β)
    (hinj : Function.Injective (hessianEnd P π hβ)) (hA : IsEndPath e α β A)
    (hfα : fα.IsFraming (endOperator P π α) (orientationSubmodule e) (orientationSubmodule e)
      (evalForms M))
    (hfβ : fβ.IsFraming (endOperator P π β) (orientationSubmodule e) (orientationSubmodule e)
      (evalForms M)) : IsSwitchable e (fun t => hessian P π (A t)) fα fβ :=
  have hL := isLocallyFramed_of_isEndPath hA hα hβ hinj
  have hm := hasSwitchModels_hessian hα hβ hA
  { linear := isLinearMap_pathOperator hA.1 _ orientationSubmodule_le_smoothPaths
    framed := hL
    exists_framing := exists_isPathFraming_hessian hα hβ hA
    exists_complex := by
      obtain ⟨H, hf, hc⟩ := exists_constantData P π
      simpa only [operatorAt_constantData hf hc] using
        exists_isPathComplexFraming_homotopy H hA hα hβ
    exists_glued := fun _ _ hb hc => exists_isGluedFraming_of_models hL hm hfα hfβ hb hc
    relSign_early := fun _ _ hb hb' => eventually_relSign_early_of_models hL hm hfα hb hb'
    relSign_late := fun _ _ hc hc' => eventually_relSign_late_of_models hL hm hfβ hc hc' }

/-- **Along curves of paths** to a connection with an injective Hessian the squares are switchable
uniformly, whatever their start. -/
theorem isSwitchableFamily_hessian (hα : IsConnection α) (hβ : IsConnection β)
    (hinj : Function.Injective (hessianEnd P π hβ)) {B : ℝ → ℝ → Form M}
    (hB : IsEndCurve e α β B)
    (hfα : fα.IsFraming (endOperator P π α) (orientationSubmodule e) (orientationSubmodule e)
      (evalForms M))
    (hfβ : fβ.IsFraming (endOperator P π β) (orientationSubmodule e) (orientationSubmodule e)
      (evalForms M)) : IsSwitchableFamily e (fun σ t => hessian P π (B σ t)) fα fβ := by
  obtain ⟨H, hf, hc⟩ := exists_constantData P π
  have hs : ∀ σ ∈ Icc (0 : ℝ) 1, IsSwitchable e (fun t => hessian P π (B σ t)) fα fβ :=
    fun σ hσ => isSwitchable_hessian hα hβ hinj (hB.1 σ hσ) hfα hfβ
  refine ⟨hs, fun σ hσ p g hg => ?_, fun σ hσ b c hb hc' => exists_uniform_of_models
    (eventually_nhdsWithin_of_forall fun τ hτ => (hs τ hτ).framed)
    (eventually_nhdsWithin_of_forall fun τ hτ => hasSwitchModels_hessian hα hβ (hB.1 τ hτ))
    (fun n hn => ?_) hfα hfβ hb hc'⟩
  · simpa only [operatorAt_constantData hf hc] using exists_isContinuousFraming_curve H hB hα hβ
      hinj hσ p (by simpa only [operatorAt_constantData hf hc] using hg)
  · simpa only [operatorAt_constantData hf hc] using exists_switchModels_curve H hB hα hβ
      ((eventually_hasMovedGap P π hα).and (eventually_hasMovedGap P π hβ)) hσ n hn

/-- **Spliced paths are glued**, if the Hessians at the middle and at the late end are injective,
whatever their start. -/
theorem isGluedPath_hessian (hα : IsConnection α) (hβ : IsConnection β) (hγ : IsConnection γ)
    (hinjγ : Function.Injective (hessianEnd P π hγ)) (hA : IsEndPath e α β A)
    (hB : IsEndPath e β γ B)
    (hfα : fα.IsFraming (endOperator P π α) (orientationSubmodule e) (orientationSubmodule e)
      (evalForms M))
    (hfβ : fβ.IsFraming (endOperator P π β) (orientationSubmodule e) (orientationSubmodule e)
      (evalForms M))
    (hfγ : fγ.IsFraming (endOperator P π γ) (orientationSubmodule e) (orientationSubmodule e)
      (evalForms M)) :
    IsGluedPath e atTop (fun t => hessian P π (A t)) (fun t => hessian P π (B t))
      (fun T t => hessian P π (preglue β A B T t)) (fun T => -T) id fα fβ fγ := by
  have hend : ∀ T, IsEndPath e α γ (preglue β A B T) := fun T =>
    isEndPath_preglue hα hγ hβ hA.1 hA.2.1 hB.1 hB.2.1 hA.2.2.1 hB.2.2.2 T
  have hsw : ∀ T, IsSwitchable e (fun t => hessian P π (preglue β A B T t)) fα fγ := fun T =>
    isSwitchable_hessian hα hγ hinjγ (hend T) hfα hfγ
  refine ⟨(tendsto_id.atTop_add_atTop tendsto_id).congr fun T => by simp, .of_forall hsw,
    fun x₁ x₂ c₁ c₂ hx₁ hx₂ hc₁ hc₂ => ?_⟩
  have hm := exists_splicedModels_preglue hA hB hα hβ hγ 0
    (Φ₁ := fun _ => hessian P π) (Φ₂ := fun _ => hessian P π)
    (Φ := fun _ _ => hessian P π) (F₁ := fun _ => e) (F₂ := fun _ => e) (F := fun _ _ => e)
    (r := fun _ => 1) (fun n hn => hasTermLift_hessian P π hn)
    (fun n hn => hasTermLift_hessian P π hn)
    (fun _ => .of_forall fun _ _ _ => ⟨.rfl, fun _ _ _ _ => rfl⟩)
    (fun _ => .of_forall fun _ _ _ => ⟨.rfl, fun _ _ _ _ => rfl⟩)
    (fun n hn => (eventually_isSwitchModel_hessian hα hβ).mono fun d h => h n hn A hA)
    (fun n hn => (eventually_isSwitchModel_hessian hβ hγ).mono fun d h => h n hn B hB)
    fun n hn => (eventually_isSwitchModel_hessian hα hγ).mono fun d h =>
      .of_forall fun _ A hA => h n hn A hA
  simp only [zero_mul, add_zero, sub_zero] at hm
  have hmx : ∀ᶠ T in atTop, HasSwitchModels e (fun t => hessian P π (preglue β A B T t))
      (endOperator P π α) (endOperator P π γ) :=
    .of_forall fun T => hasSwitchModels_hessian hα hγ (hend T)
  exact ⟨isGluedPiece_of_models_left hmx hm hx₂, isGluedPiece_of_models_right hmx hm hc₁,
    exists_spliced_of_models (.of_forall fun T => (hsw T).framed) hmx hm hfα hfβ hfγ hx₁ hx₂ hc₁
      hc₂⟩

end FarTopology.InstantonClosed

end
