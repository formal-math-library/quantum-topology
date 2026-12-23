/-
The spliced models of Hessians and interpolating data.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.SplicedMovingModels
import Canon.InstantonFloer.Closed.Proofs.Gluing.SplicedPaths
import Canon.InstantonFloer.Closed.Proofs.Gluing.HessianSwitchModel
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.MovingSwitchTheory
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.HomotopyBrokenLimit

/-!
# Spliced models along spliced paths

Where two pieces have models and terms Lipschitz in the connection, and operators which are those
of the pieces moved in time on their sides have models along paths with the outer ends, the models
along the spliced paths are spliced.  So it is for the Hessians with themselves, and for
interpolating data after or before the Hessians of their ends.

## Main results

* `FarTopology.InstantonClosed.exists_splicedModels_preglue`: spliced paths.
* `FarTopology.InstantonClosed.exists_splicedModels_hessian`: Hessians.
* `FarTopology.InstantonClosed.exists_splicedModels_hessian_homotopy`: Hessians, then data.
* `FarTopology.InstantonClosed.exists_splicedModels_homotopy_hessian`: data, then Hessians.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

/-- A property eventually true in every small weight, from one holding up to a threshold. -/
theorem eventually_small_weight {g : ℝ} (hg : 0 < g) {p : ℝ → Prop}
    (h : ∀ d ∈ Ioc (0 : ℝ) g, p d) : ∀ᶠ d in 𝓝[>] (0 : ℝ), p d :=
  mem_of_superset (Ioc_mem_nhdsGT hg) h

omit [ConnectedSpace M] in
/-- **The models along spliced paths are spliced.** -/
theorem exists_splicedModels_preglue {α β γ : Form M} {A₁ A₂ : ℝ → Form M}
    (hA₁ : IsEndPath e α β A₁) (hA₂ : IsEndPath e β γ A₂) (hα : IsConnection α)
    (hβ : IsConnection β) (hγ : IsConnection γ) (c : ℝ)
    {Φ₁ Φ₂ : ℝ → Form M → Pair M → Pair M} {Φ : ℝ → ℝ → Form M → Pair M → Pair M}
    {F₁ F₂ : ℝ → OrientedFrame o} {F : ℝ → ℝ → OrientedFrame o} {r₁ r₂ : ℝ} {r : ℝ → ℝ}
    {Dm Dp Dq : PairPath M → PairPath M}
    (h₁ : ∀ n, 2 ≤ n → HasTermLift e n F₁ Φ₁) (h₂ : ∀ n, 2 ≤ n → HasTermLift e n F₂ Φ₂)
    (hleft : ∀ ρ, ∀ᶠ T in atTop, ∀ t, t ≤ ((-T - c * T) + (T - c * T)) / 2 + ρ →
      F T =ᶠ[𝓝 t] (fun s => F₁ (s - (-T - c * T))) ∧
        ∀ A, IsConnection A → ∀ v, IsSmoothPair v → Φ T t A v = Φ₁ (t - (-T - c * T)) A v)
    (hright : ∀ ρ, ∀ᶠ T in atTop, ∀ t, ((-T - c * T) + (T - c * T)) / 2 - ρ ≤ t →
      F T =ᶠ[𝓝 t] (fun s => F₂ (s - (T - c * T))) ∧
        ∀ A, IsConnection A → ∀ v, IsSmoothPair v → Φ T t A v = Φ₂ (t - (T - c * T)) A v)
    (hm₁ : ∀ n, 2 ≤ n → ∀ᶠ d in 𝓝[>] (0 : ℝ), ∃ B Xm Xp,
      IsSwitchModel e n d (fun t => Φ₁ t (A₁ t)) Dm Dp F₁ r₁ B Xm Xp)
    (hm₂ : ∀ n, 2 ≤ n → ∀ᶠ d in 𝓝[>] (0 : ℝ), ∃ B Xm Xp,
      IsSwitchModel e n d (fun t => Φ₂ t (A₂ t)) Dp Dq F₂ r₂ B Xm Xp)
    (hm : ∀ n, 2 ≤ n → ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ᶠ T in atTop, ∀ A, IsEndPath e α γ A →
      ∃ B Xm Xp, IsSwitchModel e n d (fun t => Φ T t (A t)) Dm Dq (F T) (r T) B Xm Xp) :
    ∀ n, 2 ≤ n → ∀ᶠ d in 𝓝[>] (0 : ℝ), ∃ (F₁ : ℝ → OrientedFrame o) (r₁ : ℝ)
      (B₁ : Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (Xm Xn : Fin 2 → Completion (PairFields e) →L[ℝ] Completion (PairFields e))
      (F₂ : ℝ → OrientedFrame o) (r₂ : ℝ)
      (B₂ : Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (Xn' Xq : Fin 2 → Completion (PairFields e) →L[ℝ] Completion (PairFields e))
      (F : ℝ → ℝ → OrientedFrame o) (r : ℝ → ℝ)
      (B : ℝ → Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (Ym Yq : ℝ → Fin 2 → Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      IsSwitchModel e n d (fun t => Φ₁ t (A₁ t)) Dm Dp F₁ r₁ B₁ Xm Xn ∧
      IsSwitchModel e n d (fun t => Φ₂ t (A₂ t)) Dp Dq F₂ r₂ B₂ Xn' Xq ∧
      (∀ᶠ T in atTop, IsSwitchModel e n d (fun t => Φ T t (preglue β A₁ A₂ T (t + c * T)))
        Dm Dq (F T) (r T) (B T) (Ym T) (Yq T)) ∧
      IsSplicedModel e atTop (fun T => -T - c * T) (fun T => T - c * T) F₁ F₂ F B₁ B₂ B := by
  intro n hn
  filter_upwards [hm₁ n hn, hm₂ n hn, hm n hn] with d ⟨B₁, Xm, Xn, hd₁⟩ ⟨B₂, Yn, Yq, hd₂⟩ hd
  have hp : ∀ T, IsEndPath e α γ fun t => preglue β A₁ A₂ T (t + c * T) := fun T =>
    (isEndPath_preglue hα hγ hβ hA₁.1 hA₁.2.1 hA₂.1 hA₂.2.1 hA₁.2.2.1 hA₂.2.2.2
      T).comp_add_time hα hγ (c * T)
  have hex : ∀ T, ∃ B Zm Zq, (∀ A, IsEndPath e α γ A →
      ∃ B Xm Xp, IsSwitchModel e n d (fun t => Φ T t (A t)) Dm Dq (F T) (r T) B Xm Xp) →
      IsSwitchModel e n d (fun t => Φ T t (preglue β A₁ A₂ T (t + c * T))) Dm Dq (F T) (r T) B
        Zm Zq := fun T => by
    by_cases h : ∀ A, IsEndPath e α γ A →
        ∃ B Xm Xp, IsSwitchModel e n d (fun t => Φ T t (A t)) Dm Dq (F T) (r T) B Xm Xp
    · obtain ⟨B, Zm, Zq, hB⟩ := h _ (hp T)
      exact ⟨B, Zm, Zq, fun _ => hB⟩
    · exact ⟨B₁, Xm, Xn, fun h' => absurd h' h⟩
  choose B Zm Zq hB using hex
  refine ⟨F₁, r₁, B₁, Xm, Xn, F₂, r₂, B₂, Yn, Yq, F, r, B, Zm, Zq, hd₁, hd₂,
    hd.mono fun T hT => hB T hT, ?_⟩
  exact isSplicedModel_of_pieces hn hA₁ hA₂ hα hβ hβ hγ
    (isNearPieces_preglue hA₁ hA₂ hα hβ hγ c) (.of_forall fun T => (hp T).1) (h₁ n hn) (h₂ n hn)
    ((tendsto_id.atTop_add_atTop tendsto_id).congr fun T => by simp only [id_eq]; ring)
    hleft hright hd₁ hd₂ (hd.mono fun T hT => hB T hT)

variable {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'}
  {π' : P'.Element}

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [ConnectedSpace M] in
/-- A path with ends seen from another frame. -/
theorem IsEndPath.changeFrame {α β : Form M} {A : ℝ → Form M} (h : IsEndPath e α β A)
    (hα : IsConnection α) (hβ : IsConnection β) : IsEndPath e' α β A :=
  ⟨h.1, h.2.1, isExpSmall_frame e' h.2.1 hα h.2.2.1, isExpSmall_frame e' h.2.1 hβ h.2.2.2⟩

/-- **The Hessians with themselves**, spliced at any centre. -/
theorem exists_splicedModels_hessian {α β γ : Form M} {A₁ A₂ : ℝ → Form M}
    (hA₁ : IsEndPath e α β A₁) (hA₂ : IsEndPath e β γ A₂) (hα : IsConnection α)
    (hβ : IsConnection β) (hγ : IsConnection γ)
    (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjβ : Function.Injective (hessianEnd P π hβ))
    (hinjγ : Function.Injective (hessianEnd P π hγ)) (c : ℝ) :
    ∀ n, 2 ≤ n → ∀ᶠ d in 𝓝[>] (0 : ℝ), ∃ (F₁ : ℝ → OrientedFrame o) (r₁ : ℝ)
      (B₁ : Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (Xm Xn : Fin 2 → Completion (PairFields e) →L[ℝ] Completion (PairFields e))
      (F₂ : ℝ → OrientedFrame o) (r₂ : ℝ)
      (B₂ : Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (Xn' Xq : Fin 2 → Completion (PairFields e) →L[ℝ] Completion (PairFields e))
      (F : ℝ → ℝ → OrientedFrame o) (r : ℝ → ℝ)
      (B : ℝ → Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (Ym Yq : ℝ → Fin 2 → Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      IsSwitchModel e n d (fun t => hessian P π (A₁ t)) (endOperator P π α) (endOperator P π β)
        F₁ r₁ B₁ Xm Xn ∧
      IsSwitchModel e n d (fun t => hessian P π (A₂ t)) (endOperator P π β) (endOperator P π γ)
        F₂ r₂ B₂ Xn' Xq ∧
      (∀ᶠ T in atTop, IsSwitchModel e n d
        (fun t => hessian P π (preglue β A₁ A₂ T (t + c * T))) (endOperator P π α)
        (endOperator P π γ) (F T) (r T) (B T) (Ym T) (Yq T)) ∧
      IsSplicedModel e atTop (fun T => -T - c * T) (fun T => T - c * T) F₁ F₂ F B₁ B₂ B := by
  obtain ⟨g₁, hg₁, k₁⟩ := exists_isSwitchModel_hessian P π hα hβ hinjα hinjβ
  obtain ⟨g₂, hg₂, k₂⟩ := exists_isSwitchModel_hessian P π hβ hγ hinjβ hinjγ
  obtain ⟨g, hg, k⟩ := exists_isSwitchModel_hessian P π hα hγ hinjα hinjγ
  exact exists_splicedModels_preglue hA₁ hA₂ hα hβ hγ c (Φ₁ := fun _ => hessian P π)
    (Φ₂ := fun _ => hessian P π) (Φ := fun _ _ => hessian P π) (F := fun _ _ => e)
    (r := fun _ => 1) (fun n hn => hasTermLift_hessian P π hn)
    (fun n hn => hasTermLift_hessian P π hn)
    (fun ρ => .of_forall fun T t _ => ⟨.refl _ _, fun _ _ _ _ => rfl⟩)
    (fun ρ => .of_forall fun T t _ => ⟨.refl _ _, fun _ _ _ _ => rfl⟩)
    (fun n hn => eventually_small_weight hg₁ fun d hd => k₁ d hd n hn _ hA₁)
    (fun n hn => eventually_small_weight hg₂ fun d hd => k₂ d hd n hn _ hA₂)
    fun n hn => eventually_small_weight hg fun d hd => .of_forall fun _ A hA => k d hd n hn A hA

/-- **The Hessians before interpolating data.** -/
theorem exists_splicedModels_hessian_homotopy (H : Homotopy P π P' π') {α β γ : Form M}
    {A₁ A₂ : ℝ → Form M} (hA₁ : IsEndPath e α β A₁) (hA₂ : IsEndPath e β γ A₂)
    (hα : IsConnection α) (hβ : IsConnection β) (hγ : IsConnection γ)
    (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjβ : Function.Injective (hessianEnd P π hβ))
    (hinjγ : Function.Injective (hessianEnd P' π' hγ)) :
    ∀ n, 2 ≤ n → ∀ᶠ d in 𝓝[>] (0 : ℝ), ∃ (F₁ : ℝ → OrientedFrame o) (r₁ : ℝ)
      (B₁ : Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (Xm Xn : Fin 2 → Completion (PairFields e) →L[ℝ] Completion (PairFields e))
      (F₂ : ℝ → OrientedFrame o) (r₂ : ℝ)
      (B₂ : Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (Xn' Xq : Fin 2 → Completion (PairFields e) →L[ℝ] Completion (PairFields e))
      (F : ℝ → ℝ → OrientedFrame o) (r : ℝ → ℝ)
      (B : ℝ → Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (Ym Yq : ℝ → Fin 2 → Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      IsSwitchModel e n d (fun t => hessian P π (A₁ t)) (endOperator P π α) (endOperator P π β)
        F₁ r₁ B₁ Xm Xn ∧
      IsSwitchModel e n d (fun t => H.operatorAt t (A₂ t)) (endOperator P π β)
        (endOperator P' π' γ) F₂ r₂ B₂ Xn' Xq ∧
      (∀ᶠ T in atTop, IsSwitchModel e n d
        (fun t => H.operatorAt t (preglue β A₁ A₂ T (t + 1 * T))) (endOperator P π α)
        (endOperator P' π' γ) (F T) (r T) (B T) (Ym T) (Yq T)) ∧
      IsSplicedModel e atTop (fun T => -T - 1 * T) (fun T => T - 1 * T) F₁ F₂ F B₁ B₂ B := by
  obtain ⟨g₁, hg₁, k₁⟩ := exists_isSwitchModel_hessian P π hα hβ hinjα hinjβ
  obtain ⟨g₂, hg₂, k₂⟩ := exists_isSwitchModel_homotopy H hβ hγ hinjβ hinjγ
  obtain ⟨g, hg, k⟩ := exists_isSwitchModel_homotopy H hα hγ hinjα hinjγ
  refine exists_splicedModels_preglue hA₁ hA₂ hα hβ hγ 1 (Φ₁ := fun _ => hessian P π)
    (Φ₂ := H.operatorAt) (Φ := fun _ => H.operatorAt) (F := fun _ => H.frame)
    (r := fun _ => 1) (fun n hn => hasTermLift_hessian P π hn)
    (fun n hn => hasTermLift_homotopy H hn)
    (fun ρ => (eventually_gt_atTop ρ).mono fun T hT t ht => ?_)
    (fun ρ => .of_forall fun T t _ => ⟨.of_forall fun s => by simp, fun _ _ _ _ => by simp⟩)
    (fun n hn => eventually_small_weight hg₁ fun d hd => k₁ d hd n hn _ hA₁)
    (fun n hn => eventually_small_weight hg₂ fun d hd => k₂ d hd n hn _ hA₂)
    fun n hn => eventually_small_weight hg fun d hd => .of_forall fun _ A hA => k d hd n hn A hA
  have ht' : t < 0 := by linarith
  exact ⟨(eventually_lt_nhds ht').mono fun s hs => H.frame_left s hs.le,
    fun A _ v _ => operatorAt_of_nonpos H ht'.le A v⟩

/-- **Interpolating data before the Hessians of their late end.** -/
theorem exists_splicedModels_homotopy_hessian (H : Homotopy P π P' π') {α β γ : Form M}
    {A₁ A₂ : ℝ → Form M} (hA₁ : IsEndPath e α β A₁) (hA₂ : IsEndPath e β γ A₂)
    (hα : IsConnection α) (hβ : IsConnection β) (hγ : IsConnection γ)
    (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjβ : Function.Injective (hessianEnd P' π' hβ))
    (hinjγ : Function.Injective (hessianEnd P' π' hγ)) :
    ∀ n, 2 ≤ n → ∀ᶠ d in 𝓝[>] (0 : ℝ), ∃ (F₁ : ℝ → OrientedFrame o) (r₁ : ℝ)
      (B₁ : Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (Xm Xn : Fin 2 → Completion (PairFields e) →L[ℝ] Completion (PairFields e))
      (F₂ : ℝ → OrientedFrame o) (r₂ : ℝ)
      (B₂ : Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (Xn' Xq : Fin 2 → Completion (PairFields e) →L[ℝ] Completion (PairFields e))
      (F : ℝ → ℝ → OrientedFrame o) (r : ℝ → ℝ)
      (B : ℝ → Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (Ym Yq : ℝ → Fin 2 → Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      IsSwitchModel e n d (fun t => H.operatorAt t (A₁ t)) (endOperator P π α)
        (endOperator P' π' β) F₁ r₁ B₁ Xm Xn ∧
      IsSwitchModel e n d (fun t => hessian P' π' (A₂ t)) (endOperator P' π' β)
        (endOperator P' π' γ) F₂ r₂ B₂ Xn' Xq ∧
      (∀ᶠ T in atTop, IsSwitchModel e n d
        (fun t => H.operatorAt t (preglue β A₁ A₂ T (t + -1 * T))) (endOperator P π α)
        (endOperator P' π' γ) (F T) (r T) (B T) (Ym T) (Yq T)) ∧
      IsSplicedModel e atTop (fun T => -T - -1 * T) (fun T => T - -1 * T) F₁ F₂ F B₁ B₂ B := by
  obtain ⟨g₁, hg₁, k₁⟩ := exists_isSwitchModel_homotopy H hα hβ hinjα hinjβ
  obtain ⟨g₂, hg₂, k₂⟩ := exists_isSwitchModel_hessian P' π' hβ hγ hinjβ hinjγ
  obtain ⟨g, hg, k⟩ := exists_isSwitchModel_homotopy H hα hγ hinjα hinjγ
  refine exists_splicedModels_preglue hA₁ hA₂ hα hβ hγ (-1) (Φ₁ := H.operatorAt)
    (Φ₂ := fun _ => hessian P' π') (Φ := fun _ => H.operatorAt) (F := fun _ => H.frame)
    (r := fun _ => 1) (r₂ := 1) (fun n hn => hasTermLift_homotopy H hn)
    (fun n hn => (hasTermLift_hessian P' π' hn).changeFrame hn)
    (fun ρ => .of_forall fun T t _ => ⟨.of_forall fun s => by simp, fun _ _ _ _ => by simp⟩)
    (fun ρ => (eventually_gt_atTop (ρ + 1)).mono fun T hT t ht => ?_)
    (fun n hn => eventually_small_weight hg₁ fun d hd => k₁ d hd n hn _ hA₁)
    (fun n hn => eventually_small_weight hg₂ fun d hd => ?_)
    fun n hn => eventually_small_weight hg fun d hd => .of_forall fun _ A hA => k d hd n hn A hA
  · have ht' : 1 < t := by linarith
    exact ⟨(eventually_gt_nhds ht').mono fun s hs => H.frame_right s hs.le,
      fun A _ v _ => operatorAt_of_one_le H ht'.le A v⟩
  · obtain ⟨B, Xm, Xp, hB⟩ := k₂ d hd n hn _ (hA₂.changeFrame hβ hγ)
    exact hB.exists_changeFrame

end FarTopology.InstantonClosed

end
