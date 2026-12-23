/-
The spliced models of the composite of data and reversed data.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.CompositeFraming
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingSwitchPath
import Canon.InstantonFloer.Closed.Proofs.Gluing.SplicedModelInstances
import Canon.InstantonFloer.Closed.Proofs.Grading.CompositeValue

/-!
# Spliced models of composites

The operators of the composite of interpolating data and reversed data are those of either piece
moved in time on its side of the middle, and those of the first perturbation outside an interval.
So along spliced paths their models are spliced from those of the two pieces.

## Main results

* `FarTopology.InstantonClosed.exists_isSwitchModel_composite`: models of the composite.
* `FarTopology.InstantonClosed.exists_splicedModels_composite`: spliced models.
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
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π') (K : Homotopy P' π' P π)

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- Up to the middle and a little past it the composite is the first piece moved in time. -/
theorem composite_eq_first {T t : ℝ} (hT : 1 ≤ T) (ht : t < T - 1) :
    compositeFrame H K T =ᶠ[𝓝 t] (fun s => H.frame (s + T)) ∧
      ∀ A u, pathOperatorAt e (compositeFrame H K T) (concatGradient H K T) t A u =
        H.operatorAt (t + T) A u := by
  have hF : ∀ s < T, compositeFrame H K T s = H.frame (s + T) := fun s hs => by
    rcases le_or_gt s 0 with h | h
    · exact if_pos h
    · rw [compositeFrame_of_nonneg H K hT h.le, K.frame_left _ (by linarith),
        H.frame_right _ (by linarith)]
  have hev : ∀ᶠ s in 𝓝 t, compositeFrame H K T s = H.frame (s + T) :=
    (eventually_lt_nhds (show t < T by linarith)).mono hF
  have hG : concatGradient H K T t = H.baseGradient (t + T) := by
    rw [concatGradient_eq_gluedField, gluedField]
    split
    · rfl
    · exact reversedGradient_eq_baseGradient H K (by linarith) (by linarith)
  exact ⟨hev, fun A u => (pathOperatorAt_comp_add hev hG A u).trans rfl⟩

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- From a little before the middle on the composite is the second piece moved in time. -/
theorem composite_eq_second {T t : ℝ} (hT : 1 ≤ T) (ht : 1 - T < t) :
    compositeFrame H K T =ᶠ[𝓝 t] (fun s => K.frame (s - T)) ∧
      ∀ A u, pathOperatorAt e (compositeFrame H K T) (concatGradient H K T) t A u =
        K.operatorAt (t - T) A u := by
  have hF : ∀ s, 1 - T < s → compositeFrame H K T s = K.frame (s - T) := fun s hs => by
    rcases le_or_gt 0 s with h | h
    · exact compositeFrame_of_nonneg H K hT h
    · rw [compositeFrame, if_pos h.le, H.frame_right _ (by linarith),
        K.frame_left _ (by linarith)]
  have hev : ∀ᶠ s in 𝓝 t, compositeFrame H K T s = K.frame (s - T) :=
    (eventually_gt_nhds ht).mono hF
  have hG : concatGradient H K T t = reversedGradient K (t + -T) := by
    rw [concatGradient_eq_gluedField, gluedField, ← sub_eq_add_neg]
    split
    · exact (reversedGradient_eq_baseGradient H K (by linarith) (by linarith)).symm
    · rfl
  refine ⟨hev, fun A u => ?_⟩
  rw [pathOperatorAt_comp_add (F' := K.frame) (c := -T)
    (hev.mono fun s hs => by rw [hs, sub_eq_add_neg]) hG, pathOperatorAt_reversed,
    ← sub_eq_add_neg]

/-- **The models of the composite**, in every order and every small weight, at all lengths at
least one. -/
theorem exists_isSwitchModel_composite {α γ : Form M} (hα : IsConnection α)
    (hγ : IsConnection γ) (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjγ : Function.Injective (hessianEnd P π hγ)) :
    ∃ g > 0, ∀ d ∈ Ioc (0 : ℝ) g, ∀ n, 2 ≤ n → ∀ T, 1 ≤ T → ∀ A, IsEndPath e α γ A →
      ∃ B Xm Xp, IsSwitchModel e n d
        (fun t => pathOperatorAt e (compositeFrame H K T) (concatGradient H K T) t (A t))
        (endOperator P π α) (endOperator P π γ) (compositeFrame H K T) (T + 2) B Xm Xp := by
  obtain ⟨g, hg, h⟩ := exists_isSwitchModel_of_rest P π hα hγ hinjα hinjγ
  refine ⟨g, hg, fun d hd n hn T hT A hA => ?_⟩
  obtain ⟨η, η', hG, hη, hη', hηπ, hη0⟩ := exists_twoGradient_composite H K hT
  have hl : ∀ t ≤ 0, compositeFrame H K T t = H.frame (t + T) := fun t ht => if_pos ht
  have hr : ∀ t, 0 ≤ t → compositeFrame H K T t = K.frame (t - T) := fun t ht =>
    compositeFrame_of_nonneg H K hT ht
  have hF := isSmoothFamily_compositeFrame H K hl hr hT
  have hFe : ∀ t, T + 1 ≤ |t| → compositeFrame H K T t = e := fun t ht =>
    compositeFrame_eq H K hl hr ht
  obtain ⟨Kt, B, -, -, -, hop, hK, -, -⟩ := exists_movingTerm_pathOperatorAt (π := π) hF
    (a := T + 1) (by linarith) hFe hη hη' hηπ hη0 hG hA hα hγ
  refine h d hd n hn A hA (by linarith) hF (fun t ht => hFe t (by linarith))
    (fun t ht v _ => ?_) hop hK
  rcases lt_or_ge t 0 with h' | h'
  · rw [abs_of_neg h'] at ht
    exact ((composite_eq_first H K hT (by linarith)).2 _ v).trans
      (operatorAt_of_nonpos H (by linarith) _ v)
  · rw [abs_of_nonneg h'] at ht
    exact ((composite_eq_second H K hT (by linarith)).2 _ v).trans
      (operatorAt_of_one_le K (by linarith) _ v)

/-- **The composite of data and reversed data is spliced from the two pieces.** -/
theorem exists_splicedModels_composite {α β γ : Form M} {A₁ A₂ : ℝ → Form M}
    (hA₁ : IsEndPath e α β A₁) (hA₂ : IsEndPath e β γ A₂) (hα : IsConnection α)
    (hβ : IsConnection β) (hγ : IsConnection γ)
    (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjβ : Function.Injective (hessianEnd P' π' hβ))
    (hinjγ : Function.Injective (hessianEnd P π hγ)) :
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
      IsSwitchModel e n d (fun t => K.operatorAt t (A₂ t)) (endOperator P' π' β)
        (endOperator P π γ) F₂ r₂ B₂ Xn' Xq ∧
      (∀ᶠ T in atTop, IsSwitchModel e n d
        (fun t => pathOperatorAt e (compositeFrame H K T) (concatGradient H K T) t
          (preglue β A₁ A₂ T (t + 0 * T))) (endOperator P π α) (endOperator P π γ) (F T) (r T)
        (B T) (Ym T) (Yq T)) ∧
      IsSplicedModel e atTop (fun T => -T - 0 * T) (fun T => T - 0 * T) F₁ F₂ F B₁ B₂ B := by
  obtain ⟨g₁, hg₁, k₁⟩ := exists_isSwitchModel_homotopy H hα hβ hinjα hinjβ
  obtain ⟨g₂, hg₂, k₂⟩ := exists_isSwitchModel_homotopy K hβ hγ hinjβ hinjγ
  obtain ⟨g, hg, k⟩ := exists_isSwitchModel_composite H K hα hγ hinjα hinjγ
  refine exists_splicedModels_preglue hA₁ hA₂ hα hβ hγ 0 (Φ₁ := H.operatorAt)
    (Φ₂ := K.operatorAt)
    (Φ := fun T => pathOperatorAt e (compositeFrame H K T) (concatGradient H K T))
    (F := compositeFrame H K) (r := fun T => T + 2) (r₂ := 1)
    (fun n hn => hasTermLift_homotopy H hn) (fun n hn => (hasTermLift_homotopy K hn).changeFrame hn)
    (fun ρ => (eventually_gt_atTop (max 1 (ρ + 1))).mono fun T hT t ht => ?_)
    (fun ρ => (eventually_gt_atTop (max 1 (ρ + 1))).mono fun T hT t ht => ?_)
    (fun n hn => eventually_small_weight hg₁ fun d hd => k₁ d hd n hn _ hA₁)
    (fun n hn => eventually_small_weight hg₂ fun d hd => ?_)
    fun n hn => eventually_small_weight hg fun d hd =>
      (eventually_ge_atTop 1).mono fun T hT A hA => k d hd n hn T hT A hA
  · rw [max_lt_iff] at hT
    obtain ⟨hF, hop⟩ := composite_eq_first H K hT.1.le (show t < T - 1 by linarith)
    exact ⟨hF.mono fun s hs => by simpa [sub_neg_eq_add] using hs,
      fun A _ v _ => by simpa [sub_neg_eq_add] using hop A v⟩
  · rw [max_lt_iff] at hT
    obtain ⟨hF, hop⟩ := composite_eq_second H K hT.1.le (show 1 - T < t by linarith)
    exact ⟨hF.mono fun s hs => by simpa using hs, fun A _ v _ => by simpa using hop A v⟩
  · obtain ⟨B, Xm, Xp, hB⟩ := k₂ d hd n hn _ (hA₂.changeFrame hβ hγ)
    exact hB.exists_changeFrame

end FarTopology.InstantonClosed

end
