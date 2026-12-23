/-
The spliced models of a trajectory before data at rest outside an interval.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.PathSplicedTheory
import Canon.InstantonFloer.Closed.Proofs.Gluing.SplicedSigns

/-!
# A trajectory before data at rest

Let the frames rest at the first outside an interval and let the gradients be those of two
perturbations, there `π` and zero.  Where a path with ends is spliced with one before it at a long
distance, the readings of the operators of the data along the spliced path and those of the
Hessians along the first path and of the data along the second are spliced models, so the data have
the spliced switch theory of a trajectory before them.

## Main results

* `FarTopology.InstantonClosed.exists_splicedModels_hessian_pathOperatorAt`: the models.
* `FarTopology.InstantonClosed.hasSplicedSwitchTheory_hessian_pathOperatorAt`: the theory.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border)
open scoped Manifold ContDiff BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'}
  {F : ℝ → OrientedFrame o} {G : ℝ → Form M → Form M} {η : ℝ → P.Element} {η' : ℝ → P'.Element}
  {a : ℝ}

/-- **The spliced models** of the Hessians along a path and the data along one after it, in every
order and every small weight, where the Hessians at the three ends are injective. -/
theorem exists_splicedModels_hessian_pathOperatorAt
    (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j) (ha : 0 ≤ a)
    (hFe : ∀ t, a ≤ |t| → F t = e) (hη : ∀ j, IsBddSmooth j η) (hη' : ∀ j, IsBddSmooth j η')
    (hπ : ∀ t, a < |t| → η t = π) (hπ' : ∀ t, a < |t| → η' t = 0)
    (hG : ∀ t B, IsConnection B → G t B = P.gradient (η t) B + matForm (cofactorField e' e)
      (P'.gradient (η' t) (matForm (e.transition e') B)))
    {α β γ : Form M} {A B : ℝ → Form M} (hA : IsEndPath e α β A) (hB : IsEndPath e β γ B)
    (hα : IsConnection α) (hβ : IsConnection β) (hγ : IsConnection γ)
    (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjβ : Function.Injective (hessianEnd P π hβ))
    (hinjγ : Function.Injective (hessianEnd P π hγ)) :
    ∀ n, 2 ≤ n → ∀ᶠ d in 𝓝[>] (0 : ℝ), ∃ (F₁ : ℝ → OrientedFrame o) (r₁ : ℝ)
      (B₁ : Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (Xm Xn : Fin 2 → Completion (PairFields e) →L[ℝ] Completion (PairFields e))
      (F₂ : ℝ → OrientedFrame o) (r₂ : ℝ)
      (B₂ : Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (Xn' Xq : Fin 2 → Completion (PairFields e) →L[ℝ] Completion (PairFields e))
      (F' : ℝ → ℝ → OrientedFrame o) (r : ℝ → ℝ)
      (B' : ℝ → Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (Ym Yq : ℝ → Fin 2 → Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      IsSwitchModel e n d (fun t => hessian P π (A t)) (endOperator P π α) (endOperator P π β)
        F₁ r₁ B₁ Xm Xn ∧
      IsSwitchModel e n d (fun t => pathOperatorAt e F G t (B t)) (endOperator P π β)
        (endOperator P π γ) F₂ r₂ B₂ Xn' Xq ∧
      (∀ᶠ T in atTop, IsSwitchModel e n d
        (fun t => pathOperatorAt e F G t (preglue β A B T (t + 1 * T))) (endOperator P π α)
        (endOperator P π γ) (F' T) (r T) (B' T) (Ym T) (Yq T)) ∧
      IsSplicedModel e atTop (fun T => -T - 1 * T) (fun T => T - 1 * T) F₁ F₂ F' B₁ B₂ B' := by
  obtain ⟨g₁, hg₁, h₁⟩ := exists_isSwitchModel_hessian P π hα hβ hinjα hinjβ
  obtain ⟨g₂, hg₂, h₂⟩ :=
    exists_isSwitchModel_pathOperatorAt hF ha hFe hη hη' hπ hπ' hG hβ hγ hinjβ hinjγ
  obtain ⟨g₃, hg₃, h₃⟩ :=
    exists_isSwitchModel_pathOperatorAt hF ha hFe hη hη' hπ hπ' hG hα hγ hinjα hinjγ
  refine exists_splicedModels_preglue hA hB hα hβ hγ 1 (Φ₁ := fun _ => hessian P π)
    (Φ₂ := pathOperatorAt e F G) (Φ := fun _ => pathOperatorAt e F G) (F := fun _ => F)
    (r := fun _ => max a 1) (fun n hn => hasTermLift_hessian P π hn)
    (fun n hn => hasTermLift_pathOperatorAt hF ha hFe hη hη' hG hn)
    (fun ρ => (eventually_gt_atTop (a + ρ)).mono fun T hT t ht => ?_)
    (fun ρ => .of_forall fun T t _ => ⟨.of_forall fun s => by simp, fun _ _ _ _ => by simp⟩)
    (fun n hn => eventually_small_weight hg₁ fun d hd => h₁ d hd n hn _ hA)
    (fun n hn => eventually_small_weight hg₂ fun d hd => h₂ d hd n hn _ hB)
    fun n hn => eventually_small_weight hg₃ fun d hd => .of_forall fun _ A hA => h₃ d hd n hn A hA
  have hat : a < |t| := lt_of_lt_of_le (show a < -t by linarith) (neg_le_abs t)
  exact ⟨((continuous_abs.tendsto t).eventually (eventually_gt_nhds hat)).mono
      fun s hs => hFe s hs.le,
    fun A' hA' v hv => pathOperatorAt_eq_hessian_of_rest hFe hπ hπ' hG hat hA' hv⟩

/-- **A trajectory before data at rest**: where the squares of the data are switchable, the
operators of the data along spliced paths are glued from the Hessians along the first path and
those along the second. -/
theorem hasSplicedSwitchTheory_hessian_pathOperatorAt
    (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j) (ha : 0 ≤ a)
    (hFe : ∀ t, a ≤ |t| → F t = e) (hη : ∀ j, IsBddSmooth j η) (hη' : ∀ j, IsBddSmooth j η')
    (hπ : ∀ t, a < |t| → η t = π) (hπ' : ∀ t, a < |t| → η' t = 0)
    (hG : ∀ t B, IsConnection B → G t B = P.gradient (η t) B + matForm (cofactorField e' e)
      (P'.gradient (η' t) (matForm (e.transition e') B)))
    (hnd : ∀ A ∈ criticalSet P π, IsIrreducible e A → IsNondegenerate P π A)
    (hsw : ∀ α β A fα fβ, IsEndFraming P π α fα → IsEndFraming P π β fβ → IsEndPath e α β A →
      IsSwitchable e (fun t => pathOperatorAt e F G t (A t)) fα fβ) :
    HasSplicedSwitchTheory P π P π P π (fun _ => hessian P π) (pathOperatorAt e F G)
      (fun _ => pathOperatorAt e F G) 1 := by
  refine hasSplicedSwitchTheory_of_glued
    (fun α γ fα fγ hα hγ => .of_forall fun _ A hA => hsw α γ A fα fγ hα hγ hA)
    fun α β γ A B fα fβ fγ hα hβ hγ hA hB x₁ x₂ c₁ c₂ hx₁ hx₂ hc₁ hc₂ => ?_
  have hinj : ∀ {δ : Form M} {f : Border (PairPath M) (PairPath M)} (hδ : IsEndFraming P π δ f),
      Function.Injective (hessianEnd P π hδ.1.1) := fun hδ =>
    injective_hessianEnd_of_isNondegenerate hδ.1.1 hδ.2.1 (hnd _ hδ.1 hδ.2.1)
  have hend : ∀ T, IsEndPath e α γ fun t => preglue β A B T (t + 1 * T) := fun T =>
    (isEndPath_preglue hα.1.1 hγ.1.1 hβ.1.1 hA.1 hA.2.1 hB.1 hB.2.1 hA.2.2.1 hB.2.2.2
      T).comp_add_time hα.1.1 hγ.1.1 (1 * T)
  have hm := exists_splicedModels_hessian_pathOperatorAt hF ha hFe hη hη' hπ hπ' hG hA hB hα.1.1
    hβ.1.1 hγ.1.1 (hinj hα) (hinj hβ) (hinj hγ)
  have hmx : ∀ᶠ T in atTop, HasSwitchModels e
      (fun t => pathOperatorAt e F G t (preglue β A B T (t + 1 * T))) (endOperator P π α)
      (endOperator P π γ) := .of_forall fun T n hn => by
    obtain ⟨g, hg, hmod⟩ := exists_isSwitchModel_pathOperatorAt hF ha hFe hη hη' hπ hπ' hG
      hα.1.1 hγ.1.1 (hinj hα) (hinj hγ)
    exact eventually_small_weight hg fun d hd => ⟨F, max a 1, hmod d hd n hn _ (hend T)⟩
  have hL : ∀ᶠ T in atTop, IsLocallyFramed e
      (fun t => pathOperatorAt e F G t (preglue β A B T (t + 1 * T))) :=
    .of_forall fun T => (hsw α γ _ fα fγ hα hγ (hend T)).framed
  exact ⟨isGluedPiece_of_models_left hmx hm hx₂, isGluedPiece_of_models_right hmx hm hc₁,
    exists_spliced_of_models hL hmx hm hα.2.2 hβ.2.2 hγ.2.2 hx₁ hx₂ hc₁ hc₂⟩

end FarTopology.InstantonClosed

end
