/-
The spliced switch theory of data at rest outside an interval with a trajectory after them.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.CompositeSign
import Canon.InstantonFloer.Closed.Proofs.Gluing.ModelFramings
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingPathFramed
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingPathLifts
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingSwitchTheory
import Canon.InstantonFloer.Closed.Proofs.Gluing.RestSwitchModel
import Canon.InstantonFloer.Closed.Proofs.Gluing.SplicedModelInstances
import Canon.InstantonFloer.Closed.Proofs.Grading.CompositeValue
import Canon.InstantonFloer.Closed.Proofs.Grading.PathValue

/-!
# A trajectory after data at rest

Let the frames rest at the first outside an interval and let the gradients be those of two
perturbations, there `π` and zero.  Where a path with ends is spliced with one after it at a long
distance, the term of the operators of the data along the spliced path is near that along the first
path up to beyond the middle, and near that of the Hessians along the second from before it.  So
the readings of the three are spliced models, and where those glue the operators of the data have
the spliced switch theory of a trajectory after them.

## Main results

* `FarTopology.InstantonClosed.exists_splicedModels_pathOperatorAt_hessian`: the models.
* `FarTopology.InstantonClosed.hasSplicedSwitchTheory_pathOperatorAt`: the theory.
* `FarTopology.InstantonClosed.hasSplicedSwitchTheory_coefficient`,
  `FarTopology.InstantonClosed.eventually_hasSplicedSwitchTheory_composite`: along a family of
  frames and moved coefficients, and along composites of long necks.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SingularInstanton (Border)
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

omit [CompactSpace M] [T2Space M] in
/-- At a time near which the frames are at rest and where the gradient is that of `π` the operator
of frames and gradients is the Hessian. -/
theorem pathOperatorAt_eq_hessian {P : PerturbationFamily e} {π : P.Element}
    {F : ℝ → OrientedFrame o} {G : ℝ → Form M → Form M} {t : ℝ} (hFt : ∀ᶠ s in 𝓝 t, F s = e)
    (hG : ∀ B, IsConnection B → G t B = P.gradient π B) {A : Form M} (hA : IsConnection A)
    {v : Pair M} (hv : IsSmoothPair v) : pathOperatorAt e F G t A v = hessian P π A v := by
  have hgr : ∀ s : ℝ, pathGradient e F G t (A + s • v.2) = P.gradient π (A + s • v.2) := fun s => by
    simp only [pathGradient, hFt.self_of_nhds, transition_self_eq_one, inv_one, Matrix.det_one,
      Matrix.transpose_one, one_smul, matForm_one]
    exact hG _ (hA.add (hv.2.2.smul s))
  simp only [pathOperatorAt, pathVelocity_congr (F' := fun _ => e) hFt, pathVelocity_const,
    matForm_zero, Matrix.trace_zero, zero_smul, add_zero, hgr, hFt.self_of_nhds, hessian]
  rfl

variable [ConnectedSpace M]

-- the terms on the completion unfold slowly
set_option maxHeartbeats 400000 in
/-- **The lift of the term of two moving perturbations**, as a map of the connection in an order,
Lipschitz on balls uniformly in the time. -/
theorem exists_twoGradientTermLift (P : PerturbationFamily e) (P' : PerturbationFamily e')
    {F : ℝ → OrientedFrame o} (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
    {R : ℝ} (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr : ∀ t, R ≤ t → F t = F R)
    {η : ℝ → P.Element} {η' : ℝ → P'.Element} (hη : IsBddSmooth 0 η) (hη' : IsBddSmooth 0 η')
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ Γ : ℝ → Completion (PairFields e) →
        Completion (PairFields e) →L[ℝ] Completion (PairFields e),
      (∀ (t : ℝ) {A : Form M} (hA : IsConnection A) (u : PairFields e),
        Γ t ((trivialScale e).embed n (formField e A hA)) ((trivialScale e).embed n u) =
          (trivialScale e).embed n (movingPathTerm P P' F hF η η' t hA u)) ∧
      ∀ r : ℝ, ∃ L, 0 ≤ L ∧ ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖Γ t x - Γ t y‖ ≤ L * ‖x - y‖ := by
  obtain ⟨Φ, hΦ, hΦL⟩ := exists_gradientLift P hn
  obtain ⟨Φ', hΦ', hΦL'⟩ := exists_movedGradientLift (e := e) P' hn
  obtain ⟨V, W, O, I, C, -, -, -, -, hb, hv, -, -⟩ := exists_equationLifts F hF hn hl hr
  have hU : IsSmoothFamily fun t x => Cylinder.componentMap 0 ((F t).transition e x) :=
    Cylinder.isSmoothFamily_componentMap (s := fun _ _ => 0) (T := fun t => (F t).transition e)
      contMDiff_const (isSmoothFramePath_of_smooth hF).smooth_symm
  obtain ⟨T, -, hT, ⟨CT, hCT⟩, -, -⟩ := exists_multiplier_lifts (R := R) hn hU
    (fun t ht => by rw [hl t ht]) fun t ht => by rw [hr t ht]
  obtain ⟨Cη, hCη⟩ := hη.exists_bound
  obtain ⟨Cη', hCη'⟩ := hη'.exists_bound
  set S := SolvableOperator.scaleMap₂
    (isScaleBounded₂_bracketMap (e := e) (isConnection_trivial (M := M)) hn)
  refine ⟨fun t x => -(V t + S x + O t ∘L (Φ (η t) (T t x) + Φ' (η' t) (T t x)) ∘L I t),
    fun t A hA u => ?_, fun r => ?_⟩
  · have hA₁ := isConnection_matForm (F t) e hA
    have hTA : T t ((trivialScale e).embed n (formField e A hA)) =
        (trivialScale e).embed n (formField e (matForm ((F t).transition e) A) hA₁) := by
      rw [hT, mulField_componentMap_formField]
    obtain ⟨hV, -, hO, hI⟩ := hv t u
    simp only [neg_apply, add_apply, ContinuousLinearMap.comp_apply, hV, hI, hTA, S,
      hΦ _ hA₁, hΦ' _ hA₁ (isConnection_matForm e e' hA₁), SolvableOperator.scaleMap₂_embed,
      ← map_add, (hv t _).2.2.1, ← map_neg]
    simp only [movingPathTerm, twoGradientTerm, LinearMap.neg_apply, LinearMap.add_apply,
      Module.End.mul_apply]
  · set R' := max (max C CT) (max (max Cη Cη') (max r 0))
    have h₁ : C ≤ R' := (le_max_left _ _).trans (le_max_left _ _)
    have h₂ : CT ≤ R' := (le_max_right _ _).trans (le_max_left _ _)
    have h₃ : max Cη Cη' ≤ R' := (le_max_left _ _).trans (le_max_right _ _)
    have h₄ : max r 0 ≤ R' := (le_max_right _ _).trans (le_max_right _ _)
    obtain ⟨K, hK, hKb⟩ :=
      exists_norm_pathTerm_sub_le hΦL hΦL' S (R := R') ((le_max_right r 0).trans h₄)
    refine ⟨K, hK, fun t x y hx hy => ?_⟩
    rw [neg_sub_neg, norm_sub_rev]
    have ht := hb t
    exact hKb _ (norm_nonneg _) (V t) (O t) (I t) (T t) (V t) (O t) (I t) (T t) (η t) (η t)
      (η' t) (η' t) x y
      ⟨ht.2.2.1.trans h₁, ht.2.2.1.trans h₁, ht.2.2.2.trans h₁, (hCT t).trans h₂,
        (hCT t).trans h₂⟩
      ⟨(hCη t).trans ((le_max_left _ _).trans h₃), (hCη t).trans ((le_max_left _ _).trans h₃),
        (hCη' t).trans ((le_max_right _ _).trans h₃), (hCη' t).trans ((le_max_right _ _).trans h₃),
        hx.trans ((le_max_left _ _).trans h₄), hy.trans ((le_max_left _ _).trans h₄)⟩
      ⟨by simp, by simp, by simp, by simp⟩ ⟨by simp, by simp, le_rfl⟩

variable {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'}
  {F : ℝ → OrientedFrame o} {G : ℝ → Form M → Form M} {η : ℝ → P.Element} {η' : ℝ → P'.Element}
  {a : ℝ} (hF : ∀ i j, IsSmoothFamily fun t x => e.transition (F t) x i j) (ha : 0 ≤ a)
  (hFe : ∀ t, a ≤ |t| → F t = e) (hη : ∀ j, IsBddSmooth j η) (hη' : ∀ j, IsBddSmooth j η')
  (hπ : ∀ t, a < |t| → η t = π) (hπ' : ∀ t, a < |t| → η' t = 0)
  (hG : ∀ t B, IsConnection B → G t B = P.gradient (η t) B + matForm (cofactorField e' e)
    (P'.gradient (η' t) (matForm (e.transition e') B)))

include hF ha hFe hη hη' hπ hπ' hG

omit [ConnectedSpace M] [CompactSpace M] [T2Space M] hF ha hη hη' in
/-- Outside the interval the operators of the data are the Hessians. -/
theorem pathOperatorAt_eq_hessian_of_rest {t : ℝ} (ht : a < |t|) {A : Form M}
    (hA : IsConnection A) {v : Pair M} (hv : IsSmoothPair v) :
    pathOperatorAt e F G t A v = hessian P π A v :=
  pathOperatorAt_eq_hessian
    (((continuous_abs.tendsto t).eventually (eventually_gt_nhds ht)).mono fun s hs => hFe s hs.le)
    (fun B hB => by
      rw [hG t B hB, hπ t ht, hπ' t ht,
        show P'.gradient 0 (matForm (e.transition e') B) = 0 from gradient_zero_element _ _,
        add_eq_left]
      funext i x
      simp [matForm])
    hA hv

omit hπ hπ' in
/-- **The data have terms Lipschitz in the connection.** -/
theorem hasTermLift_pathOperatorAt {n : ℕ} (hn : 2 ≤ n) :
    HasTermLift e n F (pathOperatorAt e F G) := by
  have hl : ∀ t, t ≤ -a → F t = e := fun t ht => hFe t (by
    rw [abs_of_nonpos (ht.trans (neg_nonpos.2 ha))]; linarith)
  have hr : ∀ t, a ≤ t → F t = e := fun t ht => hFe t (ht.trans (le_abs_self t))
  obtain ⟨Γ, hΓ, hΓL⟩ := exists_twoGradientTermLift P P' hF (η := η) (η' := η')
    (fun t ht => by rw [hl t ht, hl _ le_rfl]) (fun t ht => by rw [hr t ht, hr _ le_rfl])
    (hη 0) (hη' 0) hn
  refine ⟨Γ, hΓL, fun A hA => ⟨fun t => movingPathTerm P P' F hF η η' t (hA t), ?_,
    fun t h u => hΓ t h u⟩⟩
  rw [pathOperator_pathOperatorAt_zero]
  exact isMovingOperator_pathLinearization P P' F hF η η' hG hA

/-- **The models of the data along one path**, in every order and every small weight. -/
theorem exists_isSwitchModel_pathOperatorAt {α β : Form M} (hα : IsConnection α)
    (hβ : IsConnection β) (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjβ : Function.Injective (hessianEnd P π hβ)) :
    ∃ g > 0, ∀ d ∈ Ioc (0 : ℝ) g, ∀ n, 2 ≤ n → ∀ A, IsEndPath e α β A →
      ∃ B Xm Xp, IsSwitchModel e n d (fun t => pathOperatorAt e F G t (A t))
        (endOperator P π α) (endOperator P π β) F (max a 1) B Xm Xp := by
  obtain ⟨g, hg, hmod⟩ := exists_isSwitchModel_of_rest P π hα hβ hinjα hinjβ
  refine ⟨g, hg, fun d hd n hn A hA => ?_⟩
  obtain ⟨K, B₀, -, -, -, h₀, hK, -, -⟩ :=
    exists_movingTerm_pathOperatorAt hF ha hFe hη hη' hπ hπ' hG hA hα hβ
  exact hmod d hd n hn A hA (le_max_right _ _) hF
    (fun t ht => hFe t ((le_max_left _ _).trans ht))
    (fun t ht v hv => pathOperatorAt_eq_hessian_of_rest hFe hπ hπ' hG
      ((le_max_left _ _).trans_lt ht) (hA.1 t) hv) h₀ hK

/-- **The spliced models** of the data along a path and the Hessians along one after it, in every
order and every small weight, where the Hessians at the three ends are injective. -/
theorem exists_splicedModels_pathOperatorAt_hessian {α β γ : Form M} {A B : ℝ → Form M}
    (hA : IsEndPath e α β A) (hB : IsEndPath e β γ B) (hα : IsConnection α)
    (hβ : IsConnection β) (hγ : IsConnection γ)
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
      IsSwitchModel e n d (fun t => pathOperatorAt e F G t (A t)) (endOperator P π α)
        (endOperator P π β) F₁ r₁ B₁ Xm Xn ∧
      IsSwitchModel e n d (fun t => hessian P π (B t)) (endOperator P π β) (endOperator P π γ)
        F₂ r₂ B₂ Xn' Xq ∧
      (∀ᶠ T in atTop, IsSwitchModel e n d
        (fun t => pathOperatorAt e F G t (preglue β A B T (t + -1 * T))) (endOperator P π α)
        (endOperator P π γ) (F' T) (r T) (B' T) (Ym T) (Yq T)) ∧
      IsSplicedModel e atTop (fun T => -T - -1 * T) (fun T => T - -1 * T) F₁ F₂ F' B₁ B₂ B' := by
  obtain ⟨g₁, hg₁, h₁⟩ :=
    exists_isSwitchModel_pathOperatorAt hF ha hFe hη hη' hπ hπ' hG hα hβ hinjα hinjβ
  obtain ⟨g₂, hg₂, h₂⟩ := exists_isSwitchModel_hessian P π hβ hγ hinjβ hinjγ
  obtain ⟨g₃, hg₃, h₃⟩ :=
    exists_isSwitchModel_pathOperatorAt hF ha hFe hη hη' hπ hπ' hG hα hγ hinjα hinjγ
  refine exists_splicedModels_preglue hA hB hα hβ hγ (-1) (Φ₁ := pathOperatorAt e F G)
    (Φ₂ := fun _ => hessian P π) (Φ := fun _ => pathOperatorAt e F G) (F := fun _ => F)
    (r := fun _ => max a 1) (fun n hn => hasTermLift_pathOperatorAt hF ha hFe hη hη' hG hn)
    (fun n hn => hasTermLift_hessian P π hn)
    (fun ρ => .of_forall fun T t _ => ⟨.of_forall fun s => by simp, fun _ _ _ _ => by simp⟩)
    (fun ρ => (eventually_gt_atTop (a + ρ)).mono fun T hT t ht => ?_)
    (fun n hn => eventually_small_weight hg₁ fun d hd => h₁ d hd n hn _ hA)
    (fun n hn => eventually_small_weight hg₂ fun d hd => h₂ d hd n hn _ hB)
    fun n hn => eventually_small_weight hg₃ fun d hd => .of_forall fun _ A hA => h₃ d hd n hn A hA
  have hat : a < |t| := lt_of_lt_of_le (show a < t by linarith) (le_abs_self t)
  exact ⟨((continuous_abs.tendsto t).eventually (eventually_gt_nhds hat)).mono
      fun s hs => hFe s hs.le,
    fun A' hA' v hv => pathOperatorAt_eq_hessian_of_rest hFe hπ hπ' hG hat hA' hv⟩

variable (hnd : ∀ A ∈ criticalSet P π, IsIrreducible e A → IsNondegenerate P π A)
  (hglued : ∀ (a₁ a₂ : ℝ → ℝ) (L₁ L₂ : ℝ → Pair M → Pair M) (L : ℝ → ℝ → Pair M → Pair M)
    (Dm Dp Dq : PairPath M → PairPath M)
    (fα fβ fγ x₁ x₂ c₁ c₂ : Border (PairPath M) (PairPath M)),
    (∀ᶠ T in atTop, IsLocallyFramed e (L T)) → (∀ᶠ T in atTop, HasSwitchModels e (L T) Dm Dq) →
    (∀ n, 2 ≤ n → ∀ᶠ d in 𝓝[>] (0 : ℝ), ∃ (F₁ : ℝ → OrientedFrame o) (r₁ : ℝ)
      (B₁ : Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (Xm Xn : Fin 2 → Completion (PairFields e) →L[ℝ] Completion (PairFields e))
      (F₂ : ℝ → OrientedFrame o) (r₂ : ℝ)
      (B₂ : Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (Xn' Xq : Fin 2 → Completion (PairFields e) →L[ℝ] Completion (PairFields e))
      (F' : ℝ → ℝ → OrientedFrame o) (r : ℝ → ℝ)
      (B' : ℝ → Fin 2 → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)))
      (Ym Yq : ℝ → Fin 2 → Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      IsSwitchModel e n d L₁ Dm Dp F₁ r₁ B₁ Xm Xn ∧
        IsSwitchModel e n d L₂ Dp Dq F₂ r₂ B₂ Xn' Xq ∧
      (∀ᶠ T in atTop, IsSwitchModel e n d (L T) Dm Dq (F' T) (r T) (B' T) (Ym T) (Yq T)) ∧
      IsSplicedModel e atTop a₁ a₂ F₁ F₂ F' B₁ B₂ B') →
    fα.IsFraming Dm (orientationSubmodule e) (orientationSubmodule e) (evalForms M) →
    fβ.IsFraming Dp (orientationSubmodule e) (orientationSubmodule e) (evalForms M) →
    fγ.IsFraming Dq (orientationSubmodule e) (orientationSubmodule e) (evalForms M) →
    IsPathFraming e L₁ x₁ → IsPathFraming e L₂ x₂ → IsPathComplexFraming e L₁ c₁ →
    IsPathComplexFraming e L₂ c₂ →
    IsGluedPiece e atTop L₁ L a₁ (fun T => x₂.transport (shift (a₂ T)) (shift (-(a₂ T)))) ∧
      IsGluedPiece e atTop L₂ L a₂ (fun T => c₁.transport (shift (a₁ T)) (shift (-(a₁ T)))) ∧
      ∃ R, ∀ᶠ T in atTop,
        IsPathFraming e (L T) (gluedBorder x₂ x₁ (a₂ T, a₁ T)) ∧
          IsPathComplexFraming e (L T) (gluedBorder c₁ c₂ (a₁ T, a₂ T)) ∧
          IsGluedFraming e (L T) (gluedBorder x₂ x₁ (a₂ T, a₁ T)) fα (switchEarly (R - a₁ T)) ∧
          IsGluedFraming e (L T) (gluedBorder x₂ c₁ (a₂ T, a₁ T)) fβ
            (switchLate (a₁ T + R) ∩ switchEarly (R - a₂ T)) ∧
          IsGluedFraming e (L T) (gluedBorder c₁ c₂ (a₁ T, a₂ T)) fγ (switchLate (R + a₂ T)))

include hnd hglued

/-- **A trajectory after data at rest**: where the squares of the data are switchable and spliced
models glue, the operators of the data along spliced paths are glued from those along the first
path and the Hessians along the second. -/
theorem hasSplicedSwitchTheory_pathOperatorAt
    (hsw : ∀ α β A fα fβ, IsEndFraming P π α fα → IsEndFraming P π β fβ → IsEndPath e α β A →
      IsSwitchable e (fun t => pathOperatorAt e F G t (A t)) fα fβ) :
    HasSplicedSwitchTheory P π P π P π (pathOperatorAt e F G) (fun _ => hessian P π)
      (fun _ => pathOperatorAt e F G) (-1) :=
  hasSplicedSwitchTheory_of_glued
    (fun α γ fα fγ hα hγ => .of_forall fun _ A hA => hsw α γ A fα fγ hα hγ hA)
    fun α β γ _ _ fα fβ fγ hα hβ hγ hA hB x₁ x₂ c₁ c₂ hx₁ hx₂ hc₁ hc₂ =>
      hglued _ _ _ _ _ _ _ _ fα fβ fγ x₁ x₂ c₁ c₂
        (.of_forall fun T => (hsw α γ _ fα fγ hα hγ
          ((isEndPath_preglue hα.1.1 hγ.1.1 hβ.1.1 hA.1 hA.2.1 hB.1 hB.2.1 hA.2.2.1 hB.2.2.2
            T).comp_add_time hα.1.1 hγ.1.1 (-1 * T))).framed)
        (.of_forall fun T n hn => by
          obtain ⟨g, hg, hmod⟩ := exists_isSwitchModel_pathOperatorAt hF ha hFe hη hη' hπ hπ' hG
            hα.1.1 hγ.1.1
            (injective_hessianEnd_of_isNondegenerate hα.1.1 hα.2.1 (hnd α hα.1 hα.2.1))
            (injective_hessianEnd_of_isNondegenerate hγ.1.1 hγ.2.1 (hnd γ hγ.1 hγ.2.1))
          exact eventually_small_weight hg fun d hd => ⟨F, max a 1, hmod d hd n hn _
            ((isEndPath_preglue hα.1.1 hγ.1.1 hβ.1.1 hA.1 hA.2.1 hB.1 hB.2.1 hA.2.2.1 hB.2.2.2
              T).comp_add_time hα.1.1 hγ.1.1 (-1 * T))⟩)
        (exists_splicedModels_pathOperatorAt_hessian hF ha hFe hη hη' hπ hπ' hG hA hB hα.1.1
          hβ.1.1 hγ.1.1
          (injective_hessianEnd_of_isNondegenerate hα.1.1 hα.2.1 (hnd α hα.1 hα.2.1))
          (injective_hessianEnd_of_isNondegenerate hβ.1.1 hβ.2.1 (hnd β hβ.1 hβ.2.1))
          (injective_hessianEnd_of_isNondegenerate hγ.1.1 hγ.2.1 (hnd γ hγ.1 hγ.2.1)))
        hα.2.2 hβ.2.2 hγ.2.2 hx₁ hx₂ hc₁ hc₂

omit hF ha hFe hη hη' hπ hπ' hG

/-- **A trajectory after a family of frames and moved coefficients**, rest outside one interval. -/
theorem hasSplicedSwitchTheory_coefficient {F : ℝ → ℝ → OrientedFrame o} {R : ℝ}
    {ρ : ℝ → P.Element} (hR : 0 ≤ R)
    (hF : ∀ a b, ContMDiff ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b)
    (hFe : ∀ s t, R ≤ |t| → F s t = e) (hρ : ContDiff ℝ ∞ ρ) (hρ0 : ∀ t, R ≤ |t| → ρ t = 0)
    (hsw : HasMovingSwitchTheory P π P π
      fun s : ℝ => pathOperatorAt e (F s) fun t => P.gradient (π + ρ t)) (s : ℝ) :
    HasSplicedSwitchTheory P π P π P π
      (pathOperatorAt e (F s) fun t => P.gradient (π + ρ t)) (fun _ => hessian P π)
      (fun _ => pathOperatorAt e (F s) fun t => P.gradient (π + ρ t)) (-1) :=
  hasSplicedSwitchTheory_pathOperatorAt (P' := P) (η := fun t => π + ρ t) (η' := fun _ => 0)
    (fun i j => isSmoothFamily_transition_family F hF s i j) hR (hFe s)
    (isBddSmooth_add_of_support π hρ hρ0) (fun j => isBddSmooth_const 0 j)
    (fun t ht => by rw [hρ0 t ht.le, add_zero]) (fun _ _ => rfl)
    (fun t B _ => gradient_eq_twoGradient (π + ρ t) B) hnd hglued (hsw.switchable s)

/-- **A trajectory after a composite**, for long necks. -/
theorem eventually_hasSplicedSwitchTheory_composite {π'' : P'.Element}
    (H : Homotopy P π P' π'') (K : Homotopy P' π'' P π)
    (hcomp : ∀ᶠ T in atTop, HasMovingSwitchTheory P π P π fun _ : Unit =>
      pathOperatorAt e (compositeFrame H K T) (concatGradient H K T)) :
    ∀ᶠ T in atTop, HasSplicedSwitchTheory P π P π P π
      (pathOperatorAt e (compositeFrame H K T) (concatGradient H K T)) (fun _ => hessian P π)
      (fun _ => pathOperatorAt e (compositeFrame H K T) (concatGradient H K T)) (-1) := by
  filter_upwards [hcomp, eventually_ge_atTop (1 : ℝ)] with T hT hT₁
  obtain ⟨hη₁, hη₂, hηπ, hη0⟩ := composite_coefficients H K hT₁
  have hr : ∀ t, 0 ≤ t → compositeFrame H K T t = K.frame (t - T) := fun t ht => by
    rcases ht.eq_or_lt with rfl | h
    · rw [compositeFrame, if_pos le_rfl, H.frame_right _ (by linarith),
        K.frame_left _ (by linarith)]
    · exact if_neg h.not_ge
  exact hasSplicedSwitchTheory_pathOperatorAt (a := T + 1)
    (isSmoothFamily_compositeFrame H K (fun _ hs => if_pos hs) hr hT₁) (by linarith)
    (fun t ht => compositeFrame_eq H K (fun _ hs => if_pos hs) hr ht) hη₁ hη₂ hηπ hη0
    (fun t D hD => concatGradient_eq_twoGradient H K hT₁ t hD) hnd hglued (hT.switchable ())

end FarTopology.InstantonClosed

end
