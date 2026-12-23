/-
Near every point of the switch squares of a family of moving data a border frames them
continuously.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingFramed
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingComplexOperator
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.SwitchPath

/-!
# Locally framed switch squares of moving data

The operator of the switch square with centres `(a, b)` of moving data is the translate by `a` of
the one with centres `(0, b - a)`, whose term has lifts continuous in the data and `b - a` as soon
as the term of the data has.  So where the terms converge exponentially, late to an end with a gap
around zero and early to one whose complex linear form has a gap beside zero, each switch operator
has a framing and each of its framings frames the nearby ones continuously.

## Main results

* `FarTopology.InstantonClosed.exists_isFraming_movingSwitch`: framings in families of squares.
* `FarTopology.InstantonClosed.isLocallyFramed_operatorAt`: interpolating data along paths with
  ends.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open SingularInstanton (Border)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

/-- A family continuous in one variable and equicontinuous in the other is continuous. -/
theorem continuous_of_dist_le_mul {X Y E W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PseudoMetricSpace E] [PseudoMetricSpace W] {f : X → Y → E} {g : X → W} (hg : Continuous g)
    (hf : ∀ x, Continuous (f x)) {C : ℝ}
    (h : ∀ x x' y, dist (f x y) (f x' y) ≤ C * dist (g x) (g x')) :
    Continuous fun q : X × Y => f q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun q₀ => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg)
    (fun q => (dist_triangle _ (f q₀.1 q.2) _).trans (add_le_add (h _ _ _) le_rfl)) ?_
  have hf₀ := hf q₀.1
  have hc : Continuous fun q : X × Y =>
      C * dist (g q.1) (g q₀.1) + dist (f q₀.1 q.2) (f q₀.1 q₀.2) := by fun_prop
  simpa using hc.tendsto q₀

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

variable [T2Space M] [ConnectedSpace M] {F : ℝ → OrientedFrame o}
  (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b) {a : ℝ}
  (hFl : ∀ t, t ≤ -a → F t = F (-a)) (hFr : ∀ t, a ≤ t → F t = F a)
  {Z : Type*} [TopologicalSpace Z] {L : Z → ℝ → Pair M → Pair M}
  {K : Z → ℝ → End ℝ (PairFields e)}
  {B₀ : Z → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  (hK : ∀ z, IsZeroOrderPath isConnection_trivial (K z) (B₀ z))
  (hlift : ∀ n, 2 ≤ n →
    ∃ Bn : Z → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      Continuous Bn ∧ ∀ z t u,
        Bn z t ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n u) =
          (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n (K z t u))

include hF hFl hFr hK hlift in
/-- **The switched terms.**  With a parameter in the unit interval put at a centre, the deformed
terms have lifts continuous in the data and the centre. -/
theorem exists_movingSwitchFamily {s : ℝ → ℝ} (hs : ∀ j, IsBddSmooth j s)
    (hs01 : ∀ t, s t ∈ Icc (0 : ℝ) 1) :
    ∃ B : Z × ℝ → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      (∀ q : Z × ℝ, IsZeroOrderPath isConnection_trivial
        (deformedMovingTerm e F (K q.1) fun t => s (t - q.2)) (B q)) ∧
      ∀ n, 2 ≤ n →
        ∃ Bn : Z × ℝ → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
          Continuous Bn ∧ ∀ q t x,
            ((solvableOperator_extendedHessianEnd (e := e)
              isConnection_trivial).inclusion ^ n) (Bn q t x) =
            B q t (((solvableOperator_extendedHessianEnd (e := e)
              isConnection_trivial).inclusion ^ n) x) := by
  have hz : ∀ z, ∃ B : ℝ × ℝ → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      (∀ p : ℝ × ℝ, IsZeroOrderPath isConnection_trivial
        (fun t => K z (t - p.1) + s (t - p.2) • deformIncrement e (F (t - p.1)) (K z (t - p.1)))
        (B p)) ∧
      ∀ n, 2 ≤ n →
        ∃ Bn : ℝ × ℝ → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
          Continuous Bn ∧ ∀ p t x,
            ((solvableOperator_extendedHessianEnd (e := e)
              isConnection_trivial).inclusion ^ n) (Bn p t x) =
            B p t (((solvableOperator_extendedHessianEnd (e := e)
              isConnection_trivial).inclusion ^ n) x) := fun z => by
    obtain ⟨_, hc⟩ := exists_isZeroOrderPath_complexLinearTerm hF hFl hFr (hK z)
    obtain ⟨_, hn⟩ := (hK z).exists_smul (s := fun _ => (-1 : ℝ)) (isBddSmooth_const _)
    obtain ⟨_, hi⟩ := hc.exists_add hn
    obtain ⟨B, hB, hl⟩ := (hK z).exists_switchFamily hi hs
    refine ⟨B, fun p => ?_, hl⟩
    convert hB p using 1
    funext t
    simp only [deformIncrement]
    module
  choose B hB hl using hz
  have hB' : ∀ q : Z × ℝ, IsZeroOrderPath isConnection_trivial
      (deformedMovingTerm e F (K q.1) fun t => s (t - q.2)) (B q.1 (0, q.2)) := fun q => by
    show IsZeroOrderPath _ (fun t => K q.1 t + s (t - q.2) • deformIncrement e (F t) (K q.1 t)) _
    simpa only [sub_zero] using hB q.1 (0, q.2)
  refine ⟨fun q => B q.1 (0, q.2), hB', fun n hn => ?_⟩
  choose Bn hBn hBl using fun z => hl z n hn
  obtain ⟨Kn, hKn, hKe⟩ := hlift n hn
  obtain ⟨C, hC, hlip⟩ := exists_norm_deformed_lift_sub_le (e := e) hn
  refine ⟨fun q => Bn q.1 (0, q.2), continuous_of_dist_le_mul (f := fun z c => Bn z (0, c)) hKn
    (fun z => (hBn z).comp (continuous_const.prodMk continuous_id)) (C := C) fun z z' c => ?_,
    fun q => hBl q.1 (0, q.2)⟩
  have hemb : ∀ z t u, Bn z (0, c) t
      ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n u) =
      (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
          ((K z t + s (t - c) • deformIncrement e (F t) (K z t)) u) -
        (0 : ℝ) •
          (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n u :=
    fun z t u => by
      rw [zero_smul, sub_zero]
      refine (solvableOperator_extendedHessianEnd (e := e)
        isConnection_trivial).injective_inclusion_pow n ?_
      rw [hBl, inclusion_pow_embed_self, inclusion_pow_embed_self, (hB' (z, c)).apply_coe]
      rfl
  refine (BoundedContinuousFunction.dist_le (mul_nonneg hC dist_nonneg)).2 fun t => ?_
  rw [dist_eq_norm]
  exact (hlip (F t) (hs01 _) (hemb z t) (hemb z' t) (hKe z t) (hKe z' t)).trans
    (mul_le_mul_of_nonneg_left
      ((dist_eq_norm _ _).symm.trans_le (BoundedContinuousFunction.dist_coe_le_dist _)) hC)

variable (hop : ∀ z (s : ℝ → ℝ),
    IsMovingOperator e F (deformedMovingTerm e F (K z) s) (pathOperator (L z) s))
  {Km Kp : End ℝ (PairFields e)}
  {Ym Yp Xm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
  (hYm : ∀ u : PairFields e, Ym u = (Km u : Completion (PairFields e)))
  (hYp : ∀ u : PairFields e, Yp u = (Kp u : Completion (PairFields e)))
  (hXm : ∀ u : PairFields e, Xm u =
    ((Km + (1 : ℝ) • deformIncrement e (F (-a)) Km) u : Completion (PairFields e)))
  (hrate : ∀ z, ∃ κ > 0, ∃ C, (∀ t, t ≤ 0 → ‖B₀ z t - Ym‖ ≤ C * Real.exp (κ * t)) ∧
    ∀ t, 0 ≤ t → ‖B₀ z t - Yp‖ ≤ C * Real.exp (-κ * t))
  {μ γ : ℝ} (hp : IsEndGap toCompletion (movingHessian e F a) Yp μ)
  (hm : IsEndGap toCompletion (movingHessian e F (-a))
    (Xm - γ • ContinuousLinearMap.id ℝ (Completion (PairFields e))) γ)

include hF hFl hFr hK hlift hop hYm hYp hXm hrate hp hm in
/-- **Framings of switch squares in families.**  Along a family of moving data whose terms have
lifts continuous in the parameter and converge exponentially to ends with these gaps, the switch
operators are linear, each has a framing and each of its framings frames continuously nearby. -/
theorem exists_isFraming_movingSwitch (ha : 0 ≤ a) (q₀ : Z × ℝ × ℝ) :
    (IsLinearMap ℝ fun u : orientationSubmodule e => switchOperator (L q₀.1) q₀.2 u) ∧
    (∃ g : Border (PairPath M) (PairPath M),
      g.IsFraming (switchOperator (L q₀.1) q₀.2) (orientationSubmodule e)
        (orientationSubmodule e) (evalForms M)) ∧
    ∀ g : Border (PairPath M) (PairPath M),
      g.IsFraming (switchOperator (L q₀.1) q₀.2) (orientationSubmodule e)
        (orientationSubmodule e) (evalForms M) →
      ∃ V ∈ 𝓝 q₀, IsContinuousFraming (fun q : Z × ℝ × ℝ => switchOperator (L q.1) q.2)
        (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M) V g := by
  let s : ℝ → ℝ := fun t => Real.smoothTransition (-t)
  have hs : ∀ j, IsBddSmooth j s := isBddSmooth_of_eventually_const (p := 1) (q := 0)
    (Real.smoothTransition.contDiff.comp contDiff_neg)
    (fun t ht => Real.smoothTransition.one_of_one_le (le_neg.1 ht.le))
    fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith)
  have hs01 : ∀ t, s t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  obtain ⟨B, hB, hBl⟩ := exists_movingSwitchFamily hF hFl hFr hK hlift hs hs01
  have hD : ∀ q : Z × ℝ, IsMovingOperator e F (deformedMovingTerm e F (K q.1) fun t => s (t - q.2))
      (pathOperator (L q.1) fun t => s (t - q.2)) := fun q => hop q.1 _
  have hlim : ∀ q, ∃ κ > 0, ∃ C, (∀ t, 0 ≤ t → ‖B q t - Yp‖ ≤ C * Real.exp (-κ * t)) ∧
      ∀ t, t ≤ 0 → ‖B q t - Xm‖ ≤ C * Real.exp (κ * t) := fun q => by
    obtain ⟨κ, hκ, C, hCm, hCp⟩ := hrate q.1
    have h1 : ∀ t, t ≤ -max a (|q.2| + 1) → ∀ u : PairFields e, B q t u =
        ((K q.1 t + (1 : ℝ) • deformIncrement e (F (-a)) (K q.1 t)) u :
          Completion (PairFields e)) := fun t ht u => by
      have hs1 : s (t - q.2) = 1 := Real.smoothTransition.one_of_one_le
        (by linarith [le_max_right a (|q.2| + 1), neg_abs_le q.2])
      rw [(hB q).apply_coe, deformedMovingTerm, hs1,
        hFl t (ht.trans (neg_le_neg (le_max_left _ _)))]
    have h0 : ∀ t, max a (|q.2| + 1) ≤ t → ∀ u : PairFields e, B q t u =
        ((K q.1 t + (0 : ℝ) • deformIncrement e (F a) (K q.1 t)) u :
          Completion (PairFields e)) := fun t ht u => by
      have hs0 : s (t - q.2) = 0 := Real.smoothTransition.zero_of_nonpos
        (by linarith [le_max_right a (|q.2| + 1), le_abs_self q.2])
      rw [(hB q).apply_coe, deformedMovingTerm, hs0, hFr t ((le_max_left _ _).trans ht)]
    obtain ⟨C', hm', hp'⟩ := exists_exp_rates_of_le (B q) (B₀ q.1) (N := max a (|q.2| + 1)) hκ.le
      hCm hCp (fun t ht _ => norm_deformed_extension_sub_le (F (-a)) (σ := 1) (K := K q.1 t)
        (K' := Km) (right_mem_Icc.2 zero_le_one) (h1 t ht) hXm ((hK q.1).apply_coe t) hYm)
      fun t ht _ => norm_deformed_extension_sub_le (F a) (σ := 0) (K := K q.1 t) (K' := Kp)
        (left_mem_Icc.2 zero_le_one) (h0 t ht) (fun u => by rw [hYp, zero_smul, add_zero])
        ((hK q.1).apply_coe t) hYp
    exact ⟨κ, hκ, C', hp', hm'⟩
  have hsw : ∀ q : Z × ℝ × ℝ, switchOperator (L q.1) q.2 = fun u =>
      shift q.2.1 (pathOperator (L q.1) (fun t => s (t - (q.2.2 - q.2.1)))
        (shift (-q.2.1) u)) := fun q => funext fun u => by
    rw [← pathOperator_shift, shift_shift, add_neg_cancel, shift_zero]
    simp only [sub_sub, add_sub_cancel]
    rfl
  obtain ⟨κ, hκ, C, hCp, hCm⟩ := hlim (q₀.1, q₀.2.2 - q₀.2.1)
  have hlin := (hD (q₀.1, q₀.2.2 - q₀.2.1)).isLinearMap
    (orientationSubmodule_le_smoothPaths (e := e))
  obtain ⟨g, hg⟩ := (hD (q₀.1, q₀.2.2 - q₀.2.1)).exists_isFraming_orientation hF hFl hFr hp hm
    (hB _) hκ hCp hCm hlin
  refine ⟨?_, ⟨g.transport (shift q₀.2.1) (shift (-q₀.2.1)), isFraming_transport_shift q₀.2.1
    (fun u => by simp only [hsw, shift_shift, neg_add_cancel, shift_zero]) hg⟩,
    fun f hf => ?_⟩
  · have h := ((shiftEquiv M q₀.2.1).toLinearMap.comp (IsLinearMap.mk' _ hlin)).comp
      (((shiftEquiv M (-q₀.2.1)).toLinearMap.comp (orientationSubmodule e).subtype).codRestrict
        (orientationSubmodule e) fun u => shift_mem_orientationSubmodule _ u.2) |>.isLinear
    simp only [hsw]
    exact h
  rw [hsw] at hf
  obtain ⟨V, hV, hgV⟩ := exists_mem_nhds_isContinuousFraming_shift hF hFl hFr hp hm ha hD hB hBl
    hlim (x₀ := (q₀.2.1, q₀.1, q₀.2.2 - q₀.2.1)) hf
  have hc : Continuous fun q : Z × ℝ × ℝ => (q.2.1, q.1, q.2.2 - q.2.1) := by fun_prop
  exact ⟨_, hc.continuousAt.preimage_mem_nhds hV, (funext hsw).symm ▸
    hgV.comp (γ := fun q : Z × ℝ × ℝ => (q.2.1, q.1, q.2.2 - q.2.1)) hc.continuousOn
      fun _ hq => hq⟩

variable {e' : OrientedFrame o} {P : PerturbationFamily e} {π : P.Element}
  {P' : PerturbationFamily e'} {π' : P'.Element} (H : Homotopy P π P' π') {α β : Form M}

omit hF hFl hFr in
/-- **Interpolating data.**  The switch squares along a family of paths with the same ends, the
late one of injective Hessian, with lifts of the terms continuous in the parameter, are framed, and
every framing frames continuously nearby. -/
theorem exists_isFraming_operatorAt {A : Z → ℝ → Form M} (hA : ∀ z, IsEndPath e α β (A z))
    (hlift : ∀ n, 2 ≤ n →
      ∃ Bn : Z → ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
        Continuous Bn ∧ ∀ z t u,
          Bn z t ((solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n u) =
            (solvableOperator_extendedHessianEnd (e := e) isConnection_trivial).embed n
              (homotopyTerm H t ((hA z).1 t) u))
    (hα : IsConnection α) (hβ : IsConnection β)
    (hinj : Function.Injective (hessianEnd P' π' hβ)) (q₀ : Z × ℝ × ℝ) :
    (IsLinearMap ℝ fun u : orientationSubmodule e =>
        switchOperator (fun t => H.operatorAt t (A q₀.1 t)) q₀.2 u) ∧
    (∃ g : Border (PairPath M) (PairPath M),
      g.IsFraming (switchOperator (fun t => H.operatorAt t (A q₀.1 t)) q₀.2)
        (orientationSubmodule e) (orientationSubmodule e) (evalForms M)) ∧
    ∀ g : Border (PairPath M) (PairPath M),
      g.IsFraming (switchOperator (fun t => H.operatorAt t (A q₀.1 t)) q₀.2)
        (orientationSubmodule e) (orientationSubmodule e) (evalForms M) →
      ∃ V ∈ 𝓝 q₀, IsContinuousFraming
        (fun q : Z × ℝ × ℝ => switchOperator (fun t => H.operatorAt t (A q.1 t)) q.2)
        (orientationSubmodule e : Set (PairPath M)) (orientationSubmodule e) (evalForms M) V g := by
  choose B C κ hκ hB hm hp _ _ using fun z =>
    exists_homotopyPath_of_ends H α β (hA z).1 (hA z).2.1 (hA z).2.2.1 (hA z).2.2.2 hα hβ
  have hl : ∀ t, t ≤ -(1 : ℝ) → H.frame t = H.frame (-1) := fun t ht => by
    rw [H.frame_left t (by linarith), H.frame_left (-1) (by norm_num)]
  have hr : ∀ t, (1 : ℝ) ≤ t → H.frame t = H.frame 1 := fun t ht => by
    rw [H.frame_right t ht, H.frame_right 1 le_rfl]
  obtain ⟨X, hX⟩ := exists_movedEnd_extension (e := e) P π hα 1
  obtain ⟨μ, hμ, hgp⟩ := exists_isEndGap_hessian isConnection_trivial hβ hinj (endTerm_coe hβ)
  obtain ⟨g, hg, hgap⟩ := exists_movingGap_threshold (e := e) P π hα (σ := 1) (.inl rfl)
  refine exists_isFraming_movingSwitch (K := fun z t => homotopyTerm H t ((hA z).1 t))
    (L := fun z t => H.operatorAt t (A z t)) H.smooth_frame hl hr hB hlift
    (fun z s => isMovingOperator_homotopyPathOperator H (hA z).1 s)
    (endTerm_coe_eq_movedEndMap hα) (movedTerm_endTerm_coe P' π' hβ)
    (Xm := X) (fun u => by rw [hX, H.frame_left (-1) (by norm_num)])
    (fun z => ⟨κ z, hκ z, C z, hm z, hp z⟩)
    (isEndGap_movingHessian e e' isConnection_trivial (H.frame_right 1 le_rfl) hgp)
    (hgap g ⟨hg, le_rfl⟩ H.frame (-1) (H.frame_left (-1) (by norm_num)) X hX) zero_le_one q₀

omit hF hFl hFr in
/-- **Locally framed switch squares.**  Along a path with ends, the late one of injective Hessian,
the switch square of interpolating data is locally framed. -/
theorem isLocallyFramed_operatorAt {A : ℝ → Form M} (hA : IsEndPath e α β A) (hα : IsConnection α)
    (hβ : IsConnection β) (hinj : Function.Injective (hessianEnd P' π' hβ)) :
    IsLocallyFramed e fun t => H.operatorAt t (A t) := fun p => by
  obtain ⟨B, -, -, -, hB, -, -, -, -⟩ :=
    exists_homotopyPath_of_ends H α β hA.1 hA.2.1 hA.2.2.1 hA.2.2.2 hα hβ
  obtain ⟨Bs, hBs, hBl⟩ := hB.exists_lifts
  obtain ⟨hlin, ⟨g, hg⟩, h⟩ := exists_isFraming_operatorAt (Z := Unit) H (A := fun _ => A)
    (fun _ => hA) (fun n hn => by
      obtain ⟨Cn, hCn⟩ := (hBs n hn 0).exists_bound
      refine ⟨fun _ => BoundedContinuousFunction.ofNormedAddCommGroup (Bs n)
        (hBs n hn 0).continuous Cn hCn, continuous_const, fun _ t u =>
          (solvableOperator_extendedHessianEnd (e := e)
            isConnection_trivial).injective_inclusion_pow n ?_⟩
      rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup, hBl n hn, inclusion_pow_embed_self,
        inclusion_pow_embed_self, hB.apply_coe]) hα hβ hinj ((), p)
  obtain ⟨V, hV, hgV⟩ := h g hg
  have hc : Continuous fun q : ℝ × ℝ => ((), q) := by fun_prop
  exact ⟨hlin, g, _, hc.continuousAt.preimage_mem_nhds hV,
    hgV.comp (γ := fun q : ℝ × ℝ => ((), q)) hc.continuousOn fun _ hq => hq⟩

end FarTopology.InstantonClosed

end
