/-
The corrected spliced paths of a composite, as sections without kernel.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.CompositeInverse
import Canon.InstantonFloer.Closed.Proofs.Gluing.CompositeKernel
import Canon.InstantonFloer.Closed.Proofs.Gluing.CompositePieceMaps

/-!
# The sections of a composite

For every long neck a small decaying section corrects the spliced path of two solutions without
kernel to a solution of the composite data, and near it the linearised operator with the bracket of
the time component has no decaying kernel.

## Main results

* `FarTopology.InstantonClosed.exists_composite_sections`,
  `FarTopology.InstantonClosed.exists_composite_sections_of_index`: the sections.
-/

open Set Filter Topology UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π') (K : Homotopy P' π' P π) {α η γ : Form M} {L N : ℝ → Form M} {T : ℝ}

variable {Φ Φ' : ℝ → Completion (PairFields e) → Completion (PairFields e)}
  {Λ Z Λ' Z' : ℝ → Completion (PairFields e) →L[ℝ]
    Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
  {F : ℝ → OrientedFrame o} {hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b}
  {hG : ∀ t b, IsConnection b → IsConnection (concatGradient H K T t b)}

omit [ConnectedSpace M] in
/-- The equation of the glued maps on spliced fields is that of the composite frames. -/
theorem isWeakPath_compositeForcing (hη : IsConnection η) (hL : H.IsFlowLine α η L)
    (hN : K.IsFlowLine η γ N) (hT : 2 ≤ T)
    (hl : ∀ t ≤ 0, F t = H.frame (t + T)) (hr : ∀ t, 0 ≤ t → F t = K.frame (t - T))
    (hglue : IsPieceMaps F (concatGradient H K T) hF hG 3 (gluedField Φ Φ' T)
      (gluedField Λ Λ' T) (gluedField Z Z' T))
    {P₁ v : ℝ →ᵇ Completion (PairFields e)}
    (hP : ∀ t, P₁ t = (trivialScale e).embed 3 (frameFields e (F t)
      (formField (F t) (preglue η L N T t) (isConnection_preglue hη hL.1 hN.1 T t))))
    (heq : IsWeakPath toCompletion
      (gluedField (movingOrderHessian e H.frame 3) (movingOrderHessian e K.frame 3) T) 0
      (fun t => preglue 0
          (fun r => (trivialScale e).embed 3
            (formPart (frameHessian e (H.frame r)
                (frameFields e (H.frame r) (formField (H.frame r) (L r) (hL.1 r)))) -
              frameHessian e (H.frame r)
                (frameFields e (H.frame r) (formField (H.frame r) (L r) (hL.1 r)))))
          (fun r => (trivialScale e).embed 3
            (formPart (frameHessian e (K.frame r)
                (frameFields e (K.frame r) (formField (K.frame r) (N r) (hN.1 r)))) -
              frameHessian e (K.frame r)
                (frameFields e (K.frame r) (formField (K.frame r) (N r) (hN.1 r))))) T t +
        gluedField Φ Φ' T t (P₁ t + v t) +
        gluedField (fun r => Λ r + Z r) (fun r => Λ' r + Z' r) T t (P₁ t) (v t))
      fun t => P₁ t + v t) :
    IsWeakPath toCompletion (movingOrderHessian e F 3) 0
      (fun t => (trivialScale e).embed 3
          (formPart (frameHessian e (F t) (frameFields e (F t)
              (formField (F t) (preglue η L N T t) (isConnection_preglue hη hL.1 hN.1 T t)))) -
            frameHessian e (F t) (frameFields e (F t)
              (formField (F t) (preglue η L N T t) (isConnection_preglue hη hL.1 hN.1 T t)))) +
        gluedField Φ Φ' T t (P₁ t + v t) + gluedField Λ Λ' T t (P₁ t) (v t))
      fun t => P₁ t + v t :=
  IsWeakPath.congr_values
    (Eq.mp (congrArg (IsWeakPath _ · _ _ _) (gluedField_movingOrderHessian H K 3 hl hr)) heq)
    (fun t => by
      rw [preglue_gaugeRow_composite H K 3 hl hr hT hη hL.1 hN.1 t, gluedField_add, add_apply,
        show gluedField Z Z' T t (P₁ t) = 0 by
          rw [hP]; exact hglue.functions_formPart t (formPart_frameFields_formField _ _),
        add_zero])
    fun t => rfl

/-- **The section of one neck.**  A weighted correction of the spliced fields which solves the
equation of the glued maps is the path of fields of a decaying section which solves the equation
of the composite data. -/
theorem exists_composite_section (hL : H.IsFlowLine α η L) (hN : K.IsFlowLine η γ N)
    (hα : IsConnection α) (hη : IsConnection η) (hγ : IsConnection γ) (hT : 2 ≤ T)
    (hl : ∀ t ≤ 0, F t = H.frame (t + T)) (hr : ∀ t, 0 ≤ t → F t = K.frame (t - T))
    (hglue : IsPieceMaps F (concatGradient H K T) hF hG 3 (gluedField Φ Φ' T)
      (gluedField Λ Λ' T) (gluedField Z Z' T))
    {δ : ℝ} (hδ : 0 < δ) {P₁ w v : ℝ →ᵇ Completion (PairFields e)}
    (hP : ∀ t, P₁ t = (trivialScale e).embed 3 (frameFields e (F t)
      (formField (F t) (preglue η L N T t) (isConnection_preglue hη hL.1 hN.1 T t))))
    (hv : ∀ t, v t =
      Real.exp (-(weightExponent (-δ) 0 (t + T) + weightExponent 0 δ (t - T))) • w t)
    (heq : IsWeakPath toCompletion (movingOrderHessian e F 3) 0
      (fun t => (trivialScale e).embed 3
          (formPart (frameHessian e (F t) (frameFields e (F t)
              (formField (F t) (preglue η L N T t) (isConnection_preglue hη hL.1 hN.1 T t)))) -
            frameHessian e (F t) (frameFields e (F t)
              (formField (F t) (preglue η L N T t) (isConnection_preglue hη hL.1 hN.1 T t)))) +
        gluedField Φ Φ' T t (P₁ t + v t) + gluedField Λ Λ' T t (P₁ t) (v t))
      fun t => P₁ t + v t) :
    ∃ u : smoothPaths M, (u : PairPath M) ∈ sections e ∧
      (∀ t, (trivialScale e).embed 3 (pathPairFields e F u t) = v t) ∧
      ∀ t a x, deriv (fun s => preglue η L N T s a x) t -
          pathField e F (concatGradient H K T) t (preglue η L N T t) a x +
        (pathLinearization e F (concatGradient H K T) (fun s => preglue η L N T s)
          (u : PairPath M) t).2 a x -
          (pathRemainder e F (concatGradient H K T) t (preglue η L N T t)
            ((u : PairPath M) t)).2 a x = 0 := by
  have hend : IsEndPath e α γ fun t => preglue η L N T t :=
    isEndPath_preglue hα hγ hη hL.1 hL.2.1 hN.1 hN.2.1 hL.2.2.2.1
      (isExpSmall_frame e hN.2.1 hγ hN.2.2.2.2) T
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hout := fun t (ht : T + 1 ≤ |t|) => compositeFrame_eq H K hl hr ht
  have hFl : ∀ t, t ≤ -(T + 1) → F t = e := fun t ht =>
    hout t (le_abs.2 (Or.inr (by linarith)))
  have hFr : ∀ t, T + 1 ≤ t → F t = e := fun t ht => hout t (le_abs.2 (Or.inl ht))
  refine (exists_compositeGradientMaps H K hT).elim fun Ψ hΨ => ?_
  refine (exists_smooth_movingFieldMap F hF hG (R := T + 1)
    (fun t ht => (hFl t ht).trans (hFl _ le_rfl).symm)
    (fun t ht => (hFr t ht).trans (hFr _ le_rfl).symm) (fun k hk => (hΨ k hk).1)
    (fun k hk => (hΨ k hk).2.1) fun k hk => (hΨ k hk).2.2).elim fun Φc hΦc =>
      hΦc.elim fun Λc hc => ?_
  obtain ⟨hc3, -, hv3, hΛs3, hΛv3, -, -⟩ := hc 3 (by norm_num)
  have hΦ3 : ∀ t, (fun x => Φc 3 (t, x)) = gluedField Φ Φ' T t := fun t =>
    DenseRange.equalizer ((trivialScale e).denseRange_embed 3)
      (hc3.continuous.comp (continuous_const.prodMk continuous_id))
      (hglue.differentiable t).continuous
      (funext fun u => (hv3 t u).trans (hglue.value t u).symm)
  have hΛ3 : ∀ t, Λc 3 t = gluedField Λ Λ' T t := fun t =>
    SolvableOperator.ext_embed (hT := (trivialScale e)) (m := 3) fun u =>
      SolvableOperator.ext_embed (hT := (trivialScale e)) (m := 3) fun y =>
        (hΛv3 t u y).trans (hglue.brackets t u y).symm
  have hφ : ∀ t, HasDerivAt
      (fun t => weightExponent (-δ) 0 (t + T) + weightExponent 0 δ (t - T))
      (deriv (weightExponent (-δ) 0) (t + T) + deriv (weightExponent 0 δ) (t - T)) t := fun t =>
    ((((contDiff_weightExponent _ _).differentiable (by simp)) _).hasDerivAt.comp_add_const t T).add
      ((((contDiff_weightExponent _ _).differentiable (by simp)) _).hasDerivAt.comp_sub_const t T)
  have hd : ∀ j, IsBddSmooth j fun t =>
      deriv (weightExponent (-δ) 0) (t + T) + deriv (weightExponent 0 δ) (t - T) := fun j =>
    IsBddSmooth.add
      (by simpa only [sub_neg_eq_add] using
        (isBddSmooth_deriv_weightExponent (-δ) 0 j).comp_sub_const (-T))
      ((isBddSmooth_deriv_weightExponent 0 δ j).comp_sub_const T)
  exact exists_correctionSection hF hG hFl hFr (fun k hk => (hc k hk).1)
    (fun k hk => (hc k hk).2.1) (fun k hk => (hc k hk).2.2.1)
    (fun k hk => (hc k hk).2.2.2.2.2.1) (fun k hk => (hc k hk).2.2.2.1)
    (fun k hk => (hc k hk).2.2.2.2.1) (fun k hk => (hc k hk).2.2.2.2.2.2)
    hend hα hγ (r := T + 2) (fun t ht => deriv_preglue_composite H K hL hN hl hr ht (by linarith))
    (n := 3) le_rfl hφ hd hδ (fun t => (le_compositeWeight hδ.le T t).2)
    (u₀ := P₁ + v) (Pn := P₁) (v := v) hP (fun t => rfl) (fun t => rfl)
    ⟨‖w‖, fun t => by
      rw [hv, norm_smul, Real.norm_eq_abs, Real.abs_exp, ← mul_assoc, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, one_mul]
      exact w.norm_coe_le_norm t⟩
    (heq.congr_values (fun t => by rw [sub_neg_eq_add, sub_neg_eq_add, ← hΦ3, ← hΛ3])
      fun t => rfl)

/-- **No kernel on one neck**: the fields of a section in the kernel solve the glued equation. -/
theorem eq_zero_of_composite_kernel (hη : IsConnection η) (hL : ∀ t, IsConnection (L t))
    (hN : ∀ t, IsConnection (N t))
    (hl : ∀ t ≤ 0, F t = H.frame (t + T)) (hr : ∀ t, 0 ≤ t → F t = K.frame (t - T))
    (hglue : IsPieceMaps F (concatGradient H K T) hF hG 3 (gluedField Φ Φ' T)
      (gluedField Λ Λ' T) (gluedField Z Z' T))
    {u : smoothPaths M} {P₁ : ℝ → Completion (PairFields e)}
    (hP : ∀ t, P₁ t = (trivialScale e).embed 3 (frameFields e (F t)
      (formField (F t) (preglue η L N T t) (isConnection_preglue hη hL hN T t))))
    (hzero : ∀ z : ℝ →ᵇ Completion (PairFields e),
      IsWeakPath toCompletion (movingOrderHessian e F 3)
        (fun t => -(fderiv ℝ (gluedField Φ Φ' T t)
            (P₁ t + (trivialScale e).embed 3 (pathPairFields e F u t)) +
          gluedField (fun s => Λ s + Z s) (fun s => Λ' s + Z' s) T t
            (P₁ t + (trivialScale e).embed 3 (pathPairFields e F u t)))) 0 z → z = 0)
    {w : PairPath M} (hw : w ∈ sections e)
    (hker : pathLinearization e F (concatGradient H K T)
        (fun t => preglue η L N T t + ((u : PairPath M) t).2) w +
      timeBracket (fun t => ((u : PairPath M) t).1) w = 0) : w = 0 := by
  have hout := fun t (ht : T + 1 ≤ |t|) => compositeFrame_eq H K hl hr ht
  let W : ∀ t, PairFields (F t) := fun t =>
    formField (F t) (preglue η L N T t) (isConnection_preglue hη hL hN T t) +
      smoothField (F t) u t
  have hW : ∀ t, toPair (W t) =
      (((u : PairPath M) t).1, preglue η L N T t + ((u : PairPath M) t).2) := fun t => by
    simp only [W, map_add, toPair_formField, toPair_smoothField]
    exact Prod.ext (zero_add _) rfl
  have hB : ∀ t, IsConnection (preglue η L N T t + ((u : PairPath M) t).2) := fun t =>
    (isConnection_preglue hη hL hN T t).add (isSmoothPair_slice u.2 t).2.2
  refine (hglue.exists_isWeakPath_of_kernel (a := T + 1)
    (fun t ht => by
      rw [hout t (le_abs.2 (Or.inr (by linarith))), hout _ (le_abs.2 (Or.inr (by linarith)))])
    (fun t ht => by rw [hout t (le_abs.2 (Or.inl ht)), hout _ (le_abs.2 (Or.inl le_rfl))])
    (w := ⟨w, ⟨hw.1, hw.2.1⟩, hw.2.2.1⟩) hw hB W hW hker).elim fun z hz => ?_
  have hx : ∀ t, (trivialScale e).embed 3 (frameFields e (F t) (W t)) =
      P₁ t + (trivialScale e).embed 3 (pathPairFields e F u t) := fun t => by
    rw [hP, ← map_add]
    exact congrArg _ (map_add (frameFields e (F t)) _ _)
  have h0 := hzero z (isWeakPath_congr_term (fun t => neg_linearTerm_congr _ (hx t)
    (gluedField_add Λ Z Λ' Z' T t).symm) hz.2)
  have h1 : pathPairFields e F ⟨w, ⟨hw.1, hw.2.1⟩, hw.2.2.1⟩ = pathPairFields e F 0 :=
    funext fun t => (trivialScale e).embed_injective 3 (by
      rw [← hz.1 t, h0, map_zero, Pi.zero_apply, map_zero]
      rfl)
  exact congrArg Subtype.val (injective_pathPairFields h1)

/-- **The sections of a composite.**  Two solutions without kernel of regular data, joined at an
irreducible critical point, have for every long neck a small decaying section which corrects the
spliced path to a solution of the composite data and near which the linearised operator with the
bracket of the time component has no decaying kernel. -/
theorem exists_composite_sections (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) {δ₀ δ₁ : ℝ}
    (hδ₀ : IsShift P π δ₀) (hδ₁ : IsShift P' π' δ₁) (hH : H.IsRegular) (hK : K.IsRegular)
    (hα : α ∈ criticalSet P π ∧ IsIrreducible e α) (hη : η ∈ criticalSet P' π' ∧ IsIrreducible e' η)
    (hγ : γ ∈ criticalSet P π ∧ IsIrreducible e γ) (hL : H.IsFlowLine α η L)
    (hN : K.IsFlowLine η γ N) (hkL : ∀ u ∈ sections e, H.linearizedOperator L u = 0 → u = 0)
    (hkN : ∀ u ∈ sections e', K.linearizedOperator N u = 0 → u = 0) :
    ∃ δ > 0, ∀ ε > 0, ∀ᶠ T in atTop, ∀ F : ℝ → OrientedFrame o,
      (∀ t ≤ 0, F t = H.frame (t + T)) → (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
      ∃ v ∈ sections e,
        (∀ t x, ‖(v t).1 x‖ ≤ ε * Real.exp (-δ * |t|) ∧
          ∀ i, ‖e.deriv i (v t).1 x‖ ≤ ε * Real.exp (-δ * |t|) ∧ ‖(v t).2 i x‖ ≤ ε) ∧
        (∀ t i x, deriv (fun s => preglue η L N T s i x) t -
            pathField e F (concatGradient H K T) t (preglue η L N T t) i x +
          (pathLinearization e F (concatGradient H K T) (fun s => preglue η L N T s) v t).2 i x -
            (pathRemainder e F (concatGradient H K T) t (preglue η L N T t) (v t)).2 i x = 0) ∧
        ∀ w ∈ sections e, pathLinearization e F (concatGradient H K T)
            (fun t => preglue η L N T t + (v t).2) w +
          timeBracket (fun t => (v t).1) w = 0 → w = 0 := by
  obtain ⟨Φ, Φ', Λ, Z, Λ', Z', h, h', r1, r0, r1', r0', hmid⟩ :=
    exists_compositePieceMaps H K (n := 3) (by norm_num)
  have hpieces := exists_compositeEndPieces H K hL hN hα.1.1 hη.1.1 hγ.1.1 3
  have hA : ∀ s, 1 ≤ s →
      movingOrderHessian e H.frame 3 s = movingOrderHessian e H.frame 3 1 := fun s hs =>
    by simp only [movingOrderHessian, H.frame_right s hs, H.frame_right 1 le_rfl]
  have hA' : ∀ s, s ≤ -1 →
      movingOrderHessian e K.frame 3 s = movingOrderHessian e H.frame 3 1 := fun s hs =>
    by
      simp only [movingOrderHessian, K.frame_left s (hs.trans (by norm_num)),
        H.frame_right 1 le_rfl]
  have hΦr := And.intro (fun s hs => (r1 s hs).1) fun s hs => (r0 s hs).1
  have hΦr' := And.intro (fun s hs => (r1' s hs).1) fun s hs => (r0' s hs).1
  have hΛr : ∀ s, 1 ≤ s → Λ s + Z s = Λ 1 + Z 1 := fun s hs =>
    congrArg₂ (· + ·) (r1 s hs).2.1 (r1 s hs).2.2
  have hΛr' : ∀ s, s ≤ 0 → Λ' s + Z' s = Λ' 0 + Z' 0 := fun s hs =>
    congrArg₂ (· + ·) (r0' s hs).2.1 (r0' s hs).2.2
  have hm : Φ' 0 = Φ 1 ∧ Λ' 0 + Z' 0 = Λ 1 + Z 1 := ⟨hmid.1, congrArg₂ (· + ·) hmid.2.1 hmid.2.2⟩
  have hR₀ := fun B hB =>
    exists_pieceInverse H hM hδ₀ hδ₁ hH hα hη hL hkL h (fun t => rfl) B hB
  have hR₁ := fun B hB =>
    exists_reversedPieceInverse K hM hδ₀ hδ₁ hK hη hγ hN hkN h' (fun t => rfl) B hB
  have hΛc := h.continuous_brackets.add h.continuous_functions
  have hΛc' := h'.continuous_brackets.add h'.continuous_functions
  obtain ⟨δ, μ, T₀, C', c, ρ, hδ, hδμ, -, hT₀, hall⟩ := exists_gluedComposite_field
    (Λ := fun s => Λ s + Z s) (Λ' := fun s => Λ' s + Z' s) hpieces hA hA' hΦr hΦr' hΛr hΛr' hm
    h.differentiable h'.differentiable h.continuous h'.continuous h.continuous_fderiv
    h'.continuous_fderiv hΛc hΛc' h.lipschitz h'.lipschitz
    (isWeakPath_homotopyPiece H hL h) (isWeakPath_reversedPiece K hN h') hR₀ hR₁
  obtain ⟨T₁, ρ₁, hρ₁, hkall⟩ := eventually_eq_zero_of_gluedField
    (Λ := fun s => Λ s + Z s) (Λ' := fun s => Λ' s + Z' s) hpieces hA hA' hΦr hΦr' hΛr hΛr' hm
    h.continuous_fderiv h'.continuous_fderiv hΛc hΛc' h.lipschitz h'.lipschitz hR₀ hR₁
  obtain ⟨C, hC, hbound⟩ := exists_norm_le_compositeFields H K (n := 3) le_rfl
  refine ⟨δ, hδ, fun ε hε => ?_⟩
  have hlim : Tendsto (fun T : ℝ => C * (|C'| * Real.exp δ) * Real.exp ((δ - μ) * T))
      atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (show δ - μ < 0 by linarith))).const_mul
        (C * (|C'| * Real.exp δ))
  have hlim' : Tendsto (fun T : ℝ => |C'| * Real.exp (-μ * T)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (show -μ < 0 by linarith))).const_mul |C'|
  filter_upwards [eventually_ge_atTop T₀, eventually_ge_atTop T₁, hlim.eventually_le_const hε,
    hlim'.eventually_le_const hρ₁] with T hT₀T hT₁T hsmall hsmall' F hl hr
  have hT2 : 2 ≤ T := hT₀.trans hT₀T
  have hF := isSmoothFamily_compositeFrame H K hl hr (by linarith)
  have hglue := isPieceMaps_composite H K (hF := hF)
    (hG := fun t _ hb => isConnection_concatGradient H K T t hb) h h' r1 r0' hmid hT2 hl hr
  refine (hall T hT₀T).elim fun P₁ hP₁ => hP₁.elim fun w hw₁ => hw₁.elim fun v hv₁ => ?_
  have hP : ∀ t, P₁ t = (trivialScale e).embed 3 (frameFields e (F t)
      (formField (F t) (preglue η L N T t) (isConnection_preglue hη.1.1 hL.1 hN.1 T t))) :=
    fun t => (hv₁.1 t).trans
      (map_fields_composite H K (fun _ => (trivialScale e).embed 3) _ hl hr hT2 hη.1.1 hL.1 hN.1
        t).symm
  refine (exists_composite_section H K hL hN hα.1.1 hη.1.1 hγ.1.1 hT2 hl hr hglue hδ hP hv₁.2.1
    (isWeakPath_compositeForcing H K hη.1.1 hL hN hT2 hl hr hglue hP hv₁.2.2.1)).elim fun u hu => ?_
  have hw : ‖w‖ ≤ |C'| * Real.exp (-μ * T) :=
    hv₁.2.2.2.1.trans (mul_le_mul_of_nonneg_right (le_abs_self C') (Real.exp_pos _).le)
  have hvt : ∀ t, ‖(trivialScale e).embed 3 (pathPairFields e F u t)‖ =
      Real.exp (-(weightExponent (-δ) 0 (t + T) + weightExponent 0 δ (t - T))) * ‖w t‖ :=
    fun t => by rw [hu.2.1, hv₁.2.1, norm_smul, Real.norm_eq_abs, Real.abs_exp]
  have hdec : ∀ t, C * ‖(trivialScale e).embed 3 (pathPairFields e F u t)‖ ≤
      ε * Real.exp (-δ * |t|) := fun t => by
    rw [hvt]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hsmall (Real.exp_pos _).le)
    rw [mul_assoc C, mul_assoc C]
    refine mul_le_mul_of_nonneg_left ?_ hC
    refine (mul_le_mul (Real.exp_le_exp.2 (neg_le_neg (le_compositeWeight hδ.le T t).2))
      ((w.norm_coe_le_norm t).trans hw) (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_assoc |C'|, mul_assoc |C'|, mul_left_comm, ← Real.exp_add, ← Real.exp_add,
      ← Real.exp_add]
    ring_nf
  refine ⟨u, hu.1, fun t x => ?_, hu.2.2, fun w' hw' hker => ?_⟩
  · obtain ⟨h1, h2⟩ := hbound T F hl hr u t x
    exact ⟨h1.trans (hdec t), fun i => ⟨(h2 i).1.trans (hdec t), ((h2 i).2.trans (hdec t)).trans
      (mul_le_of_le_one_right hε.le (Real.exp_le_one_iff.2
        ((neg_mul δ |t|).trans_le (neg_nonpos.2 (mul_nonneg hδ.le (abs_nonneg t))))))⟩⟩
  · refine eq_zero_of_composite_kernel H K hη.1.1 hL.1 hN.1 hl hr hglue hP
      (fun z hz => hkall T hT₁T (fun t => v t) v.continuous (fun t => ?_) z ?_) hw' hker
    · rw [hv₁.2.1, norm_smul, Real.norm_eq_abs, Real.abs_exp]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2
        (neg_nonpos.2 (le_compositeWeight hδ.le T t).1))).trans
          ((w.norm_coe_le_norm t).trans (hw.trans hsmall'))
    · rw [gluedField_movingOrderHessian H K 3 hl hr]
      simpa only [hu.2.1, hv₁.1] using hz

variable (d : OrientationData P π) (d' : OrientationData P' π')
  {a z : IrreducibleCriticalClass P π} {b : IrreducibleCriticalClass P' π'} {L' : ℝ → Form M}
  {h k : M → ℍ[ℝ]}

/-- **The sections of two solutions of index zero** through one connection: the input `hsec` of
`eventually_exists_rigid_near`. -/
theorem exists_composite_sections_of_index (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hπ : IsAdmissible P π) (hπ' : IsAdmissible P' π') (hH : H.IsRegular) (hK : K.IsRegular)
    (hL : (L, h) ∈ H.indexZeroSolutions d d' a b) (hL' : (L', k) ∈ K.indexZeroSolutions d' d b z) :
    ∃ δ > 0, ∀ ε > 0, ∀ᶠ T in atTop, ∀ F : ℝ → OrientedFrame o,
      (∀ t ≤ 0, F t = H.frame (t + T)) → (∀ t, 0 ≤ t → F t = K.frame (t - T)) →
      ∃ v ∈ sections e,
        (∀ t x, ‖(v t).1 x‖ ≤ ε * Real.exp (-δ * |t|) ∧
          ∀ i, ‖e.deriv i (v t).1 x‖ ≤ ε * Real.exp (-δ * |t|) ∧ ‖(v t).2 i x‖ ≤ ε) ∧
        (∀ t i x, deriv (fun s => compositePath K d' b h L L' T s i x) t -
            pathField e F (concatGradient H K T) t (compositePath K d' b h L L' T t) i x +
          (pathLinearization e F (concatGradient H K T) (compositePath K d' b h L L' T) v t).2 i x -
            (pathRemainder e F (concatGradient H K T) t (compositePath K d' b h L L' T t)
              (v t)).2 i x = 0) ∧
        ∀ w ∈ sections e, pathLinearization e F (concatGradient H K T)
            (fun t => compositePath K d' b h L L' T t + (v t).2) w +
          timeBracket (fun t => (v t).1) w = 0 → w = 0 := by
  have := finite_irreducibleCriticalClass_of_isGeneric P π hπ.2
  have := finite_irreducibleCriticalClass_of_isGeneric P' π' hπ'.2
  obtain ⟨δ₀, hδ₀⟩ := exists_isShift P π fun A hA _ => hπ.2.1 A hA
  obtain ⟨δ₁, hδ₁⟩ := exists_isShift P' π' fun A hA _ => hπ'.2.1 A hA
  have hkh := mul_mem_gaugeGroup hL'.1 hL.1
  have hb := isConnection_rep d' b
  have hN := homotopy_isFlowLine_gaugeTransform K hL.1 hb
    (isConnection_gaugeTransform e hL'.1 (isConnection_rep d z)) hL'.2.1
  rw [← gaugeTransform_mul e hL'.1 hL.1] at hN
  exact exists_composite_sections H K hM hδ₀ hδ₁ hH hK
    ⟨rep_mem_criticalSet d a, isIrreducible_rep d a⟩
    ⟨gaugeTransform_mem_criticalSet P' π' hL.1 (rep_mem_criticalSet d' b),
      isIrreducible_gaugeTransform (isIrreducible_rep d' b) hL.1⟩
    ⟨gaugeTransform_mem_criticalSet P π hkh (rep_mem_criticalSet d z),
      isIrreducible_gaugeTransform (isIrreducible_rep d z) hkh⟩
    hL.2.1 hN hL.2.2 (kernel_gaugeTransform_eq_zero K hL.1 hL'.2.1.1 hL'.2.2)

end FarTopology.InstantonClosed

end
