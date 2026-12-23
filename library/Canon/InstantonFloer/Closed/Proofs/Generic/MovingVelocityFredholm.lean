/-
The derivative of the moving model map at a reading is Fredholm.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyTerm
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingOrderFredholm
import Canon.InstantonFloer.Closed.Proofs.Cylinder.MovingSections
import Canon.InstantonFloer.Closed.Proofs.Generic.MovingVelocityLinear
import Canon.InstantonFloer.Closed.Proofs.Generic.MovingVelocityReduction
import Canon.InstantonFloer.Closed.Proofs.Generic.VelocityFredholm

/-!
# The Fredholm property of the moving model map

At a reading of a path with ends the derivative of the moving model map in the point is
triangular.  The row of paths is the principal part with the term of the velocity, which in order
zero tends to the terms of the ends less and plus the rate of the weight times the reflection,
and a term through the primitive; so it is Fredholm where these ends have end operators, as they
have for small weights at non-degenerate critical points.  The row of the early end is the
identity plus a compact term without kernel.  So the derivative is Fredholm.

## Main results

* `FarTopology.InstantonClosed.exists_isEndOperator_shiftedRest`: the ends in order zero.
* `FarTopology.InstantonClosed.exists_solution_order`: their equations in an order.
* `FarTopology.InstantonClosed.MovingVelocityModel.Reads.exists_velocityLimits`: the limits in the
  second order.
* `FarTopology.InstantonClosed.MovingVelocityModel.Reads.bijective_earlyRow`: the early end.
* `FarTopology.InstantonClosed.MovingVelocityModel.Reads.isFredholm_fderiv`: the derivative.
* `FarTopology.InstantonClosed.MovingVelocityModel.Reads.isFredholm_fderiv_of_injective`: both
  ends at rest.
-/

open Set Module Filter Topology MeasureTheory UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

section Abstract

/-- A Fredholm operator after a bijective one is Fredholm. -/
theorem isFredholm_comp_of_bijective {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [CompleteSpace Z] {T : Y →L[ℝ] Z} (hT : T.IsFredholm) {Φ : X →L[ℝ] Y}
    (hΦ : Function.Bijective Φ) : (T ∘L Φ).IsFredholm := by
  refine isFredholm_of_finite_ker_coker ?_ ?_
  · have := hT.finite_ker
    exact Module.Finite.of_injective
      ({ toFun := fun x => ⟨Φ x.1, x.2⟩
         map_add' := fun x y => Subtype.ext (map_add Φ x.1 y.1)
         map_smul' := fun c x => Subtype.ext (map_smul Φ c x.1) } : (T ∘L Φ).ker →ₗ[ℝ] T.ker)
      fun x y h => Subtype.ext (hΦ.1 (congrArg Subtype.val h))
  · rw [show (T ∘L Φ).range = T.range from Submodule.ext fun z => ⟨fun ⟨x, hx⟩ => ⟨Φ x, hx⟩,
      fun ⟨y, hy⟩ => (hΦ.2 y).elim fun x hx => ⟨x, (congrArg T hx).trans hy⟩⟩]
    exact hT.finite_coker

/-- An intertwining passes to the limits. -/
theorem intertwine_of_tendsto {H K : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K] {l : Filter ℝ} [l.NeBot] {R : H →L[ℝ] K}
    {N : ℝ → H →L[ℝ] H} {B : ℝ → K →L[ℝ] K} {N₀ : H →L[ℝ] H} {B₀ : K →L[ℝ] K}
    (h : ∀ t x, R (N t x) = B t (R x)) (hN : Tendsto N l (𝓝 N₀)) (hB : Tendsto B l (𝓝 B₀))
    (x : H) : R (N₀ x) = B₀ (R x) :=
  tendsto_nhds_unique ((R.continuous.tendsto _).comp
    (((ContinuousLinearMap.apply ℝ H x).continuous.tendsto _).comp hN))
    ((((ContinuousLinearMap.apply ℝ K (R x)).continuous.tendsto _).comp hB).congr
      fun t => (h t x).symm)

/-- The hyperbolic tangent tends to its ends. -/
theorem tendsto_tanh_ends :
    Tendsto Real.tanh atTop (𝓝 1) ∧ Tendsto Real.tanh atBot (𝓝 (-1)) := by
  refine ⟨tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun t => norm_nonneg _)
    (fun t => abs_tanh_sub_one_le) ?_), tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (g := fun t => 2 * Real.exp (2 * t)) (fun t => norm_nonneg _)
      (fun t => by rw [Real.norm_eq_abs, sub_neg_eq_add]; exact abs_tanh_add_one_le) ?_)⟩
  · simpa using ((Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (by norm_num : (-2 : ℝ) < 0)).2 tendsto_id)).const_mul 2)
  · simpa using ((Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_pos (by norm_num : (0 : ℝ) < 2)).2 tendsto_id)).const_mul 2)

end Abstract

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [ConnectedSpace M] in
variable (e) in
/-- **The ends in order zero.**  At a time at rest an end with an injective shifted Hessian gives
the term less the rate times the reflection an end operator. -/
theorem exists_isEndOperator_shiftedRest {P : PerturbationFamily e} {π : P.Element}
    {F : ℝ → OrientedFrame o} {t : ℝ} (ht : F t = e) {c : Form M} (hc : IsConnection c)
    (hnd : IsNondegenerate P π c) {s : ℝ}
    (hinj : Function.Injective (shiftedHessianEnd P π hc (-s) s)) :
    ∃ G, IsEndOperator toCompletion (Cylinder.movingHessian e F t) (endTerm P π hc + (-s) •
      ((2 : ℝ) • (isJetBounded_formPart (e := e)).extension -
        ContinuousLinearMap.id ℝ (Completion (PairFields e)))) G := by
  obtain ⟨Bc, hBc, G, hG⟩ :=
    exists_isEndOperator_velocityEnd isConnection_trivial hc hnd hinj 0
  rw [zero_smul, add_zero, zero_smul, add_zero] at hG
  refine ⟨G, ?_⟩
  rw [Cylinder.movingHessian, ht, frameHessian_self]
  convert hG using 1
  refine DFunLike.coe_injective (Completion.denseRange_coe.equalizer
    (ContinuousLinearMap.continuous _) Bc.continuous (funext fun u => ?_))
  simp only [Function.comp_apply, hBc, _root_.add_apply, _root_.smul_apply, _root_.sub_apply,
    endTerm_coe, ContinuousLinearMap.id_apply, IsJetBounded.extension_coe, ← Completion.coe_smul,
    ← Completion.coe_sub, ← Completion.coe_add]
  refine congrArg _ ?_
  simp only [shiftedHessianEnd, functionEnd, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, Module.End.one_apply]
  module

variable {F : ℝ → OrientedFrame o}
  {hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b}

omit [ConnectedSpace M] in
/-- **The equation of an end in an order** is solvable on bounded paths if the end has an end
operator in order zero. -/
theorem exists_solution_order (n : ℕ) {t : ℝ}
    {B N : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    {G : FieldPaths e →L[ℝ] FieldPaths e}
    (hG : IsEndOperator toCompletion (Cylinder.movingHessian e F t) B G)
    (hN : ∀ x, ((trivialScale e).inclusion ^ n) (N x) = B (((trivialScale e).inclusion ^ n) x))
    (f : FieldPaths e) :
    ∃ v : FieldPaths e, IsWeak toCompletion (movingOrderHessian e F n t) (fun _ => N) f v := by
  have hF' : ∀ a b, IsSmoothFamily fun (_ : ℝ) x => e.transition (F t) x a b := fun a b =>
    (contMDiff_transition e (F t) a b).comp contMDiff_snd
  have huniq : ∀ g v : FieldPaths e,
      IsWeak toCompletion (Cylinder.movingHessian e F t) (fun _ => B) g v → v = G g :=
    fun g v hv => sub_eq_zero.1 (hG.eq_zero _ fun φ s => by
      have h : HasDerivAt (fun u => ⟪v u, toCompletion φ⟫ - ⟪G g u, toCompletion φ⟫) _ s :=
        (hv φ s).sub (hG.isWeak g φ s)
      refine (h.congr_of_eventuallyEq (.of_forall fun u => ?_)).congr_deriv ?_
      · simp [inner_sub_left]
      · simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply, Pi.zero_apply, map_sub,
          inner_sub_left, inner_zero_left]
        ring)
  obtain ⟨R, hR⟩ := exists_solutionOperator_movingOrderHessian (fun _ => F t) hF' (n := n)
    (B := BoundedContinuousFunction.const ℝ B) (B' := BoundedContinuousFunction.const ℝ N)
    (fun _ x => hN x) (fun g => ⟨G g, hG.isWeak g, fun v hv => huniq g v hv⟩)
    fun f' v hv => exists_lift_of_constant_ends (fun _ => F t) hF' le_rfl (fun _ => rfl)
      (B := BoundedContinuousFunction.const ℝ B) (B' := BoundedContinuousFunction.const ℝ N)
      (fun _ x => hN x) hv
  exact ⟨R f, (hR f (R f)).2 rfl⟩

omit [ConnectedSpace M] in
/-- The moving equation in order zero with ends is finite in the kernel and the cokernel. -/
theorem finiteDimensional_movingHessian_ends
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b) {R : ℝ}
    (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr : ∀ t, R ≤ t → F t = F R)
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    {Bm Bp : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hm : Tendsto B atBot (𝓝 Bm)) (hp : Tendsto B atTop (𝓝 Bp))
    {Gm Gp : FieldPaths e →L[ℝ] FieldPaths e}
    (hGm : IsEndOperator toCompletion (Cylinder.movingHessian e F (-R)) Bm Gm)
    (hGp : IsEndOperator toCompletion (Cylinder.movingHessian e F R) Bp Gp) :
    FiniteDimensional ℝ (pathSolutions toCompletion (Cylinder.movingHessian e F) B) ∧
      FiniteDimensional ℝ ((ℝ →ᵇ Completion (PairFields e)) ⧸
        pathRightHandSides toCompletion (Cylinder.movingHessian e F) B) := by
  have hAp : ∀ t, R ≤ t → Cylinder.movingHessian e F t = Cylinder.movingHessian e F R :=
    fun t ht => by rw [Cylinder.movingHessian, Cylinder.movingHessian, hr t ht]
  have hAm : ∀ t, t ≤ -R → Cylinder.movingHessian e F t = Cylinder.movingHessian e F (-R) :=
    fun t ht => by rw [Cylinder.movingHessian, Cylinder.movingHessian, hl t ht]
  obtain ⟨K, hK, hsol⟩ := exists_finiteDimensional_solutions_symmetric
    (inner_movingHessian (e := e) F) (eventually_norm_movingHessian_sub_le F hF) hGp hGm
    hAp hAm (Cylinder.exists_le_of_tendsto_atTop hp) (Cylinder.exists_le_of_tendsto_atBot hm)
    (exists_eigenBasis_movingHessian F)
  obtain ⟨V, hV, hrhs⟩ := exists_finiteDimensional_cokernel_symmetric
    (inner_movingHessian (e := e) F) (eventually_norm_movingHessian_sub_le F hF) hGp hGm
    hAp hAm (Cylinder.exists_le_of_tendsto_atTop hp) (Cylinder.exists_le_of_tendsto_atBot hm)
    (exists_eigenBasis_movingHessian F)
  refine ⟨Submodule.finiteDimensional_of_le (show pathSolutions _ _ B ≤ K from
    fun v hv => hsol v hv), Module.Finite.of_surjective ((Submodule.mkQ _).comp V.subtype)
      fun x => Submodule.Quotient.induction_on _ x fun f => ?_⟩
  obtain ⟨v, g, hg, hfg⟩ := hrhs f
  exact ⟨⟨f - g, hfg⟩, (Submodule.Quotient.eq _).2 (by
    show f - g - f ∈ _
    rw [show f - g - f = -g by abel]
    exact neg_mem (mem_pathRightHandSides.2 ⟨v, hg⟩))⟩

omit [ConnectedSpace M] in
/-- **The principal part on the pairs with their primitive is Fredholm** with a term which in
order zero is Fredholm and any bounded term applied to the primitive. -/
theorem isFredholm_pairRow (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
    {R : ℝ} (hR : 0 ≤ R) (hFc : ∀ t, F t = F (max (-R) (min R t))) {wt μ : ℝ →ᵇ ℝ}
    (hwtp : ∀ t, 0 < wt t) (hwti : Integrable wt)
    (hμ : ∀ t, HasDerivAt wt (wt t * μ t) t) (hwt0 : Tendsto wt (cocompact ℝ) (𝓝 0))
    {J : FieldPaths e →L[ℝ] FieldPaths e} (hJ : ∀ f t, J f t = ∫ s in Iic t, wt s • f s)
    [CompleteSpace (velocityPairs e F J)]
    {B N : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hB : ∀ t x, ((trivialScale e).inclusion ^ 2) (N t x) =
      B t (((trivialScale e).inclusion ^ 2) x))
    [FiniteDimensional ℝ (pathSolutions toCompletion (Cylinder.movingHessian e F) B)]
    [FiniteDimensional ℝ ((ℝ →ᵇ Completion (PairFields e)) ⧸
      pathRightHandSides toCompletion (Cylinder.movingHessian e F) B)]
    (K : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))) :
    (pairRhs e F J + mulOp N ∘L pairVelocity e F J +
      mulOp K ∘L pairPrimitive e F J).IsFredholm := by
  refine (exists_orderPrimitive_moving F hF hR hFc hwtp hwti hμ hwt0 hJ 1).elim fun η₀ hη₀ => ?_
  have : CompleteSpace (weakGraph toCompletion (movingOrderHessian e F (1 + 1)) 0) :=
    (isClosed_weakGraph (continuous_movingOrderHessian e F hF (1 + 1)) 0).completeSpace_coe
  have key := isFredholm_moving_add_primitive F hF hR hFc hwtp hwti hμ hwt0 hJ 1 (B := B)
    (N := N) hB K hη₀
  let Φ : velocityPairs e F J →L[ℝ] weakGraph toCompletion (movingOrderHessian e F (1 + 1)) 0 :=
    ((ContinuousLinearMap.fst ℝ (FieldPaths e × FieldPaths e) (FieldPaths e)).comp
      (velocityPairs e F J).subtypeL).codRestrict _ fun p => p.2.1.1
  have hι : Function.Injective (trivialScale e).inclusion := by
    simpa using (trivialScale e).injective_inclusion_pow 1
  have hpri : ∀ p, η₀ (Φ p) = pairPrimitive e F J p := fun p =>
    BoundedContinuousFunction.ext fun t =>
      hι ((hη₀ (Φ p) t).trans (inclusion_pairPrimitive p t).symm)
  have hbij : Function.Bijective Φ := by
    refine ⟨fun p p' hpp => Subtype.ext (Prod.ext (congrArg Subtype.val hpp) ?_), fun g => ?_⟩
    · exact (hpri p).symm.trans ((congrArg η₀ hpp).trans (hpri p'))
    · refine ⟨⟨(g.1, η₀ g), ⟨g.2, trivial⟩, LinearMap.mem_ker.2 (sub_eq_zero.2
        (BoundedContinuousFunction.ext fun t => ?_))⟩, Subtype.ext rfl⟩
      exact hη₀ g t
  have h := isFredholm_comp_of_bijective key hbij
  have heq : (graphMap toCompletion (movingOrderHessian e F (1 + 1)) 0 +
      mulOp N ∘L (ContinuousLinearMap.snd ℝ _ _ ∘L Submodule.subtypeL _) + mulOp K ∘L η₀) ∘L Φ =
      pairRhs e F J + mulOp N ∘L pairVelocity e F J + mulOp K ∘L pairPrimitive e F J :=
    ContinuousLinearMap.ext fun p =>
      congrArg (fun v => pairRhs e F J p + mulOp N (pairVelocity e F J p) + mulOp K v) (hpri p)
  exact heq ▸ h

variable {P : PerturbationFamily e} {π : P.Element}

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- Gradients of one perturbation as those of two, the second zero. -/
theorem gradient_eq_twoGradient_zero {G : Form M → Form M} (hG : G = P.gradient π) (b : Form M) :
    G b = P.gradient π b +
      matForm (cofactorField e e) (P.gradient 0 (matForm (e.transition e) b)) := by
  have h0 : ∀ c : Form M, P.gradient (0 : P.Element) c = 0 := fun c => funext fun a =>
    funext fun y => (tsum_congr fun i => zero_smul ℝ _).trans tsum_zero
  rw [hG, h0]
  refine (add_eq_left.2 (funext fun a => funext fun x => ?_)).symm
  simp [matForm]

omit [T2Space M] [ConnectedSpace M] in
/-- The fields in a frame equal to the first. -/
theorem frameFields_formField_of_eq {f : OrientedFrame o} (h : f = e) {b : Form M}
    (hb : IsConnection b) : frameFields e f (formField f b hb) = formField e b hb := by
  subst h
  rw [frameFields_self]

namespace MovingVelocityModel

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {G : X → ℝ → Form M → Form M} {hG : ∀ q t b, IsConnection b → IsConnection (G q t b)}
  {α : Form M} {hα : IsConnection α} {r R : ℝ}
  (m : MovingVelocityModel e F hF G hG hα r R)

omit [ConnectedSpace M] in
/-- Where the data are those of another time so are the field and the brackets. -/
theorem field_gauge_congr {s t : ℝ} {q : X} (hFst : F s = F t)
    (hd : driftTerm e F s = driftTerm e F t)
    (hGst : G q s = G q t) :
    (fun y => m.field (s, (q, y))) = (fun y => m.field (t, (q, y))) ∧
      m.gauge s = m.gauge t := by
  have hc : ∀ u : ℝ, Continuous fun y => m.field (u, (q, y)) := fun u =>
    m.isTimeMap_field.contDiff.continuous.comp (by fun_prop)
  refine ⟨((trivialScale e).denseRange_embed 2).equalizer (hc s) (hc t) (funext fun u => ?_), ?_⟩
  · show m.field (s, (q, _)) = m.field (t, (q, _))
    rw [m.field_embed, m.field_embed, movingTerm_congr hF hF (hG q) (hG q) hd hFst hGst]
  · refine DFunLike.coe_injective (((trivialScale e).denseRange_embed 2).equalizer
      (m.gauge s).continuous (m.gauge t).continuous (funext fun u => DFunLike.coe_injective
      (((trivialScale e).denseRange_embed 2).equalizer (ContinuousLinearMap.continuous _)
        (ContinuousLinearMap.continuous _) (funext fun v => ?_))))
    simp only [Function.comp_apply, m.gauge_embed]
    refine congrArg _ (FrameFields.ext' (funext fun x => ?_))
    simp only [mulField_apply, (frameMultipliers_congr F hFst).1]

omit [ConnectedSpace M] in
/-- Where the frame rests the derivative of the field consists of forms. -/
theorem orderForms_fderiv_field_of_driftTerm {q : X} {T : ℝ} (hdT : driftTerm e F T = 0)
    (x v : Completion (PairFields e)) :
    orderForms e (le_refl 2) (fderiv ℝ (fun y => m.field (T, (q, y))) x v) =
      fderiv ℝ (fun y => m.field (T, (q, y))) x v := by
  have hc : Differentiable ℝ fun y => m.field (T, (q, y)) :=
    (m.isTimeMap_field.contDiff.comp ((contDiff_prodMk_right T).comp
      (contDiff_prodMk_right q))).differentiable (by simp)
  have h := apply_fderiv_of_eq_sub hc (fun y => orderForms_movingField (hF := hF) (hG := hG q)
    (le_refl 2) hc.continuous (m.field_embed T q) (L := 0) (fun u => by
      rw [_root_.zero_apply, show mulField (driftTerm e F T)
        (contMDiff_slice (isSmoothFamily_multipliers F hF).1 T) u = 0 from
          FrameFields.ext' (funext fun z => by simp [hdT]), map_zero]) y) x v
  rwa [_root_.zero_apply, sub_zero] at h

omit [ConnectedSpace M] in
/-- The term of the velocity where the data are those of a time at rest. -/
theorem velocityTerm_eq_of_rest {q : X} {t T : ℝ} (hdT : driftTerm e F T = 0) (hFt : F t = F T)
    (hdt : driftTerm e F t = 0) (hGt : G q t = G q T) (u v x : Completion (PairFields e)) :
    -fderiv ℝ (movingForcing e F r R m.field m.gauge m.drift m.highDrift)
        (t, (q, (u, v))) (0, (0, (0, x))) =
      (-(r * Real.tanh t)) • ((2 : ℝ) • orderForms e (le_refl 2) x - x) -
        (fderiv ℝ (fun y => m.field (T, (q, y))) ((trivialScale e).inclusion u) x +
          m.gauge T ((trivialScale e).inclusion u) x) := by
  obtain ⟨hf, hg⟩ := m.field_gauge_congr hFt (hdt.trans hdT.symm) hGt
  rw [fderiv_forcing_velocity, ← fderiv_slice_apply m.isTimeMap_field,
    congrArg (fun f => fderiv ℝ f ((trivialScale e).inclusion u) x) hf,
    DFunLike.congr_fun (DFunLike.congr_fun hg ((trivialScale e).inclusion u)) x, map_add,
    m.orderForms_fderiv_field_of_driftTerm hdT, map_smul]
  module

omit [ConnectedSpace M] in
/-- **The term of the velocity has a limit** where the data rest and the point converges. -/
theorem exists_tendsto_velocityTerm (q : X) {l : Filter ℝ} {T s : ℝ}
    (hdT : driftTerm e F T = 0)
    (hev : ∀ᶠ t in l, F t = F T ∧ driftTerm e F t = 0 ∧ G q t = G q T)
    (hs : Tendsto Real.tanh l (𝓝 s)) {u v : FieldPaths e} {y : Completion (PairFields e)}
    (hy : Tendsto (fun t => (trivialScale e).inclusion (u t)) l (𝓝 y))
    {N : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hN : ∀ t x, N t x = -fderiv ℝ (movingForcing e F r R m.field m.gauge m.drift m.highDrift)
      (t, (q, (u t, v t))) (0, (0, (0, x)))) :
    ∃ N₀, Tendsto N l (𝓝 N₀) := by
  have hcd : ContDiff ℝ ∞ fun y => m.field (T, (q, y)) :=
    m.isTimeMap_field.contDiff.comp ((contDiff_prodMk_right T).comp (contDiff_prodMk_right q))
  have hlim : Tendsto (fun t => (-(r * Real.tanh t)) • ((2 : ℝ) • orderForms e (le_refl 2) -
        ContinuousLinearMap.id ℝ (Completion (PairFields e))) -
      (fderiv ℝ (fun y => m.field (T, (q, y))) ((trivialScale e).inclusion (u t)) +
        m.gauge T ((trivialScale e).inclusion (u t)))) l (𝓝 _) :=
    ((hs.const_mul r).neg.smul_const _).sub
      ((((hcd.continuous_fderiv (by simp)).tendsto y).comp hy).add
        (((m.gauge T).continuous.tendsto y).comp hy))
  refine ⟨_, hlim.congr' (hev.mono fun t ⟨hFt, hdt, hGt⟩ => ?_)⟩
  refine ContinuousLinearMap.ext fun x => ?_
  rw [hN, m.velocityTerm_eq_of_rest hdT hFt hdt hGt]
  rfl

namespace Reads

variable {m} {A C : ℝ → Form M} {a b : Form M}
  {w : Completion (PairFields e) × velocityPairs e F m.primitive}

omit [ConnectedSpace M] in
/-- The points of a reading tend to the fields of both ends. -/
theorem tendsto_point (h : IsEndPath e a b C) (ha : IsConnection a) (hb : IsConnection b)
    (hw : m.Reads C h.1 w) :
    Tendsto (fun t => (trivialScale e).inclusion
      ((BoundedContinuousFunction.const ℝ w.1 + pairPrimitive e F m.primitive w.2) t))
      atBot (𝓝 ((trivialScale e).embed 2 (formField e a ha))) ∧
    Tendsto (fun t => (trivialScale e).inclusion
      ((BoundedContinuousFunction.const ℝ w.1 + pairPrimitive e F m.primitive w.2) t))
      atTop (𝓝 ((trivialScale e).embed 2 (formField e b hb))) := by
  have he : ∀ t, (trivialScale e).inclusion
      ((BoundedContinuousFunction.const ℝ w.1 + pairPrimitive e F m.primitive w.2) t) =
      (trivialScale e).embed 2 (formField e (C t) (h.1 t)) := fun t =>
    (congrArg (trivialScale e).inclusion (hw t)).trans ((trivialScale e).inclusion_embed 2 _)
  simp only [he]
  refine ⟨tendsto_embed_formField_atBot h ha hb 2, ?_⟩
  obtain ⟨δ, hδ, hp⟩ := exists_isDecayingPiece_of_ends h.1 h.2.1 h.2.2.1 h.2.2.2 ha hb (β := 0)
    isConnection_trivial (by simpa using ha) (by simpa using hb)
  obtain ⟨K, d, hp, -⟩ := hp 2
  simp only [sub_zero] at hp
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero_norm' (a := fun s => K * Real.exp (-δ * s)) ?_ ?_)
  · filter_upwards [eventually_ge_atTop 0] with s hs
    rw [norm_norm]
    exact hp.norm_sub_le s hs
  · simpa using ((Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.2 hδ)).2 tendsto_id)).const_mul K)

variable {q : X} {e' : OrientedFrame o} {Pl : PerturbationFamily e}
  {P' : PerturbationFamily e'} {η : ℝ → Pl.Element} {η' : ℝ → P'.Element}

variable (hl : ∀ t, t ≤ -R → F t = F (-R)) (hr : ∀ t, R ≤ t → F t = F R)
  (hη : ∀ t b, IsConnection b → G q t b = Pl.gradient (η t) b + matForm (cofactorField e' e)
    (P'.gradient (η' t) (matForm (e.transition e') b)))
  {hA : ∀ t, IsConnection (A t)} {hC : ∀ t, IsConnection (densityComponents e F A t)}
  (hw : m.Reads (densityComponents e F A) hC w)
  {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
  (hB : IsZeroOrderPath isConnection_trivial
    (fun t => movingPathTerm Pl P' F hF η η' t (hA t)) B)

include hl hr hη hw hB in
/-- **The term of the velocity in order zero**: a path of order zero, far out the term less the
rate times the reflection. -/
theorem exists_velocityPath
    {N : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hN : ∀ t v, N t v = -fderiv ℝ (movingForcing e F r R m.field m.gauge m.drift m.highDrift)
      (t, (q, ((BoundedContinuousFunction.const ℝ w.1 + pairPrimitive e F m.primitive w.2) t,
        pairVelocity e F m.primitive w.2 t))) (0, (0, (0, v)))) :
    ∃ B' : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      (∀ t x, ((trivialScale e).inclusion ^ 2) (N t x) =
        B' t (((trivialScale e).inclusion ^ 2) x)) ∧
      ∀ t, R ≤ |t| → B' t = B t + (-(r * Real.tanh t)) •
        ((2 : ℝ) • (isJetBounded_formPart (e := e)).extension -
          ContinuousLinearMap.id ℝ (Completion (PairFields e))) := by
  obtain ⟨B', hB', hout⟩ := exists_velocityPartPath F Pl P' hl hr hF hB r
  exact ⟨B', inclusion_pow_apply_of_embed hB'.apply_coe (velocityPart_embed hl hr hη hA hw hN),
    hout⟩

omit [T2Space M] [ConnectedSpace M] in
/-- The limits of the path of the velocity in order zero. -/
theorem tendsto_velocityPath
    {B' B₀ : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hout : ∀ t, R ≤ |t| → B' t = B₀ t + (-(r * Real.tanh t)) •
      ((2 : ℝ) • (isJetBounded_formPart (e := e)).extension -
        ContinuousLinearMap.id ℝ (Completion (PairFields e))))
    {Bm Bp : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hm : Tendsto B₀ atBot (𝓝 Bm)) (hp : Tendsto B₀ atTop (𝓝 Bp)) :
    Tendsto B' atBot (𝓝 (Bm + r • ((2 : ℝ) • (isJetBounded_formPart (e := e)).extension -
      ContinuousLinearMap.id ℝ (Completion (PairFields e))))) ∧
    Tendsto B' atTop (𝓝 (Bp + (-r) • ((2 : ℝ) • (isJetBounded_formPart (e := e)).extension -
      ContinuousLinearMap.id ℝ (Completion (PairFields e))))) := by
  refine ⟨(hm.add ((show Tendsto (fun t => -(r * Real.tanh t)) atBot (𝓝 r) by
      simpa using (tendsto_tanh_ends.2.const_mul r).neg).smul_const _)).congr'
        ((eventually_le_atBot (-R)).mono fun t ht => ?_),
    (hp.add ((show Tendsto (fun t => -(r * Real.tanh t)) atTop (𝓝 (-r)) by
      simpa using (tendsto_tanh_ends.1.const_mul r).neg).smul_const _)).congr'
        ((eventually_ge_atTop R).mono fun t ht => ?_)⟩
  · exact (hout t ((le_neg.1 ht).trans (neg_le_abs t))).symm
  · exact (hout t (ht.trans (le_abs_self t))).symm

variable {Bm Bp : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
  (hm : Tendsto B atBot (𝓝 Bm)) (hp : Tendsto B atTop (𝓝 Bp))
  {Gm Gp : FieldPaths e →L[ℝ] FieldPaths e}
  (hGm : IsEndOperator toCompletion (Cylinder.movingHessian e F (-R))
    (Bm + r • ((2 : ℝ) • (isJetBounded_formPart (e := e)).extension -
      ContinuousLinearMap.id ℝ (Completion (PairFields e)))) Gm)
  (hGp : IsEndOperator toCompletion (Cylinder.movingHessian e F R)
    (Bp + (-r) • ((2 : ℝ) • (isJetBounded_formPart (e := e)).extension -
      ContinuousLinearMap.id ℝ (Completion (PairFields e)))) Gp)

include hl hr hη hw hB hm hp hGm hGp in
/-- **The limits of the term of the velocity** in the second order, where the equations of the
ends are solvable. -/
theorem exists_velocityLimits {γ γ' : Form M} (hγ : IsConnection γ) (hγ' : IsConnection γ')
    (hend : IsEndPath e γ γ' (densityComponents e F A))
    (hGl : ∀ s t, s < -R → t < -R → G q s = G q t) (hGr : ∀ s t, R < s → R < t → G q s = G q t)
    {N : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hN : ∀ t v, N t v = -fderiv ℝ (movingForcing e F r R m.field m.gauge m.drift m.highDrift)
      (t, (q, ((BoundedContinuousFunction.const ℝ w.1 + pairPrimitive e F m.primitive w.2) t,
        pairVelocity e F m.primitive w.2 t))) (0, (0, (0, v)))) :
    ∃ Nm Np : Completion (PairFields e) →L[ℝ] Completion (PairFields e),
      Tendsto N atBot (𝓝 Nm) ∧ Tendsto N atTop (𝓝 Np) ∧
      (∀ f : FieldPaths e, ∃ v : FieldPaths e,
        IsWeak toCompletion (movingOrderHessian e F 2 (-R)) (fun _ => Nm) f v) ∧
      ∀ f : FieldPaths e, ∃ v : FieldPaths e,
        IsWeak toCompletion (movingOrderHessian e F 2 R) (fun _ => Np) f v := by
  obtain ⟨B', hB2, hout⟩ := exists_velocityPath hl hr hη hw hB hN
  obtain ⟨hm', hp'⟩ := tendsto_velocityPath hout hm hp
  have hw' : m.Reads (densityComponents e F A) hend.1 w := hw
  obtain ⟨hym, hyp⟩ := tendsto_point hend hγ hγ' hw'
  have hdl := (driftTerm_eq_zero_of_ray (e := e) F hF).2 hl
  have hdr := (driftTerm_eq_zero_of_ray (e := e) F hF).1 hr
  obtain ⟨Nm, hNm⟩ := m.exists_tendsto_velocityTerm q (T := -R - 1) (hdl _ (by linarith))
    ((eventually_lt_atBot (-R)).mono fun t ht => ⟨(hl t ht.le).trans (hl _ (by linarith)).symm,
      hdl t ht.le, hGl t _ ht (by linarith)⟩) tendsto_tanh_ends.2 hym hN
  obtain ⟨Np, hNp⟩ := m.exists_tendsto_velocityTerm q (T := R + 1) (hdr _ (by linarith))
    ((eventually_gt_atTop R).mono fun t ht => ⟨(hr t ht.le).trans (hr _ (by linarith)).symm,
      hdr t ht.le, hGr t _ ht (by linarith)⟩) tendsto_tanh_ends.1 hyp hN
  exact ⟨Nm, Np, hNm, hNp, exists_solution_order 2 hGm (intertwine_of_tendsto hB2 hNm hm'),
    exists_solution_order 2 hGp (intertwine_of_tendsto hB2 hNp hp')⟩

include hl hr hη hw hB hm hp hGm hGp in
/-- **The row of paths in the point is Fredholm.** -/
theorem isFredholm_pathRow (hR : 0 ≤ R) (hr0 : 0 < r)
    [CompleteSpace (velocityPairs e F m.primitive)]
    {N : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    (hN : ∀ t v, N t v = -fderiv ℝ (movingForcing e F r R m.field m.gauge m.drift m.highDrift)
      (t, (q, ((BoundedContinuousFunction.const ℝ w.1 + pairPrimitive e F m.primitive w.2) t,
        pairVelocity e F m.primitive w.2 t))) (0, (0, (0, v))))
    (K : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))) :
    (pairRhs e F m.primitive + mulOp N ∘L pairVelocity e F m.primitive +
      mulOp K ∘L pairPrimitive e F m.primitive).IsFredholm := by
  refine (exists_velocityPath hl hr hη hw hB hN).elim fun B' h => ?_
  have hmp := tendsto_velocityPath h.2 hm hp
  have hfin := finiteDimensional_movingHessian_ends hF hl hr hmp.1 hmp.2 hGm hGp
  have := hfin.1
  have := hfin.2
  refine (exists_expWeight hr0).elim fun wt hw' => hw'.elim fun μ hμ => ?_
  exact isFredholm_pairRow hF hR (frame_eq_clamp_of_rest hR hl hr) hμ.2.1 hμ.2.2.1 hμ.2.2.2.1
    hμ.2.2.2.2 (fun f t => by simp only [hμ.1, m.primitive_apply]) h.1 K

/-- The forms of the derivative in the third order at the early end. -/
theorem highField_early {β : Form M} {T : ℝ} (hev : ∀ᶠ s in 𝓝 T, F s = e)
    (hGT : G q T = P.gradient π) (hl : ∀ t, t ≤ -R → F t = F (-R))
    (hr : ∀ t, R ≤ t → F t = F R) (hβ : IsConnection β) (u : PairFields e) :
    fderiv ℝ (fun y => m.highField (T, (q, y))) ((trivialScale e).embed 3 (formField e β hβ))
        ((trivialScale e).embed 3 u) +
      m.highGauge T ((trivialScale e).embed 3 (formField e β hβ))
        ((trivialScale e).embed 3 u) =
      (trivialScale e).embed 3
        (hessianEnd P π hβ u - extendedHessianEnd isConnection_trivial u) := by
  have h := fderiv_add_twoGradient_of_values hF (hG q) (η := fun _ => π)
    (η' := fun _ => (0 : P.Element)) (fun b _ => gradient_eq_twoGradient_zero hGT b) hl hr (k := 3)
    (by norm_num) (φ := fun y => m.highField (T, (q, y)))
    (m.isTimeMap_highField.contDiff.continuous.comp (by fun_prop))
    (m.highField_embed T q) (m.highGauge_embed T) hβ u
  rw [frameFields_formField_of_eq hev.self_of_nhds] at h
  rw [h, movingPathTerm_eq_of_rest P P F hF _ _ hev rfl hβ, LinearMap.sub_apply,
    neg_sub]

omit [ConnectedSpace M] in
/-- The forms of that derivative. -/
theorem orderForms_highField_early {T : ℝ} (hd : driftTerm e F T = 0)
    (x v : Completion (PairFields e)) :
    orderForms e (n := 3) (by norm_num) (fderiv ℝ (fun y => m.highField (T, (q, y))) x v) =
      fderiv ℝ (fun y => m.highField (T, (q, y))) x v := by
  have hc : Differentiable ℝ fun y => m.highField (T, (q, y)) :=
    (m.isTimeMap_highField.contDiff.comp ((contDiff_prodMk_right T).comp
      (contDiff_prodMk_right q))).differentiable (by simp)
  have h := apply_fderiv_of_eq_sub hc (fun y => orderForms_movingField (hF := hF) (hG := hG q)
    (n := 3) (by norm_num) hc.continuous (m.highField_embed T q) (L := 0) (fun u => by
      rw [_root_.zero_apply, show mulField (driftTerm e F T)
        (contMDiff_slice (isSmoothFamily_multipliers F hF).1 T) u = 0 from
          FrameFields.ext' (funext fun z => by simp [hd]), map_zero]) y) x v
  rwa [_root_.zero_apply, sub_zero] at h

/-- The term of the row of the early end in order zero. -/
theorem inclusion_pow_earlyTerm {T : ℝ} (hev : ∀ᶠ s in 𝓝 T, F s = e)
    (hGT : G q T = P.gradient π) (hl : ∀ t, t ≤ -R → F t = F (-R))
    (hr : ∀ t, R ≤ t → F t = F R) {Bc : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hBc : ∀ u : PairFields e, Bc u = ((extendedHessianEnd isConnection_trivial u -
      shiftedHessianEnd P π hα (2 * r) 0 u : PairFields e) : Completion (PairFields e)))
    (x : Completion (PairFields e)) :
    ((trivialScale e).inclusion ^ 3) (((trivialScale e).shiftConst + 2 * r) • x -
        (2 * r) • orderForms e (n := 3) (by norm_num) x +
        m.highGauge T ((trivialScale e).embed 3 (formField e α hα)) x +
      orderForms e (n := 3) (by norm_num) (fderiv ℝ (fun y => m.highField (T, (q, y)))
        ((trivialScale e).embed 3 (formField e α hα)) x)) =
      (trivialScale e).shiftConst • ((trivialScale e).inclusion ^ 3) x -
        Bc (((trivialScale e).inclusion ^ 3) x) := by
  have hd : driftTerm e F T = 0 :=
    driftTerm_eq_zero F (hev.mono fun s hs => hs.trans hev.self_of_nhds.symm)
  rw [orderForms_highField_early hd]
  refine inclusion_pow_apply_eq (trivialScale e)
    (L := ((trivialScale e).shiftConst + 2 * r) • ContinuousLinearMap.id ℝ _ -
      (2 * r) • orderForms e (n := 3) (by norm_num) +
      m.highGauge T ((trivialScale e).embed 3 (formField e α hα)) +
      fderiv ℝ (fun y => m.highField (T, (q, y))) ((trivialScale e).embed 3 (formField e α hα)))
    (L₀ := (trivialScale e).shiftConst • ContinuousLinearMap.id ℝ _ - Bc)
    (K := fun u => (trivialScale e).shiftConst • u -
      (extendedHessianEnd isConnection_trivial u - shiftedHessianEnd P π hα (2 * r) 0 u))
    (fun u => ?_) (fun u => ?_) x
  · simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply,
      ContinuousLinearMap.id_apply, orderForms_embed]
    rw [add_assoc, add_comm (m.highGauge T _ _), highField_early hev hGT hl hr hα u]
    simp only [shiftedHessianEnd, functionEnd, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, Module.End.one_apply, map_add, map_sub, map_smul]
    module
  · rw [_root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.id_apply, hBc,
      ← Completion.coe_smul, ← Completion.coe_sub]

/-- **The row of the early end is bijective** at a reading of a path from `α` where the data rest
early and the shifted Hessian at `α` is injective. -/
theorem bijective_earlyRow (hFe : ∀ t, t ≤ -R → F t = e)
    (hr : ∀ t, R ≤ t → F t = F R) (hGe : ∀ t, t < -R → G q t = P.gradient π)
    (hαn : IsNondegenerate P π α)
    (hinj : Function.Injective (shiftedHessianEnd P π hα (2 * r) 0))
    (h : IsEndPath e α b C) (hb : IsConnection b) (hw : m.Reads C h.1 w) :
    ∃ D₂ : Completion (PairFields e) →L[ℝ] Completion (PairFields e), Function.Bijective D₂ ∧
      ∀ x p, (fderiv ℝ m.map (q, w) (0, (x, p))).2 = D₂ x := by
  have hl : ∀ t, t ≤ -R → F t = F (-R) := fun t ht => (hFe t ht).trans (hFe _ le_rfl).symm
  have hlt : -(R + 1) < -R := by linarith
  have hev : ∀ᶠ s in 𝓝 (-(R + 1)), F s = e :=
    (eventually_lt_nhds hlt).mono fun s hs => hFe s hs.le
  have hx : w.1 = (trivialScale e).embed 3 (formField e α hα) := hw.fst_eq h hα hb
  have hcd : Differentiable ℝ fun z : X × Completion (PairFields e) =>
      m.highField (-(R + 1), z) :=
    (m.isTimeMap_highField.contDiff.comp (contDiff_prodMk_right _)).differentiable (by simp)
  let K : Completion (PairFields e) →L[ℝ] Completion (PairFields e) :=
    ((trivialScale e).shiftConst + 2 * r) • ContinuousLinearMap.id ℝ _ -
      (2 * r) • orderForms e (n := 3) (by norm_num) +
      m.highGauge (-(R + 1)) ((trivialScale e).embed 3 (formField e α hα)) +
      (orderForms e (n := 3) (by norm_num)).comp
        (fderiv ℝ (fun y => m.highField (-(R + 1), (q, y)))
          ((trivialScale e).embed 3 (formField e α hα)))
  let D₂ := ((ContinuousLinearEquiv.refl ℝ (Completion (PairFields e)) :
    Completion (PairFields e) →L[ℝ] Completion (PairFields e)) + (trivialScale e).inclusion ∘L K)
  refine ⟨D₂, SpectralFlow.CompactResolvent.bijective_add_of_isCompactOperator _
    ((trivialScale e).isCompactOperator_inclusion.comp_clm K) ?_, fun x p => ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun x hx0 =>
      (trivialScale e).injective_inclusion_pow 3 ?_
    rw [map_zero]
    refine VelocityModel.eq_zero_of_startRow isConnection_trivial hαn hinj fun Bc hBc => ?_
    rw [← inclusion_pow_earlyTerm (m := m) hev (hGe _ hlt) hl hr hBc x]
    show ((trivialScale e).inclusion ^ 3) x +
      (trivialScale e).inclusion (((trivialScale e).inclusion ^ 3) (K x)) = 0
    rw [show (trivialScale e).inclusion (((trivialScale e).inclusion ^ 3) (K x)) =
      ((trivialScale e).inclusion ^ 3) ((trivialScale e).inclusion (K x)) from
      congrArg (fun L : _ →L[ℝ] _ => L (K x))
        (Commute.self_pow (trivialScale e).inclusion 3).eq, ← map_add,
      show x + (trivialScale e).inclusion (K x) = 0 from hx0, map_zero]
  · have hfd : ∀ v, fderiv ℝ (fun z : X × Completion (PairFields e) =>
        orderForms e (n := 3) (by norm_num) (m.highField (-(R + 1), z)) -
          (trivialScale e).embed 3 (functionEnd (extendedHessianEnd isConnection_trivial
            (formField e α hα) + bracketMap (formField e α hα) (formField e α hα))))
        (q, w.1) ((0 : X), v) = orderForms e (n := 3) (by norm_num)
          (fderiv ℝ (fun y => m.highField (-(R + 1), (q, y))) w.1 v) := fun v => by
      rw [fderiv_sub_const, show fderiv ℝ (fun z : X × Completion (PairFields e) =>
          orderForms e (n := 3) (by norm_num) (m.highField (-(R + 1), z))) (q, w.1) = _ from
        ((orderForms e (n := 3) (by norm_num)).hasFDerivAt.comp _
          (hcd (q, w.1)).hasFDerivAt).fderiv,
        show fderiv ℝ (fun y => m.highField (-(R + 1), (q, y))) w.1 = _ from
          ((hcd (q, w.1)).hasFDerivAt.comp w.1 (hasFDerivAt_prodMk_right q w.1)).fderiv]
      rfl
    rw [m.fderiv_map_snd, hfd, hx]
    rfl

include hl hr hη hw hB hm hp hGm hGp in
/-- **The derivative at a reading is Fredholm** once both ends in order zero have end operators and
the row of the early end is bijective. -/
theorem isFredholm_fderiv (hR : 0 ≤ R) (hr0 : 0 < r)
    {D₂ : Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hD₂ : Function.Bijective D₂)
    (hsnd : ∀ x p, (fderiv ℝ m.map (q, w) (0, (x, p))).2 = D₂ x) :
    ((fderiv ℝ m.map (q, w)).comp (ContinuousLinearMap.inr ℝ X
      (Completion (PairFields e) × velocityPairs e F m.primitive))).IsFredholm := by
  have : CompleteSpace (velocityPairs e F m.primitive) :=
    completeSpace_velocityPairs hF m.primitive
  refine (exists_rowTerms m.isTimeMap_forcing q
    (BoundedContinuousFunction.const ℝ w.1 + pairPrimitive e F m.primitive w.2)
    (pairVelocity e F m.primitive w.2)).elim fun N h => h.elim fun K hNK => ?_
  refine isFredholm_of_triangular (D₂ := D₂) (D₁ := pairRhs e F m.primitive +
      mulOp N ∘L pairVelocity e F m.primitive + mulOp K ∘L pairPrimitive e F m.primitive)
    (fun p => ?_) (fun x p => hsnd x p)
    (isFredholm_pathRow hl hr hη hw hB hm hp hGm hGp hR hr0 hNK.1 K) hD₂
  exact Prod.ext (m.fderiv_map_fst_zero q w p hNK.1 hNK.2) ((hsnd 0 p).trans (map_zero D₂))

end Reads

/-- **The derivative at a reading is Fredholm where both ends rest at one critical pair**: the
frames and the perturbation are the first ones on both rays and the shifted Hessians at the
non-degenerate ends have no kernel. -/
theorem Reads.isFredholm_fderiv_of_injective {e' : OrientedFrame o}
    {P' : PerturbationFamily e'} {η : ℝ → P.Element} {η' : ℝ → P'.Element} {q : X}
    {A : ℝ → Form M} {β : Form M} {m : MovingVelocityModel e F hF G hG hα r R}
    {w : Completion (PairFields e) × velocityPairs e F m.primitive} (hR : 0 ≤ R) (hr0 : 0 < r)
    (hFe : ∀ t, R ≤ |t| → F t = e)
    (hη : ∀ t b, IsConnection b → G q t b = P.gradient (η t) b + matForm (cofactorField e' e)
      (P'.gradient (η' t) (matForm (e.transition e') b)))
    (hηs : ∀ j, IsBddSmooth j η) (hη's : ∀ j, IsBddSmooth j η')
    (hπ : ∀ t, R < |t| → η t = π) (hπ' : ∀ t, R < |t| → η' t = 0)
    (hGe : ∀ t, t < -R → G q t = P.gradient π) (hβ : IsConnection β)
    (hαn : IsNondegenerate P π α) (hβn : IsNondegenerate P π β)
    (h : IsEndPath e α β A) (hC : IsEndPath e α β (densityComponents e F A))
    (h₂ : Function.Injective (shiftedHessianEnd P π hα (2 * r) 0))
    (hinjm : Function.Injective (shiftedHessianEnd P π hα r (-r)))
    (hinjp : Function.Injective (shiftedHessianEnd P π hβ (-r) r))
    (hw : m.Reads (densityComponents e F A) hC.1 w) :
    ((fderiv ℝ m.map (q, w)).comp (ContinuousLinearMap.inr ℝ X
      (Completion (PairFields e) × velocityPairs e F m.primitive))).IsFredholm := by
  have hlr := constant_rays hR hFe
  refine (exists_movingPath_of_ends P P' F hF η η' hR hFe hηs hη's hπ hπ' hα hβ h.1 h.2.1 h.2.2.1
    h.2.2.2).elim fun B hB' => hB'.elim fun C₀ hC₀ => hC₀.elim fun κ hκ => ?_
  have hm' := exists_isEndOperator_shiftedRest e (F := F) (t := -R)
    (hFe _ (by rw [abs_neg, abs_of_nonneg hR])) hα hαn (s := -r) (by simpa using hinjm)
  rw [neg_neg] at hm'
  have hrow := bijective_earlyRow
    (fun t ht => hFe t (by rw [abs_of_nonpos (by linarith)]; linarith)) hlr.2 hGe hαn h₂ hC hβ hw
  refine hm'.elim fun Gm hGm => (exists_isEndOperator_shiftedRest e (F := F) (t := R)
    (hFe _ (le_abs_self R)) hβ hβn (s := r) hinjp).elim fun Gp hGp => hrow.elim fun D₂ hD₂ => ?_
  exact isFredholm_fderiv hlr.1 hlr.2 hη hw hκ.2.1 hκ.2.2.2.2.1 hκ.2.2.2.2.2 hGm hGp hR hr0 hD₂.1
    hD₂.2

end MovingVelocityModel

end FarTopology.InstantonClosed

end
