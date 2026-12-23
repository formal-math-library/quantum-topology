/-
The gradients of interpolating data as smooth maps of the time and an order.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.FrameOrders
import Canon.InstantonFloer.Closed.Proofs.Cylinder.SectionTransfer
import Canon.InstantonFloer.Closed.Proofs.Generic.GradientMap
import Canon.InstantonFloer.Closed.Proofs.Generic.Linearise
import Canon.InstantonFloer.Closed.Proofs.Gluing.EndPathPiece
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingFieldMap
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingSliceFields
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.CoefficientSmooth
import Canon.Lemmas.TopologicalTheories.InstantonFloer.VelocityEquation

/-!
# The gradients of interpolating data

In the components of the first frame the gradient of interpolating data at the time `t` is the
gradient of a moving perturbation of the first space and the moved gradient of a moving multiple
of the second perturbation.  Both perturbations are bounded smooth paths, so on every order from
the second the gradients are a smooth map of the time and the field whose derivatives are bounded
on balls uniformly in the time, constant after the time `1` and before the time `0`.  With them
the field of the moving equation is that of interpolating data.

## Main results

* `FarTopology.InstantonClosed.exists_bound_iteratedFDeriv_along`: maps along a bounded path.
* `FarTopology.InstantonClosed.exists_gradientMaps`: the gradients.
* `FarTopology.InstantonClosed.exists_homotopyFieldMap`: the field of interpolating data.
-/

open Set Filter Topology Module UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open FarTopology.InstantonClosed.Cylinder
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

section Calculus

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- A smooth map with derivatives bounded on bounded sets, along a bounded smooth path, has
derivatives bounded on balls uniformly in the time. -/
theorem exists_bound_iteratedFDeriv_along {Φ : X × Y → Z} (hΦ : ContDiff ℝ ∞ Φ)
    (hb : ∀ (k : ℕ) (R : ℝ), ∃ C, ∀ p, ‖p‖ ≤ R → ‖iteratedFDeriv ℝ k Φ p‖ ≤ C) {c : ℝ → X}
    (hc : ∀ j, IsBddSmooth j c) :
    ContDiff ℝ ∞ (fun p : ℝ × Y => Φ (c p.1, p.2)) ∧
      ∀ (k : ℕ) (R : ℝ), ∃ C, ∀ t y, ‖y‖ ≤ R →
        ‖iteratedFDeriv ℝ k (fun p : ℝ × Y => Φ (c p.1, p.2)) (t, y)‖ ≤ C := by
  have hcs := contDiff_of_forall_isBddSmooth hc
  have hc1 : ContDiff ℝ ∞ fun p : ℝ × Y => c p.1 := hcs.comp contDiff_fst
  refine ⟨hΦ.comp (hc1.prodMk contDiff_snd), fun k R => ?_⟩
  choose K hK using fun i => (forall_isBddSmooth_iteratedDeriv hc i 0).exists_bound
  choose C hC using fun i => hb i (max (K 0) R)
  have hCn : ∀ i ∈ Finset.range (k + 1), |C i| ≤ ∑ i ∈ Finset.range (k + 1), |C i| := fun i hi =>
    Finset.single_le_sum (fun j _ => abs_nonneg (C j)) hi
  have hKn : ∀ i ∈ Finset.range (k + 1), |K i| ≤ ∑ i ∈ Finset.range (k + 1), |K i| := fun i hi =>
    Finset.single_le_sum (fun j _ => abs_nonneg (K j)) hi
  refine ⟨k.factorial * (∑ i ∈ Finset.range (k + 1), |C i|) *
    (1 + ∑ i ∈ Finset.range (k + 1), |K i|) ^ k, fun t y hy => ?_⟩
  refine norm_iteratedFDeriv_comp_le (N := ∞) hΦ (hc1.prodMk contDiff_snd)
    (WithTop.coe_le_coe.2 le_top) (t, y) (fun i hi => ?_) fun i h1 hi => ?_
  · refine ((hC i _ (norm_prod_le_iff.2 ⟨le_max_of_le_left ?_, le_max_of_le_right hy⟩)).trans
      (le_abs_self _)).trans (hCn i (Finset.mem_range.2 (by omega)))
    simpa using hK 0 t
  have hD1 : (1 : ℝ) ≤ 1 + ∑ i ∈ Finset.range (k + 1), |K i| :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => abs_nonneg _)
  refine le_trans ?_ (le_self_pow₀ hD1 (by omega))
  rw [iteratedFDeriv_prodMk hc1.contDiffAt contDiff_snd.contDiffAt (WithTop.coe_le_coe.2 le_top),
    ContinuousMultilinearMap.opNorm_prod]
  refine max_le ?_ ?_
  · show ‖iteratedFDeriv ℝ i (c ∘ ContinuousLinearMap.fst ℝ ℝ Y) (t, y)‖ ≤ _
    rw [ContinuousLinearMap.iteratedFDeriv_comp_right _ hcs (t, y) (i := i)
      (WithTop.coe_le_coe.2 le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _)
      fun _ _ => ContinuousLinearMap.norm_fst_le _ _ _)).trans ?_
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact ((hK i _).trans (le_abs_self _)).trans ((hKn i (Finset.mem_range.2 (by omega))).trans
      (le_add_of_nonneg_left zero_le_one))
  · show ‖iteratedFDeriv ℝ i (ContinuousLinearMap.snd ℝ ℝ Y) (t, y)‖ ≤ _
    rcases Nat.eq_or_lt_of_le h1 with rfl | h2
    · rw [norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]
      exact (ContinuousLinearMap.norm_snd_le ℝ ℝ Y).trans hD1
    · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      rw [← norm_iteratedFDeriv_fderiv,
        show fderiv ℝ ⇑(ContinuousLinearMap.snd ℝ ℝ Y) = fun _ => ContinuousLinearMap.snd ℝ ℝ Y from
          funext fun _ => ContinuousLinearMap.fderiv _,
        iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]
      linarith

/-- Two maps along bounded paths, the second conjugated by linear maps: smooth, with derivatives
bounded on balls uniformly in the time, and the derivative in the field. -/
theorem exists_bound_sum_along {X' Y' Z' : Type*} [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [NormedAddCommGroup Z'] [NormedSpace ℝ Z']
    {G : X × Y → Z} (hG : ContDiff ℝ ∞ G)
    (hGb : ∀ (k : ℕ) (R : ℝ), ∃ C, ∀ p, ‖p‖ ≤ R → ‖iteratedFDeriv ℝ k G p‖ ≤ C)
    {G' : X' × Y' → Z'} (hG' : ContDiff ℝ ∞ G')
    (hG'b : ∀ (k : ℕ) (R : ℝ), ∃ C, ∀ p, ‖p‖ ≤ R → ‖iteratedFDeriv ℝ k G' p‖ ≤ C)
    {c : ℝ → X} (hc : ∀ j, IsBddSmooth j c) {c' : ℝ → X'} (hc' : ∀ j, IsBddSmooth j c')
    (U : Y →L[ℝ] Y') (V : Z' →L[ℝ] Z) :
    ∃ Ψ : ℝ → Y → Z, (∀ t x, Ψ t x = G (c t, x) + V (G' (c' t, U x))) ∧
      ContDiff ℝ ∞ (Function.uncurry Ψ) ∧
      (∀ (k : ℕ) (R : ℝ), ∃ C, ∀ t x, ‖x‖ ≤ R →
        ‖iteratedFDeriv ℝ k (Function.uncurry Ψ) (t, x)‖ ≤ C) ∧
      ∀ t x v, fderiv ℝ (Ψ t) x v =
        fderiv ℝ G (c t, x) (0, v) + V (fderiv ℝ G' (c' t, U x) (0, U v)) := by
  set I := (ContinuousLinearMap.fst ℝ X' Y).prod (U.comp (ContinuousLinearMap.snd ℝ X' Y))
  have hG'' : ContDiff ℝ ∞ fun p => V (G' (I p)) := V.contDiff.comp (hG'.comp I.contDiff)
  have hG''b : ∀ (k : ℕ) (R : ℝ), ∃ C, ∀ p, ‖p‖ ≤ R →
      ‖iteratedFDeriv ℝ k (fun p => V (G' (I p))) p‖ ≤ C := fun k R => by
    obtain ⟨C, hC⟩ := hG'b k (‖I‖ * R)
    refine ⟨‖V‖ * (|C| * ‖I‖ ^ k), fun p hp => ?_⟩
    show ‖iteratedFDeriv ℝ k (V ∘ fun p => G' (I p)) p‖ ≤ _
    refine (V.norm_iteratedFDeriv_comp_left (hG'.comp I.contDiff).contDiffAt
      (WithTop.coe_le_coe.2 le_top)).trans (mul_le_mul_of_nonneg_left ?_ V.opNorm_nonneg)
    show ‖iteratedFDeriv ℝ k (G' ∘ I) p‖ ≤ _
    rw [I.iteratedFDeriv_comp_right hG' p (i := k) (WithTop.coe_le_coe.2 le_top)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (((hC _ ((I.le_opNorm p).trans
      (mul_le_mul_of_nonneg_left hp I.opNorm_nonneg)))).trans (le_abs_self C)) (by positivity)
  obtain ⟨h1c, h1b⟩ := exists_bound_iteratedFDeriv_along hG hGb hc
  obtain ⟨h2c, h2b⟩ := exists_bound_iteratedFDeriv_along hG'' hG''b hc'
  refine ⟨fun t x => G (c t, x) + V (G' (c' t, U x)), fun _ _ => rfl, h1c.add h2c,
    fun k R => ?_, fun t x v => ?_⟩
  · obtain ⟨C, hC⟩ := h1b k R
    obtain ⟨D, hD⟩ := h2b k R
    refine ⟨C + D, fun t x hx => ?_⟩
    show ‖iteratedFDeriv ℝ k ((fun p : ℝ × Y => G (c p.1, p.2)) +
      fun p => V (G' (I (c' p.1, p.2)))) (t, x)‖ ≤ _
    rw [iteratedFDeriv_add_apply (h1c.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
      (h2c.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))]
    exact (norm_add_le _ _).trans (add_le_add (hC t x hx) (hD t x hx))
  · have h1 : HasFDerivAt (fun y => G (c t, y))
        ((fderiv ℝ G (c t, x)).comp (ContinuousLinearMap.inr ℝ X Y)) x :=
      (hG.differentiable (by simp) _).hasFDerivAt.comp x (hasFDerivAt_prodMk_right (c t) x)
    have h2 : HasFDerivAt (fun y => V (G' (c' t, U y))) (V.comp ((fderiv ℝ G' (c' t, U x)).comp
        ((ContinuousLinearMap.inr ℝ X' Y').comp U))) x :=
      V.hasFDerivAt.comp x ((hG'.differentiable (by simp) _).hasFDerivAt.comp x
        ((hasFDerivAt_prodMk_right (c' t) _).comp x U.hasFDerivAt))
    rw [(h1.fun_add h2).fderiv]
    rfl

/-- The members of a jointly smooth family and their derivatives. -/
theorem differentiable_of_uncurry {Ψ : ℝ → Y → Z} (hΨ : ContDiff ℝ ∞ (Function.uncurry Ψ)) :
    (∀ t, Differentiable ℝ (Ψ t)) ∧
      Continuous (Function.uncurry fun t => fderiv ℝ (Ψ t)) := by
  have hd : ∀ t x, HasFDerivAt (Ψ t)
      ((fderiv ℝ (Function.uncurry Ψ) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ Y)) x :=
    fun t x => (hΨ.differentiable (by simp) (t, x)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right t x)
  refine ⟨fun t x => (hd t x).differentiableAt, ?_⟩
  show Continuous fun p : ℝ × Y => fderiv ℝ (Ψ p.1) p.2
  simp only [fun t x => (hd t x).fderiv]
  exact (hΨ.continuous_fderiv (by simp)).clm_comp continuous_const

/-- The Lipschitz constants of a family with derivatives bounded on balls. -/
theorem exists_lipschitz_of_bound_uncurry {Ψ : ℝ → Y → Z}
    (hΨ : ContDiff ℝ ∞ (Function.uncurry Ψ))
    (hb : ∀ (k : ℕ) (R : ℝ), ∃ C, ∀ t y, ‖y‖ ≤ R →
      ‖iteratedFDeriv ℝ k (Function.uncurry Ψ) (t, y)‖ ≤ C) (r : ℝ) :
    ∃ k, ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖Ψ t x - Ψ t y‖ ≤ k * ‖x - y‖ ∧
      ‖fderiv ℝ (Ψ t) x - fderiv ℝ (Ψ t) y‖ ≤ k * ‖x - y‖ := by
  obtain ⟨C, hC⟩ := hb 1 r
  obtain ⟨D, hD⟩ := hb 2 r
  refine ⟨max C D, fun t x y hx hy => ?_⟩
  set U := Function.uncurry Ψ
  have hd : ∀ z, HasFDerivAt (Ψ t) ((fderiv ℝ U (t, z)).comp (ContinuousLinearMap.inr ℝ ℝ Y)) z :=
    fun z => ((hΨ.differentiable (by simp) (t, z)).hasFDerivAt).comp z
      (hasFDerivAt_prodMk_right t z)
  have hU : ContDiff ℝ ∞ (fderiv ℝ U) := hΨ.fderiv_right (by simp)
  have h1 : ∀ z ∈ Metric.closedBall (0 : Y) r,
      ‖fderiv ℝ U (t, z)‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ U) (t, z)‖ ≤ D := fun z hz => by
    rw [← norm_iteratedFDeriv_one, ← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact ⟨hC t z (mem_closedBall_zero_iff.1 hz), hD t z (mem_closedBall_zero_iff.1 hz)⟩
  have hin : ∀ (T : ℝ × Y →L[ℝ] Z), ‖T.comp (ContinuousLinearMap.inr ℝ ℝ Y)‖ ≤ ‖T‖ := fun T =>
    (T.opNorm_comp_le _).trans
      (mul_le_of_le_one_right T.opNorm_nonneg (ContinuousLinearMap.norm_inr_le_one ℝ ℝ Y))
  have hmem : ∀ {z : Y}, ‖z‖ ≤ r → z ∈ Metric.closedBall (0 : Y) r := fun h =>
    mem_closedBall_zero_iff.2 h
  constructor
  · exact (convex_closedBall (0 : Y) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ => (hd z).hasFDerivWithinAt)
      (fun z hz => (hin _).trans ((h1 z hz).1.trans (le_max_left _ _))) (hmem hy) (hmem hx)
  · rw [(hd x).fderiv, (hd y).fderiv, ← ContinuousLinearMap.sub_comp]
    refine (hin _).trans ?_
    exact (convex_closedBall (0 : Y) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun z => fderiv ℝ U (t, z))
      (fun z _ => ((hU.differentiable (by simp) (t, z)).hasFDerivAt.comp z
        (hasFDerivAt_prodMk_right t z)).hasFDerivWithinAt)
      (fun z hz => ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right
        (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ ℝ Y))).trans
          ((h1 z hz).2.trans (le_max_right _ _))) (hmem hy) (hmem hx)

end Calculus

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

omit [ConnectedSpace M] in
/-- A smooth field of matrices moves the forms of a field, between the orders of two frames. -/
theorem exists_matFormMap (e f : OrientedFrame o) {n : ℕ} (hn : 2 ≤ n)
    {T : M → Matrix (Fin 3) (Fin 3) ℝ} (hT : ∀ a b, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => T x a b) :
    ∃ U : Completion (PairFields e) →L[ℝ] Completion (PairFields f),
      ∀ (u : PairFields e) (h : IsConnection (matForm T (toPair u).2)),
        U ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n u) =
          (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
            (formField f (matForm T (toPair u).2) h) := by
  obtain ⟨U₀, hU₀, -⟩ := exists_orderCongr e f n
  have hZ : ContMDiff (𝓡 3) 𝓘(ℝ, imaginaryValues →L[ℝ] imaginaryValues) ∞ fun x =>
      pairMultiplier ((0 : ℝ), fun a b => rootDensity e f x * T x a b) :=
    pairMultiplier.contMDiff.comp (contMDiff_const.prodMk_space (contMDiff_pi_space.2 fun a =>
      contMDiff_pi_space.2 fun b => (contMDiff_rootDensity e f).mul (hT a b)))
  refine ⟨(U₀.symm : Completion (PairFields e) →L[ℝ] Completion (PairFields f)).comp
    (SolvableOperator.scaleMap ((isJetBounded_mulField (e := e) _ hZ).isScaleBounded
      isConnection_trivial hn)), fun u h => ?_⟩
  rw [ContinuousLinearMap.comp_apply, SolvableOperator.scaleMap_embed,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_eq, hU₀]
  refine congrArg _ (FrameFields.ext' (funext fun x => Subtype.ext (PiLp.ext fun k => ?_)))
  refine Fin.cases ?_ (fun a => ?_) k
  · have h2 : (formField f (matForm T (toPair u).2) h x).1 0 = (0 : Quaternion ℝ) :=
      congrFun (congrArg Prod.fst (toPair_formField (e := f) h)) x
    simp [h2]
  · have h2 : (formField f (matForm T (toPair u).2) h x).1 a.succ = matForm T (toPair u).2 a x :=
      congrFun (congrFun (congrArg Prod.snd (toPair_formField (e := f) h)) a) x
    simp only [mulField_apply, coe_pairMultiplier, Fin.cons_succ, frameFields_apply,
      Submodule.coe_smul, PiLp.smul_apply, h2, matForm, Finset.smul_sum, smul_smul]
    rfl

omit [ConnectedSpace M] in
/-- The linearised equation of a path of frames and gradients on an order, from the derivative of
the gradients and that of the field. -/
theorem exists_linearised_term (F : ℝ → OrientedFrame o)
    (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b) {G : ℝ → Form M → Form M}
    (t : ℝ) {n : ℕ} {Ψ Φ : Completion (PairFields e) → Completion (PairFields e)}
    {Λ : Completion (PairFields e) →L[ℝ] Completion (PairFields e) →L[ℝ] Completion (PairFields e)}
    (hΨ : ∀ u v : PairFields e, ∃ (W : Form M) (hW : IsConnection W),
      (∀ a x, HasDerivAt (fun s : ℝ => G t ((toPair u).2 + s • (toPair v).2) a x) (W a x) 0) ∧
      fderiv ℝ Ψ ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n u)
          ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n v) =
        (solvableOperator_extendedHessianEnd isConnection_trivial).embed n (formField e W hW))
    (hΦ : ∀ (b : Form M) (hb : IsConnection b) (v w : PairFields e),
      fderiv ℝ Ψ
          ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n
            (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.2.1 t)
              (formField e b hb)))
          ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n
            (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.2.1 t) v)) =
        (solvableOperator_extendedHessianEnd isConnection_trivial).embed n w →
      fderiv ℝ Φ
            ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n (formField e b hb))
            ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n v) +
          Λ ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n (formField e b hb))
            ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n v) =
        (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
          (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).1 t) v +
            mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.1 t)
              (bracketMap (formField e b hb) v) +
            mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.2.2 t) w))
    {A : Form M} (hA : IsConnection A) (w : PairFields (F t)) :
    ∃ X : PairFields e,
      fderiv ℝ Φ ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n
            (frameFields e (F t) (formField (F t) A hA)))
          ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n
            (frameFields e (F t) w)) +
        Λ ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n
            (frameFields e (F t) (formField (F t) A hA)))
          ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n
            (frameFields e (F t) w)) =
        (solvableOperator_extendedHessianEnd isConnection_trivial).embed n X ∧
      toPair (frameHessian e (F t) (frameFields e (F t) w) + X) =
        ((fun x => deriv (fun s => rootDensity e (F s) x) t • (toPair w).1 x +
            rootDensity e (F t) x • (pathOperatorAt e F G t A (toPair w)).1 x),
          fun a x => deriv (fun s => rootDensity e (F s) x) t • (toPair w).2 a x +
            rootDensity e (F t) x • (pathOperatorAt e F G t A (toPair w)).2 a x) := by
  obtain ⟨W, hW, hWd, hWv⟩ := hΨ
    (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.2.1 t)
      (formField e _ (isConnection_rootDensity_smul (e := e) (F t) hA)))
    (mulField _ (contMDiff_slice (isSmoothFamily_multipliers F hF).2.2.1 t)
      (frameFields e (F t) w))
  refine ⟨_, by
    rw [frameFields_formField (F t) hA]
    exact hΦ _ _ _ (formField e W hW) hWv, ?_⟩
  rw [← frameFields_formField (F t) hA]
  refine toPair_frameHessian_add_linearTerm F hF t hA w hW fun a x => ?_
  have h := hWd a x
  rw [← frameFields_formField (F t) hA, toPair_intoGradient F hF t (formField (F t) A hA),
    toPair_intoGradient F hF t w, toPair_formField] at h
  simp only [matForm_add, matForm_smul]
  exact h

variable {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π')

omit [CompactSpace M] [T2Space M] [ConnectedSpace M] in
/-- The gradient of interpolating data through two moving perturbations. -/
theorem baseGradient_eq (t : ℝ) {A : Form M} (hA : IsConnection A) :
    H.baseGradient t A =
      P.gradient ((1 - Real.smoothTransition t) • π + coeffElement H t) A +
        matForm (cofactorField e' e)
          (P'.gradient (Real.smoothTransition t • π') (matForm (e.transition e') A)) := by
  rw [gradient_add_element P _ _ hA, gradient_smul_element P _ π hA,
    gradient_smul_element P' _ π' (isConnection_matForm e e' hA), matForm_smul,
    baseGradient_eq_cofactor, add_right_comm]

omit [T2Space M] [ConnectedSpace M] in
/-- The derivative of the gradient of interpolating data along a line. -/
theorem hasDerivAt_baseGradient_line (t : ℝ) {A b : Form M} (hA : IsConnection A)
    (hb : IsConnection b) (a : Fin 3) (x : M) :
    HasDerivAt (fun s : ℝ => H.baseGradient t (A + s • b) a x)
      ((P.gradientDeriv ((1 - Real.smoothTransition t) • π + coeffElement H t) A b +
        matForm (cofactorField e' e) (P'.gradientDeriv (Real.smoothTransition t • π')
          (matForm (e.transition e') A) (matForm (e.transition e') b))) a x) 0 := by
  have hC : ∀ {B c : Form M}, IsConnection B → IsConnection c →
      IsSmoothPath (fun r : ℝ => B + r • c) := fun {B c} hB hc i =>
    ((hB i).1.comp contMDiff_snd).add (contMDiff_fst.smul ((hc i).1.comp contMDiff_snd))
  have hv : ∀ (B c : Form M), formVelocity (fun r : ℝ => B + r • c) 0 = c := fun B c => by
    funext i y
    exact ((((hasDerivAt_id (0 : ℝ)).smul_const (c i y)).const_add
      (B i y)).congr_deriv (one_smul _ _)).deriv
  have hA' := isConnection_matForm e e' hA
  have hb' := isConnection_matForm e e' hb
  have h1 := hasDerivAt_gradient_path (P := P)
    (π := (1 - Real.smoothTransition t) • π + coeffElement H t) (hC hA hb)
    (fun r => hA.add (hb.smul r)) 0 a x
  have h2 := fun c => hasDerivAt_gradient_path (P := P') (π := Real.smoothTransition t • π')
    (hC hA' hb') (fun r => hA'.add (hb'.smul r)) 0 c x
  simp only [hv, zero_smul, add_zero] at h1 h2
  refine ((h1.fun_add (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun c _ =>
    (h2 c).const_smul (cofactorField e' e x a c))).congr_of_eventuallyEq
      (.of_forall fun r => ?_))
  show H.baseGradient t (A + r • b) a x = _
  rw [baseGradient_eq H t (hA.add (hb.smul r)), matForm_add, matForm_smul]
  rfl

omit [ConnectedSpace M] in
/-- **The gradients of interpolating data as smooth maps of the time and an order.** -/
theorem exists_gradientMaps {n : ℕ} (hn : 2 ≤ n) :
    ∃ Ψ : ℝ → Completion (PairFields e) → Completion (PairFields e),
      ContDiff ℝ ∞ (Function.uncurry Ψ) ∧
      (∀ (k : ℕ) (R : ℝ), ∃ C, ∀ t x, ‖x‖ ≤ R →
        ‖iteratedFDeriv ℝ k (Function.uncurry Ψ) (t, x)‖ ≤ C) ∧
      (∀ t (u : PairFields e) (h : IsConnection (H.baseGradient t (toPair u).2)),
        Ψ t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n u) =
          (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
            (formField e (H.baseGradient t (toPair u).2) h)) ∧
      (∀ t (u v : PairFields e), ∃ (W : Form M) (hW : IsConnection W),
        (∀ a x, HasDerivAt
          (fun s : ℝ => H.baseGradient t ((toPair u).2 + s • (toPair v).2) a x) (W a x) 0) ∧
        fderiv ℝ (Ψ t) ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n u)
            ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n v) =
          (solvableOperator_extendedHessianEnd isConnection_trivial).embed n (formField e W hW)) ∧
      (∀ t, 1 ≤ t → Ψ t = Ψ 1) ∧ ∀ t, t ≤ 0 → Ψ t = Ψ 0 := by
  obtain ⟨G, hGc, hGb, hG0, hGd⟩ := exists_contDiff_gradientMap P
    (isConnection_trivial (M := M)) hn
  obtain ⟨G', hG'c, hG'b, hG'0, hG'd⟩ := exists_contDiff_gradientMap P'
    (isConnection_trivial (M := M)) hn
  obtain ⟨U, hU⟩ := exists_matFormMap e e' hn (contMDiff_transition e e')
  obtain ⟨V, hV⟩ := exists_matFormMap e' e hn (T := cofactorField e' e) fun a b => by
    simp only [cofactorField_apply]
    exact ((contMDiff_transition e' e _ _).mul (contMDiff_transition e' e _ _)).sub
      ((contMDiff_transition e' e _ _).mul (contMDiff_transition e' e _ _))
  have hs : ∀ j, IsBddSmooth j Real.smoothTransition :=
    isBddSmooth_of_eventually_const Real.smoothTransition.contDiff (p := 0) (q := 1)
      (fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith))
      (fun t ht => Real.smoothTransition.one_of_one_le ht.le)
  let c : ℝ → P.Element := fun t => (1 - Real.smoothTransition t) • π + coeffElement H t
  let c' : ℝ → P'.Element := fun t => Real.smoothTransition t • π'
  have hc' : ∀ j, IsBddSmooth j c' := fun j =>
    (hs j).map ((1 : ℝ →L[ℝ] ℝ).smulRight π')
  have hc : ∀ j, IsBddSmooth j c := fun j =>
    (((isBddSmooth_const (1 : ℝ) j).sub (hs j)).map ((1 : ℝ →L[ℝ] ℝ).smulRight π)).add
      (isBddSmooth_coeffElement H j)
  obtain ⟨Ψ, hv, hΨc, hΨb, hd⟩ := exists_bound_sum_along hGc hGb hG'c hG'b hc hc' U V
  refine ⟨Ψ, hΨc, hΨb, fun t u h => ?_, fun t u v => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have hu := (isSmoothPair_toPair u).2.2
    have hTu := isConnection_matForm e e' hu
    rw [hv, hG0, hU u hTu, hG'0,
      hV _ (isConnection_matForm_cofactor e' e
        (isSmoothPair_toPair (e := e') (formField e' _ _)).2.2), ← map_add]
    refine congrArg _ (toPair_injective ?_)
    simp only [map_add, toPair_formField, zero_add, Prod.mk_add_mk]
    rw [baseGradient_eq H t hu]
  · have hu := (isSmoothPair_toPair u).2.2
    have hv' := (isSmoothPair_toPair v).2.2
    have hTu := isConnection_matForm e e' hu
    have hTv := isConnection_matForm e e' hv'
    have hW : IsConnection (P.gradientDeriv (c t) (toPair u).2 (toPair v).2 +
        matForm (cofactorField e' e) (P'.gradientDeriv (c' t)
          (matForm (e.transition e') (toPair u).2) (matForm (e.transition e') (toPair v).2))) :=
      (isConnection_gradientDeriv P _ hu hv').add (isConnection_matForm_cofactor e' e
        (isConnection_gradientDeriv P' _ hTu hTv))
    refine ⟨_, hW, hasDerivAt_baseGradient_line H t hu hv', ?_⟩
    rw [hd, hGd, hU v hTv, hU u hTu, hG'd, hV _ (isConnection_matForm_cofactor e' e
      (isSmoothPair_toPair (e := e') _).2.2), ← map_add]
    refine congrArg _ (toPair_injective ?_)
    simp only [map_add, formField_gradient_zero, zero_add, gradientDerivEnd, toPair_liftPairMap,
      toPair_formField, Prod.mk_add_mk]
  · have hst : Real.smoothTransition t = Real.smoothTransition 1 := by
      rw [Real.smoothTransition.one_of_one_le ht, Real.smoothTransition.one_of_one_le le_rfl]
    have hco : ∀ s : ℝ, 1 ≤ s → coeffElement H s = 0 := fun s hs =>
      Set.EqOn.closure (f := coeffElement H) (g := fun _ => 0) (fun r (hr : r ∈ Ioi (1 : ℝ)) =>
        Subtype.ext (H.coeff_support r fun h => (not_le.2 hr) h.2))
        (isBddSmooth_coeffElement H 0).continuous continuous_const (by rw [closure_Ioi]; exact hs)
    funext x
    simp only [hv, c, c', hst, hco t ht, hco 1 le_rfl]
  · have hst : Real.smoothTransition t = Real.smoothTransition 0 := by
      rw [Real.smoothTransition.zero_of_nonpos ht, Real.smoothTransition.zero_of_nonpos le_rfl]
    have hco : ∀ s : ℝ, s ≤ 0 → coeffElement H s = 0 := fun s hs =>
      Set.EqOn.closure (f := coeffElement H) (g := fun _ => 0) (fun r (hr : r ∈ Iio (0 : ℝ)) =>
        Subtype.ext (H.coeff_support r fun h => (not_le.2 hr) h.1))
        (isBddSmooth_coeffElement H 0).continuous continuous_const (by rw [closure_Iio]; exact hs)
    funext x
    simp only [hv, c, c', hst, hco t ht, hco 0 le_rfl]

/-- **The field of interpolating data on an order**: the maps asked by the gluing, equal after the
time `1` and before the time `-1`, with the linearised operator. -/
theorem exists_homotopyFieldMap {n : ℕ} (hn : 2 ≤ n) :
    ∃ (Φ : ℝ → Completion (PairFields e) → Completion (PairFields e))
      (Λ : ℝ → Completion (PairFields e) →L[ℝ]
        Completion (PairFields e) →L[ℝ] Completion (PairFields e)),
      (∀ t, Differentiable ℝ (Φ t)) ∧ Continuous (Function.uncurry Φ) ∧
      Continuous (Function.uncurry fun t => fderiv ℝ (Φ t)) ∧ Continuous Λ ∧
      (∀ r, ∃ k, 0 ≤ k ∧ ∀ t x y, ‖x‖ ≤ r → ‖y‖ ≤ r →
        ‖Φ t x - Φ t y‖ ≤ k * ‖x - y‖ ∧ ‖fderiv ℝ (Φ t) x - fderiv ℝ (Φ t) y‖ ≤ k * ‖x - y‖ ∧
          ‖Λ t x - Λ t y‖ ≤ k * ‖x - y‖) ∧
      (∀ t u, Φ t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n u) =
        (solvableOperator_extendedHessianEnd isConnection_trivial).embed n
          (movingTerm e H.frame H.smooth_frame (fun s _ hb => isConnection_baseGradient H s hb)
            t u)) ∧
      (∀ t, 1 ≤ t → Φ t = Φ 1 ∧ Λ t = Λ 1) ∧ (∀ t, t ≤ -1 → Φ t = Φ (-1) ∧ Λ t = Λ (-1)) ∧
      ∀ t (A : Form M) (hA : IsConnection A) (w : PairFields (H.frame t)),
        ∃ X : PairFields e,
          fderiv ℝ (Φ t) ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n
                (frameFields e (H.frame t) (formField (H.frame t) A hA)))
              ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n
                (frameFields e (H.frame t) w)) +
            Λ t ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n
                (frameFields e (H.frame t) (formField (H.frame t) A hA)))
              ((solvableOperator_extendedHessianEnd isConnection_trivial).embed n
                (frameFields e (H.frame t) w)) =
            (solvableOperator_extendedHessianEnd isConnection_trivial).embed n X ∧
          toPair (frameHessian e (H.frame t) (frameFields e (H.frame t) w) + X) =
            ((fun x => deriv (fun s => rootDensity e (H.frame s) x) t • (toPair w).1 x +
                rootDensity e (H.frame t) x • (H.operatorAt t A (toPair w)).1 x),
              fun a x => deriv (fun s => rootDensity e (H.frame s) x) t • (toPair w).2 a x +
                rootDensity e (H.frame t) x • (H.operatorAt t A (toPair w)).2 a x) := by
  refine (exists_gradientMaps H hn).elim fun Ψ hΨ => ?_
  refine (exists_movingFieldMap H.frame H.smooth_frame
    (fun s _ hb => isConnection_baseGradient H s hb) hn (R := 1)
    (fun t ht => by rw [H.frame_left t (by linarith), H.frame_left (-1) (by norm_num)])
    (fun t ht => by rw [H.frame_right t ht, H.frame_right 1 le_rfl])
    (differentiable_of_uncurry hΨ.1).1 hΨ.1.continuous (differentiable_of_uncurry hΨ.1).2
    (exists_lipschitz_of_bound_uncurry hΨ.1 hΨ.2.1) fun t u => hΨ.2.2.1 t u _).elim
    fun Φ hΦ => ?_
  refine hΦ.elim fun Λ h => ?_
  exact ⟨Φ, Λ, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    fun t ht => h.2.2.2.2.2.2.1 t ht (hΨ.2.2.2.2.1 t ht),
    fun t ht => h.2.2.2.2.2.2.2.1 t ht ((hΨ.2.2.2.2.2 t (ht.trans (by norm_num))).trans
      (hΨ.2.2.2.2.2 (-1) (by norm_num)).symm),
    fun t A hA w => exists_linearised_term H.frame H.smooth_frame t (G := H.baseGradient)
      (hΨ.2.2.2.1 t) (h.2.2.2.2.2.2.2.2 t) hA w⟩

end FarTopology.InstantonClosed

end
