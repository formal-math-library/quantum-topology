/-
Pure gauge tangents of the model along a trajectory.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.FunctionRow
import Canon.InstantonFloer.Closed.Proofs.Generic.VelocityGradients
import Canon.InstantonFloer.Closed.Proofs.Generic.VelocityTangent
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.WeightedIntegral

/-!
# Pure gauge tangents

A function `ν` with `(cosh t) ^ r ν` bounded has a primitive `η` from the early end, and the pure
gauge path `(ν, d_A η)` has weighted bounded velocity.  Its forms solve the linearised equation,
and its functions in the second order equation give `ν'' + 2 φ' ν' - d_A^* d_A ν`.

## Main results

* `FarTopology.InstantonClosed.covAdjoint_add_lie`: the coderivative of a bracket with a
  coclosed form.
* `FarTopology.InstantonClosed.exists_gaugePath`: the path.
-/

open Set Module Filter Topology MeasureTheory UniformSpace InstantonFloer.Closed
open SpectralFlow (SolvableOperator)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- **The coderivative of a bracket with a coclosed form.** -/
theorem covAdjoint_add_lie {B D X : Form M} (hD : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (D a))
    (hX : IsConnection X) (h0 : covAdjoint e B X = 0) {ξ : M → ℍ[ℝ]}
    (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ) (x : M) :
    covAdjoint e B (fun a y => D a y + ⁅X a y, ξ y⁆) x =
      covAdjoint e B D x - ∑ a, ⁅X a x, covDeriv e B ξ a x⁆ := by
  have hξd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ξ x := hξ.mdifferentiableAt (by simp)
  have hterm : ∀ a, e.deriv a (fun y => D a y + ⁅X a y, ξ y⁆) x =
      e.deriv a (D a) x + ⁅e.deriv a (X a) x, ξ x⁆ + ⁅X a x, e.deriv a ξ x⁆ := fun a => by
    have hXd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (X a) x :=
      (hX a).1.mdifferentiableAt (by simp)
    have h₁ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => X a y * ξ y) x := hXd.mul hξd
    have h₂ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => ξ y * X a y) x := hξd.mul hXd
    have hneg : e.deriv a (fun y => -(ξ y * X a y)) x = -e.deriv a (fun y => ξ y * X a y) x :=
      InstantonFloer.Closed.deriv_clm_comp e (-ContinuousLinearMap.id ℝ ℍ[ℝ]) h₂ a
    simp only [Ring.lie_def, sub_eq_add_neg]
    rw [e.deriv_fun_add a (q := fun y => X a y * ξ y + -(ξ y * X a y))
        ((hD a).mdifferentiableAt (by simp)) (h₁.add h₂.neg),
      e.deriv_fun_add a (q := fun y => -(ξ y * X a y)) h₁ h₂.neg, hneg, e.deriv_fun_mul a hXd hξd,
      e.deriv_fun_mul a hξd hXd]
    abel
  have hsum : ∑ a, ⁅e.deriv a (X a) x + Manifold.frameDivergence e.isFrame a x • X a x +
      ⁅B a x, X a x⁆, ξ x⁆ = 0 := by
    simp only [Ring.lie_def (_ + _), Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [show ∑ a, (e.deriv a (X a) x + Manifold.frameDivergence e.isFrame a x • X a x +
      ⁅B a x, X a x⁆) = 0 by simpa [covAdjoint] using congrFun h0 x, zero_mul, mul_zero, sub_self]
  simp only [covAdjoint, hterm]
  rw [neg_sub_left, neg_inj, ← sub_eq_zero, ← hsum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [covDeriv, Ring.lie_def, smul_add, smul_sub, mul_add, add_mul, mul_sub, sub_mul,
    smul_mul_assoc, mul_smul_comm, mul_assoc]
  abel

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The functions of the brackets with the field of a form. -/
theorem fst_toPair_bracketMap_formField (p : PairFields e) {X : Form M} (hX : IsConnection X)
    (x : M) :
    (toPair (bracketMap p (formField e X hX))).1 x = -∑ a, ⁅(toPair p).2 a x, X a x⁆ := by
  show (bracketMap p (formField e X hX) x).1 0 = _
  simp [bracketValue]
  rfl

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The brackets of the field of a form with functions. -/
theorem toPair_bracketMap_formField_functionEnd {X : Form M} (hX : IsConnection X)
    (p : PairFields e) :
    toPair (bracketMap (formField e X hX) (functionEnd p)) =
      (0, fun a x => ⁅X a x, (toPair p).1 x⁆) := by
  have hp : ∀ (a : Fin 3) (x : M), (functionEnd p x).1 a.succ = 0 := fun a x =>
    congrFun (congrFun (congrArg Prod.snd (toPair_functionEnd p)) a) x
  have hp0 : ∀ x : M, (functionEnd p x).1 0 = (toPair p).1 x := fun x =>
    congrFun (congrArg Prod.fst (toPair_functionEnd p)) x
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · show (bracketMap (formField e X hX) (functionEnd p) x).1 0 = 0
    simp [bracketValue, hp, Ring.lie_def]
  · have hX' : (formField e X hX x).1 a.succ = X a x :=
      congrFun (congrFun (congrArg Prod.snd (toPair_formField (e := e) hX)) a) x
    show (bracketMap (formField e X hX) (functionEnd p) x).1 a.succ = _
    simp [bracketValue, hp, hp0, hX', Ring.lie_def]

omit [T2Space M] [CompactSpace M] in
/-- The functions of the Hessian. -/
theorem hessian_fst_apply (P : PerturbationFamily e) (q : P.Element) (B : Form M) (u : Pair M)
    (x : M) : (hessian P q B u).1 x = covAdjoint e B u.2 x := by
  simp [hessian, extendedHessian]

variable [ConnectedSpace M]

section Paths

variable {A₀ : Form M} {hA₀ : IsConnection A₀}

omit [ConnectedSpace M] in
/-- The fields of the time derivative are the derivative of the fields. -/
theorem fieldPath_timeDeriv_of_hasDerivAt {u : PairPath M} (hu : IsBddPairPath e u)
    {p : ℝ → PairFields e}
    (hp : ∀ t, hu.fieldPath t = p t) {v : PairFields e} {t : ℝ}
    (hd : HasDerivAt (fun s => (solvableOperator_extendedHessianEnd hA₀).embed 2 (p s))
      ((solvableOperator_extendedHessianEnd hA₀).embed 2 v) t) :
    hu.timeDeriv.fieldPath t = v :=
  (solvableOperator_extendedHessianEnd hA₀).embed_injective 2 <|
    (hu.hasDerivAt_fieldPath hA₀ 2 t).unique <| hd.congr_of_eventuallyEq
      (Eventually.of_forall fun s => congrArg _ (hp s))

omit [ConnectedSpace M] in
/-- Differences of bounded paths of fields. -/
theorem isBddFieldPath_sub {p q : ℝ → PairFields e}
    (hp : IsBddFieldPath (solvableOperator_extendedHessianEnd hA₀) p)
    (hq : IsBddFieldPath (solvableOperator_extendedHessianEnd hA₀) q) :
    IsBddFieldPath (solvableOperator_extendedHessianEnd hA₀) fun t => p t - q t := fun n j => by
  simpa only [map_sub] using (hp n j).sub (hq n j)

omit [ConnectedSpace M] in
/-- Sums of bounded paths of fields. -/
theorem isBddFieldPath_add {p q : ℝ → PairFields e}
    (hp : IsBddFieldPath (solvableOperator_extendedHessianEnd hA₀) p)
    (hq : IsBddFieldPath (solvableOperator_extendedHessianEnd hA₀) q) :
    IsBddFieldPath (solvableOperator_extendedHessianEnd hA₀) fun t => p t + q t := fun n j => by
  simpa only [map_add] using (hp n j).add (hq n j)

/-- Brackets of bounded paths of fields. -/
theorem isBddFieldPath_bracketMap {p q : ℝ → PairFields e}
    (hp : IsBddFieldPath (solvableOperator_extendedHessianEnd hA₀) p)
    (hq : IsBddFieldPath (solvableOperator_extendedHessianEnd hA₀) q) :
    IsBddFieldPath (solvableOperator_extendedHessianEnd hA₀)
      fun t => bracketMap (p t) (q t) :=
  IsBddFieldPath.of_two_le fun n hn j => by
    simpa only [SolvableOperator.scaleMap₂_embed] using (hp n j).bilinear (hq n j)
      (SolvableOperator.scaleMap₂ (isScaleBounded₂_bracketMap hA₀ hn))

omit [ConnectedSpace M] in
/-- **The primitive of a weighted bounded path of fields** from the early end. -/
theorem exists_primitivePath {r : ℝ} (hr : 0 < r) {S : ℝ → PairFields e}
    (hS : IsBddFieldPath (solvableOperator_extendedHessianEnd hA₀) S) :
    ∃ o : ℝ → PairFields e, IsBddFieldPath (solvableOperator_extendedHessianEnd hA₀) o ∧
      (∀ n t, HasDerivAt (fun s => (solvableOperator_extendedHessianEnd hA₀).embed n (o s))
        ((solvableOperator_extendedHessianEnd hA₀).embed n
          (Real.exp (-weightLog r t) • S t)) t) ∧
      ∀ n, Tendsto (fun t => (solvableOperator_extendedHessianEnd hA₀).embed n (o t))
        atBot (𝓝 0) := by
  set hT := solvableOperator_extendedHessianEnd (e := e) hA₀
  have hw : Continuous fun t => Real.exp (-weightLog r t) :=
    continuous_iff_continuousAt.2 fun t => ((hasDerivAt_weightLog r t).neg.exp).continuousAt
  obtain ⟨J, hJ, hJd, hJb, -⟩ := exists_weightedPrimitive (H := Completion (PairFields e)) hw
    (integrable_exp_neg_weightLog hr)
  choose C hC using fun n => (hS n 0).exists_bound
  set f : ℕ → ℝ →ᵇ Completion (PairFields e) := fun n =>
    BoundedContinuousFunction.ofNormedAddCommGroup _ (hS n 0).continuous (C n) (hC n)
  have hR : ∀ n t, (hT.inclusion ^ n) (J (f n) t) = J (f 0) t := fun n t => by
    rw [hJ, hJ, ← (hT.inclusion ^ n).integral_comp_comm
      (integrable_weight_smul hw (integrable_exp_neg_weightLog hr) (f n)).integrableOn]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    show (hT.inclusion ^ n) (Real.exp (-weightLog r s) • f n s) =
      Real.exp (-weightLog r s) • f 0 s
    rw [map_smul]
    refine congrArg _ ?_
    simp only [f, BoundedContinuousFunction.coe_ofNormedAddCommGroup, inclusion_pow_embed_self]
    rfl
  choose o ho using fun t => exists_coe_eq hT (exists_jetNorm_le_extendedHessian hA₀)
    (x := J (f 0) t) fun n => ⟨_, hR n t⟩
  have he : ∀ n, (fun t => hT.embed n (o t)) = J (f n) := fun n => funext fun t =>
    hT.injective_inclusion_pow n (by rw [inclusion_pow_embed_self, hR, ho])
  refine ⟨o, fun n j => ?_, fun n t => ?_, fun n => ?_⟩
  · rw [he n]
    rcases j with _ | j
    · exact ⟨(J (f n)).continuous, _, (J (f n)).norm_coe_le_norm⟩
    refine ⟨⟨_, (J (f n)).norm_coe_le_norm⟩, _, hJd (f n), ?_⟩
    refine (isBddSmooth_exp (ψ := fun t => -weightLog r t) (C := 0)
      (fun t => (hasDerivAt_weightLog r t).fun_neg) (fun j => ?_) (fun t => ?_) j).bilinear
        (hS n j) (ContinuousLinearMap.lsmul ℝ ℝ)
    · exact ((isBddSmooth_tanh j).map (ContinuousLinearMap.mul ℝ ℝ r)).map
        (-ContinuousLinearMap.id ℝ ℝ)
    · exact neg_nonpos.2 (mul_nonneg hr.le (Real.log_nonneg (Real.one_le_cosh t)))
  · rw [he n, map_smul]
    exact hJd (f n) t
  · rw [he n]
    exact hJb (f n)

end Paths

variable {P : PerturbationFamily e} {q : P.Element} {α α' β' : Form M} {A : ℝ → Form M}
  (h : IsFlowLine P q α' β' A) (hα : IsConnection α) (hα' : IsConnection α')
  (hβ' : IsConnection β')

include hα' hβ' in
/-- The Hessians along a trajectory on a bounded path of fields. -/
theorem isBddFieldPath_hessianEnd {p : ℝ → PairFields e}
    (hp : IsBddFieldPath (solvableOperator_extendedHessianEnd hα) p) :
    IsBddFieldPath (solvableOperator_extendedHessianEnd hα)
      fun t => hessianEnd P q (h.1 t) (p t) := by
  obtain ⟨B, hB⟩ := exists_isZeroOrderPath_velocityTerm P q hα h.1
    (isBddPairPath_sub_of_isFlowLine h hα' hβ' hα) (p := 0) (q := 0)
    (fun j => isBddSmooth_const 0 j) fun j => isBddSmooth_const 0 j
  convert isBddFieldPath_sub (isBddFieldPath_extendedHessianEnd hα hp) (hB.isBddFieldPath hα hp)
    using 2 with t
  simp [velocityTerm]

include hα' hβ' in
/-- The Hessians along a trajectory of a path which tends to zero in the third order tend to
zero. -/
theorem tendsto_embed_hessianEnd {p : ℝ → PairFields e} {l : Filter ℝ}
    (hp : Tendsto (fun t => (solvableOperator_extendedHessianEnd hα).embed 3 (p t)) l (𝓝 0)) :
    Tendsto (fun t => (solvableOperator_extendedHessianEnd hα).embed 2
      (hessianEnd P q (h.1 t) (p t))) l (𝓝 0) := by
  set hT := solvableOperator_extendedHessianEnd (e := e) hα
  obtain ⟨B, hB⟩ := exists_isZeroOrderPath_velocityTerm P q hα h.1
    (isBddPairPath_sub_of_isFlowLine h hα' hβ' hα) (p := 0) (q := 0)
    (fun j => isBddSmooth_const 0 j) fun j => isBddSmooth_const 0 j
  obtain ⟨Bs, hBs, hlift⟩ := hB.exists_lifts
  obtain ⟨C, hC⟩ := (hBs 2 le_rfl 0).exists_bound
  have hp2 : Tendsto (fun t => hT.embed 2 (p t)) l (𝓝 0) := by
    simpa only [Function.comp_def, hT.inclusion_embed 2, map_zero] using
      (hT.inclusion.continuous.tendsto 0).comp hp
  have hK : ∀ t, hT.embed 2 (velocityTerm P q hα h.1 0 0 t (p t)) =
      Bs 2 t (hT.embed 2 (p t)) := fun t => hT.injective_inclusion_pow 2 (by
    rw [inclusion_pow_embed_self, hlift 2 le_rfl, inclusion_pow_embed_self, hB.apply_coe])
  have hlim : Tendsto (fun t => Bs 2 t (hT.embed 2 (p t))) l (𝓝 0) :=
    squeeze_zero_norm (fun t => ((Bs 2 t).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hC t) (norm_nonneg _))) (by
        simpa using (tendsto_zero_iff_norm_tendsto_zero.1 hp2).const_mul C)
  have hTlim : Tendsto (fun t => hT.embed 2 (extendedHessianEnd hα (p t))) l (𝓝 0) := by
    simpa only [Function.comp_def, SolvableOperator.scaleMap_embed, map_zero] using
      ((SolvableOperator.scaleMap (hT.isScaleBounded_self 2)).continuous.tendsto 0).comp hp
  have hsub := hTlim.sub hlim
  rw [sub_zero] at hsub
  refine hsub.congr fun t => ?_
  rw [← hK, ← map_sub]
  refine congrArg _ ?_
  simp [velocityTerm]

omit [ConnectedSpace M] in
include h in
/-- The forms of a pure gauge path solve the linearised equation and its functions give the
second order equation of the velocity of the gauge function. -/
theorem functionRow_pureGauge {F : ℝ → M → ℍ[ℝ]} (hF : IsSmoothFamily F)
    (c : ℝ) (t : ℝ) (x : M) :
    (timeDeriv (timeDeriv (pureGauge e A F)) t).1 x +
        c • (timeDeriv (pureGauge e A F) t).1 x -
        covAdjoint e (A t) (timeDeriv (pureGauge e A F) t).2 x +
        ∑ a, ⁅(pureGauge e A F t).2 a x, vectorField P q (A t) a x⁆ =
      deriv (fun s => deriv (fun z => deriv (fun r => F r x) z) s) t +
        c • deriv (fun s => deriv (fun r => F r x) s) t -
        covAdjoint e (A t) (covDeriv e (A t) fun y => deriv (fun s => F s y) t) x := by
  have hd : (timeDeriv (pureGauge e A F) t).2 = fun a y =>
      covDeriv e (A t) (fun z => deriv (fun s => F s z) t) a y +
        ⁅vectorField P q (A t) a y, F t y⁆ :=
    funext fun a => funext fun y => (hasDerivAt_covDeriv_flowLine h hF t a y).deriv
  have hFd : IsSmoothFamily fun s y => deriv (fun r => F r y) s := contMDiff_timeDeriv hF
  rw [hd, covAdjoint_add_lie
    (fun a => contMDiff_slice (isSmoothFamily_covDeriv h.2.1 hFd a) t)
    (isConnection_vectorField P q (h.1 t)) (covAdjoint_vectorField P q (h.1 t))
    (contMDiff_slice hF t) x]
  show _ + _ - _ + ∑ a, ⁅covDeriv e (A t) (F t) a x, vectorField P q (A t) a x⁆ = _
  simp only [Ring.lie_def, Finset.sum_sub_distrib, timeDeriv, pureGauge]
  abel

include h hα' hβ' in
/-- **The pure gauge path** of a weighted bounded function. -/
theorem exists_gaugePath {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    (hv : IsBddPairPath e fun t =>
      Real.exp (weightExponent (-s) s t) • ((0 : M → ℍ[ℝ]), vectorField P q (A t)))
    {sol : ℝ → M → ℍ[ℝ]}
    (hs : IsBddPairPath e fun t => Real.exp (weightLog r t) • ((sol t, 0) : Pair M)) :
    ∃ (u : PairPath M) (hu : IsBddPairPath e u),
      IsBddFieldPath (solvableOperator_extendedHessianEnd hα)
        (fun t => Real.exp (weightLog r t) • hu.timeDeriv.fieldPath t) ∧
      Tendsto (fun t => (solvableOperator_extendedHessianEnd hα).embed 2 (hu.fieldPath t))
        atBot (𝓝 0) ∧
      (∀ t, formPart (hu.timeDeriv.fieldPath t - hessianEnd P q (h.1 t) (hu.fieldPath t)) = 0) ∧
      ∀ (t c : ℝ), (toPair (functionEnd (hu.timeDeriv.timeDeriv.fieldPath t +
          c • hu.timeDeriv.fieldPath t - hessianEnd P q (h.1 t) (hu.timeDeriv.fieldPath t) -
          bracketMap (hu.fieldPath t) (formField e (vectorField P q (A t))
            (isConnection_vectorField P q (h.1 t)))))).1 =
        fun x => deriv (fun z => deriv (fun y => sol y x) z) t +
          c • deriv (fun z => sol z x) t - covAdjoint e (A t) (covDeriv e (A t) (sol t)) x := by
  set hT := solvableOperator_extendedHessianEnd (e := e) hα
  set φ := weightLog r
  set ν : ℝ → PairFields e := fun t => Real.exp (-φ t) • hs.fieldPath t
  have hS := hs.isBddFieldPath_fieldPath hα
  have hexp : ∀ j, IsBddSmooth j fun t => Real.exp (-φ t) := isBddSmooth_exp (C := 0)
    (fun t => (hasDerivAt_weightLog r t).fun_neg)
    (fun j => ((isBddSmooth_tanh j).map (ContinuousLinearMap.mul ℝ ℝ r)).map
      (-ContinuousLinearMap.id ℝ ℝ))
    fun t => neg_nonpos.2 (mul_nonneg hr.le (Real.log_nonneg (Real.one_le_cosh t)))
  have hν : ∀ t, toPair (ν t) = (sol t, 0) := fun t => by
    rw [map_smul, IsBddPairPath.toPair_fieldPath, smul_smul, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, one_smul]
  obtain ⟨o, ho, hod, hol⟩ := exists_primitivePath hr hS
  have hO := isBddPairPath_toPair hα ho
  set η : ℝ → M → ℍ[ℝ] := fun t => (toPair (o t)).1
  have hOd : ∀ t, hO.timeDeriv.fieldPath t = ν t := fun t => fieldPath_timeDeriv_of_hasDerivAt hO
    (fun s => toPair_injective (hO.toPair_fieldPath s)) (hod 2 t)
  have hωd : ∀ t x, deriv (fun s => η s x) t = sol t x := fun t x => by
    have h1 := congrArg (fun u => (toPair u).1 x) (hOd t)
    simp only [IsBddPairPath.toPair_fieldPath, hν] at h1
    exact h1
  set o₁ : ℝ → PairFields e := fun t => functionEnd (o t)
  set G : ℝ → PairFields e := fun t => ν t + hessianEnd P q (h.1 t) (o₁ t)
  have hG : (fun t => toPair (G t)) = pureGauge e A η := funext fun t => by
    rw [map_add, hν, toPair_hessianEnd, toPair_functionEnd, hessian_function (h.1 t),
      Prod.mk_add_mk, add_zero, zero_add]
    exact Prod.ext (funext fun x => (hωd t x).symm) rfl
  have hGb : IsBddFieldPath hT G := isBddFieldPath_add
    (isBddFieldPath_smul hexp hS)
    (isBddFieldPath_hessianEnd h hα hα' hβ' (isBddFieldPath_comp hα isJetBounded_functionEnd ho))
  have hu := isBddPairPath_toPair hα hGb
  have hGf : ∀ t, hu.fieldPath t = G t := fun t => toPair_injective (hu.toPair_fieldPath t)
  have hsol : IsSmoothFamily η := hO.smooth_fst
  have hre : ∀ t x, (η t x).re = 0 := fun t x => (hO.re_eq_zero t x).1
  have hN := isBddPairPath_toPair hα (isBddFieldPath_smul hexp hS)
  have hV₁ : ∀ t, hN.timeDeriv.fieldPath t =
      Real.exp (-φ t) • (hs.timeDeriv.fieldPath t - (r * Real.tanh t) • hs.fieldPath t) := fun t =>
    fieldPath_timeDeriv_of_hasDerivAt (hA₀ := hα) hN
      (fun y => toPair_injective (hN.toPair_fieldPath y)) <| by
      simp only [map_smul]
      refine (((hasDerivAt_weightLog r t).fun_neg.exp).fun_smul
        (hs.hasDerivAt_fieldPath hα 2 t)).congr_deriv ?_
      simp only [map_sub, map_smul, φ]
      module
  have hv₁ : ∀ t, hu.timeDeriv.fieldPath t = hN.timeDeriv.fieldPath t +
      (hessianEnd P q (h.1 t) (ν t) + bracketMap
        (formField e (vectorField P q (A t)) (isConnection_vectorField P q (h.1 t)))
        (o₁ t)) := fun t => by
    refine toPair_injective ?_
    rw [map_add, map_add, toPair_hessianEnd, hν, hessian_function (h.1 t),
      IsBddPairPath.toPair_fieldPath, IsBddPairPath.toPair_fieldPath,
      toPair_bracketMap_formField_functionEnd]
    have hG' : (fun y => toPair (G y)) = pureGauge e A η := hG
    rw [hG', show (fun y => toPair (ν y)) = fun y => ((sol y, 0) : Pair M) from funext hν]
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
    · show deriv (fun y => deriv (fun z => η z x) y) t = deriv (fun y => sol y x) t + (0 + 0)
      rw [funext fun y => hωd y x, add_zero, add_zero]
    · show deriv (fun y => covDeriv e (A y) (η y) a x) t =
        deriv (fun _ => (0 : ℍ[ℝ])) t + (covDeriv e (A t) (sol t) a x + _)
      rw [(hasDerivAt_covDeriv_flowLine h hsol t a x).deriv, deriv_const, zero_add,
        funext fun y => hωd t y]
  refine ⟨_, hu, ?_, ?_, fun t => ?_, fun t c => funext fun x => ?_⟩
  · have hV : IsBddFieldPath hT fun t => Real.exp (φ t) • formField e (vectorField P q (A t))
        (isConnection_vectorField P q (h.1 t)) :=
      fun n j => VelocityModel.isBddSmooth_weightedVectorField h.1 hr.le hrs hv hα n j
    have hrt : ∀ j, IsBddSmooth j fun t => r * Real.tanh t := fun j =>
      (isBddSmooth_tanh j).map (ContinuousLinearMap.mul ℝ ℝ r)
    convert isBddFieldPath_add
      (isBddFieldPath_sub (hs.timeDeriv.isBddFieldPath_fieldPath hα) (isBddFieldPath_smul hrt hS))
      (isBddFieldPath_add (isBddFieldPath_hessianEnd h hα hα' hβ' hS)
        (isBddFieldPath_bracketMap hV (isBddFieldPath_comp hα isJetBounded_functionEnd ho)))
      using 2 with t
    rw [hv₁, hV₁, smul_add, smul_add, ← map_smul (hessianEnd P q (h.1 t)), ← LinearMap.smul_apply,
      ← map_smul (bracketMap (e := e)), smul_smul, smul_smul, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_smul, one_smul]
  · have hz : Tendsto (fun t => Real.exp (-φ t)) atBot (𝓝 0) :=
      tendsto_exp_neg_weightLog_atBot hr
    obtain ⟨C, hC⟩ := (hS 2 0).exists_bound
    have hν0 : Tendsto (fun t => hT.embed 2 (ν t)) atBot (𝓝 0) :=
      squeeze_zero_norm (a := fun t => Real.exp (-φ t) * C) (fun t => by
        rw [map_smul, norm_smul, Real.norm_eq_abs, Real.abs_exp]
        exact mul_le_mul_of_nonneg_left (hC t) (Real.exp_pos _).le) (by simpa using hz.mul_const C)
    have ho₁ : Tendsto (fun t => hT.embed 3 (o₁ t)) atBot (𝓝 0) := by
      simpa only [o₁, Function.comp_def, SolvableOperator.scaleMap_embed, map_zero] using
        ((SolvableOperator.scaleMap ((isJetBounded_functionEnd (e := e)).isScaleBounded hα
          (Nat.le_succ 2))).continuous.tendsto 0).comp (hol 3)
    have hlim := hν0.add (tendsto_embed_hessianEnd h hα hα' hβ' (p := o₁) ho₁)
    rw [add_zero] at hlim
    exact hlim.congr fun t => by rw [hGf, map_add]
  · refine toPair_injective ?_
    rw [toPair_formPart, map_zero, map_sub, toPair_hessianEnd, IsBddPairPath.toPair_fieldPath,
      IsBddPairPath.toPair_fieldPath, show (fun s => toPair (G s)) = pureGauge e A η from hG]
    have hl := congrArg Prod.snd (linearizedOperator_pureGauge (P := P) (π := q) h hsol hre t)
    rw [← hG] at hl ⊢
    exact Prod.ext rfl hl
  · have hrow := functionRow_pureGauge (P := P) (q := q) h hsol c t x
    simp only [hωd] at hrow
    rw [← hG] at hrow
    refine Eq.trans ?_ hrow
    simp only [toPair_functionEnd, map_add, map_sub, map_smul, toPair_hessianEnd,
      IsBddPairPath.toPair_fieldPath, Prod.fst_add, Prod.fst_sub, Prod.smul_fst, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, hessian_fst_apply, fst_toPair_bracketMap_formField]
    abel

end FarTopology.InstantonClosed

end
