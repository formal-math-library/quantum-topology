/-
An almost parallel function in square mean gives a gauge transformation between two connections.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.Embedding
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.SpectralWindow
import Canon.InstantonFloer.Closed.Proofs.Compact.TwistedBound

/-!
# From an almost parallel function to a function of almost unit length

Let `A`, `B` be connections bounded by `K` with curvatures bounded by `C`, and `q` a function near
one whose twisted derivative is small, both in square mean.  The projection `p` of the pair
`(q, 0)` to a small spectral window of the twisted extended Hessian is small in all powers of the
operator, its twisted derivatives have a bounded derivative, and by Morrey's inequality the
function component of `p` has length uniformly near one.

* `FarTopology.InstantonClosed.exists_pair_near_unit`: the pair.
-/

open Set Module MeasureTheory Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

section Algebra

/-- The part of degree zero of a vector of four quaternions. -/
def functionPart : PairValue →L[ℝ] PairValue :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => WithLp.toLp 2 ![p 0, 0, 0, 0]
      map_add' := fun p q => by ext k : 1; fin_cases k <;> simp
      map_smul' := fun c p => by ext k : 1; fin_cases k <;> simp }

/-- The vector of the constant function one. -/
def unitValue : PairValue :=
  WithLp.toLp 2 ![1, 0, 0, 0]

/-- The part of degree zero has the norm of the first component. -/
theorem norm_functionPart (p : PairValue) : ‖functionPart p‖ = ‖p 0‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [PiLp.norm_sq_eq_of_L2]
  simp [functionPart, Fin.sum_univ_four]

/-- The rest is bounded by the distance to every vector of degree zero. -/
theorem norm_sub_functionPart_le (p : PairValue) (q : ℍ[ℝ]) :
    ‖p - functionPart p‖ ≤ ‖p - valueMul q unitValue‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun k _ => ?_
  fin_cases k <;> simp [functionPart, unitValue]

/-- The action of two quaternions commutes with the part of degree zero. -/
theorem functionPart_valueTwist (a b : ℍ[ℝ]) (p : PairValue) :
    functionPart (valueTwist a b p) = valueTwist a b (functionPart p) := by
  ext k : 1
  fin_cases k <;> simp [functionPart]

end Algebra

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {A B : Form M}

omit [MeasurableSpace M] [BorelSpace M] in
/-- The twisted operator of two equal connections kills the constant one. -/
theorem twistedEnd_unitValue (hB : IsConnection B) {u : QuatPairs e}
    (hu : ∀ x, u x = unitValue) (x : M) : twistedEnd hB hB u x = 0 := by
  rw [coe_twistedEnd, systemApply, show ⇑u = fun _ => unitValue from funext hu]
  simp only [Manifold.frameDeriv_fun_const, map_zero, Finset.sum_const_zero, zero_add,
    twistedOrder, sub_self, add_apply, symbolMul_apply]
  ext k : 1
  fin_cases k <;>
    simp [zeroOrder, unitValue, valuePair, pairVec, extendedHessian, covDeriv, covAdjoint,
      starCovCurl, OrientedFrame.deriv, Manifold.frameDeriv_fun_const, Ring.lie_def,
      Fin.sum_univ_three]

omit [MeasurableSpace M] [BorelSpace M] in
/-- The twisted derivative of the part of degree zero. -/
theorem pairDeriv_functionPart {u : M → PairValue}
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, PairValue) ∞ u) (i : Fin 3) (x : M) :
    pairDeriv e A B i (fun y => functionPart (u y)) x =
      functionPart (pairDeriv e A B i u x) := by
  rw [pairDeriv, pairDeriv, map_add, functionPart_valueTwist,
    Manifold.frameDeriv_clm_apply e.toFun i functionPart (hu.mdifferentiableAt (by simp))]

omit [MeasurableSpace M] [BorelSpace M] in
/-- On a pair without form the twisted operator is the twisted derivative of the function. -/
theorem twistedEnd_functionPart (hA : IsConnection A) (hB : IsConnection B) {u v : QuatPairs e}
    (hv : ⇑v = fun y => functionPart (u y)) (x : M) :
    twistedEnd hA hB v x = ∑ i, hessianSymbol i (functionPart (pairDeriv e A B i ⇑u x)) ∧
      ∀ i, ‖pairDeriv e A B i ⇑u x 0‖ ≤ ‖twistedEnd hA hB v x‖ := by
  have h : twistedEnd hA hB v x =
      ∑ i, hessianSymbol i (functionPart (pairDeriv e A B i ⇑u x)) := by
    rw [twistedEnd_eq_pairDeriv hA hB v x, hv]
    simp only [pairDeriv_functionPart u.contMDiff]
    refine add_eq_left.2 ?_
    ext k : 1
    fin_cases k <;>
      simp [zeroOrder, functionPart, valuePair, pairVec, extendedHessian, covDeriv, covAdjoint,
        starCovCurl, OrientedFrame.deriv, Manifold.frameDeriv_fun_const, Ring.lie_def,
      Fin.sum_univ_three]
  refine ⟨h, fun i => ?_⟩
  refine le_trans (le_of_eq ?_) (PiLp.norm_apply_le (twistedEnd hA hB v x) i.succ)
  rw [h, Fin.sum_univ_three]
  fin_cases i <;> simp [hessianSymbol, functionPart]

variable [CompactSpace M]

/-- A pointwise bound by two functions bounds the norm of `L⁴`. -/
theorem l4Norm_le_add_mul {F G G' : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    [NormedAddCommGroup G'] {f : M → F} {g : M → G} {g' : M → G'} (hg : Continuous g)
    (hg' : Continuous g') {c c' : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c')
    (h : ∀ x, ‖f x‖ ≤ c * ‖g x‖ + c' * ‖g' x‖) :
    l4Norm e.toFun f ≤ c * l4Norm e.toFun g + c' * l4Norm e.toFun g' := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  set μ := Manifold.frameVolume e.toFun
  set F1 : M → ℝ := fun x => c * ‖g x‖
  set F2 : M → ℝ := fun x => c' * ‖g' x‖
  have hm : ∀ {φ : M → ℝ}, Continuous φ → MemLp φ 4 μ := fun hφ =>
    hφ.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF1 : MemLp F1 4 μ := hm (by fun_prop)
  have hF2 : MemLp F2 4 μ := hm (by fun_prop)
  have h1 : eLpNorm f 4 μ ≤ eLpNorm F1 4 μ + eLpNorm F2 4 μ :=
    (eLpNorm_mono_real (g := fun x => F1 x + F2 x) h).trans
      (eLpNorm_add_le hF1.1 hF2.1 (by norm_num))
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hF1.eLpNorm_ne_top, hF2.eLpNorm_ne_top⟩)
    h1).trans ?_
  rw [ENNReal.toReal_add hF1.eLpNorm_ne_top hF2.eLpNorm_ne_top]
  refine (le_of_eq (congrArg₂ (· + ·) ?_ ?_))
  · rw [show F1 = c • fun x => ‖g x‖ from rfl, eLpNorm_const_smul, ENNReal.toReal_mul,
      eLpNorm_norm, Real.enorm_eq_ofReal hc, ENNReal.toReal_ofReal hc]
    rfl
  · rw [show F2 = c' • fun x => ‖g' x‖ from rfl, eLpNorm_const_smul, ENNReal.toReal_mul,
      eLpNorm_norm, Real.enorm_eq_ofReal hc', ENNReal.toReal_ofReal hc']
    rfl

variable [T2Space M]

omit [T2Space M] in
/-- The twisted operator is bounded by one derivative. -/
theorem exists_norm_twistedEnd_le (e : OrientedFrame o) {K : ℝ} (hK : 0 ≤ K) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {A B : Form M} (hA : IsConnection A) (hB : IsConnection B),
      (∀ i x, ‖A i x‖ ≤ K) → (∀ i x, ‖B i x‖ ≤ K) → ∀ v : QuatPairs e,
        ‖twistedEnd hA hB v‖ ≤ c * jetNorm e.toFun 1 ⇑v := by
  obtain ⟨D, hD0, hD⟩ := exists_jetNorm_firstOrder_le e.isFrame 0
    (Z := fun i (_ : M) => hessianSymbol i) (fun _ => contMDiff_const)
    (contMDiff_zeroOrder e (B := (0 : Form M)) fun _ => contMDiff_const)
  set L : ℝ := ∑ i : Fin 3, ‖hessianSymbol i‖ * (2 * K) with hL
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hessianSymbol i).opNorm_nonneg (by linarith)
  refine ⟨D + L, by positivity, fun {A B} hA hB hAK hBK v => ?_⟩
  rw [FrameFields.norm_eq, add_mul]
  refine (meanNorm_le_add_mul (contMDiff_systemApply e.isFrame (σ := hessianSymbol)
    (contMDiff_zeroOrder e (B := (0 : Form M)) fun _ => contMDiff_const) v.contMDiff).continuous
    v.contMDiff.continuous zero_le_one hL0 fun x => ?_).trans (add_le_add ?_ ?_)
  · rw [twistedEnd_eq_pairDeriv, one_mul, hL, Finset.sum_mul]
    have he : (∑ i, hessianSymbol i (pairDeriv e A B i ⇑v x)) +
        zeroOrder e (0 : Form M) x (v x) =
        systemApply hessianSymbol (zeroOrder e (0 : Form M)) e.toFun (⇑v) x +
          ∑ i, hessianSymbol i (valueTwist (A i x) (B i x) (v x)) := by
      simp only [systemApply, pairDeriv, map_add, Finset.sum_add_distrib]
      abel
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i _ => ?_)))
    rw [mul_assoc]
    exact ((hessianSymbol i).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((norm_valueTwist_le _ _ _).trans (mul_le_mul_of_nonneg_right
        (by linarith [hAK i x, hBK i x]) (norm_nonneg _))) (hessianSymbol i).opNorm_nonneg)
  · rw [one_mul]
    exact hD ⇑v v.contMDiff
  · exact mul_le_mul_of_nonneg_left (meanNorm_le_jetNorm 1 _) hL0

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- The twisted operator on the pair of a function, pointwise. -/
theorem norm_twistedEnd_valueMul_unitValue_apply_le (hA : IsConnection A) (hB : IsConnection B)
    {q : M → ℍ[ℝ]} (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q) {t : QuatPairs e}
    (ht : ∀ x, t x = valueMul (q x) unitValue) (x : M) :
    ‖twistedEnd hA hB t x‖ ≤ ∑ i, ‖hessianSymbol i‖ * ‖unitValue‖ *
      ‖e.deriv i q x + A i x * q x - q x * B i x‖ := by
  let u : QuatPairs e := FrameFields.mk e.isFrame (fun _ => unitValue) contMDiff_const
  have h := twistedEnd_valueMul hB hA hB hq (u := u) (v := t) ht x
  rw [twistedEnd_unitValue hB (u := u) (fun _ => rfl) x, map_zero, zero_add,
    symbolMul_apply] at h
  rw [h]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_valueMul_le _ _).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ((hessianSymbol i).le_opNorm _) (norm_nonneg _)

omit [T2Space M] in
/-- The twisted operator on the pair of a function is bounded by its twisted derivatives. -/
theorem norm_twistedEnd_valueMul_unitValue_le (hA : IsConnection A) (hB : IsConnection B)
    {q : M → ℍ[ℝ]} (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q) {t : QuatPairs e}
    (ht : ∀ x, t x = valueMul (q x) unitValue) :
    ‖twistedEnd hA hB t‖ ≤ ∑ i, ‖hessianSymbol i‖ * ‖unitValue‖ *
      meanNorm e.toFun (fun x => e.deriv i q x + A i x * q x - q x * B i x) := by
  have hrc : ∀ i, Continuous fun x => e.deriv i q x + A i x * q x - q x * B i x := fun i =>
    ((e.contMDiff_deriv i hq).continuous.add ((hA i).1.continuous.mul hq.continuous)).sub
      (hq.continuous.mul (hB i).1.continuous)
  have hk : ∀ i, 0 ≤ ‖hessianSymbol i‖ * ‖unitValue‖ := fun i =>
    mul_nonneg (hessianSymbol i).opNorm_nonneg (norm_nonneg _)
  set w : Fin 3 → M → ℝ := fun i x =>
    ‖hessianSymbol i‖ * ‖unitValue‖ * ‖e.deriv i q x + A i x * q x - q x * B i x‖ with hw
  have hwc : ∀ i, Continuous (w i) := fun i => continuous_const.mul (hrc i).norm
  have hw0 : ∀ i x, 0 ≤ w i x := fun i x => mul_nonneg (hk i) (norm_nonneg _)
  have hsum : Continuous fun x => ∑ i, ‖w i x‖ := continuous_finsetSum _ fun i _ => (hwc i).norm
  have h1 : ∀ x, ‖twistedEnd hA hB t x‖ ≤ 1 * ‖∑ i, ‖w i x‖‖ := fun x => by
    rw [one_mul, Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)]
    refine (norm_twistedEnd_valueMul_unitValue_apply_le hA hB hq ht x).trans_eq ?_
    exact Finset.sum_congr rfl fun i _ => (Real.norm_of_nonneg (hw0 i x)).symm
  have h2 : ∀ i, meanNorm e.toFun (w i) ≤ ‖hessianSymbol i‖ * ‖unitValue‖ *
      meanNorm e.toFun (fun x => e.deriv i q x + A i x * q x - q x * B i x) := fun i =>
    meanNorm_le_mul e.isFrame (hrc i) (hk i) fun x => by
      rw [Real.norm_of_nonneg (hw0 i x)]
  rw [FrameFields.norm_eq]
  refine (meanNorm_le_mul e.isFrame hsum zero_le_one h1).trans ?_
  rw [one_mul]
  exact (meanNorm_sum_norm_le _ hwc).trans (Finset.sum_le_sum fun i _ => h2 i)

/-- The supremum of a field is bounded by the twisted derivatives in `L⁴`. -/
theorem exists_norm_le_pairDeriv [ConnectedSpace M] (e : OrientedFrame o) {K : ℝ}
    (hK : 0 ≤ K) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {A B : Form M}, IsConnection A → IsConnection B →
      (∀ i x, ‖A i x‖ ≤ K) → (∀ i x, ‖B i x‖ ≤ K) → ∀ v : QuatPairs e, ∀ x,
        ‖v x‖ ≤ c * (jetNorm e.toFun 1 ⇑v +
          ∑ i, jetNorm e.toFun 1 (pairDeriv e A B i ⇑v)) := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨S, hS0, hS⟩ := exists_l4Norm_le (V := PairValue) e.isFrame hE
  obtain ⟨S2, hS20, hS2⟩ := exists_norm_le_four (V := PairValue) e.isFrame hE
  refine ⟨S2 * (1 + S + 6 * K * S), by positivity, fun {A B} hA hB hAK hBK v x => ?_⟩
  have hTs : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, PairValue) ∞ (pairDeriv e A B i ⇑v) := fun i =>
    contMDiff_pairDeriv hA hB i v.contMDiff
  have h1 : ∀ i, l4Norm e.toFun (Manifold.frameDeriv e.toFun i ⇑v) ≤
      S * jetNorm e.toFun 1 (pairDeriv e A B i ⇑v) + 2 * K * (S * jetNorm e.toFun 1 ⇑v) :=
    fun i => by
    refine (l4Norm_le_add_mul (hTs i).continuous v.contMDiff.continuous zero_le_one
      (by linarith : (0 : ℝ) ≤ 2 * K) fun y => ?_).trans (add_le_add ?_
        (mul_le_mul_of_nonneg_left ((hS _ v.contMDiff).1) (by linarith)))
    · rw [one_mul, show Manifold.frameDeriv e.toFun i (⇑v) y = pairDeriv e A B i (⇑v) y -
        valueTwist (A i y) (B i y) (v y) from (add_sub_cancel_right _ _).symm]
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_valueTwist_le _ _ _).trans
        (mul_le_mul_of_nonneg_right (by linarith [hAK i y, hBK i y]) (norm_nonneg _))))
    · rw [one_mul]
      exact (hS _ (hTs i)).1
  refine (hS2 ⇑v v.contMDiff x).trans ((mul_le_mul_of_nonneg_left (add_le_add
    (meanNorm_le_jetNorm 1 _) (Finset.sum_le_sum fun i _ => h1 i)) hS20).trans ?_)
  refine (mul_le_mul_of_nonneg_left ?_ hS20).trans_eq (mul_assoc _ _ _).symm
  have hJ := jetNorm_nonneg (e := e.toFun) 1 ⇑v
  have hT : 0 ≤ ∑ i, jetNorm e.toFun 1 (pairDeriv e A B i ⇑v) :=
    Finset.sum_nonneg fun i _ => jetNorm_nonneg _ _
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  nlinarith [mul_nonneg hS0 hJ, mul_nonneg (mul_nonneg hK hS0) hT]

/-- The spectral window of the pair of an almost parallel function near one. -/
theorem exists_window_pair [ConnectedSpace M] (e : OrientedFrame o) {K C : ℝ} (hK : 0 ≤ K)
    (hC : 0 ≤ C) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ {A B : Form M} (hA : IsConnection A) (hB : IsConnection B),
      (∀ i x, ‖A i x‖ ≤ K) → (∀ i x, ‖B i x‖ ≤ K) →
      (∀ a x, ‖starCurvature e A a x‖ ≤ C) → (∀ a x, ‖starCurvature e B a x‖ ≤ C) →
      ∀ q : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q →
        meanNorm e.toFun (fun x => q x - 1) ≤ ε →
        (∀ i, meanNorm e.toFun (fun x => e.deriv i q x + A i x * q x - q x * B i x) ≤ ε) →
        ∃ p : QuatPairs e,
          meanNorm e.toFun (fun x => p x - valueMul (q x) unitValue) ≤ R * Real.sqrt ε ∧
          ‖p‖ ≤ R ∧ (∀ k : ℕ, ‖(twistedEnd hA hB ^ (k + 1)) p‖ ≤ R * ε) ∧
          (∀ i, jetNorm e.toFun 1 (pairDeriv e A B i ⇑p) ≤ R) ∧ ∀ x, ‖p x‖ ≤ R := by
  obtain ⟨c, hc0, hc⟩ := exists_jetNorm_one_le_twistedEnd e hK
  obtain ⟨c', hc'0, hc'⟩ := exists_jetNorm_one_pairDeriv_le e hK hC
  obtain ⟨c'', hc''0, hc''⟩ := exists_norm_le_pairDeriv e hK
  set L : ℝ := ∑ i : Fin 3, ‖hessianSymbol i‖ * ‖unitValue‖ with hL
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hessianSymbol i).opNorm_nonneg (norm_nonneg _)
  set T0 : ℝ := meanNorm e.toFun (fun _ : M => unitValue) + ‖unitValue‖ with hT0
  have hT00 : 0 ≤ T0 := add_nonneg ENNReal.toReal_nonneg (norm_nonneg _)
  set J : ℝ := c' * (L + L + T0) with hJ
  have hJ0 : 0 ≤ J := by positivity
  set R0 : ℝ := c'' * (c * (L + T0) + 3 * J) with hR0
  have hR00 : 0 ≤ R0 := by positivity
  refine ⟨L + T0 + J + R0, by positivity,
    fun {ε} hε0 hε1 {A B} hA hB hAK hBK hAC hBC q hq hq1 hq2 => ?_⟩
  let t : QuatPairs e := FrameFields.mk e.isFrame (fun x => valueMul (q x) unitValue)
    (Manifold.contMDiff_bilin valueMul hq contMDiff_const)
  have hqc : Continuous fun x => q x - 1 := hq.continuous.sub continuous_const
  have ht : ‖t‖ ≤ T0 := by
    rw [hT0, FrameFields.norm_eq]
    refine (meanNorm_le_add_mul (g := fun _ : M => unitValue) (g' := fun x => q x - 1)
      continuous_const hqc zero_le_one (norm_nonneg unitValue) fun x => ?_).trans ?_
    · rw [one_mul, mul_comm]
      calc ‖valueMul (q x) unitValue‖
          = ‖valueMul 1 unitValue + valueMul (q x - 1) unitValue‖ := by
            rw [← add_apply, ← map_add, add_sub_cancel]
        _ ≤ ‖valueMul 1 unitValue‖ + ‖valueMul (q x - 1) unitValue‖ := norm_add_le _ _
        _ ≤ _ := add_le_add ((norm_valueMul_le _ _).trans_eq (by rw [norm_one, one_mul]))
            (norm_valueMul_le _ _)
    · rw [one_mul]
      exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (hq1.trans hε1)
        (norm_nonneg _)).trans_eq (mul_one _))
  have hDt : ‖twistedEnd hA hB t‖ ≤ L * ε := by
    refine (norm_twistedEnd_valueMul_unitValue_le hA hB hq fun x => rfl).trans ?_
    rw [hL, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hq2 i)
      (mul_nonneg (hessianSymbol i).opNorm_nonneg (norm_nonneg _))
  have hsε : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε0
  have hsε1 : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.2 hε1
  obtain ⟨p, hpd, hpt, hpk⟩ :=
    exists_windowProjection (solvableOperator_twistedEnd hA hB).toRegularOperator hsε t
  have hd' : ‖t - p‖ ≤ L * Real.sqrt ε := by
    refine le_of_mul_le_mul_left ((hpd.trans hDt).trans_eq ?_) hsε
    linear_combination -L * Real.mul_self_sqrt hε0.le
  have hk : ∀ k : ℕ, ‖(twistedEnd hA hB ^ (k + 1)) p‖ ≤ L * ε := fun k => (hpk k).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hsε.le hsε1)).trans hDt)
  have hLε : L * ε ≤ L := mul_le_of_le_one_right hL0 hε1
  have hp0 : ‖p‖ ≤ T0 := hpt.trans ht
  have hD1 : ‖twistedEnd hA hB p‖ ≤ L := by simpa using (hk 0).trans hLε
  have hD2 : ‖twistedEnd hA hB (twistedEnd hA hB p)‖ ≤ L := by
    simpa [pow_succ'] using (hk 1).trans hLε
  have hpJ : ∀ i, jetNorm e.toFun 1 (pairDeriv e A B i ⇑p) ≤ J := fun i =>
    (hc' hA hB hAK hBK hAC hBC p i).trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add hD2 hD1) hp0) hc'0)
  refine ⟨p, ?_, hp0.trans (by linarith), fun k => (hk k).trans ?_,
    fun i => (hpJ i).trans (by linarith), fun x => ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (by linarith : L ≤ L + T0 + J + R0) hsε.le)
    refine le_trans (le_of_eq ?_) hd'
    rw [norm_sub_rev, FrameFields.norm_eq]
    rfl
  · exact mul_le_mul_of_nonneg_right (by linarith) hε0.le
  · refine ((hc'' hA hB hAK hBK p x).trans (mul_le_mul_of_nonneg_left (add_le_add
      (((hc hA hB hAK hBK p).1).trans (mul_le_mul_of_nonneg_left (add_le_add hD1 hp0) hc0))
      ((Finset.sum_le_sum fun i _ => hpJ i).trans_eq (by simp : ∑ _i : Fin 3, J = 3 * J)))
        hc''0)).trans ?_
    linarith

/-- The twisted derivatives of the function of such a pair are small in square mean. -/
theorem exists_meanNorm_pairDeriv_le (e : OrientedFrame o) {K : ℝ} (hK : 0 ≤ K) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {A B : Form M} (hA : IsConnection A) (hB : IsConnection B),
      (∀ i x, ‖A i x‖ ≤ K) → (∀ i x, ‖B i x‖ ≤ K) →
      ∀ (p : QuatPairs e) {η J : ℝ}, ‖p - FrameFields.mk e.isFrame (fun x => functionPart (p x))
        (functionPart.contMDiff.comp p.contMDiff)‖ ≤ η →
        ‖twistedEnd hA hB (twistedEnd hA hB p)‖ ≤ J →
        (∀ i, jetNorm e.toFun 1 (pairDeriv e A B i ⇑p) ≤ J) → ∀ i,
        meanNorm e.toFun (fun x => functionPart (pairDeriv e A B i ⇑p x)) ≤
          ‖twistedEnd hA hB p‖ + Real.sqrt (η * (c * J)) := by
  obtain ⟨c'', hc''0, hc''⟩ := exists_norm_twistedEnd_le e hK
  set N : ℝ := ∑ i, ‖(hessianSymbol i).comp functionPart‖ with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun i _ => ContinuousLinearMap.opNorm_nonneg _
  refine ⟨1 + c'' * N, by positivity, fun {A B} hA hB hAK hBK p {η J} hη hJ hTJ i => ?_⟩
  let v : QuatPairs e := FrameFields.mk e.isFrame (fun x => functionPart (p x))
    (functionPart.contMDiff.comp p.contMDiff)
  have hDv := fun x => twistedEnd_functionPart hA hB (u := p) (v := v) rfl x
  have hTs : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, PairValue) ∞ (pairDeriv e A B i ⇑p) := fun i =>
    contMDiff_pairDeriv hA hB i p.contMDiff
  set D := twistedEnd (e := e) hA hB
  have hDDv : ‖D (D v)‖ ≤ c'' * (N * J) := by
    refine (hc'' hA hB hAK hBK _).trans (mul_le_mul_of_nonneg_left ?_ hc''0)
    have hs : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, PairValue) ∞
        fun x => (hessianSymbol i).comp functionPart (pairDeriv e A B i ⇑p x) := fun i =>
      ((hessianSymbol i).comp functionPart).contMDiff.comp (hTs i)
    rw [show ⇑(D v) = ∑ i, fun x => (hessianSymbol i).comp functionPart
        (pairDeriv e A B i ⇑p x) from funext fun x => by
      rw [(hDv x).1, Finset.sum_apply]; rfl, hN, Finset.sum_mul]
    refine (jetNorm_sum_le e.isFrame 1 _ hs).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (jetNorm_clm_le e.isFrame _ 1 (hTs i)).trans
      (mul_le_mul_of_nonneg_left (hTJ i) (ContinuousLinearMap.opNorm_nonneg _))
  have h2 : ‖D (p - v)‖ ≤ Real.sqrt (η * ((1 + c'' * N) * J)) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← real_inner_self_eq_norm_sq, isSymmetric_twistedEnd hA hB]
    refine (real_inner_le_norm _ _).trans (mul_le_mul hη ?_ (norm_nonneg _)
      ((norm_nonneg _).trans hη))
    rw [map_sub, map_sub]
    refine ((norm_sub_le _ _).trans (add_le_add hJ hDDv)).trans_eq ?_
    ring
  have hδ : ‖D v‖ ≤ ‖D p‖ + Real.sqrt (η * ((1 + c'' * N) * J)) := by
    calc ‖D v‖ = ‖D p - D (p - v)‖ := by rw [map_sub, sub_sub_cancel]
      _ ≤ ‖D p‖ + ‖D (p - v)‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add le_rfl h2
  refine le_trans ?_ hδ
  rw [FrameFields.norm_eq]
  refine (meanNorm_le_mul e.isFrame (D v).contMDiff.continuous zero_le_one fun x => ?_).trans_eq
    (one_mul _)
  rw [one_mul, norm_functionPart]
  exact (hDv x).2 i

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- The derivative of the squared length of the function of a pair sees its twisted derivative. -/
theorem abs_frameDeriv_normSq_le (hA : IsConnection A) (hB : IsConnection B) (p : QuatPairs e)
    (i : Fin 3) (y : M) :
    |Manifold.frameDeriv e.toFun i (fun x => ⟪p x 0, p x 0⟫) y| ≤
      2 * ‖p y‖ * ‖functionPart (pairDeriv e A B i ⇑p y)‖ := by
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => p x 0 :=
    (PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) 0).contMDiff.comp p.contMDiff
  have hud : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => p y 0) y :=
    hu.mdifferentiableAt (by simp)
  have h1 : Manifold.frameDeriv e.toFun i (fun x => ⟪p x 0, p x 0⟫) y =
      ⟪e.deriv i (fun y => p y 0) y, p y 0⟫ + ⟪p y 0, e.deriv i (fun y => p y 0) y⟫ :=
    Manifold.frameDeriv_fun_bilin e.toFun i (innerSL ℝ (E := ℍ[ℝ])) hud hud
  have h2 : ⟪p y 0, e.deriv i (fun y => p y 0) y⟫ =
      ⟪p y 0, pairDeriv e A B i (⇑p) y 0⟫ := by
    rw [pairDeriv, PiLp.add_apply, valueTwist_apply, inner_add_right, inner_sub_right,
      show (Manifold.frameDeriv e.toFun i (⇑p) y) 0 = e.deriv i (fun y => p y 0) y from
        (Manifold.frameDeriv_clm_apply e.toFun i (PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) 0)
          (p.contMDiff.mdifferentiableAt (by simp))).symm]
    have ha : ⟪p y 0, A i y * p y 0⟫ = 0 := by
      simp [Quaternion.inner_def, (hA i).2 y]
      ring
    have hb : ⟪p y 0, p y 0 * B i y⟫ = 0 := by
      simp [Quaternion.inner_def, (hB i).2 y]
      ring
    rw [ha, hb, sub_zero, add_zero]
  rw [h1, real_inner_comm (p y 0), h2, ← two_mul, abs_mul, abs_two, mul_assoc, norm_functionPart]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (p y) 0) (norm_nonneg _))) (by norm_num)

/-- The squared length of the function is uniformly one if the pair is near a function near one
and the twisted derivative of its function is small in square mean. -/
theorem exists_abs_normSq_sub_one_le [ConnectedSpace M] (e : OrientedFrame o) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {A B : Form M}, IsConnection A → IsConnection B →
      ∀ (p : QuatPairs e) {q : M → ℍ[ℝ]}, Continuous q → ∀ {R η δ : ℝ}, 0 ≤ R → 0 ≤ δ →
        (∀ x, ‖p x‖ ≤ R) → meanNorm e.toFun (fun x => q x - 1) ≤ η →
        meanNorm e.toFun (fun x => p x - valueMul (q x) unitValue) ≤ η →
        (∀ i, jetNorm e.toFun 1 (pairDeriv e A B i ⇑p) ≤ R) →
        (∀ i, meanNorm e.toFun (fun x => functionPart (pairDeriv e A B i ⇑p x)) ≤ δ) → ∀ x,
        |‖p x 0‖ ^ 2 - 1| ≤ c * (R + 1) * (η + δ ^ (1 / 4 : ℝ) * R ^ (3 / 4 : ℝ)) := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨S, hS0, hS⟩ := exists_l4Norm_le (V := PairValue) e.isFrame hE
  obtain ⟨S1, hS10, hS1⟩ := exists_norm_le_four (V := ℝ) e.isFrame hE
  set P : ℝ := ‖functionPart‖ ^ (3 / 4 : ℝ)
  have hP : 0 ≤ P := Real.rpow_nonneg functionPart.opNorm_nonneg _
  refine ⟨S1 * (2 + 6 * S * P), by positivity,
    fun {A B} hA hB p {q} hq {R η δ} hR hδ hsup hq1 hpq hTR hTδ x => ?_⟩
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => p x 0 :=
    (PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) 0).contMDiff.comp p.contMDiff
  let f : M → ℝ := fun x => ⟪p x 0, p x 0⟫ + (-1)
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f := (contMDiff_inner hu hu).add contMDiff_const
  set X : ℝ := δ ^ (1 / 4 : ℝ) * R ^ (3 / 4 : ℝ) with hX
  have hX0 : 0 ≤ X := mul_nonneg (Real.rpow_nonneg hδ _) (Real.rpow_nonneg hR _)
  have hTs : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, PairValue) ∞ (pairDeriv e A B i ⇑p) := fun i =>
    contMDiff_pairDeriv hA hB i p.contMDiff
  have hfd : ∀ i, l4Norm e.toFun (Manifold.frameDeriv e.toFun i f) ≤ 2 * R * (S * (P * X)) :=
    fun i => by
    have hzs : ContMDiff (𝓡 3) 𝓘(ℝ, PairValue) ∞
        fun x => functionPart (pairDeriv e A B i ⇑p x) := functionPart.contMDiff.comp (hTs i)
    have hfe : ∀ y, Manifold.frameDeriv e.toFun i f y =
        Manifold.frameDeriv e.toFun i (fun x => ⟪p x 0, p x 0⟫) y := fun y => by
      refine (Manifold.frameDeriv_fun_add e.toFun i
        ((contMDiff_inner hu hu).mdifferentiableAt (by simp)) mdifferentiableAt_const).trans ?_
      exact add_eq_left.2 (Manifold.frameDeriv_fun_const e.toFun i (-1 : ℝ) y)
    refine (l4Norm_le_add_mul hzs.continuous hzs.continuous (by linarith : (0 : ℝ) ≤ 2 * R) le_rfl
      fun y => ?_).trans ?_
    · rw [zero_mul, add_zero, Real.norm_eq_abs, hfe]
      exact (abs_frameDeriv_normSq_le hA hB p i y).trans
        (mul_le_mul_of_nonneg_right (by linarith [hsup y]) (norm_nonneg _))
    rw [zero_mul, add_zero]
    refine mul_le_mul_of_nonneg_left (((hS _ hzs).2).trans (mul_le_mul_of_nonneg_left ?_ hS0))
      (by linarith)
    rw [hX, mul_left_comm, ← Real.mul_rpow functionPart.opNorm_nonneg hR]
    refine mul_le_mul (Real.rpow_le_rpow ENNReal.toReal_nonneg (hTδ i) (by norm_num))
      (Real.rpow_le_rpow (jetNorm_nonneg _ _) ?_ (by norm_num))
      (Real.rpow_nonneg (jetNorm_nonneg _ _) _) (Real.rpow_nonneg hδ _)
    exact (jetNorm_clm_le e.isFrame _ 1 (hTs i)).trans
      (mul_le_mul_of_nonneg_left (hTR i) functionPart.opNorm_nonneg)
  have hfm : meanNorm e.toFun f ≤ (R + 1) * η + (R + 1) * η := by
    refine (meanNorm_le_add_mul (g := fun y => p y - valueMul (q y) unitValue)
      (g' := fun y => q y - 1) (p.contMDiff.continuous.sub
        ((valueMul.continuous.comp hq).clm_apply continuous_const)) (hq.sub continuous_const)
      (by linarith : (0 : ℝ) ≤ R + 1) (by linarith : (0 : ℝ) ≤ R + 1) fun y => ?_).trans
      (add_le_add (mul_le_mul_of_nonneg_left hpq (by linarith))
        (mul_le_mul_of_nonneg_left hq1 (by linarith)))
    have h1 : ‖p y 0 - 1‖ ≤ ‖p y - valueMul (q y) unitValue‖ + ‖q y - 1‖ := by
      refine le_trans (norm_sub_le_norm_sub_add_norm_sub _ (q y) _) (add_le_add ?_ le_rfl)
      refine le_trans (le_of_eq ?_) (PiLp.norm_apply_le (p y - valueMul (q y) unitValue) 0)
      simp [unitValue]
    have h2 : ‖p y 0‖ ≤ R := (PiLp.norm_apply_le (p y) 0).trans (hsup y)
    have h3 : |‖p y 0‖ - 1| ≤ ‖p y 0 - 1‖ := by simpa using abs_norm_sub_norm_le (p y 0) 1
    rw [Real.norm_eq_abs, ← mul_add,
      show f y = (‖p y 0‖ + 1) * (‖p y 0‖ - 1) by simp only [f, real_inner_self_eq_norm_sq]; ring,
      abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul (by linarith) (h3.trans h1) (abs_nonneg _) (by linarith)
  have h := hS1 f hf x
  rw [Real.norm_eq_abs] at h
  have hη : 0 ≤ η := le_trans ENNReal.toReal_nonneg hq1
  refine le_trans (le_of_eq ?_) (h.trans ((mul_le_mul_of_nonneg_left (add_le_add hfm
    ((Finset.sum_le_sum fun i _ => hfd i).trans_eq
      (by simp : ∑ _i : Fin 3, 2 * R * (S * (P * X)) = 3 * (2 * R * (S * (P * X))))))
        hS10).trans ?_))
  · simp [f, sub_eq_add_neg]
  rw [mul_assoc S1, mul_assoc S1]
  refine mul_le_mul_of_nonneg_left ?_ hS10
  nlinarith [mul_nonneg (mul_nonneg hS0 hP) hX0, mul_nonneg (mul_nonneg hS0 hP) hη,
    mul_nonneg (mul_nonneg (mul_nonneg hS0 hP) hη) hR, hX0, mul_nonneg hR hX0]

/-- **A pair of almost unit length**: if a function near one in square mean has twisted
derivative small in square mean, some pair is small in all powers of the twisted operator, its
twisted derivatives have bounded derivatives and its function has length uniformly near one. -/
theorem exists_pair_near_unit [ConnectedSpace M] (e : OrientedFrame o) {K C : ℝ} (hK : 0 ≤ K)
    (hC : 0 ≤ C) {τ : ℝ} (hτ : 0 < τ) :
    ∃ ε > 0, ∃ R : ℝ, ∀ {A B : Form M} (hA : IsConnection A) (hB : IsConnection B),
      (∀ i x, ‖A i x‖ ≤ K) → (∀ i x, ‖B i x‖ ≤ K) →
      (∀ a x, ‖starCurvature e A a x‖ ≤ C) → (∀ a x, ‖starCurvature e B a x‖ ≤ C) →
      ∀ q : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q →
        meanNorm e.toFun (fun x => q x - 1) ≤ ε →
        (∀ i, meanNorm e.toFun (fun x => e.deriv i q x + A i x * q x - q x * B i x) ≤ ε) →
        ∃ p : QuatPairs e, (∀ x, |‖p x 0‖ ^ 2 - 1| ≤ τ) ∧ (∀ x, ‖p x‖ ≤ R) ∧
          (∀ k : ℕ, ‖(twistedEnd hA hB ^ k) p‖ ≤ R) ∧
          ∀ i, jetNorm e.toFun 1 (pairDeriv e A B i ⇑p) ≤ R := by
  obtain ⟨R, hR0, hR⟩ := exists_window_pair e hK hC
  obtain ⟨c, hc0, hc⟩ := exists_meanNorm_pairDeriv_le e hK
  obtain ⟨c', hc'0, hc'⟩ := exists_abs_normSq_sub_one_le e
  let φ : ℝ → ℝ := fun ε => c' * (R + 1) * ((R + 1) * Real.sqrt ε +
    (R * ε + Real.sqrt (R * Real.sqrt ε * (c * R))) ^ (1 / 4 : ℝ) * R ^ (3 / 4 : ℝ))
  have hφc : Continuous φ := by
    have h : Continuous fun ε => (R * ε + Real.sqrt (R * Real.sqrt ε * (c * R))) ^ (1 / 4 : ℝ) :=
      (Real.continuous_rpow_const (by norm_num)).comp (by fun_prop)
    fun_prop
  have hφ0 : φ 0 = 0 := by simp [φ, Real.zero_rpow]
  obtain ⟨d, hd, hdφ⟩ := Metric.continuous_iff.1 hφc 0 τ hτ
  refine ⟨min (d / 2) 1, lt_min (by linarith) zero_lt_one, R,
    fun {A B} hA hB hAK hBK hAC hBC q hq hq1 hq2 => ?_⟩
  set ε : ℝ := min (d / 2) 1 with hε
  have hε0 : 0 < ε := lt_min (by linarith) zero_lt_one
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hφε : φ ε < τ := by
    have h := hdφ ε (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
      linarith [min_le_left (d / 2) 1])
    rw [hφ0, Real.dist_eq, sub_zero] at h
    exact lt_of_abs_lt h
  obtain ⟨p, hpq, hp0, hpk, hpT, hsup⟩ := hR hε0 hε1 hA hB hAK hBK hAC hBC q hq hq1 hq2
  have hRε : R * ε ≤ R := mul_le_of_le_one_right hR0 hε1
  have hD1 : ‖twistedEnd hA hB p‖ ≤ R * ε := by simpa using hpk 0
  have hD2 : ‖twistedEnd hA hB (twistedEnd hA hB p)‖ ≤ R := by
    simpa [pow_succ'] using (hpk 1).trans hRε
  refine ⟨p, fun x => ?_, hsup, fun k => ?_, hpT⟩
  · have hη : ‖p - FrameFields.mk e.isFrame (fun x => functionPart (p x))
        (functionPart.contMDiff.comp p.contMDiff)‖ ≤ R * Real.sqrt ε := by
      refine le_trans ?_ hpq
      rw [FrameFields.norm_eq]
      refine (meanNorm_le_mul e.isFrame (p.contMDiff.continuous.sub
        ((valueMul.continuous.comp hq.continuous).clm_apply continuous_const)) zero_le_one
          fun y => ?_).trans_eq (one_mul _)
      rw [one_mul, FrameFields.coe_sub, Pi.sub_apply]
      exact norm_sub_functionPart_le (p y) (q y)
    have hδ := fun i => (hc hA hB hAK hBK p hη hD2 hpT i).trans (add_le_add hD1 le_rfl)
    have hsε : ε ≤ Real.sqrt ε :=
      (Real.le_sqrt hε0.le hε0.le).2 (by nlinarith)
    refine (hc' hA hB p hq.continuous hR0 (add_nonneg (mul_nonneg hR0 hε0.le) (Real.sqrt_nonneg _))
      hsup (η := (R + 1) * Real.sqrt ε) ?_ ?_ hpT hδ x).trans hφε.le
    · exact hq1.trans (hsε.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) (by linarith)))
    · exact hpq.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  · rcases k with _ | k
    · simpa using hp0
    · exact (hpk k).trans hRε

end FarTopology.InstantonClosed
