/-
The row of functions of the square of the conjugated linearised operator.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.FieldPathExists
import Canon.InstantonFloer.Closed.Proofs.Generic.VelocityOperator
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.GaugeRow

/-!
# The row of functions of a conjugated square

Along a trajectory let `J = m (P₀ - P₁)` for a function `m` of the time, `L` the Hessian and
suppose `s' + L s - J s = p` and `p' - L p + J p = q`.  Then the function `η` of `s` solves
`η'' - d_A^* d_A η - (m² + m') η = q₀`: the forms drop out, because the derivative of the vector
field along `d_A ξ` is its bracket with `ξ`.  Bounded solutions are unique where `m² + m' > 0`.

## Main results

* `FarTopology.InstantonClosed.functionRow_eq`: the equation.
* `FarTopology.InstantonClosed.functionRow_eq_zero`: uniqueness.
-/

open Set Module Filter Topology MeasureTheory InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {α β : Form M} {A : ℝ → Form M}

/-- The inner product of two smooth paths of pairs varies by the product rule. -/
theorem hasDerivAt_integral_pairInner {u v : PairPath M} (hu : IsSmoothPairPath u)
    (hv : IsSmoothPairPath v) (t : ℝ) :
    HasDerivAt (fun r => ∫ x, pairInner (u r) (v r) x ∂Manifold.frameVolume e.toFun)
      (∫ x, (pairInner (timeDeriv u t) (v t) x + pairInner (u t) (timeDeriv v t) x)
        ∂Manifold.frameVolume e.toFun) t := by
  have hc : ∀ {a b : PairPath M}, IsSmoothPairPath a → IsSmoothPairPath b →
      Continuous fun q : ℝ × M => pairInner (a q.1) (b q.1) q.2 := fun ha hb =>
    (ha.1.continuous.inner hb.1.continuous).add
      (continuous_finsetSum _ fun i _ => (ha.2 i).continuous.inner (hb.2 i).continuous)
  have hd : ∀ {w : PairPath M}, IsSmoothPairPath w → IsSmoothPairPath (timeDeriv w) := fun {w} hw =>
    ⟨contMDiff_timeDeriv hw.1, fun i => contMDiff_timeDeriv (F := fun t => (w t).2 i)
      (hw.2 i)⟩
  refine hasDerivAt_integral_family (e := e) (f := fun r x => pairInner (u r) (v r) x)
    (f' := fun r x => pairInner (timeDeriv u r) (v r) x + pairInner (u r) (timeDeriv v r) x)
    (fun r => (hc hu hv).comp (Continuous.prodMk_right r)) ((hc (hd hu) hv).add (hc hu (hd hv)))
    (fun r x => ?_) t
  have hi : ∀ {F G : ℝ → M → ℍ[ℝ]}, IsSmoothFamily F → IsSmoothFamily G →
      HasDerivAt (fun q => ⟪F q x, G q x⟫)
        (⟪deriv (fun q => F q x) r, G r x⟫ + ⟪F r x, deriv (fun q => G q x) r⟫) r :=
    fun hF hG => ((((contDiff_time hF x).differentiable (by simp)) r).hasDerivAt.inner ℝ
      ((contDiff_time hG x).differentiable (by simp) r).hasDerivAt).congr_deriv (add_comm _ _)
  refine ((hi hu.1 hv.1).add (HasDerivAt.fun_sum fun i _ => hi (F := fun q => (u q).2 i)
    (G := fun q => (v q).2 i) (hu.2 i) (hv.2 i))).congr_deriv ?_
  simp only [pairInner, timeDeriv, Finset.sum_add_distrib]
  abel

/-- The product rule for the fields of bounded paths. -/
theorem hasDerivAt_inner_fieldPaths {u v : PairPath M} (hu : IsBddPairPath e u)
    (hv : IsBddPairPath e v) (t : ℝ) :
    HasDerivAt (fun r => ⟪hu.fieldPath r, hv.fieldPath r⟫)
      (⟪hu.timeDeriv.fieldPath t, hv.fieldPath t⟫ + ⟪hu.fieldPath t, hv.timeDeriv.fieldPath t⟫)
      t := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have hint : ∀ {a b : Pair M}, IsSmoothPair a → IsSmoothPair b →
      Integrable (pairInner a b) (Manifold.frameVolume e.toFun) := fun ha hb =>
    ((ha.1.continuous.inner hb.1.continuous).add (continuous_finsetSum _ fun i _ =>
      (ha.2.2 i).1.continuous.inner (hb.2.2 i).1.continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  refine (hasDerivAt_integral_pairInner (e := e) ⟨hu.smooth_fst, hu.smooth_snd⟩
    ⟨hv.smooth_fst, hv.smooth_snd⟩ t).congr_deriv ?_ |>.congr_of_eventuallyEq
    (Eventually.of_forall fun r => by
      simp [inner_eq_integral_pairInner, IsBddPairPath.toPair_fieldPath])
  simp only [inner_eq_integral_pairInner, IsBddPairPath.toPair_fieldPath]
  exact integral_add (hint (hu.timeDeriv.isSmoothPair t) (hv.isSmoothPair t))
    (hint (hu.isSmoothPair t) (hv.timeDeriv.isSmoothPair t))

omit [T2Space M] in
/-- The Hessian of a function is its covariant derivative. -/
theorem hessian_function {B : Form M} (hB : IsConnection B) (ξ : M → ℍ[ℝ]) :
    hessian P π B (ξ, 0) = (0, covDeriv e B ξ) := by
  have h : P.gradientDeriv π B 0 = 0 := by
    have := gradientDeriv_smul P π hB (b := 0) isConnection_trivial (0 : ℝ)
    rwa [zero_smul, zero_smul] at this
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · simp [hessian, extendedHessian, covAdjoint, Pi.zero_def, OrientedFrame.deriv,
      Manifold.frameDeriv_fun_const, Ring.lie_def]
  · simp [hessian, extendedHessian, starCovCurl, Pi.zero_def, OrientedFrame.deriv,
      Manifold.frameDeriv_fun_const, Ring.lie_def]
    exact congrFun (congrFun h a) x

omit [T2Space M] in
/-- The Hessian of a covariant derivative is the Laplacian and the bracket with the vector
field. -/
theorem hessian_covDeriv {B : Form M} (hB : IsConnection B) {ξ : M → ℍ[ℝ]}
    (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ) (hre : ∀ x, (ξ x).re = 0) :
    hessian P π B (0, covDeriv e B ξ) =
      (covAdjoint e B (covDeriv e B ξ), fun a x => ⁅vectorField P π B a x, ξ x⁆) := by
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · simp [hessian, extendedHessian]
  · show _ = ⁅vectorField P π B a x, ξ x⁆
    rw [← starCovCurl_add_gradientDeriv_covDeriv P π hB hξ hre a x]
    simp [hessian, extendedHessian, covDeriv, Pi.zero_def, OrientedFrame.deriv,
      Manifold.frameDeriv_fun_const, Ring.lie_def]

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The reflection `P₀ - P₁` of fields. -/
theorem toPair_functionEnd_sub_formPart (u : PairFields e) :
    toPair ((functionEnd - formPart : End ℝ (PairFields e)) u) =
      ((toPair u).1, -(toPair u).2) := by
  simp only [LinearMap.sub_apply, map_sub, toPair_functionEnd, toPair_formPart]
  exact Prod.ext (sub_zero _) (zero_sub _)

omit [T2Space M] in
/-- The covariant derivative of an imaginary function and its bracket with the vector field are
forms of smooth pairs. -/
theorem isSmoothPair_covDeriv_bracket {B : Form M} (hB : IsConnection B) {ξ : M → ℍ[ℝ]}
    (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ) (hre : ∀ x, (ξ x).re = 0) :
    IsSmoothPair (covAdjoint e B (covDeriv e B ξ), (0 : Form M)) ∧
      IsSmoothPair ((0 : M → ℍ[ℝ]), covDeriv e B ξ) ∧
      IsSmoothPair ((0 : M → ℍ[ℝ]), fun a x => ⁅vectorField P π B a x, ξ x⁆) := by
  have hX : IsSmoothPair ((ξ, 0) : Pair M) := ⟨hξ, hre, isConnection_trivial⟩
  have h1 := isSmoothPair_toPair (hessianEnd P π hB (ofPair e _ hX))
  rw [toPair_hessianEnd, toPair_ofPair, hessian_function hB] at h1
  have h2 := isSmoothPair_toPair (hessianEnd P π hB (ofPair e _ h1))
  rw [toPair_hessianEnd, toPair_ofPair, hessian_covDeriv hB hξ hre] at h2
  exact ⟨⟨h2.1, h2.2.1, isConnection_trivial⟩, h1, ⟨contMDiff_const, fun _ => rfl, h2.2.2⟩⟩

/-- The pairing with the covariant derivative along a trajectory varies by the bracket with the
vector field. -/
theorem hasDerivAt_inner_covDeriv (h : IsFlowLine P π α β A) {s : PairPath M}
    (hs : IsBddPairPath e s) {ξ : M → ℍ[ℝ]} (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ)
    (hre : ∀ x, (ξ x).re = 0) {W Z : ℝ → PairFields e}
    (hW : ∀ r, toPair (W r) = (0, covDeriv e (A r) ξ))
    (hZ : ∀ r, toPair (Z r) = (0, fun a x => ⁅vectorField P π (A r) a x, ξ x⁆)) (t : ℝ) :
    HasDerivAt (fun r => ⟪hs.fieldPath r, W r⟫)
      (⟪hs.timeDeriv.fieldPath t, W t⟫ + ⟪hs.fieldPath t, Z t⟫) t := by
  have hA : IsSmoothPath A := h.2.1
  have hWs : IsSmoothPairPath fun r => ((0 : M → ℍ[ℝ]), covDeriv e (A r) ξ) :=
    ⟨contMDiff_const, fun a => isSmoothFamily_covDeriv hA (hξ.comp contMDiff_snd) a⟩
  have hWd : timeDeriv (fun r => ((0 : M → ℍ[ℝ]), covDeriv e (A r) ξ)) t =
      ((0 : M → ℍ[ℝ]), fun a x => ⁅vectorField P π (A t) a x, ξ x⁆) := by
    refine Prod.ext (funext fun x => deriv_const _ _) (funext fun a => funext fun x => ?_)
    have hAx : HasDerivAt (fun q => A q a x) (vectorField P π (A t) a x) t :=
      h.2.2.1 t a x ▸ hasDerivAt_formVelocity hA t a x
    exact (((hAx.mul_const (ξ x)).fun_sub (hAx.const_mul (ξ x))).const_add
      (e.deriv a ξ x)).deriv
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have hint : ∀ {a b : Pair M}, IsSmoothPair a → IsSmoothPair b →
      Integrable (pairInner a b) (Manifold.frameVolume e.toFun) := fun ha hb =>
    ((ha.1.continuous.inner hb.1.continuous).add (continuous_finsetSum _ fun i _ =>
      (ha.2.2 i).1.continuous.inner (hb.2.2 i).1.continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  refine (hasDerivAt_integral_pairInner (e := e) ⟨hs.smooth_fst, hs.smooth_snd⟩ hWs
    t).congr_deriv ?_ |>.congr_of_eventuallyEq (Eventually.of_forall fun q => by
      simp [hW, inner_eq_integral_pairInner, IsBddPairPath.toPair_fieldPath])
  simp only [inner_eq_integral_pairInner, IsBddPairPath.toPair_fieldPath, hW, hZ, hWd]
  exact integral_add
    (hint (hs.timeDeriv.isSmoothPair t) (isSmoothPair_covDeriv_bracket (P := P) (π := π)
      (h.1 t) hξ hre).2.1)
    (hint (hs.isSmoothPair t) (isSmoothPair_covDeriv_bracket (h.1 t) hξ hre).2.2)

/-- The Laplacian of functions is symmetric. -/
theorem inner_laplacian_comm {B : Form M} (hB : IsConnection B) {S U V X : PairFields e}
    (hX : (toPair X).2 = 0)
    (hV : toPair V = (covAdjoint e B (covDeriv e B (toPair X).1), 0))
    (hU : toPair U = (covAdjoint e B (covDeriv e B (toPair S).1), 0)) :
    ⟪S, V⟫ = ⟪U, X⟫ := by
  rw [inner_eq_integral_pairInner, inner_eq_integral_pairInner, hU, hV]
  simp only [pairInner, hX, Pi.zero_apply, inner_zero_right,
    Finset.sum_const_zero, add_zero]
  have hS := (isSmoothPair_toPair S).1
  have hXs := (isSmoothPair_toPair X).1
  rw [integral_inner_covAdjoint_covDeriv e hB hS hXs]
  simp only [real_inner_comm (covAdjoint e B (covDeriv e B (toPair X).1) _)]
  rw [integral_inner_covAdjoint_covDeriv e hB hXs hS]
  simp only [real_inner_comm (covDeriv e B (toPair S).1 _ _)]

variable {m m' : ℝ → ℝ} {s p q : PairPath M}

/-- The equation tested against a function. -/
theorem inner_functionRow (h : IsFlowLine P π α β A) (hm : ∀ t, HasDerivAt m (m' t) t)
    (hs : IsBddPairPath e s) (hp : IsBddPairPath e p) (hq : IsBddPairPath e q)
    (hse : ∀ t, timeDeriv s t = p t - hessian P π (A t) (s t) +
      m t • ((s t).1, -(s t).2))
    (hpe : ∀ t, timeDeriv p t = q t + hessian P π (A t) (p t) -
      m t • ((p t).1, -(p t).2)) (t : ℝ) {X U : PairFields e} (hX : (toPair X).2 = 0)
    (hU : toPair U = (covAdjoint e (A t) (covDeriv e (A t) (s t).1), 0)) :
    ⟪hs.timeDeriv.timeDeriv.fieldPath t, X⟫ =
      ⟪hq.fieldPath t, X⟫ + ⟪U, X⟫ + (m t ^ 2 + m' t) * ⟪hs.fieldPath t, X⟫ := by
  set E : End ℝ (PairFields e) := functionEnd - formPart with hE
  have hEs : E.IsSymmetric := isSymmetric_functionEnd.sub isSymmetric_formPart
  have hHs : ∀ r, (hessianEnd P π (h.1 r)).IsSymmetric := fun r =>
    (solvableOperator_hessianEnd P π (h.1 r)).isSymmetric
  have hS : ∀ r, hs.timeDeriv.fieldPath r = hp.fieldPath r -
      hessianEnd P π (h.1 r) (hs.fieldPath r) + m r • E (hs.fieldPath r) := fun r =>
    toPair_injective (by
      rw [map_add, map_sub, map_smul, IsBddPairPath.toPair_fieldPath, hse, toPair_hessianEnd,
        hE, toPair_functionEnd_sub_formPart, IsBddPairPath.toPair_fieldPath,
        IsBddPairPath.toPair_fieldPath])
  have hP : hp.timeDeriv.fieldPath t = hq.fieldPath t +
      hessianEnd P π (h.1 t) (hp.fieldPath t) - m t • E (hp.fieldPath t) :=
    toPair_injective (by
      rw [map_sub, map_add, map_smul, IsBddPairPath.toPair_fieldPath, hpe, toPair_hessianEnd,
        hE, toPair_functionEnd_sub_formPart, IsBddPairPath.toPair_fieldPath,
        IsBddPairPath.toPair_fieldPath])
  set ξ := (toPair X).1 with hξdef
  obtain ⟨hξ, hre, -⟩ := isSmoothPair_toPair X
  have hsm := fun r => isSmoothPair_covDeriv_bracket (P := P) (π := π) (h.1 r) hξ hre
  set W : ℝ → PairFields e := fun r => ofPair e _ (hsm r).2.1
  set Z : ℝ → PairFields e := fun r => ofPair e _ (hsm r).2.2
  have hW : ∀ r, toPair (W r) = (0, covDeriv e (A r) ξ) := fun r => toPair_ofPair _ _
  have hZ : ∀ r, toPair (Z r) = (0, fun a x => ⁅vectorField P π (A r) a x, ξ x⁆) :=
    fun r => toPair_ofPair _ _
  have hXp : toPair X = (ξ, 0) := Prod.ext rfl hX
  have hHX : ∀ r, hessianEnd P π (h.1 r) X = W r := fun r => toPair_injective (by
    rw [toPair_hessianEnd, hW, hXp, hessian_function (h.1 r)])
  have hEX : E X = X := toPair_injective (by
    rw [hE, toPair_functionEnd_sub_formPart, hX, neg_zero, hXp])
  have hEW : ∀ r, E (W r) = -W r := fun r => toPair_injective (by
    rw [hE, toPair_functionEnd_sub_formPart, map_neg, hW]
    exact Prod.ext neg_zero.symm rfl)
  have hV : toPair (hessianEnd P π (h.1 t) (W t) - Z t) =
      (covAdjoint e (A t) (covDeriv e (A t) ξ), 0) := by
    rw [map_sub, toPair_hessianEnd, hW, hessian_covDeriv (h.1 t) hξ hre, hZ]
    exact Prod.ext (sub_zero _) (sub_self _)
  have hU₂ := inner_laplacian_comm (h.1 t) (S := hs.fieldPath t) (U := U) hX hV
    (by rwa [IsBddPairPath.toPair_fieldPath])
  rw [inner_sub_right] at hU₂
  have ha : ∀ r, HasDerivAt (fun r => ⟪hs.fieldPath r, X⟫)
      (⟪hp.fieldPath r, X⟫ - ⟪hs.fieldPath r, W r⟫ + m r * ⟪hs.fieldPath r, X⟫) r := fun r =>
    (hs.hasDerivAt_inner_fieldPath X r).congr_deriv (by
      rw [hS, inner_add_left, inner_sub_left, real_inner_smul_left, hHs r, hEs, hHX, hEX])
  have hb := hp.hasDerivAt_inner_fieldPath X t
  rw [hP, inner_sub_left, inner_add_left, real_inner_smul_left, hHs t, hEs, hHX, hEX] at hb
  have hd := (hb.fun_sub (hasDerivAt_inner_covDeriv h hs hξ hre hW hZ t)).fun_add
    ((hm t).fun_mul (ha t))
  have key := (hs.timeDeriv.hasDerivAt_inner_fieldPath X t).unique
    (hd.congr_of_eventuallyEq (Eventually.of_forall fun r =>
      (hs.hasDerivAt_inner_fieldPath X r).unique (ha r)))
  rw [hS t, inner_add_left, inner_sub_left, real_inner_smul_left, hHs t, hEs, hEW,
    inner_neg_right] at key
  linear_combination key + hU₂

/-- **The row of functions.**  Along a trajectory, if `s' + L s - m (P₀ - P₁) s = p` and
`p' - L p + m (P₀ - P₁) p = q`, then the function `η` of `s` has
`η'' - d_A^* d_A η - (m² + m') η = q₀`. -/
theorem functionRow_eq (h : IsFlowLine P π α β A) (hm : ∀ t, HasDerivAt m (m' t) t)
    (hs : IsBddPairPath e s) (hp : IsBddPairPath e p) (hq : IsBddPairPath e q)
    (hse : ∀ t, timeDeriv s t = p t - hessian P π (A t) (s t) +
      m t • ((s t).1, -(s t).2))
    (hpe : ∀ t, timeDeriv p t = q t + hessian P π (A t) (p t) -
      m t • ((p t).1, -(p t).2)) (t : ℝ) :
    (timeDeriv (timeDeriv s) t).1 - covAdjoint e (A t) (covDeriv e (A t) (s t).1) -
      (m t ^ 2 + m' t) • (s t).1 = (q t).1 := by
  set U : PairFields e := ofPair e _ (isSmoothPair_covDeriv_bracket (P := P) (π := π) (h.1 t)
    (hs.isSmoothPair t).1 (hs.isSmoothPair t).2.1).1
  have hU : toPair U = (covAdjoint e (A t) (covDeriv e (A t) (s t).1), 0) := toPair_ofPair _ _
  set X : PairFields e := functionEnd (hs.timeDeriv.timeDeriv.fieldPath t) - U -
    (m t ^ 2 + m' t) • functionEnd (hs.fieldPath t) - functionEnd (hq.fieldPath t) with hX
  have hX₂ : (toPair X).2 = 0 := by simp [hX, hU]
  have hfun : functionEnd X = X := toPair_injective (by
    rw [toPair_functionEnd]
    exact Prod.ext rfl hX₂.symm)
  have key := inner_functionRow h hm hs hp hq hse hpe t hX₂ hU
  have hz : ⟪X, X⟫ = 0 := by
    show ⟪functionEnd (hs.timeDeriv.timeDeriv.fieldPath t) - U -
      (m t ^ 2 + m' t) • functionEnd (hs.fieldPath t) - functionEnd (hq.fieldPath t), X⟫ = 0
    simp only [inner_sub_left, real_inner_smul_left, isSymmetric_functionEnd _ X, hfun]
    linear_combination key
  have h0 := congrArg (fun u => (toPair u).1) (inner_self_eq_zero.1 hz)
  simp only [hX, map_sub, map_smul, toPair_functionEnd, map_zero, hU,
    IsBddPairPath.toPair_fieldPath, Prod.fst_sub, Prod.smul_fst, Prod.fst_zero] at h0
  exact sub_eq_zero.1 h0

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- The functions of a bounded path of pairs are one. -/
theorem isBddPairPath_fst {u : PairPath M} (hu : IsBddPairPath e u) :
    IsBddPairPath e fun t => ((u t).1, 0) := by
  have hiter : ∀ j t, timeDeriv^[j] (fun r => ((u r).1, (0 : Form M))) t =
      ((timeDeriv^[j] u t).1, 0) := fun j => by
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro t
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', funext ih]
      exact Prod.ext rfl (funext fun a => funext fun x => deriv_const _ _)
  refine ⟨hu.smooth_fst, fun _ => contMDiff_const,
    fun t x => ⟨(hu.re_eq_zero t x).1, fun _ => rfl⟩, fun j w => ?_⟩
  obtain ⟨C, hC⟩ := hu.exists_bound j w
  refine ⟨C, fun t x => ?_⟩
  rw [hiter]
  refine ⟨(hC t x).1, fun a => ?_⟩
  show ‖e.iteratedDeriv w ((0 : Form M) a) x‖ ≤ C
  rw [Pi.zero_apply, e.iteratedDeriv_zero_fun, Pi.zero_apply, norm_zero]
  exact (norm_nonneg _).trans (hC t x).1

/-- **Uniqueness.**  Without right hand side a bounded solution has no function where
`m² + m' > 0`. -/
theorem functionRow_eq_zero (h : IsFlowLine P π α β A) (hm : ∀ t, HasDerivAt m (m' t) t)
    (hpos : ∀ t, 0 < m t ^ 2 + m' t) {A₀ : Form M} (hA₀ : IsConnection A₀)
    (hs : IsBddPairPath e s)
    (hse : ∀ t, timeDeriv s t = -hessian P π (A t) (s t) + m t • ((s t).1, -(s t).2))
    (t : ℝ) : (s t).1 = 0 := by
  have h0 : IsBddPairPath e (fun _ => (0 : Pair M)) :=
    isBddPairPath_iff.2 ⟨⟨contMDiff_const, fun _ => contMDiff_const⟩,
      fun _ _ => ⟨rfl, fun _ => rfl⟩, isBoundedBy_zero⟩
  have hse' : ∀ r, timeDeriv s r = (fun _ => (0 : Pair M)) r - hessian P π (A r) (s r) +
      m r • ((s r).1, -(s r).2) := fun r => by rw [hse, zero_sub]
  have hpe : ∀ r, timeDeriv (fun _ : ℝ => (0 : Pair M)) r = (fun _ => (0 : Pair M)) r +
      hessian P π (A r) ((fun _ => (0 : Pair M)) r) -
        m r • (((fun _ => (0 : Pair M)) r).1, -((fun _ => (0 : Pair M)) r).2) := fun r => by
    have hh : hessian P π (A r) (0 : Pair M) = 0 := by
      rw [← map_zero (toPair (e := e)), ← toPair_hessianEnd P π (h.1 r), map_zero]
    show _ = (0 : Pair M) + hessian P π (A r) 0 - m r • ((0 : Pair M).1, -(0 : Pair M).2)
    rw [hh, Prod.fst_zero, Prod.snd_zero, neg_zero, Prod.mk_zero_zero, smul_zero, add_zero,
      sub_zero]
    exact Prod.ext (funext fun _ => deriv_const _ _)
      (funext fun _ => funext fun _ => deriv_const _ _)
  set F : PairPath M := fun r => ((s r).1, 0)
  have hF : IsBddPairPath e F := isBddPairPath_fst hs
  set E₀ : ℝ → ℝ := fun r => ⟪hF.fieldPath r, hF.fieldPath r⟫
  set E₁ : ℝ → ℝ := fun r => 2 * ⟪hF.timeDeriv.fieldPath r, hF.fieldPath r⟫
  set E₂ : ℝ → ℝ := fun r => 2 * (⟪hF.timeDeriv.timeDeriv.fieldPath r, hF.fieldPath r⟫ +
    ⟪hF.timeDeriv.fieldPath r, hF.timeDeriv.fieldPath r⟫)
  have hE₁ : ∀ r, HasDerivAt E₀ (E₁ r) r := fun r =>
    (hasDerivAt_inner_fieldPaths hF hF r).congr_deriv (by
      simp only [E₁, real_inner_comm (hF.fieldPath r)]
      ring)
  have hE₂ : ∀ r, HasDerivAt E₁ (E₂ r) r := fun r =>
    (hasDerivAt_inner_fieldPaths hF.timeDeriv hF r).const_mul 2
  have hlow : ∀ r, (m r ^ 2 + m' r) * E₀ r ≤ ⟪hF.timeDeriv.timeDeriv.fieldPath r,
      hF.fieldPath r⟫ := fun r => by
    set U : PairFields e := ofPair e _ (isSmoothPair_covDeriv_bracket (P := P) (π := π) (h.1 r)
      (hs.isSmoothPair r).1 (hs.isSmoothPair r).2.1).1
    have hU : toPair U = (covAdjoint e (A r) (covDeriv e (A r) (s r).1), 0) := toPair_ofPair _ _
    have hr := functionRow_eq h hm hs h0 h0 hse' hpe r
    have hFF : toPair (hF.timeDeriv.timeDeriv.fieldPath r) =
        toPair (U + (m r ^ 2 + m' r) • hF.fieldPath r) := by
      rw [map_add, map_smul, IsBddPairPath.toPair_fieldPath, IsBddPairPath.toPair_fieldPath, hU]
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_zero, sub_sub, sub_eq_zero] at hr
        exact hr
      · have hd : ∀ q, (timeDeriv F q).2 = 0 := fun q =>
          funext fun a => funext fun x => deriv_const _ _
        refine funext fun a => funext fun x => ?_
        show deriv (fun q => (timeDeriv F q).2 a x) r = _
        simp [hd, F]
    rw [toPair_injective hFF, inner_add_left, real_inner_smul_left]
    refine le_add_of_nonneg_left ?_
    rw [inner_eq_integral_pairInner, hU, IsBddPairPath.toPair_fieldPath]
    simp only [pairInner, F, Pi.zero_apply, inner_zero_left, Finset.sum_const_zero, add_zero]
    rw [integral_inner_covAdjoint_covDeriv e (h.1 r) (hs.isSmoothPair r).1 (hs.isSmoothPair r).1]
    exact integral_nonneg fun x => Finset.sum_nonneg fun a _ => real_inner_self_nonneg
  have hnn : ∀ r, 0 ≤ E₂ r := fun r => mul_nonneg zero_le_two (add_nonneg
    ((mul_nonneg (hpos r).le real_inner_self_nonneg).trans (hlow r)) real_inner_self_nonneg)
  have hmono : Monotone E₁ := monotone_of_hasDerivAt_nonneg hE₂ hnn
  obtain ⟨C, hC⟩ := (hF.isBddFieldPath_fieldPath hA₀ 0 0).exists_bound
  have hbd : ∀ r, E₀ r ≤ C ^ 2 := fun r => by
    have := hC r
    rw [SpectralFlow.SolvableOperator.embed_zero, UniformSpace.Completion.norm_coe] at this
    show ⟪hF.fieldPath r, hF.fieldPath r⟫ ≤ _
    rw [real_inner_self_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have hconv : ConvexOn ℝ univ E₀ := by
    refine Monotone.convexOn_univ_of_deriv (fun r => (hE₁ r).differentiableAt) ?_
    rwa [funext fun r => (hE₁ r).deriv]
  have hconst : ∀ r, E₁ r = 0 := fun r => by
    by_contra hne
    have hb := hC
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · set y := r + (C ^ 2 + 1 - E₀ r) / E₁ r with hy
      have hneg : (C ^ 2 + 1 - E₀ r) / E₁ r < 0 := by
        refine div_neg_of_pos_of_neg ?_ hlt
        linarith [hbd r]
      have := hconv.slope_le_deriv (x := y) (y := r) trivial trivial (by linarith)
        (hE₁ r).differentiableAt
      rw [(hE₁ r).deriv, slope_def_field, div_le_iff₀ (by linarith)] at this
      have h2 : E₁ r * (r - y) = -(C ^ 2 + 1 - E₀ r) := by
        rw [hy]; field_simp; ring
      linarith [hbd y]
    · set y := r + (C ^ 2 + 1 - E₀ r) / E₁ r with hy
      have hgt' : 0 < (C ^ 2 + 1 - E₀ r) / E₁ r := div_pos (by linarith [hbd r]) hgt
      have := hconv.deriv_le_slope (x := r) (y := y) trivial trivial (by linarith)
        (hE₁ r).differentiableAt
      rw [(hE₁ r).deriv, slope_def_field, le_div_iff₀ (by linarith)] at this
      have h2 : E₁ r * (y - r) = C ^ 2 + 1 - E₀ r := by
        rw [hy]; field_simp; ring
      linarith [hbd y]
  have hz : E₂ t = 0 := ((hE₂ t).congr_of_eventuallyEq
    (Eventually.of_forall fun r => (hconst r).symm)).unique (hasDerivAt_const t 0)
  have h00 : E₀ t = 0 := by
    have h1 := hlow t
    have h2 : 0 ≤ E₀ t := real_inner_self_nonneg
    have h3 : 0 ≤ ⟪hF.timeDeriv.fieldPath t, hF.timeDeriv.fieldPath t⟫ := real_inner_self_nonneg
    simp only [E₂] at hz
    nlinarith [hpos t]
  have h4 := congrArg (fun u => (toPair u).1) (inner_self_eq_zero.1 h00)
  simpa [F, IsBddPairPath.toPair_fieldPath] using h4

end FarTopology.InstantonClosed
