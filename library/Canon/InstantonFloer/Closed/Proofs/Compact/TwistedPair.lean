/-
The extended Hessian of a connection twisted on the left by a second connection.
-/
import Canon.InstantonFloer.Closed.Proofs.Spectral.PairFields

/-!
# The twisted extended Hessian

Two connections `A`, `B` couple the trivial bundle of quaternions by `∇ u = du + A u - u B`: its
parallel sections of unit length are the gauge transformations that carry `A` to `B`.  On pairs of
a quaternion function and a quaternion form the operator `(u, w) ↦ (∇^* w, ∇ u + * ∇ w)` is the
extended Hessian of `B` plus the symbol with coefficients `A - B`, multiplied from the left.  It is
a symmetric system of Dirac type, so solvable, and its square sees the two curvatures.

## Main definitions and results

* `FarTopology.InstantonClosed.QuatPairs`: pairs with arbitrary quaternion values, as fields.
* `FarTopology.InstantonClosed.twistedEnd`: the operator.
* `FarTopology.InstantonClosed.solvableOperator_twistedEnd`: its solvability.
* `FarTopology.InstantonClosed.twistedEnd_valueMul`: the Leibniz rule for a function on the left.
* `FarTopology.InstantonClosed.twistedEnd_valueMul_star`: covariance under gauge transformations.
-/

open Set Module MeasureTheory InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

section Algebra

/-- Multiplication of the four components by a quaternion from the left. -/
def valueMul : ℍ[ℝ] →L[ℝ] PairValue →L[ℝ] PairValue :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => LinearMap.toContinuousLinearMap
        { toFun := fun p => WithLp.toLp 2 fun k => q * p k
          map_add' := fun p p' => by ext k : 1; simp [mul_add]
          map_smul' := fun c p => by ext k : 1; simp }
      map_add' := fun q q' => by ext p k : 2; simp [add_mul]
      map_smul' := fun c q => by ext p k : 2; simp }

/-- The components of a product. -/
@[simp]
theorem valueMul_apply (q : ℍ[ℝ]) (p : PairValue) (k : Fin 4) : valueMul q p k = q * p k := rfl

/-- A product with a product. -/
theorem valueMul_valueMul (q q' : ℍ[ℝ]) (p : PairValue) :
    valueMul q (valueMul q' p) = valueMul (q * q') p := by
  ext k : 1
  simp [mul_assoc]

/-- The symbol commutes with products from the left. -/
theorem hessianSymbol_valueMul (i : Fin 3) (q : ℍ[ℝ]) (p : PairValue) :
    hessianSymbol i (valueMul q p) = valueMul q (hessianSymbol i p) := by
  ext k : 1
  fin_cases i <;> fin_cases k <;> simp [hessianSymbol]

/-- A unit quaternion keeps the inner product. -/
theorem inner_valueMul_valueMul {q : ℍ[ℝ]} (hq : ‖q‖ = 1) (p p' : PairValue) :
    ⟪valueMul q p, valueMul q p'⟫ = ⟪p, p'⟫ := by
  have h : Quaternion.normSq q = 1 := by rw [Quaternion.normSq_eq_norm_mul_self, hq, one_mul]
  simp only [PiLp.inner_apply, valueMul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Quaternion.inner_def, Quaternion.inner_def, star_mul, ← mul_assoc, mul_assoc q, mul_assoc q]
  rw [Quaternion.normSq_def] at h
  simp at h ⊢
  linear_combination (p k).re * (p' k).re * h + (p k).imI * (p' k).imI * h +
    (p k).imJ * (p' k).imJ * h + (p k).imK * (p' k).imK * h

/-- The symbol with quaternion coefficients on the left. -/
def symbolMul (a : Fin 3 → ℍ[ℝ]) : PairValue →L[ℝ] PairValue :=
  ∑ i, (valueMul (a i)).comp (hessianSymbol i)

/-- The symbol with coefficients, applied. -/
theorem symbolMul_apply (a : Fin 3 → ℍ[ℝ]) (p : PairValue) :
    symbolMul a p = ∑ i, valueMul (a i) (hessianSymbol i p) := by
  simp [symbolMul]

/-- The symbol with imaginary coefficients is symmetric. -/
theorem inner_symbolMul {a : Fin 3 → ℍ[ℝ]} (ha : ∀ i, (a i).re = 0) (p p' : PairValue) :
    ⟪symbolMul a p, p'⟫ = ⟪p, symbolMul a p'⟫ := by
  simp only [symbolMul_apply, Fin.sum_univ_three, PiLp.inner_apply, Fin.sum_univ_four]
  simp [hessianSymbol, Quaternion.inner_def, ha]
  ring

end Algebra

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The pair of a function with four quaternion values. -/
def valuePair (u : M → PairValue) : Pair M := (fun x => u x 0, fun a x => u x a.succ)

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The vector of the pair of a function is the function. -/
theorem pairVec_valuePair (u : M → PairValue) : pairVec (valuePair u) = u := by
  funext x
  ext k : 1
  fin_cases k <;> rfl

omit [IsManifold (𝓡 3) ∞ M] in
/-- The components of a smooth function are smooth. -/
theorem contMDiff_valuePair {u : M → PairValue} (hu : ContMDiff (𝓡 3) 𝓘(ℝ, PairValue) ∞ u) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (valuePair u).1 ∧
      ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ((valuePair u).2 a) :=
  ⟨(PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) 0).contMDiff.comp hu,
    fun a => (PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) a.succ).contMDiff.comp hu⟩

variable (e : OrientedFrame o)

/-- The part of order zero of the extended Hessian of `B`. -/
def zeroOrder (B : Form M) (x : M) : PairValue →L[ℝ] PairValue :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => pairVec (extendedHessian e B (valuePair fun _ => p)) x
      map_add' := fun p q => by
        ext k : 1
        fin_cases k <;>
          · simp [pairVec, valuePair, extendedHessian, covDeriv, covAdjoint, starCovCurl,
              OrientedFrame.deriv, Manifold.frameDeriv_fun_const, Fin.sum_univ_three, Ring.lie_def,
              mul_add, add_mul]
            abel
      map_smul' := fun c p => by
        ext k : 1
        fin_cases k <;>
          · simp [pairVec, valuePair, extendedHessian, covDeriv, covAdjoint, starCovCurl,
              OrientedFrame.deriv, Manifold.frameDeriv_fun_const, Fin.sum_univ_three, Ring.lie_def]
            module }

/-- The extended Hessian is the symbol and its part of order zero. -/
theorem pairVec_extendedHessian_eq (B : Form M) {u : Pair M}
    (h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u.1) (h2 : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (u.2 a))
    (x : M) : pairVec (extendedHessian e B u) x =
      (∑ i, hessianSymbol i (Manifold.frameDeriv e.toFun i (pairVec u) x)) +
        zeroOrder e B x (pairVec u x) := by
  ext k : 1
  simp only [frameDeriv_pairVec e h1 h2, Fin.sum_univ_three]
  fin_cases k <;>
    · simp [zeroOrder, valuePair, hessianSymbol, pairVec, extendedHessian, covDeriv, covAdjoint,
        starCovCurl, OrientedFrame.deriv, Manifold.frameDeriv_fun_const, Fin.sum_univ_three]
      abel

/-- The part of order zero passes a product from the left by a bracket. -/
theorem zeroOrder_valueMul (B : Form M) (x : M) (q : ℍ[ℝ]) (p : PairValue) :
    zeroOrder e B x (valueMul q p) =
      valueMul q (zeroOrder e B x p) + symbolMul (fun i => ⁅B i x, q⁆) p := by
  ext k : 1
  simp only [symbolMul_apply, Fin.sum_univ_three]
  fin_cases k <;>
    · simp [zeroOrder, valuePair, hessianSymbol, pairVec, extendedHessian, covDeriv, covAdjoint,
        starCovCurl, OrientedFrame.deriv, Manifold.frameDeriv_fun_const, Fin.sum_univ_three,
        Ring.lie_def, mul_add, mul_sub, mul_assoc]
      abel

/-- The part of order zero of a smooth connection form is smooth. -/
theorem contMDiff_zeroOrder {B : Form M} (hB : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (B a)) :
    ContMDiff (𝓡 3) 𝓘(ℝ, PairValue →L[ℝ] PairValue) ∞ (zeroOrder e B) := by
  have hsc : ∀ i j k, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (Manifold.structureFunction e.isFrame i j k) :=
    fun i j k => Manifold.contMDiff_structureFunction e.isFrame i j k
  have hdiv : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (Manifold.frameDivergence e.isFrame i) :=
    fun i => contMDiff_finsetSum fun j _ => hsc j i j
  have hlie : ∀ (a : Fin 3) (q : ℍ[ℝ]), ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => ⁅B a x, q⁆ :=
    fun a q => by
      simp only [Ring.lie_def]
      exact (Manifold.contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (hB a) contMDiff_const).sub
        (Manifold.contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) contMDiff_const (hB a))
  have hcol : ∀ p, ContMDiff (𝓡 3) 𝓘(ℝ, PairValue) ∞ fun x => zeroOrder e B x p := fun p => by
    change ContMDiff (𝓡 3) 𝓘(ℝ, PairValue) ∞
      (pairVec (extendedHessian e B (valuePair fun _ => p)))
    have hd : ∀ (a : Fin 3) (q : ℍ[ℝ]), e.deriv a (fun _ : M => q) = fun _ => 0 :=
      fun a q => funext fun x => Manifold.frameDeriv_fun_const e.toFun a q x
    refine contMDiff_pairVec ?_ fun a => ?_
    · refine ((contMDiff_finsetSum (t := Finset.univ) fun b _ =>
        ((hdiv b).smul (contMDiff_const (c := p b.succ))).add (hlie b (p b.succ))).neg).congr
          fun x => ?_
      simp [extendedHessian, covAdjoint, valuePair, hd]
    · refine ((hlie a (p 0)).add (((contMDiff_finsetSum (t := Finset.univ) fun k _ =>
        (hsc (a + 1) (a + 2) k).smul (contMDiff_const (c := p k.succ))).neg.add
          (hlie (a + 1) (p (a + 2).succ))).sub (hlie (a + 2) (p (a + 1).succ)))).congr fun x => ?_
      simp [extendedHessian, covDeriv, starCovCurl, valuePair, hd]
  set b := Module.finBasis ℝ PairValue
  have hY : ∀ x, zeroOrder e B x = ∑ k, (LinearMap.toContinuousLinearMap (b.coord k)).smulRight
      (zeroOrder e B x (b k)) := fun x => ContinuousLinearMap.ext fun p => by
    conv_lhs => rw [← b.sum_repr p, map_sum]
    simp only [map_smul, _root_.sum_apply, ContinuousLinearMap.smulRight_apply]
    rfl
  rw [funext hY]
  refine contMDiff_finsetSum fun k _ => ?_
  exact ((ContinuousLinearMap.smulRightL ℝ PairValue PairValue)
    (LinearMap.toContinuousLinearMap (b.coord k))).contMDiff.comp (hcol (b k))

/-- The part of order zero of the twisted operator. -/
def twistedOrder (A B : Form M) (x : M) : PairValue →L[ℝ] PairValue :=
  zeroOrder e B x + symbolMul fun i => A i x - B i x

variable {A A' B : Form M}

/-- The part of order zero of the twisted operator is smooth. -/
theorem contMDiff_twistedOrder (hA : IsConnection A) (hB : IsConnection B) :
    ContMDiff (𝓡 3) 𝓘(ℝ, PairValue →L[ℝ] PairValue) ∞ (twistedOrder e A B) := by
  refine (contMDiff_zeroOrder e fun a => (hB a).1).add ?_
  refine contMDiff_finsetSum fun i _ => ?_
  have h := (ContinuousLinearMap.contMDiff (E := ℍ[ℝ]) (F := PairValue →L[ℝ] PairValue) (n := ∞)
    valueMul).comp ((hA i).1.sub (hB i).1)
  exact ((ContinuousLinearMap.compL ℝ PairValue PairValue PairValue).flip
    (hessianSymbol i)).contMDiff.comp h

variable {e} [MeasurableSpace M] [BorelSpace M]

variable (e) in
/-- The pairs of quaternion functions and forms, as fields. -/
abbrev QuatPairs : Type _ := FrameFields e.isFrame PairValue

/-- **The twisted extended Hessian.** -/
def twistedEnd (hA : IsConnection A) (hB : IsConnection B) : End ℝ (QuatPairs e) where
  toFun u := FrameFields.mk e.isFrame (systemApply hessianSymbol (twistedOrder e A B) e.toFun ⇑u)
    (contMDiff_systemApply e.isFrame (contMDiff_twistedOrder e hA hB) u.contMDiff)
  map_add' u v := FrameFields.ext' <| funext fun x => by
    simp only [FrameFields.coe_mk, FrameFields.coe_add, systemApply, Pi.add_apply, map_add]
    rw [add_add_add_comm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_add]
    exact congrArg _ (Manifold.frameDeriv_fun_add e.toFun i
      (u.contMDiff.mdifferentiableAt (by simp)) (v.contMDiff.mdifferentiableAt (by simp)))
  map_smul' c u := FrameFields.ext' <| funext fun x => by
    simp only [FrameFields.coe_mk, FrameFields.coe_smul, systemApply, RingHom.id_apply,
      Pi.smul_apply, map_smul, Finset.smul_sum, smul_add]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_smul]
    exact congrArg _ (Manifold.frameDeriv_clm_apply e.toFun i
      (c • ContinuousLinearMap.id ℝ PairValue) (u.contMDiff.mdifferentiableAt (by simp)))

omit [MeasurableSpace M] [BorelSpace M] in
/-- The twisted operator is a system of Dirac type. -/
@[simp]
theorem coe_twistedEnd (hA : IsConnection A) (hB : IsConnection B) (u : QuatPairs e) :
    ⇑(twistedEnd hA hB u) = systemApply hessianSymbol (twistedOrder e A B) e.toFun ⇑u := rfl

omit [MeasurableSpace M] [BorelSpace M] in
/-- The twisted operator is the extended Hessian and a product. -/
theorem twistedEnd_apply (hA : IsConnection A) (hB : IsConnection B) (u : QuatPairs e) (x : M) :
    twistedEnd hA hB u x = pairVec (extendedHessian e B (valuePair ⇑u)) x +
      symbolMul (fun i => A i x - B i x) (u x) := by
  rw [pairVec_extendedHessian_eq e B (contMDiff_valuePair u.contMDiff).1
    (contMDiff_valuePair u.contMDiff).2, pairVec_valuePair, coe_twistedEnd, systemApply,
    twistedOrder, add_apply, add_assoc]

omit [MeasurableSpace M] [BorelSpace M] in
/-- **The Leibniz rule**: a function on the left passes to the twisted operator of another left
connection up to the symbol with coefficients its twisted derivative. -/
theorem twistedEnd_valueMul (hA : IsConnection A) (hA' : IsConnection A') (hB : IsConnection B)
    {q : M → ℍ[ℝ]} (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q) {u v : QuatPairs e}
    (hv : ∀ x, v x = valueMul (q x) (u x)) (x : M) :
    twistedEnd hA' hB v x = valueMul (q x) (twistedEnd hA hB u x) +
      symbolMul (fun i => e.deriv i q x + A' i x * q x - q x * A i x) (u x) := by
  have hd : ∀ i, Manifold.frameDeriv e.toFun i ⇑v x =
      valueMul (q x) (Manifold.frameDeriv e.toFun i ⇑u x) + valueMul (e.deriv i q x) (u x) :=
    fun i => by
      rw [show ⇑v = fun y => valueMul (q y) (u y) from funext hv]
      rw [add_comm]
      exact Manifold.frameDeriv_fun_bilin e.toFun i valueMul (hq.mdifferentiableAt (by simp))
        (u.contMDiff.mdifferentiableAt (by simp))
  simp only [coe_twistedEnd, systemApply, twistedOrder, add_apply, hd, hv x, map_add, map_sum,
    zeroOrder_valueMul, hessianSymbol_valueMul, symbolMul_apply, valueMul_valueMul,
    Finset.sum_add_distrib, Ring.lie_def, map_sub, sub_apply, Finset.sum_sub_distrib]
  abel

omit [MeasurableSpace M] [BorelSpace M] in
/-- **Covariance**: the conjugate of a gauge transformation carries the twisted operator to that
of the transformed connection. -/
theorem twistedEnd_valueMul_star (hA : IsConnection A) (hB : IsConnection B) {g : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M) {u v : QuatPairs e} (hv : ∀ x, v x = valueMul (star (g x)) (u x))
    (x : M) :
    twistedEnd (isConnection_gaugeTransform e hg hA) hB v x =
      valueMul (star (g x)) (twistedEnd hA hB u x) := by
  rw [twistedEnd_valueMul hA (isConnection_gaugeTransform e hg hA) hB
    (star_mem_gaugeGroup hg).1 hv, add_eq_left, symbolMul_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h : e.deriv i (fun y => star (g y)) x + gaugeTransform e g A i x * star (g x) -
      star (g x) * A i x = 0 := by
    simp only [gaugeTransform, inv_eq_star_of_mem_gaugeGroup hg, add_mul, mul_assoc,
      mul_star_of_mem_gaugeGroup hg, mul_one, deriv_star_of_mem_gaugeGroup e hg]
    abel
  simp only [h, map_zero, zero_apply]

variable [CompactSpace M] [T2Space M]

/-- The twisted operator is symmetric. -/
theorem isSymmetric_twistedEnd (hA : IsConnection A) (hB : IsConnection B) :
    (twistedEnd (e := e) hA hB).IsSymmetric := fun u v => by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  obtain ⟨hu, hub⟩ := contMDiff_valuePair u.contMDiff
  obtain ⟨hv, hvb⟩ := contMDiff_valuePair v.contMDiff
  have hint : ∀ {h : M → ℝ}, Continuous h → Integrable h (Manifold.frameVolume e.toFun) :=
    fun hh => hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hex : ∀ w : QuatPairs e,
      Continuous (pairVec (extendedHessian e B (valuePair ⇑w))) := fun w => by
    rw [funext fun x => pairVec_extendedHessian_eq e B (contMDiff_valuePair w.contMDiff).1
      (contMDiff_valuePair w.contMDiff).2 x, pairVec_valuePair]
    exact (contMDiff_systemApply e.isFrame (σ := hessianSymbol)
      (contMDiff_zeroOrder e fun a => (hB a).1) w.contMDiff).continuous
  have hsm : ∀ w : QuatPairs e,
      Continuous fun x => symbolMul (fun i => A i x - B i x) (w x) := fun w => by
    simp only [symbolMul_apply]
    exact continuous_finsetSum _ fun i _ => (valueMul.continuous.comp
      ((hA i).1.continuous.sub (hB i).1.continuous)).clm_apply
        ((hessianSymbol i).continuous.comp w.contMDiff.continuous)
  rw [FrameFields.inner_def, FrameFields.inner_def]
  simp only [twistedEnd_apply, inner_add_left, inner_add_right]
  rw [integral_add (hint ((hex u).inner v.contMDiff.continuous))
      (hint ((hsm u).inner v.contMDiff.continuous)),
    integral_add (hint (u.contMDiff.continuous.inner (hex v)))
      (hint (u.contMDiff.continuous.inner (hsm v)))]
  have h := integral_inner_extendedHessian e B hB _ _ hu hub hv hvb
  have hp : ∀ p q : Pair M, pairInner p q = fun x => ⟪pairVec p x, pairVec q x⟫ :=
    fun p q => funext fun x => by
      exact (inner_pairVec ..).symm
  simp only [hp, pairVec_valuePair] at h
  rw [h]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  exact inner_symbolMul (fun i => by simp [(hA i).2 x, (hB i).2 x]) _ _

/-- **The twisted operator is solvable.** -/
theorem solvableOperator_twistedEnd (hA : IsConnection A) (hB : IsConnection B) :
    SpectralFlow.SolvableOperator (twistedEnd (e := e) hA hB) :=
  solvableOperator_of_diracType inner_hessianSymbol hessianSymbol_clifford
    (contMDiff_twistedOrder e hA hB) (fun _ => rfl) (isSymmetric_twistedEnd hA hB)

end FarTopology.InstantonClosed
