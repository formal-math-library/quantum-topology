/-
The square of the twisted extended Hessian and the equations of the difference of two connections.
-/
import Canon.InstantonFloer.Closed.Proofs.Compact.GaugeTransfer

/-!
# The equations of the difference of two connections

The square of the twisted operator of `A` and `B` sees a form through the two curvatures alone.
So, for a pair `v` with real function `ρ`, the coderivative of `a = A - B` times `ρ` is made of
the square of the operator on `v`, `dρ` times `a` and curvature times `v`; the curl of `a` is the
difference of the curvatures less the bracket of `a` with itself.

* `FarTopology.InstantonClosed.twistedEnd_sq_function`: the square on functions.
* `FarTopology.InstantonClosed.twistedEnd_sq_form`: the function component of the square on forms.
* `FarTopology.InstantonClosed.smul_covAdjoint_sub`: the coderivative.
* `FarTopology.InstantonClosed.starCurvature_eq_add`: the curl.
-/

open Set Module MeasureTheory InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {A B : Form M}

/-- The components of the derivative on pairs. -/
theorem pairDeriv_apply {u : M → PairValue} (hu : ContMDiff (𝓡 3) 𝓘(ℝ, PairValue) ∞ u)
    (i : Fin 3) (x : M) (k : Fin 4) :
    pairDeriv e A B i u x k =
      e.deriv i (fun y => u y k) x + A i x * u x k - u x k * B i x := by
  rw [pairDeriv, PiLp.add_apply, valueTwist_apply, add_sub_assoc]
  congr 1
  exact (Manifold.frameDeriv_clm_apply e.toFun i (PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) k)
    (hu.mdifferentiableAt (by simp))).symm

/-- The components of the twisted operator. -/
theorem twistedEnd_apply_components (hA : IsConnection A) (hB : IsConnection B) (v : QuatPairs e)
    (x : M) :
    twistedEnd hA hB v x 0 = -∑ i : Fin 3, (pairDeriv e A B i ⇑v x i.succ +
        Manifold.frameDivergence e.isFrame i x • v x i.succ) ∧
      ∀ a : Fin 3, twistedEnd hA hB v x a.succ = pairDeriv e A B a ⇑v x 0 +
        (pairDeriv e A B (a + 1) ⇑v x (a + 2).succ - pairDeriv e A B (a + 2) ⇑v x (a + 1).succ) -
        ∑ k : Fin 3, Manifold.structureFunction e.isFrame (a + 1) (a + 2) k x • v x k.succ := by
  rw [twistedEnd_eq_pairDeriv]
  refine ⟨?_, fun a => ?_⟩
  · simp [zeroOrder, hessianSymbol, valuePair, pairVec, extendedHessian, covAdjoint,
      OrientedFrame.deriv, Manifold.frameDeriv_fun_const, Fin.sum_univ_three, Ring.lie_def]
    abel
  · fin_cases a <;>
    · simp [zeroOrder, hessianSymbol, valuePair, pairVec, extendedHessian, covDeriv, starCovCurl,
        OrientedFrame.deriv, Manifold.frameDeriv_fun_const, Fin.sum_univ_three, Ring.lie_def]
      abel

/-- The star of the curvature of a connection is imaginary. -/
theorem re_starCurvature (hA : IsConnection A) (a : Fin 3) (x : M) :
    (starCurvature e A a x).re = 0 := by
  simp [starCurvature, Ring.lie_def, Fin.sum_univ_three, (hA _).2 x,
    re_deriv_eq_zero e (hA _).1 (hA _).2]
  ring

/-- On a pair without form the twisted operator has no function and the derivative as form. -/
theorem twistedEnd_function_components (hA : IsConnection A) (hB : IsConnection B)
    {u v : QuatPairs e} (hv : ⇑v = fun y => functionPart (u y)) (x : M) :
    twistedEnd hA hB v x 0 = 0 ∧
      ∀ a : Fin 3, twistedEnd hA hB v x a.succ = pairDeriv e A B a ⇑v x 0 := by
  have h0 : ∀ (i k : Fin 3), pairDeriv e A B i ⇑v x k.succ = 0 := fun i k => by
    rw [hv, pairDeriv_functionPart u.contMDiff]
    fin_cases k <;> simp [functionPart]
  have hz : ∀ k : Fin 3, v x k.succ = 0 := fun k => by
    rw [hv]
    fin_cases k <;> simp [functionPart]
  obtain ⟨h1, h2⟩ := twistedEnd_apply_components hA hB v x
  exact ⟨by rw [h1]; simp [h0, hz], fun a => by rw [h2 a]; simp [h0, hz]⟩

/-- **The square on functions** is the difference of the curvatures. -/
theorem twistedEnd_sq_function (hA : IsConnection A) (hB : IsConnection B) {u v : QuatPairs e}
    (hv : ⇑v = fun y => functionPart (u y)) (x : M) (a : Fin 3) :
    twistedEnd hA hB (twistedEnd hA hB v) x a.succ =
      starCurvature e A a x * v x 0 - v x 0 * starCurvature e B a x := by
  set z := twistedEnd hA hB v
  have hz := twistedEnd_function_components hA hB (u := u) (v := v) hv
  have hz0 : pairDeriv e A B a ⇑z x 0 = 0 := by
    rw [pairDeriv_apply z.contMDiff, show (fun y => z y 0) = fun _ => (0 : ℍ[ℝ]) from
      funext fun y => (hz y).1, (hz x).1]
    simp [OrientedFrame.deriv, Manifold.frameDeriv_fun_const]
  have hzk : ∀ i k : Fin 3, pairDeriv e A B i ⇑z x k.succ =
      pairDeriv e A B i (pairDeriv e A B k ⇑v) x 0 := fun i k => by
    rw [pairDeriv_apply z.contMDiff, pairDeriv_apply (contMDiff_pairDeriv hA hB k v.contMDiff),
      show (fun y => z y k.succ) = fun y => pairDeriv e A B k ⇑v y 0 from
        funext fun y => (hz y).2 k, (hz x).2 k]
  rw [(twistedEnd_apply_components hA hB z x).2 a, hz0, hzk, hzk, zero_add]
  have hzx : ∀ k : Fin 3, z x k.succ = pairDeriv e A B k ⇑v x 0 := (hz x).2
  simp only [hzx]
  have h := congrArg (fun q : PairValue => q 0)
    (pairDeriv_comm (e := e) hA hB v.contMDiff (a + 1) (a + 2) x)
  simp only [PiLp.sub_apply, PiLp.add_apply, valueTwist_apply, curvaturePair_succ,
    WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply] at h
  rw [h, add_sub_cancel_left]

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

/-- **The function of the square on forms** is minus the difference of the curvatures. -/
theorem twistedEnd_sq_form (hA : IsConnection A) (hB : IsConnection B) {w : QuatPairs e}
    (hw : ∀ x, w x 0 = 0) (x : M) :
    twistedEnd hA hB (twistedEnd hA hB w) x 0 =
      -∑ a : Fin 3, (starCurvature e A a x * w x a.succ - w x a.succ * starCurvature e B a x) := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have := Manifold.isOpenPosMeasure_frameVolume e.isFrame
  set D := twistedEnd (e := e) hA hB
  set S : M → ℍ[ℝ] := fun y =>
    ∑ a : Fin 3, (starCurvature e A a y * w y a.succ - w y a.succ * starCurvature e B a y) with hS
  set ψ : M → ℍ[ℝ] := fun y => D (D w) y 0 + S y with hψ'
  have hcur : ∀ {C : Form M}, IsConnection C → ∀ a,
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (starCurvature e C a) := fun {C} hC a => by
    unfold starCurvature
    simp only [Ring.lie_def]
    exact (((e.contMDiff_deriv _ (hC _).1).sub (e.contMDiff_deriv _ (hC _).1)).sub
      (contMDiff_finsetSum fun k _ => (Manifold.contMDiff_structureFunction e.isFrame _ _ k).smul
        (hC k).1)).add ((Manifold.contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (hC _).1
          (hC _).1).sub (Manifold.contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (hC _).1
            (hC _).1))
  have hp : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => w y k := fun k =>
    (PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) k).contMDiff.comp w.contMDiff
  have hD0 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => D (D w) y 0 :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) 0).contMDiff.comp (D (D w)).contMDiff
  have hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ :=
    hD0.add
      (contMDiff_finsetSum fun a _ => (Manifold.contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
        (hcur hA a) (hp a.succ)).sub (Manifold.contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
          (hp a.succ) (hcur hB a)))
  let u : QuatPairs e := FrameFields.mk e.isFrame (fun y => valueMul (ψ y) unitValue)
    (Manifold.contMDiff_bilin valueMul hψ contMDiff_const)
  let v : QuatPairs e := FrameFields.mk e.isFrame (fun y => functionPart (u y))
    (functionPart.contMDiff.comp u.contMDiff)
  have hv0 : ∀ y, v y 0 = ψ y := fun y => by simp [v, u, functionPart, unitValue]
  have hvs : ∀ y (a : Fin 3), v y a.succ = 0 := fun y a => by
    fin_cases a <;> simp [v, functionPart]
  have hsym : ⟪D (D w), v⟫ = ⟪w, D (D v)⟫ := by
    rw [isSymmetric_twistedEnd hA hB, isSymmetric_twistedEnd hA hB]
  have hskew : ∀ {F : ℍ[ℝ]}, F.re = 0 → ∀ p q : ℍ[ℝ],
      ⟪p, F * q⟫ = -⟪F * p, q⟫ ∧ ⟪p, q * F⟫ = -⟪p * F, q⟫ := fun {F} hF p q => by
    constructor <;> simp [Quaternion.inner_def, hF] <;> ring
  have hint : ∀ {h : M → ℝ}, Continuous h → Integrable h (Manifold.frameVolume e.toFun) :=
    fun hh => hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hDc : Continuous fun y => D (D w) y 0 := hD0.continuous
  have hSc : Continuous S := by
    rw [show S = fun y => ψ y - D (D w) y 0 from funext fun y => (add_sub_cancel_left _ _).symm]
    exact hψ.continuous.sub hDc
  have h0 : ∫ y, ⟪ψ y, ψ y⟫ ∂Manifold.frameVolume e.toFun = 0 := by
    have e1 : ∀ y, ⟪D (D w) y, v y⟫ = ⟪D (D w) y 0, ψ y⟫ := fun y => by
      simp only [PiLp.inner_apply, Fin.sum_univ_succ, Finset.univ_unique, Finset.sum_singleton]
      simp [hv0, show v y 1 = 0 from hvs y 0, show v y 2 = 0 from hvs y 1,
        show v y 3 = 0 from hvs y 2]
    have e2 : ∀ y, ⟪w y, D (D v) y⟫ = -⟪S y, ψ y⟫ := fun y => by
      rw [PiLp.inner_apply, Fin.sum_univ_succ, hw y, inner_zero_left, zero_add, hS, sum_inner,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [twistedEnd_sq_function hA hB (u := u) (v := v) rfl y a, hv0, inner_sub_right,
        inner_sub_left, (hskew (re_starCurvature hA a y) _ _).1,
        (hskew (re_starCurvature hB a y) _ _).2]
      ring
    rw [FrameFields.inner_def, FrameFields.inner_def] at hsym
    simp only [e1, e2] at hsym
    rw [integral_neg] at hsym
    have hsum : ∀ y, ⟪ψ y, ψ y⟫ = ⟪D (D w) y 0, ψ y⟫ + ⟪S y, ψ y⟫ := fun y =>
      inner_add_left _ _ _
    simp only [hsum]
    rw [integral_add (hint (hDc.inner hψ.continuous)) (hint (hSc.inner hψ.continuous)), hsym,
      neg_add_cancel]
  have hz := (integral_eq_zero_iff_of_nonneg (fun y => real_inner_self_nonneg)
    (hint (hψ.continuous.inner hψ.continuous))).1 h0
  have hx := inner_self_eq_zero.1 (congrFun
    (((hψ.continuous.inner hψ.continuous).ae_eq_iff_eq (Manifold.frameVolume e.toFun)
      continuous_const).1 hz) x)
  exact eq_neg_of_add_eq_zero_left hx

/-- **The coderivative of the difference** times the function of a pair with real function. -/
theorem smul_covAdjoint_sub (hA : IsConnection A) (hB : IsConnection B) (v : QuatPairs e)
    (hre : ∀ x, v x 0 = (((v x 0).re : ℝ) : ℍ[ℝ])) (x : M) :
    (v x 0).re • covAdjoint e B (fun a y => A a y - B a y) x =
      imaginaryPart (twistedEnd hA hB (twistedEnd hA hB v) x 0) +
        ((2 : ℝ) • ∑ i, Manifold.frameDeriv e.toFun i (fun y => (v y 0).re) x • (A i x - B i x) +
          imaginaryPart (∑ a : Fin 3, (starCurvature e A a x * v x a.succ -
            v x a.succ * starCurvature e B a x))) := by
  let v₀ : QuatPairs e := FrameFields.mk e.isFrame (fun y => functionPart (v y))
    (functionPart.contMDiff.comp v.contMDiff)
  set w : QuatPairs e := v - v₀ with hw'
  have hw : ∀ y, w y 0 = 0 := fun y => by simp [w, v₀, functionPart]
  have hws : ∀ (a : Fin 3), w x a.succ = v x a.succ := fun a => by
    fin_cases a <;> simp [w, v₀, functionPart]
  have hsplit : twistedEnd hA hB (twistedEnd hA hB v) x 0 =
      twistedEnd hA hB (twistedEnd hA hB v₀) x 0 -
        ∑ a : Fin 3, (starCurvature e A a x * v x a.succ - v x a.succ * starCurvature e B a x) := by
    have h := twistedEnd_sq_form hA hB hw x
    simp only [hws] at h
    rw [sub_eq_add_neg, ← h, hw', map_sub, map_sub, FrameFields.coe_sub, Pi.sub_apply,
      PiLp.sub_apply, add_sub_cancel]
  set z := twistedEnd hA hB v₀
  have hz : ∀ y (a : Fin 3), z y a.succ = pairDeriv e A B a ⇑v y 0 := fun y a => by
    rw [(twistedEnd_function_components hA hB (u := v) (v := v₀) rfl y).2 a,
      show ⇑v₀ = fun y => functionPart (v y) from rfl, pairDeriv_functionPart v.contMDiff]
    simp [functionPart]
  set ρ : M → ℝ := fun y => (v y 0).re
  set r : Fin 3 → ℝ := fun i => Manifold.frameDeriv e.toFun i ρ x
  have hρ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ρ :=
    realPart.contMDiff.comp (show ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => v y 0) from
      (PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) 0).contMDiff.comp v.contMDiff)
  have hs := fun i y => pairDeriv_apply_zero (e := e) hA hB v.contMDiff hre i y
  have him : ∀ i, imaginaryPart (e.deriv i (fun y => z y i.succ) x) =
      r i • (A i x - B i x) + ρ x • e.deriv i (fun y => A i y - B i y) x := fun i => by
    have hzs : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => z y i.succ) x :=
      ((PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) i.succ).contMDiff.comp z.contMDiff).mdifferentiableAt
        (by simp)
    rw [OrientedFrame.deriv, ← Manifold.frameDeriv_clm_apply e.toFun i imaginaryPart hzs,
      show (fun y => imaginaryPart (z y i.succ)) = fun y => ρ y • (A i y - B i y) from
        funext fun y => by rw [hz, (hs i y).2]]
    exact Manifold.frameDeriv_fun_bilin e.toFun i (ContinuousLinearMap.lsmul ℝ ℝ (E := ℍ[ℝ]))
      (hρ.mdifferentiableAt (by simp)) (((hA i).1.sub (hB i).1).mdifferentiableAt (by simp))
  have hzx : ∀ i, z x i.succ = (r i : ℍ[ℝ]) + ρ x • (A i x - B i x) := fun i => by
    have h1 := (hs i x).2
    rw [imaginaryPart_apply, (hs i x).1] at h1
    rw [hz, ← h1, add_sub_cancel]
  have hterm : ∀ i, imaginaryPart (pairDeriv e A B i ⇑z x i.succ +
      Manifold.frameDivergence e.isFrame i x • z x i.succ) =
      (2 * r i) • (A i x - B i x) + ρ x • (e.deriv i (fun y => A i y - B i y) x +
        Manifold.frameDivergence e.isFrame i x • (A i x - B i x) +
          ⁅B i x, A i x - B i x⁆) := fun i => by
    rw [pairDeriv_apply z.contMDiff, map_add, map_sub, map_add, him, map_smul, hzx]
    simp only [imaginaryPart_apply, Ring.lie_def]
    ext <;> simp [(hA i).2 x, (hB i).2 x] <;> first | ring1 | exact Or.inr (by ring)
  rw [hsplit, map_sub, (twistedEnd_apply_components hA hB z x).1, map_neg, map_sum]
  simp only [hterm, Finset.sum_add_distrib, ← Finset.smul_sum, mul_smul, covAdjoint, smul_neg,
    smul_add]
  abel

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- **The curvature of a sum**: that of `B`, the curl of the difference and its bracket. -/
theorem starCurvature_eq_add (hA : IsConnection A) (hB : IsConnection B) (a : Fin 3) (x : M) :
    starCurvature e A a x = starCurvature e B a x + starCovCurl e B (fun i y => A i y - B i y) a x +
      ⁅A (a + 1) x - B (a + 1) x, A (a + 2) x - B (a + 2) x⁆ := by
  have hd : ∀ i j, e.deriv i (fun y => A j y - B j y) x = e.deriv i (A j) x - e.deriv i (B j) x :=
    fun i j => by
    have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => A j y - B j y) x :=
      ((hA j).1.sub (hB j).1).mdifferentiableAt (by simp)
    rw [eq_sub_iff_add_eq, ← e.deriv_fun_add i h1 ((hB j).1.mdifferentiableAt (by simp))]
    simp
  simp only [starCurvature, starCovCurl, hd, Ring.lie_def, smul_sub, Finset.sum_sub_distrib,
    mul_sub, sub_mul]
  abel

end FarTopology.InstantonClosed
