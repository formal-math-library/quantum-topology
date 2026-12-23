/-
The gauge transformation of a pair whose function has length near one.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.Algebra
import Canon.InstantonFloer.Closed.Proofs.Compact.GaugeNear

/-!
# From a pair of almost unit length to a gauge transformation

The function of such a pair, divided by its length, is a gauge transformation `g`.  Its conjugate
carries the pair to one with real function, on which all powers of the twisted operator of `g · A`
and `B` are as small as before, and the difference `g · A - B` is the imaginary part of the twisted
derivative of this function, divided by it: it is bounded with one derivative in square mean.

* `FarTopology.InstantonClosed.exists_gauge_of_pair`: the transfer.
-/

open Set Module MeasureTheory InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

section Algebra

/-- The imaginary part of a quaternion. -/
def imaginaryPart : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => q - (q.re : ℍ[ℝ])
      map_add' := fun q q' => by ext <;> simp
      map_smul' := fun c q => by ext <;> simp }

/-- The imaginary part, applied. -/
theorem imaginaryPart_apply (q : ℍ[ℝ]) : imaginaryPart q = q - (q.re : ℍ[ℝ]) := rfl

/-- The imaginary part is not longer. -/
theorem norm_imaginaryPart_le (q : ℍ[ℝ]) : ‖imaginaryPart q‖ ≤ ‖q‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [sq, sq, ← Quaternion.normSq_eq_norm_mul_self, ← Quaternion.normSq_eq_norm_mul_self,
    imaginaryPart_apply, Quaternion.normSq_def', Quaternion.normSq_def']
  simp
  positivity

/-- The real part as a continuous linear map. -/
def realPart : ℍ[ℝ] →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => q.re
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp }

/-- The real part, applied. -/
theorem realPart_apply (q : ℍ[ℝ]) : realPart q = q.re := rfl

/-- The real part is not longer. -/
theorem abs_re_le (q : ℍ[ℝ]) : |q.re| ≤ ‖q‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [sq_abs, sq ‖q‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  linarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]

end Algebra

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {A B : Form M}

/-- Where the function of a field is real, its twisted derivative splits into the derivative of
the function and the difference of the connections. -/
theorem pairDeriv_apply_zero (hA : IsConnection A) (hB : IsConnection B) {v : M → PairValue}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, PairValue) ∞ v) (hre : ∀ x, v x 0 = (((v x 0).re : ℝ) : ℍ[ℝ]))
    (i : Fin 3) (x : M) :
    (pairDeriv e A B i v x 0).re = Manifold.frameDeriv e.toFun i (fun y => (v y 0).re) x ∧
      imaginaryPart (pairDeriv e A B i v x 0) = (v x 0).re • (A i x - B i x) := by
  have hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => v y 0 :=
    (PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) 0).contMDiff.comp hv
  have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => v y 0) x := hc.mdifferentiableAt (by simp)
  set d := e.deriv i (fun y => v y 0) x with hd'
  have h1 : (Manifold.frameDeriv e.toFun i v x) 0 = d :=
    (Manifold.frameDeriv_clm_apply e.toFun i (PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) 0)
      (hv.mdifferentiableAt (by simp))).symm
  have h2 : imaginaryPart d = 0 := by
    rw [hd', OrientedFrame.deriv, ← Manifold.frameDeriv_clm_apply e.toFun i imaginaryPart hd,
      show (fun y => imaginaryPart (v y 0)) = fun _ => (0 : ℍ[ℝ]) from funext fun y => by
        rw [imaginaryPart_apply]; exact sub_eq_zero.2 (hre y)]
    exact Manifold.frameDeriv_fun_const e.toFun i (0 : ℍ[ℝ]) x
  have h3 : d.re = Manifold.frameDeriv e.toFun i (fun y => (v y 0).re) x :=
    (Manifold.frameDeriv_clm_apply e.toFun i realPart hd).symm
  have h4 : pairDeriv e A B i v x 0 = d + (v x 0).re • (A i x - B i x) := by
    rw [pairDeriv, PiLp.add_apply, h1, valueTwist_apply, hre x]
    simp [Quaternion.coe_mul_eq_smul, Quaternion.mul_coe_eq_smul, smul_sub]
  refine ⟨by rw [h4, ← h3]; simp [(hA i).2 x, (hB i).2 x], ?_⟩
  rw [h4, map_add, h2, zero_add, imaginaryPart_apply]
  simp [(hA i).2 x, (hB i).2 x]

/-- **The difference of the connections, one derivative, pointwise**: it is controlled by the
twisted derivative of the function before the gauge transformation. -/
theorem norm_sub_le_of_gauge {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) (hA : IsConnection A)
    (hB : IsConnection B) {K : ℝ} (hAK : ∀ i x, ‖A i x‖ ≤ K) (hBK : ∀ i x, ‖B i x‖ ≤ K)
    {p : M → PairValue} (hp : ContMDiff (𝓡 3) 𝓘(ℝ, PairValue) ∞ p)
    (hre : ∀ x, star (g x) * p x 0 = (((star (g x) * p x 0).re : ℝ) : ℍ[ℝ]))
    (hlow : ∀ x, 1 / 2 ≤ (star (g x) * p x 0).re) (i j : Fin 3) (x : M) :
    ‖gaugeTransform e g A i x - B i x‖ ≤ 2 * ‖pairDeriv e A B i p x 0‖ ∧
      ‖e.deriv j (fun y => gaugeTransform e g A i y - B i y) x‖ ≤
        2 * ‖e.deriv j (fun y => pairDeriv e A B i p y 0) x‖ +
          (4 * K * ‖pairDeriv e A B i p x 0‖ +
            8 * ‖pairDeriv e A B j p x 0 * pairDeriv e A B i p x 0‖) := by
  set A' := gaugeTransform e g A
  have hA' := isConnection_gaugeTransform e hg hA
  set v : M → PairValue := fun y => valueMul (star (g y)) (p y) with hv'
  have hv : ContMDiff (𝓡 3) 𝓘(ℝ, PairValue) ∞ v :=
    Manifold.contMDiff_bilin valueMul (star_mem_gaugeGroup hg).1 hp
  have hreal : ∀ y, v y 0 = (((v y 0).re : ℝ) : ℍ[ℝ]) := hre
  have hρ : ∀ y, 1 / 2 ≤ (v y 0).re := hlow
  have hz : ∀ k y, pairDeriv e A' B k v y 0 = star (g y) * pairDeriv e A B k p y 0 :=
    fun k y => by rw [hv', pairDeriv_valueMul_star hg hp k y]; rfl
  have hsp := fun k y => pairDeriv_apply_zero (e := e) hA' hB hv hreal k y
  have hzn : ∀ k y, ‖pairDeriv e A' B k v y 0‖ = ‖pairDeriv e A B k p y 0‖ := fun k y => by
    rw [hz, norm_mul, norm_star, hg.2 y, one_mul]
  have ha : ∀ k y, ‖A' k y - B k y‖ ≤ 2 * ‖pairDeriv e A B k p y 0‖ := fun k y => by
    have h := congrArg norm (hsp k y).2
    rw [norm_smul, Real.norm_of_nonneg (by linarith [hρ y])] at h
    have h' : (v y 0).re * ‖A' k y - B k y‖ ≤ ‖pairDeriv e A B k p y 0‖ := by
      rw [← h, ← hzn]
      exact norm_imaginaryPart_le _
    nlinarith [hρ y, norm_nonneg (A' k y - B k y)]
  refine ⟨ha i x, ?_⟩
  set ρ : M → ℝ := fun y => (v y 0).re with hρdef
  have hρs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ρ :=
    realPart.contMDiff.comp (show ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => v y 0) from
      (PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) 0).contMDiff.comp hv)
  have has : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => A' i y - B i y := (hA' i).1.sub (hB i).1
  have hzs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => pairDeriv e A B i p y 0 :=
    (PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) 0).contMDiff.comp (contMDiff_pairDeriv hA hB i hp)
  have hds : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => star (g y)) x :=
    mdifferentiableAt_of_mem_gaugeGroup (star_mem_gaugeGroup hg) x
  have hL : e.deriv j (fun y => ρ y • (A' i y - B i y)) x =
      imaginaryPart (e.deriv j (fun y => star (g y) * pairDeriv e A B i p y 0) x) := by
    rw [show (fun y => ρ y • (A' i y - B i y)) =
      fun y => imaginaryPart (star (g y) * pairDeriv e A B i p y 0) from funext fun y => by
        rw [← hz, (hsp i y).2]]
    exact Manifold.frameDeriv_clm_apply e.toFun j imaginaryPart
      (hds.mul (hzs.mdifferentiableAt (by simp)))
  have hR : e.deriv j (fun y => ρ y • (A' i y - B i y)) x =
      Manifold.frameDeriv e.toFun j ρ x • (A' i x - B i x) +
        ρ x • e.deriv j (fun y => A' i y - B i y) x :=
    Manifold.frameDeriv_fun_bilin e.toFun j (ContinuousLinearMap.lsmul ℝ ℝ (E := ℍ[ℝ]))
      (hρs.mdifferentiableAt (by simp)) (has.mdifferentiableAt (by simp))
  have hdρ : |Manifold.frameDeriv e.toFun j ρ x| ≤ ‖pairDeriv e A B j p x 0‖ := by
    rw [hρdef, ← (hsp j x).1, ← hzn]
    exact abs_re_le _
  have hdg : ‖star (g x) * e.deriv j g x‖ ≤ 2 * ‖pairDeriv e A B j p x 0‖ + 2 * K := by
    have he : star (g x) * e.deriv j g x =
        (A' j x - B j x) + (B j x - star (g x) * A j x * g x) := by
      simp only [A', gaugeTransform, inv_eq_star_of_mem_gaugeGroup hg]
      abel
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add (ha j x) ((norm_sub_le _ _).trans ?_))
    rw [norm_mul, norm_mul, norm_star, hg.2 x, one_mul, mul_one, two_mul]
    exact add_le_add (hBK j x) (hAK j x)
  have hds' : ‖e.deriv j (fun y => star (g y) * pairDeriv e A B i p y 0) x‖ ≤
      ‖e.deriv j (fun y => pairDeriv e A B i p y 0) x‖ +
        (2 * ‖pairDeriv e A B j p x 0‖ + 2 * K) * ‖pairDeriv e A B i p x 0‖ := by
    rw [e.deriv_fun_mul j hds (hzs.mdifferentiableAt (by simp)),
      deriv_star_of_mem_gaugeGroup e hg]
    refine (norm_add_le _ _).trans (add_le_add (by rw [norm_mul, norm_star, hg.2 x, one_mul]) ?_)
    rw [norm_mul, norm_neg, norm_mul, norm_star, hg.2 x, mul_one]
    exact mul_le_mul_of_nonneg_right hdg (norm_nonneg _)
  have hmain : ‖ρ x • e.deriv j (fun y => A' i y - B i y) x‖ ≤
      ‖e.deriv j (fun y => pairDeriv e A B i p y 0) x‖ +
        (2 * ‖pairDeriv e A B j p x 0‖ + 2 * K) * ‖pairDeriv e A B i p x 0‖ +
      ‖pairDeriv e A B j p x 0‖ * (2 * ‖pairDeriv e A B i p x 0‖) := by
    rw [show ρ x • e.deriv j (fun y => A' i y - B i y) x =
      imaginaryPart (e.deriv j (fun y => star (g y) * pairDeriv e A B i p y 0) x) -
        Manifold.frameDeriv e.toFun j ρ x • (A' i x - B i x) by rw [← hL, hR]; abel]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_imaginaryPart_le _).trans hds') ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hdρ (ha i x) (norm_nonneg _) (norm_nonneg _)
  rw [norm_smul, Real.norm_of_nonneg (by linarith [hρ x])] at hmain
  rw [norm_mul]
  nlinarith [hρ x, norm_nonneg (e.deriv j (fun y => A' i y - B i y) x)]

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

/-- **The gauge transformation of a pair of almost unit length.** -/
theorem exists_gauge_of_pair (e : OrientedFrame o) (K R : ℝ) :
    ∃ R' : ℝ, ∀ {A B : Form M} (hA : IsConnection A) (hB : IsConnection B),
      (∀ i x, ‖A i x‖ ≤ K) → (∀ i x, ‖B i x‖ ≤ K) →
      ∀ p : QuatPairs e, (∀ x, |‖p x 0‖ ^ 2 - 1| ≤ 1 / 2) → (∀ x, ‖p x‖ ≤ R) →
        (∀ k : ℕ, ‖(twistedEnd hA hB ^ k) p‖ ≤ R) →
        (∀ i, jetNorm e.toFun 1 (pairDeriv e A B i ⇑p) ≤ R) →
        ∃ (g : M → ℍ[ℝ]) (hg : g ∈ gaugeGroup M) (v : QuatPairs e),
          (∀ x, v x 0 = (((v x 0).re : ℝ) : ℍ[ℝ]) ∧ 1 / 2 ≤ (v x 0).re ∧ ‖v x‖ ≤ R) ∧
          (∀ k : ℕ, ‖(twistedEnd (isConnection_gaugeTransform e hg hA) hB ^ k) v‖ ≤ R) ∧
          ∀ i, jetNorm e.toFun 1 (gaugeTransform e g A i - B i) ≤ R' := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨S, hS0, hS⟩ := exists_l4Norm_le (V := ℍ[ℝ]) e.isFrame hE
  set π₀ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) 0
  set W : ℝ := ‖π₀‖ * R with hW
  set P : ℝ := ‖ContinuousLinearMap.mul ℝ ℍ[ℝ]‖
  refine ⟨2 * W + ∑ _j : Fin 3, (2 * W + (4 * |K| * W + 8 * (P * (S * W * (S * W))))),
    fun {A B} hA hB hAK hBK p hunit hsup hpow hT => ?_⟩
  set u : M → ℍ[ℝ] := fun x => p x 0
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u := π₀.contMDiff.comp p.contMDiff
  have hpos : ∀ x, 1 / 2 ≤ ‖u x‖ := fun x => by
    have h := (abs_le.1 (hunit x)).1
    nlinarith [norm_nonneg (u x)]
  have hn : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => Real.sqrt ⟪u x, u x⟫ := fun x =>
    (Real.contDiffAt_sqrt (by
      rw [real_inner_self_eq_norm_sq]
      exact pow_ne_zero 2 (by linarith [hpos x] : ‖u x‖ ≠ 0))).contMDiffAt.comp x
        (contMDiff_inner hu hu x)
  set g : M → ℍ[ℝ] := fun x => (Real.sqrt ⟪u x, u x⟫)⁻¹ • u x with hg'
  have hsq : ∀ x, Real.sqrt ⟪u x, u x⟫ = ‖u x‖ := fun x => by
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hg : g ∈ gaugeGroup M := by
    refine ⟨(hn.inv₀ fun x => by rw [hsq]; linarith [hpos x]).smul hu, fun x => ?_⟩
    simp only [hg', hsq]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith [hpos x])]
  let v : QuatPairs e := FrameFields.mk e.isFrame (fun x => valueMul (star (g x)) (p x))
    (Manifold.contMDiff_bilin valueMul (star_mem_gaugeGroup hg).1 p.contMDiff)
  have hv0 : ∀ x, star (g x) * p x 0 = ((‖u x‖ : ℝ) : ℍ[ℝ]) := fun x => by
    simp only [hg', hsq, Quaternion.star_smul, smul_mul_assoc, u]
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, Quaternion.smul_coe]
    congr 1
    field_simp [ne_of_gt (lt_of_lt_of_le one_half_pos (hpos x))]
  have hre : ∀ x, star (g x) * p x 0 = (((star (g x) * p x 0).re : ℝ) : ℍ[ℝ]) := fun x => by
    rw [hv0, Quaternion.re_coe]
  have hlow : ∀ x, 1 / 2 ≤ (star (g x) * p x 0).re := fun x => by
    rw [hv0, Quaternion.re_coe]
    exact hpos x
  have hgn : ∀ x, ‖star (g x)‖ = 1 := fun x => by rw [norm_star, hg.2 x]
  refine ⟨g, hg, v, fun x => ⟨hre x, hlow x, (norm_valueMul_le _ _).trans
    (by rw [hgn, one_mul]; exact hsup x)⟩, fun k => ?_, fun i => ?_⟩
  · have hk : ∀ x, ((twistedEnd (isConnection_gaugeTransform e hg hA) hB ^ k) v) x =
        valueMul (star (g x)) ((twistedEnd hA hB ^ k) p x) := by
      induction k with
      | zero => exact fun x => rfl
      | succ k ih =>
        intro x
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
        exact twistedEnd_valueMul_star hA hB hg ih x
    refine le_trans ?_ (hpow k)
    rw [FrameFields.norm_eq, FrameFields.norm_eq]
    refine (meanNorm_le_mul e.isFrame ((twistedEnd hA hB ^ k) p).contMDiff.continuous zero_le_one
      fun x => ?_).trans_eq (one_mul _)
    rw [hk]
    exact (norm_valueMul_le _ _).trans_eq (by rw [hgn])
  · set y : Fin 3 → M → ℍ[ℝ] := fun k x => pairDeriv e A B k ⇑p x 0
    have hys : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (y k) := fun k =>
      π₀.contMDiff.comp (contMDiff_pairDeriv hA hB k p.contMDiff)
    have hy1 : ∀ k, jetNorm e.toFun 1 (y k) ≤ W := fun k =>
      (jetNorm_clm_le e.isFrame π₀ 1 (contMDiff_pairDeriv hA hB k p.contMDiff)).trans
        (mul_le_mul_of_nonneg_left (hT k) π₀.opNorm_nonneg)
    have hW0 : 0 ≤ W := (jetNorm_nonneg _ _).trans (hy1 i)
    have hy0 : ∀ k, meanNorm e.toFun (y k) ≤ W := fun k =>
      (meanNorm_le_jetNorm 1 _).trans (hy1 k)
    have hbd := fun j x => norm_sub_le_of_gauge (e := e) hg hA hB
      (K := |K|) (fun i x => (hAK i x).trans (le_abs_self K))
      (fun i x => (hBK i x).trans (le_abs_self K)) p.contMDiff hre hlow i j x
    change meanNorm e.toFun _ + ∑ j, meanNorm e.toFun _ ≤ _
    refine add_le_add ((meanNorm_le_mul e.isFrame (hys i).continuous zero_le_two
      fun x => (hbd 0 x).1).trans (mul_le_mul_of_nonneg_left (hy0 i) zero_le_two))
      (Finset.sum_le_sum fun j _ => ?_)
    have hpc : Continuous fun x => y j x * y i x := (hys j).continuous.mul (hys i).continuous
    refine (meanNorm_le_add_mul (c := 2) (c' := 1)
      (e.contMDiff_deriv j (hys i)).continuous
      (g' := fun x => 4 * |K| * ‖y i x‖ + 8 * ‖y j x * y i x‖)
      (((hys i).continuous.norm.const_mul _).add (hpc.norm.const_mul _)) zero_le_two zero_le_one
      fun x => ?_).trans (add_le_add (mul_le_mul_of_nonneg_left
        ((jetNorm_frameDeriv_le 0 (y i) j).trans (hy1 i)) zero_le_two) ?_)
    · rw [one_mul, Real.norm_of_nonneg (by positivity)]
      exact (hbd j x).2
    rw [one_mul]
    refine (meanNorm_le_add_mul (hys i).continuous hpc (by positivity : (0 : ℝ) ≤ 4 * |K|)
      (by norm_num : (0 : ℝ) ≤ 8) fun x => ?_).trans (add_le_add
        (mul_le_mul_of_nonneg_left (hy0 i) (by positivity))
        (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
    · rw [Real.norm_of_nonneg (by positivity)]
    refine (meanNorm_bilin_le_four e.isFrame (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      (hys j).continuous (hys i).continuous).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul ?_ ?_ (l4Norm_nonneg _) (mul_nonneg hS0 hW0))
        (ContinuousLinearMap.mul ℝ ℍ[ℝ]).opNorm_nonneg)
    · exact ((hS _ (hys j)).1).trans (mul_le_mul_of_nonneg_left (hy1 j) hS0)
    · exact ((hS _ (hys i)).1).trans (mul_le_mul_of_nonneg_left (hy1 i) hS0)

end FarTopology.InstantonClosed
