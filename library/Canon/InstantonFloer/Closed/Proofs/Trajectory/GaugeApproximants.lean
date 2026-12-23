/-
Smooth functions with a prescribed approximate differential and one more derivative.
-/
import Canon.InstantonFloer.Closed.Proofs.Compact.TwistedPair
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.JetNorm

/-!
# Approximants with one more derivative

The extended Hessian `T` of the trivial connection on quaternion pairs is solvable and gains one
derivative.  If `φ` is a function and `θ` a form, the vector `X` with the kernel part of `(φ, 0)`
and with `T X` the part of `(0, θ)` orthogonal to the kernel has as function component a `χ` which
is one derivative better than `θ` and as near to `φ` in square mean as `θ` is to `dφ`.

## Main results

* `FarTopology.InstantonClosed.exists_gaugeApproximant`: the approximant.
* `FarTopology.InstantonClosed.exists_approximants_succ`: a sequence Cauchy in square mean whose
  differentials are near forms bounded in a jet norm is near one bounded with one jet more.
-/

open Set Module MeasureTheory Filter InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- The extended Hessian on pairs twisted by two connections gains one derivative. -/
theorem exists_jetNorm_succ_le_twistedEnd {A B : Form M} (hA : IsConnection A)
    (hB : IsConnection B) (k : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ X : QuatPairs e,
      jetNorm e.toFun (k + 1) ⇑X ≤ c * (jetNorm e.toFun k ⇑(twistedEnd hA hB X) + ‖X‖) := by
  induction k with
  | zero =>
    obtain ⟨D, hD0, hD⟩ := jetNorm_succ_le_of_diracType e.isFrame inner_hessianSymbol
      hessianSymbol_clifford (contMDiff_twistedOrder e hA hB) 0
    refine ⟨D, hD0, fun X => ?_⟩
    have h := hD ⇑X X.contMDiff
    rw [← coe_twistedEnd hA hB X, show jetNorm e.toFun 0 ⇑X = ‖X‖ from
      (FrameFields.norm_eq X).symm] at h
    exact h
  | succ k ih =>
    obtain ⟨c, hc0, hc⟩ := ih
    obtain ⟨D, hD0, hD⟩ := jetNorm_succ_le_of_diracType e.isFrame inner_hessianSymbol
      hessianSymbol_clifford (contMDiff_twistedOrder e hA hB) (k + 1)
    refine ⟨D * (1 + c), by positivity, fun X => ?_⟩
    have h := hD ⇑X X.contMDiff
    rw [← coe_twistedEnd hA hB X] at h
    have h1 := hc X
    have h2 := jetNorm_mono (e := e.toFun) k.le_succ ⇑(twistedEnd hA hB X)
    have h3 := jetNorm_nonneg (e := e.toFun) (k + 1) ⇑(twistedEnd hA hB X)
    refine h.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hD0
    nlinarith [norm_nonneg X, mul_le_mul_of_nonneg_left h2 hc0]

/-- **An approximate preimage with one more derivative.**  Some `X` is one derivative better than
`W` and as near to `u` in square mean as `T u` is to `W`. -/
theorem exists_twistedEnd_approximant {A B : Form M} (hA : IsConnection A) (hB : IsConnection B)
    (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u W : QuatPairs e, ∃ X : QuatPairs e,
      jetNorm e.toFun (m + 1) ⇑X ≤ C * (jetNorm e.toFun m ⇑W + ‖u‖) ∧
        ‖X - u‖ ≤ C * ‖W - twistedEnd hA hB u‖ := by
  obtain ⟨c, hc0, hc⟩ := exists_jetNorm_succ_le_twistedEnd (e := e) hA hB m
  set T : End ℝ (QuatPairs e) := twistedEnd hA hB with hTdef
  have hT : SpectralFlow.SolvableOperator T := solvableOperator_twistedEnd hA hB
  set K := LinearMap.ker (T - (0 : ℝ) • LinearMap.id)
  have hK : ∀ z, z ∈ K ↔ T z = 0 := fun z => by
    rw [SpectralFlow.mem_ker_sub_smul_iff, zero_smul]
  have : FiniteDimensional ℝ K := hT.toRegularOperator.finiteDimensional_ker_sub 0
  obtain ⟨g, hg, hgap⟩ := hT.toRegularOperator.exists_pos_le_norm_sub_orthogonal 0
  have hinv : 0 ≤ g⁻¹ := inv_nonneg.2 hg.le
  have hC : c ≤ c + 1 ∧ 0 ≤ c + 1 := ⟨by linarith, by linarith⟩
  refine ⟨(c + 1) * (c + 1) * (1 + g⁻¹), by positivity, fun u W => ?_⟩
  obtain ⟨p, hp, q, hq, hu⟩ := K.exists_add_mem_mem_orthogonal u
  obtain ⟨kW, hkW, w, hw, hW⟩ := K.exists_add_mem_mem_orthogonal W
  obtain ⟨v, hv, hvK⟩ := hT.exists_apply_sub_eq 0 (f := w) fun z hz =>
    Submodule.inner_left_of_mem_orthogonal ((hK z).2 (by rw [hz, zero_smul])) hw
  rw [zero_smul, sub_zero] at hv
  have hvK' : v ∈ Kᗮ := (Submodule.mem_orthogonal' K v).2 fun z hz =>
    hvK z (by rw [(hK z).1 hz, zero_smul])
  have hgap' : ∀ z ∈ Kᗮ, ‖z‖ ≤ g⁻¹ * ‖T z‖ := fun z hz => by
    rw [← div_eq_inv_mul, le_div_iff₀ hg, mul_comm]
    simpa using hgap z hz
  have hTK : ∀ y, T y ∈ Kᗮ := fun y => (Submodule.mem_orthogonal' K _).2 fun z hz => by
    rw [hT.isSymmetric, (hK z).1 hz, inner_zero_right]
  have hTu : T u = T q := by rw [hu, map_add, (hK p).1 hp, zero_add]
  set X := v + p
  have hTX : T X = w := by rw [map_add, hv, (hK p).1 hp, add_zero]
  -- sizes
  have hsplit : ∀ {y a b : QuatPairs e}, y = a + b → a ∈ K → b ∈ Kᗮ → ‖a‖ ≤ ‖y‖ ∧ ‖b‖ ≤ ‖y‖ :=
    fun {y a b} hy ha hb => by
      have h := norm_add_sq_real a b
      rw [Submodule.inner_right_of_mem_orthogonal ha hb, mul_zero, add_zero, ← hy] at h
      exact ⟨le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
          (by nlinarith [sq_nonneg ‖b‖]),
        le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (by nlinarith [sq_nonneg ‖a‖])⟩
  obtain ⟨hpu, -⟩ := hsplit hu hp hq
  obtain ⟨hkWW, hwW⟩ := hsplit hW hkW hw
  have hzero : jetNorm e.toFun m ⇑(T kW) = 0 := by
    rw [(hK kW).1 hkW]
    exact le_antisymm ((jetNorm_clm_le e.isFrame (0 : PairValue →L[ℝ] PairValue) m
      (0 : QuatPairs e).contMDiff).trans (by simp)) (jetNorm_nonneg _ _)
  have hWnorm : ‖W‖ ≤ jetNorm e.toFun m ⇑W := by
    rw [FrameFields.norm_eq]; exact meanNorm_le_jetNorm m _
  have hkjet : jetNorm e.toFun m ⇑kW ≤ c * jetNorm e.toFun m ⇑W := by
    refine ((jetNorm_mono m.le_succ _).trans (hc kW)).trans ?_
    rw [hzero, zero_add]
    exact mul_le_mul_of_nonneg_left (hkWW.trans hWnorm) hc0
  have hwjet : jetNorm e.toFun m ⇑w ≤ (c + 1) * jetNorm e.toFun m ⇑W := by
    have h : ⇑w = ⇑W - ⇑kW := by rw [hW]; funext x; simp
    rw [h]
    refine (jetNorm_sub_le e.isFrame m W.contMDiff kW.contMDiff).trans ?_
    linarith
  have hXnorm : ‖X‖ ≤ g⁻¹ * jetNorm e.toFun m ⇑W + ‖u‖ := by
    refine (norm_add_le v p).trans (add_le_add ((hgap' v hvK').trans ?_) hpu)
    rw [hv]
    exact mul_le_mul_of_nonneg_left (hwW.trans hWnorm) hinv
  refine ⟨X, ?_, ?_⟩
  · refine (hc X).trans ?_
    rw [hTX]
    have hJ := jetNorm_nonneg (e := e.toFun) m ⇑W
    calc c * (jetNorm e.toFun m ⇑w + ‖X‖)
        ≤ (c + 1) * ((c + 1) * (1 + g⁻¹) * (jetNorm e.toFun m ⇑W + ‖u‖)) := by
          refine mul_le_mul hC.1 ?_ (add_nonneg (jetNorm_nonneg _ _) (norm_nonneg _)) hC.2
          nlinarith [mul_nonneg hc0 hinv, norm_nonneg u, mul_nonneg hC.2 (norm_nonneg u)]
      _ = _ := by ring
  · have hXu : X - u = v - q := by rw [hu]; simp [X]; abel
    rw [hXu]
    refine (hgap' _ (sub_mem hvK' hq)).trans ?_
    rw [map_sub, hv, ← hTu]
    refine mul_le_mul ?_ ((hsplit (y := W - T u) (a := kW) (b := w - T u) (by rw [hW]; abel) hkW
      (sub_mem hw (hTK u))).2) (norm_nonneg _) (by positivity)
    nlinarith [mul_le_mul hC.1 hC.1 hc0 hC.2]

/-- The inclusion of a component among four. -/
def slotInclusion (k : Fin 4) : ℍ[ℝ] →L[ℝ] PairValue :=
  ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm :
    (Fin 4 → ℍ[ℝ]) →L[ℝ] PairValue).comp (ContinuousLinearMap.single ℝ (fun _ : Fin 4 => ℍ[ℝ]) k)

omit [T2Space M] in
/-- A form read in the last three components is no larger than its components. -/
theorem jetNorm_sum_slotInclusion_le (e : OrientedFrame o) (m : ℕ) {θ : Form M}
    (hθ : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (θ a)) :
    jetNorm e.toFun m (∑ a : Fin 3, fun x => slotInclusion a.succ (θ a x)) ≤
      (∑ k, ‖slotInclusion k‖) * ∑ a, jetNorm e.toFun m (θ a) := by
  rw [Finset.mul_sum]
  refine (jetNorm_sum_le e.isFrame m Finset.univ
    (f := fun (a : Fin 3) x => slotInclusion a.succ (θ a x))
    fun a => (slotInclusion a.succ).contMDiff.comp (hθ a)).trans (Finset.sum_le_sum fun a _ => ?_)
  exact (jetNorm_clm_le e.isFrame (slotInclusion a.succ) m (hθ a)).trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun k => ‖slotInclusion k‖)
      (fun k _ => (slotInclusion k).opNorm_nonneg) (Finset.mem_univ _)) (jetNorm_nonneg _ _))

/-- **A smooth function near a given one whose differential is near a given form and which has
one derivative more than the form.** -/
theorem exists_gaugeApproximant (e : OrientedFrame o) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : M → ℍ[ℝ]) (θ : Form M), ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ →
      (∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (θ a)) →
      ∃ χ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ χ ∧
        jetNorm e.toFun (m + 1) χ ≤
          C * (meanNorm e.toFun φ + ∑ a, jetNorm e.toFun m (θ a)) ∧
        meanNorm e.toFun (χ - φ) ≤ C * ∑ a, meanNorm e.toFun (e.deriv a φ - θ a) := by
  have h0 : IsConnection (0 : Form M) := fun a => ⟨contMDiff_const, fun _ => rfl⟩
  obtain ⟨C, hC0, hC⟩ := exists_twistedEnd_approximant (e := e) h0 h0 m
  set π : PairValue →L[ℝ] ℍ[ℝ] := PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) 0
  set N := ∑ k, ‖slotInclusion k‖
  have hNk : ∀ k, ‖slotInclusion k‖ ≤ N := fun k =>
    Finset.single_le_sum (f := fun k => ‖slotInclusion k‖)
      (fun k _ => (slotInclusion k).opNorm_nonneg) (Finset.mem_univ k)
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun k _ => (slotInclusion k).opNorm_nonneg
  have hι : ∀ k (f : M → ℍ[ℝ]), ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f →
      ContMDiff (𝓡 3) 𝓘(ℝ, PairValue) ∞ fun x => slotInclusion k (f x) := fun k f hf =>
    (slotInclusion k).contMDiff.comp hf
  refine ⟨‖π‖ * C * N, mul_nonneg (mul_nonneg π.opNorm_nonneg hC0) hN0,
    fun φ θ hφ hθ => ?_⟩
  obtain ⟨u, hu⟩ : ∃ u : QuatPairs e, ⇑u = fun x => slotInclusion 0 (φ x) :=
    ⟨FrameFields.mk e.isFrame _ (hι 0 φ hφ), rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : QuatPairs e, ⇑W = ∑ a : Fin 3, fun x => slotInclusion a.succ (θ a x) :=
    ⟨FrameFields.mk e.isFrame (∑ a : Fin 3, fun x => slotInclusion a.succ (θ a x))
      (by simpa [Finset.sum_fn] using
        contMDiff_finsetSum (t := Finset.univ) fun a _ => hι a.succ (θ a) (hθ a)),
      FrameFields.coe_mk _ _⟩
  obtain ⟨X, hX, hXu⟩ := hC u W
  refine ⟨fun x => π (X x), π.contMDiff.comp X.contMDiff, ?_, ?_⟩
  · refine (jetNorm_clm_le e.isFrame π (m + 1) X.contMDiff).trans ?_
    refine (mul_le_mul_of_nonneg_left hX π.opNorm_nonneg).trans ?_
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hC0) π.opNorm_nonneg
    rw [mul_add, add_comm]
    refine add_le_add ?_ ?_
    · rw [FrameFields.norm_eq, hu]
      exact (meanNorm_le_mul e.isFrame hφ.continuous (slotInclusion 0).opNorm_nonneg
        fun x => (slotInclusion 0).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hNk 0) ENNReal.toReal_nonneg)
    · rw [hW]
      exact jetNorm_sum_slotInclusion_le e m hθ
  · have hd : ‖W - twistedEnd h0 h0 u‖ ≤ N * ∑ a, meanNorm e.toFun (e.deriv a φ - θ a) := by
      have hval : ⇑(W - twistedEnd h0 h0 u) =
          ∑ a : Fin 3, fun x => slotInclusion a.succ ((θ a - e.deriv a φ) x) := by
        funext x
        have hzero : ∀ a, e.deriv a (fun _ => (0 : ℍ[ℝ])) x = 0 := fun a => by
          simp [OrientedFrame.deriv, Manifold.frameDeriv, mfderiv_const]
          rfl
        rw [FrameFields.coe_sub, Pi.sub_apply, twistedEnd_apply h0 h0]
        ext k : 1
        fin_cases k <;>
          simp [hW, hu, slotInclusion, pairVec, valuePair, extendedHessian, covDeriv, covAdjoint,
            starCovCurl, symbolMul_apply, Fin.sum_univ_three, Ring.lie_def, hzero]
      have hs : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, PairValue) ∞
          fun x => slotInclusion (Fin.succ a) ((θ a - e.deriv a φ) x) := fun a =>
        hι _ _ ((hθ a).sub (e.contMDiff_deriv a hφ))
      rw [FrameFields.norm_eq, Finset.mul_sum, hval]
      refine (jetNorm_sum_le e.isFrame 0 Finset.univ hs).trans (Finset.sum_le_sum fun a _ => ?_)
      refine meanNorm_le_mul e.isFrame (g := e.deriv a φ - θ a)
        ((e.contMDiff_deriv a hφ).sub (hθ a)).continuous hN0 fun x => ?_
      rw [Pi.sub_apply, Pi.sub_apply, ← norm_sub_rev (θ a x)]
      exact ((slotInclusion a.succ).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hNk _) (norm_nonneg _))
    have he : meanNorm e.toFun ((fun x => π (X x)) - φ) ≤ ‖π‖ * ‖X - u‖ := by
      rw [FrameFields.norm_eq]
      refine meanNorm_le_mul e.isFrame (X - u).contMDiff.continuous π.opNorm_nonneg fun x => ?_
      refine le_trans (le_of_eq ?_) (π.le_opNorm _)
      simp [π, hu, slotInclusion]
    refine he.trans ((mul_le_mul_of_nonneg_left (hXu.trans (mul_le_mul_of_nonneg_left hd hC0))
      π.opNorm_nonneg).trans (le_of_eq ?_))
    ring

/-- **One derivative more along a sequence.**  Functions Cauchy in square mean with differentials
asymptotic to forms bounded in the jet norm of order `m` are asymptotic to functions bounded in
the jet norm of order `m + 1`. -/
theorem exists_approximants_succ (e : OrientedFrame o) (m : ℕ) {C : ℝ} {γ : ℕ → M → ℍ[ℝ]}
    {η : ℕ → Fin 3 → M → ℍ[ℝ]} (hγ : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (γ k))
    (hη : ∀ k a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (η k a))
    (hcau : ∀ ε > 0, ∃ N, ∀ k ≥ N, ∀ l ≥ N, meanNorm e.toFun (γ k - γ l) < ε)
    (hd : ∀ a, Tendsto (fun k => meanNorm e.toFun (η k a - Manifold.frameDeriv e.toFun a (γ k)))
      atTop (𝓝 0))
    (hb : ∀ k a, jetNorm e.toFun m (η k a) ≤ C) :
    ∃ (C' : ℝ) (χ : ℕ → M → ℍ[ℝ]), (∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (χ k)) ∧
      (∀ k, jetNorm e.toFun (m + 1) (χ k) ≤ C') ∧
      Tendsto (fun k => meanNorm e.toFun (χ k - γ k)) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := hcau 1 one_pos
  obtain ⟨B, hB⟩ : ∃ B, ∀ k, meanNorm e.toFun (γ k) ≤ B := by
    refine ⟨∑ k ∈ Finset.range (N + 1), meanNorm e.toFun (γ k) + 1, fun k => ?_⟩
    have hs : ∀ j ≤ N, meanNorm e.toFun (γ j) ≤
        ∑ i ∈ Finset.range (N + 1), meanNorm e.toFun (γ i) := fun j hj =>
      Finset.single_le_sum (f := fun i => meanNorm e.toFun (γ i))
        (fun i _ => ENNReal.toReal_nonneg) (Finset.mem_range.2 (Nat.lt_succ_iff.2 hj))
    rcases le_or_gt k N with hk | hk
    · linarith [hs k hk]
    · have h := meanNorm_add_le (e := e.toFun) e.isFrame (hγ N).continuous
        ((hγ k).continuous.sub (hγ N).continuous)
      rw [add_sub_cancel] at h
      linarith [hs N le_rfl, hN k hk.le N le_rfl]
  obtain ⟨D, hD0, hD⟩ := exists_gaugeApproximant e m
  choose χ hχ hjet hmean using fun k => hD (γ k) (η k) (hγ k) (hη k)
  refine ⟨D * (B + ∑ _a : Fin 3, C), χ, hχ, fun k => (hjet k).trans (mul_le_mul_of_nonneg_left
    (add_le_add (hB k) (Finset.sum_le_sum fun a _ => hb k a)) hD0), ?_⟩
  refine squeeze_zero (fun k => ENNReal.toReal_nonneg) hmean ?_
  have h := (tendsto_finsetSum Finset.univ fun a _ => hd a).const_mul D
  simp only [meanNorm, eLpNorm_sub_comm (η _ _), Finset.sum_const_zero, mul_zero] at h ⊢
  exact h

end FarTopology.InstantonClosed
