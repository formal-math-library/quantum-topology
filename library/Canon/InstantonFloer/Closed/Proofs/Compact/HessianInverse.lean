/-
The inverse of the Hessian off its kernel in the jet norms, and the solution it gives of the
equation for a form coclosed relative to a critical point.
-/
import Canon.InstantonFloer.Closed.Proofs.Compact.CriticalOrbit
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.TameEstimates
import Canon.Lemmas.SpectralFlow.RegularScale.PartialInverse

/-!
# The inverse of the Hessian in the jet norms

The Hessian of a perturbed functional gains one derivative off its kernel in every order from the
second, with one top coefficient for all orders.  At a critical point the function part of its
inverse inverts the Laplacian on coderivatives: it sends a form to a function with the same
coderivative as the covariant derivative of that function.

* `FarTopology.InstantonClosed.exists_jetNorm_hessianEnd_le`: the elliptic estimate.
* `FarTopology.InstantonClosed.exists_jetNorm_le_hessianEnd_norm`: up to the square mean.
* `FarTopology.InstantonClosed.exists_tame_inverse`: the inverse.
* `FarTopology.InstantonClosed.exists_coclosing`: the equation of coclosed forms.
-/

open Set Module MeasureTheory InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  (P : PerturbationFamily e) (π : P.Element) {A : Form M} (hA : IsConnection A)

/-- The second order lies below any small multiple of the third and a multiple of the square
mean. -/
theorem exists_jetNorm_two_le {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : PairFields e,
    jetNorm e.toFun 2 ⇑u ≤ ε * jetNorm e.toFun 3 ⇑u + C * ‖u‖ := by
  obtain ⟨D, hD, hDb⟩ := exists_jetNorm_sq_le (W := imaginaryValues) e.isFrame 1
  obtain ⟨D', hD', hD'b⟩ := exists_jetNorm_sq_le (W := imaginaryValues) e.isFrame 0
  refine ⟨D ^ 2 * D' / ε ^ 2, by positivity, fun u => ?_⟩
  set a := jetNorm e.toFun 2 ⇑u
  set c := jetNorm e.toFun 3 ⇑u
  set b := jetNorm e.toFun 1 ⇑u
  set d := jetNorm e.toFun 0 ⇑u
  have hd : ‖u‖ = d := FrameFields.norm_eq u
  have ha : 0 ≤ a := jetNorm_nonneg _ _
  have hb : 0 ≤ b := jetNorm_nonneg _ _
  have hc : 0 ≤ c := jetNorm_nonneg _ _
  have hd0 : 0 ≤ d := jetNorm_nonneg _ _
  rw [hd]
  set C := D ^ 2 * D' / ε ^ 2
  have hC : 0 ≤ C := by positivity
  by_contra! h
  have h1 : a ^ 2 ≤ D * (b * c) := hDb _ u.contMDiff
  have h2 : b ^ 2 ≤ D' * (d * a) := hD'b _ u.contMDiff
  have hεc : 0 ≤ ε * c := mul_nonneg hε.le hc
  have hCd : 0 ≤ C * d := mul_nonneg hC hd0
  have ha0 : 0 < a := lt_of_le_of_lt (add_nonneg hεc hCd) h
  have h3 : a ^ 3 ≤ D ^ 2 * D' * (d * c ^ 2) := by
    refine le_of_mul_le_mul_left ?_ ha0
    calc a * a ^ 3 = (a ^ 2) ^ 2 := by ring
      _ ≤ (D * (b * c)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
      _ = D ^ 2 * c ^ 2 * b ^ 2 := by ring
      _ ≤ D ^ 2 * c ^ 2 * (D' * (d * a)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have h4 : D ^ 2 * D' * (d * c ^ 2) = (ε * c) ^ 2 * (C * d) := by
    rw [show D ^ 2 * D' = ε ^ 2 * C by
      rw [mul_div_cancel₀ _ (pow_ne_zero 2 hε.ne')]]
    ring
  have h5 : (ε * c) ^ 2 * (C * d) ≤ a ^ 2 * (C * d) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hεc (by linarith) 2) hCd
  nlinarith [mul_pos (pow_pos ha0 2) (show 0 < a - C * d by linarith)]

/-- **The elliptic estimate of the Hessian**, with one top coefficient for all orders. -/
theorem exists_jetNorm_hessianEnd_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ m, 2 ≤ m → ∃ C : ℝ, 0 ≤ C ∧
    ∀ u : PairFields e, jetNorm e.toFun (m + 1) ⇑u ≤
      K * jetNorm e.toFun m ⇑(hessianEnd P π hA u) + C * jetNorm e.toFun m ⇑u := by
  obtain ⟨Y, hY, hD⟩ := exists_extendedHessianEnd_eq_systemApply (e := e) hA
  obtain ⟨K, hK, hKb⟩ :=
    exists_jetNorm_succ_le_tame e.isFrame inner_imaginarySymbol imaginarySymbol_clifford hY
  refine ⟨K, hK, fun m hm => ?_⟩
  obtain ⟨C, hC, hCb⟩ := hKb m
  obtain ⟨G, hG⟩ := exists_jetNorm_gradientDerivEnd_le P π hA hm
  refine ⟨K * |G| + C, by positivity, fun u => (hCb _ u.contMDiff).trans ?_⟩
  have hs : ⇑(extendedHessianEnd hA u) =
      ⇑(hessianEnd P π hA u) - ⇑(gradientDerivEnd P π hA u) := by
    rw [hessianEnd, LinearMap.add_apply, FrameFields.coe_add, add_sub_cancel_right]
  rw [← hD, hs, add_mul, ← add_assoc, mul_assoc, ← mul_add]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ hK) le_rfl
  refine (jetNorm_sub_le e.isFrame m (FrameFields.contMDiff _) (FrameFields.contMDiff _)).trans
    (add_le_add le_rfl ((hG u).trans ?_))
  exact mul_le_mul_of_nonneg_right (le_abs_self G) (jetNorm_nonneg _ _)

/-- **The Hessian gains a derivative up to the square mean.** -/
theorem exists_jetNorm_le_hessianEnd_norm : ∀ m, 2 ≤ m → ∃ C : ℝ, 0 ≤ C ∧
    ∀ u : PairFields e, jetNorm e.toFun (m + 1) ⇑u ≤
      C * (jetNorm e.toFun m ⇑(hessianEnd P π hA u) + ‖u‖) := by
  obtain ⟨K, hK, hKb⟩ := exists_jetNorm_hessianEnd_le P π hA
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    obtain ⟨C, hC, hCb⟩ := hKb 2 le_rfl
    obtain ⟨D, hD, hDb⟩ := exists_jetNorm_two_le (e := e) (ε := 1 / (2 * (C + 1))) (by positivity)
    refine ⟨2 * K + 2 * (C * D), by positivity, fun u => ?_⟩
    have h := hCb u
    have h2 := mul_le_mul_of_nonneg_left (hDb u) hC
    have h3 : C * (1 / (2 * (C + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    have h4 := mul_le_mul_of_nonneg_right h3 (jetNorm_nonneg (e := e.toFun) 3 ⇑u)
    have hT := jetNorm_nonneg (e := e.toFun) 2 ⇑(hessianEnd P π hA u)
    nlinarith [mul_nonneg hK (norm_nonneg u), mul_nonneg (mul_nonneg hC hD) hT]
  | succ m hm ih =>
    obtain ⟨C, hC, hCb⟩ := hKb (m + 1) (hm.trans m.le_succ)
    obtain ⟨D, hD, hDb⟩ := ih
    refine ⟨K + C * D, by positivity, fun u => (hCb u).trans ?_⟩
    have h := mul_le_mul_of_nonneg_left ((hDb u).trans (mul_le_mul_of_nonneg_left
      (add_le_add (jetNorm_mono m.le_succ _) le_rfl) hD)) hC
    nlinarith [mul_nonneg hK (norm_nonneg u)]

/-- **The inverse of the Hessian off its kernel** gains one derivative, with one top coefficient
for all orders. -/
theorem exists_tame_inverse : ∃ R Q : PairFields e →ₗ[ℝ] PairFields e,
    (∀ w, hessianEnd P π hA (R w) = w - Q w) ∧ (∀ w, hessianEnd P π hA (Q w) = 0) ∧
    (∀ m, 2 ≤ m → ∃ C : ℝ, 0 ≤ C ∧ ∀ w,
      jetNorm e.toFun (m + 1) ⇑(R w) ≤ C * jetNorm e.toFun m ⇑w) ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m, 2 ≤ m → ∃ C : ℝ, 0 ≤ C ∧ ∀ w,
      jetNorm e.toFun (m + 2) ⇑(R w) ≤
        K * jetNorm e.toFun (m + 1) ⇑w + C * jetNorm e.toFun m ⇑w := by
  have hT := solvableOperator_hessianEnd P π hA
  set T := hessianEnd P π hA
  obtain ⟨R, hR0, hR1, hR2, -⟩ := hT.exists_partialInverse
  obtain ⟨c, hc, hcb⟩ := hT.toRegularOperator.exists_pos_le_norm_sub_orthogonal 0
  have hker : LinearMap.ker (T - (0 : ℝ) • LinearMap.id) = LinearMap.ker T := by
    rw [zero_smul, sub_zero]
  rw [hker] at hcb
  have : FiniteDimensional ℝ (LinearMap.ker T) :=
    hker ▸ hT.toRegularOperator.finiteDimensional_ker_sub 0
  set N := LinearMap.ker T
  let Q : PairFields e →ₗ[ℝ] PairFields e := N.subtype ∘ₗ N.orthogonalProjectionOnto.toLinearMap
  have hQ : ∀ w, T (Q w) = 0 := fun w => LinearMap.mem_ker.1 (N.orthogonalProjectionOnto w).2
  have hQn : ∀ w, ‖Q w‖ ≤ ‖w‖ := fun w => (N.orthogonalProjectionOnto.le_of_opNorm_le
    N.orthogonalProjectionOnto_norm_le w).trans_eq (one_mul _)
  have hTR : ∀ w, T (R w) = w - Q w := fun w => by
    have h := hR1 (w - Q w) fun z hz => Submodule.inner_left_of_mem_orthogonal
      (LinearMap.mem_ker.2 hz) (N.sub_starProjection_mem_orthogonal w)
    rwa [map_sub, hR2 _ (hQ w), sub_zero] at h
  have hRn : ∀ w, ‖R w‖ ≤ c⁻¹ * (2 * ‖w‖) := fun w => by
    have h := hcb (R w) ((Submodule.mem_orthogonal' _ _).2 fun z hz =>
      hR0 w z (LinearMap.mem_ker.1 hz))
    rw [zero_smul, sub_zero, hTR] at h
    rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
    exact h.trans ((norm_sub_le _ _).trans (by linarith [hQn w]))
  have hQj : ∀ m, 2 ≤ m → ∃ C : ℝ, 0 ≤ C ∧ ∀ w,
      jetNorm e.toFun (m + 1) ⇑(Q w) ≤ C * ‖w‖ := fun m hm => by
    obtain ⟨C, hC, hCb⟩ := exists_jetNorm_le_hessianEnd_norm P π hA m hm
    refine ⟨C, hC, fun w => (hCb (Q w)).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
    have h0 := jetNorm_const_smul (0 : ℝ) m (FrameFields.contMDiff w) e.isFrame
    rw [zero_smul, abs_zero, zero_mul] at h0
    rw [show T (Q w) = 0 from hQ w, FrameFields.coe_zero, h0, zero_add]
    exact hQn w
  have hsub : ∀ m, 2 ≤ m → ∃ C : ℝ, 0 ≤ C ∧ ∀ w,
      jetNorm e.toFun (m + 1) ⇑(T (R w)) ≤ jetNorm e.toFun (m + 1) ⇑w + C * ‖w‖ := fun m hm => by
    obtain ⟨C, hC, hCb⟩ := hQj m hm
    refine ⟨C, hC, fun w => ?_⟩
    rw [hTR, FrameFields.coe_sub]
    exact (jetNorm_sub_le e.isFrame _ w.contMDiff (FrameFields.contMDiff _)).trans
      (add_le_add le_rfl (hCb w))
  have hmean : ∀ m (w : PairFields e), ‖w‖ ≤ jetNorm e.toFun m ⇑w := fun m w =>
    (FrameFields.norm_eq w).trans_le (meanNorm_le_jetNorm m _)
  have hgain : ∀ m, 2 ≤ m → ∃ C : ℝ, 0 ≤ C ∧ ∀ w,
      jetNorm e.toFun (m + 1) ⇑(R w) ≤ C * jetNorm e.toFun m ⇑w := fun m hm => by
    obtain ⟨D, hD, hDb⟩ := exists_jetNorm_le_hessianEnd_norm P π hA m hm
    obtain ⟨C, hC, hCb⟩ := hQj m hm
    refine ⟨D * (1 + C + c⁻¹ * 2), by positivity, fun w => (hDb (R w)).trans ?_⟩
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hD
    have h1 : jetNorm e.toFun m ⇑(T (R w)) ≤ jetNorm e.toFun m ⇑w + C * ‖w‖ := by
      rw [hTR, FrameFields.coe_sub]
      exact (jetNorm_sub_le e.isFrame _ w.contMDiff (FrameFields.contMDiff _)).trans
        (add_le_add le_rfl ((jetNorm_mono m.le_succ _).trans (hCb w)))
    nlinarith [hRn w, mul_le_mul_of_nonneg_left (hmean m w) hC,
      mul_le_mul_of_nonneg_left (hmean m w) (inv_nonneg.2 hc.le)]
  obtain ⟨K, hK, hKb⟩ := exists_jetNorm_hessianEnd_le P π hA
  refine ⟨R, Q, hTR, hQ, hgain, K, hK, fun m hm => ?_⟩
  obtain ⟨C, hC, hCb⟩ := hKb (m + 1) (hm.trans m.le_succ)
  obtain ⟨D, hD, hDb⟩ := hgain m hm
  obtain ⟨B, hB, hBb⟩ := hsub m hm
  refine ⟨K * B + C * D, by positivity, fun w => (hCb (R w)).trans ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left (hBb w) hK, mul_le_mul_of_nonneg_left (hDb w) hC,
    mul_le_mul_of_nonneg_left (hmean m w) (mul_nonneg hK hB)]

/-- **The equation of coclosed forms at a critical point.**  The coderivative of a form is the
Laplacian of a function that depends linearly on the form and has one derivative more. -/
theorem exists_coclosing {α : Form M} (hα : α ∈ criticalSet P π) :
    ∃ S : Form M → M → ℍ[ℝ],
    (∀ W, IsConnection W → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (S W) ∧ (∀ x, (S W x).re = 0) ∧
      covAdjoint e α (covDeriv e α (S W)) = covAdjoint e α W) ∧
    (∀ W W', IsConnection W → IsConnection W' → S (W - W') = S W - S W') ∧
    (∀ m, 2 ≤ m → ∃ C : ℝ, 0 ≤ C ∧ ∀ W, IsConnection W →
      jetNorm e.toFun (m + 1) (S W) ≤ C * ∑ a, jetNorm e.toFun m (W a)) ∧
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m, 2 ≤ m → ∃ C : ℝ, 0 ≤ C ∧ ∀ W, IsConnection W →
      jetNorm e.toFun (m + 2) (S W) ≤
        K * ∑ a, jetNorm e.toFun (m + 1) (W a) + C * ∑ a, jetNorm e.toFun m (W a) := by
  classical
  obtain ⟨R, Q, hTR, hTQ, hgain, K, hK, hKb⟩ := exists_tame_inverse P π hα.1
  let pr : imaginaryValues →L[ℝ] ℍ[ℝ] :=
    (PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) 0).comp imaginaryValues.subtypeL
  let S : Form M → M → ℍ[ℝ] :=
    fun W => if h : IsConnection W then (toPair (R (formField e W h))).1 else 0
  have hS : ∀ W (h : IsConnection W), S W = (toPair (R (formField e W h))).1 := fun W h => dif_pos h
  set N : ℝ := ‖componentInclusion 1‖ + ‖componentInclusion 2‖ + ‖componentInclusion 3‖
  have hfield : ∀ m W (h : IsConnection W),
      jetNorm e.toFun m ⇑(formField e W h) ≤ N * ∑ a, jetNorm e.toFun m (W a) := fun m W h => by
    have hs : ∀ (k : Fin 4) (a : Fin 3), ContMDiff (𝓡 3) 𝓘(ℝ, imaginaryValues) ∞
        fun x => componentInclusion k (W a x) := fun k a =>
      (ContinuousLinearMap.contMDiff (E := ℍ[ℝ]) (F := imaginaryValues)
        (componentInclusion k)).comp (h a).1
    have hle : ∀ (k : Fin 4) (a : Fin 3),
        jetNorm e.toFun m (fun x => componentInclusion k (W a x)) ≤
          ‖componentInclusion k‖ * ∑ b, jetNorm e.toFun m (W b) := fun k a =>
      (jetNorm_clm_le e.isFrame _ m (h a).1).trans (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun b => jetNorm e.toFun m (W b))
          (fun b _ => jetNorm_nonneg m _) (Finset.mem_univ a)) (by positivity))
    rw [coe_formField, show N * ∑ a, jetNorm e.toFun m (W a) = _ from add_mul _ _ _, add_mul]
    exact (jetNorm_add_le e.isFrame m ((hs 1 0).add (hs 2 1)) (hs 3 2)).trans (add_le_add
      ((jetNorm_add_le e.isFrame m (hs 1 0) (hs 2 1)).trans (add_le_add (hle 1 0) (hle 2 1)))
      (hle 3 2))
  have hproj : ∀ m W (h : IsConnection W),
      jetNorm e.toFun m (S W) ≤ ‖pr‖ * jetNorm e.toFun m ⇑(R (formField e W h)) := fun m W h => by
    rw [hS W h]
    exact jetNorm_clm_le e.isFrame pr m (FrameFields.contMDiff _)
  refine ⟨S, fun W h => ?_, fun W W' h h' => ?_, fun m hm => ?_, ‖pr‖ * (K * N), by positivity,
    fun m hm => ?_⟩
  · set w := formField e W h
    obtain ⟨hs, hre, -⟩ := isSmoothPair_toPair (R w)
    rw [hS W h]
    refine ⟨hs, hre, ?_⟩
    rw [← covAdjoint_hessian_snd hα (isSmoothPair_toPair (R w)), ← toPair_hessianEnd P π hα.1,
      ← hessian_fst (P := P) (π := π), ← toPair_hessianEnd P π hα.1, hTR, map_sub, hTQ, sub_zero,
      toPair_hessianEnd, hessian_fst]
    exact congrArg (covAdjoint e α) (congrArg Prod.snd (toPair_ofPair _ _))
  · have hd : IsConnection (W - W') := fun a => ⟨(h a).1.sub (h' a).1, fun x => by
      simp [(h a).2 x, (h' a).2 x]⟩
    rw [hS W h, hS W' h', hS _ hd]
    rw [← Prod.fst_sub, ← map_sub, ← map_sub]
    congr 3
    refine toPair_injective ((toPair_ofPair _ _).trans (Eq.symm ?_))
    refine ((map_sub toPair _ _).trans
      (congrArg₂ (· - ·) (toPair_ofPair _ _) (toPair_ofPair _ _))).trans ?_
    exact Prod.ext (sub_self _) rfl
  · obtain ⟨C, hC, hCb⟩ := hgain m hm
    refine ⟨‖pr‖ * (C * N), by positivity, fun W h => (hproj _ W h).trans ?_⟩
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hCb _).trans
      (mul_le_mul_of_nonneg_left (hfield m W h) hC)) (by positivity)
  · obtain ⟨C, hC, hCb⟩ := hKb m hm
    refine ⟨‖pr‖ * (C * N), by positivity, fun W h => (hproj _ W h).trans ?_⟩
    rw [mul_assoc, mul_assoc ‖pr‖, ← mul_add, mul_assoc, mul_assoc C]
    exact mul_le_mul_of_nonneg_left ((hCb _).trans (add_le_add
      (mul_le_mul_of_nonneg_left (hfield (m + 1) W h) hK)
      (mul_le_mul_of_nonneg_left (hfield m W h) hC))) (by positivity)

end FarTopology.InstantonClosed
