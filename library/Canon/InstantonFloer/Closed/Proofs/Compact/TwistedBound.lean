/-
Estimates for the twisted operator that see connections through suprema and curvatures.
-/
import Canon.InstantonFloer.Closed.Proofs.Compact.TwistedDeriv
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.JetNorm

/-!
# Bounds for the twisted operator

For two connections bounded by `K` and with curvatures bounded by `C` the twisted extended Hessian
controls one derivative in square mean and its square controls the derivative of every twisted
derivative, with constants that depend on the frame, `K` and `C` alone: no derivative of a
connection enters.

* `FarTopology.InstantonClosed.exists_jetNorm_one_le_twistedEnd`: the first order.
* `FarTopology.InstantonClosed.exists_jetNorm_one_pairDeriv_le`: the second order.
-/

open Set Module MeasureTheory InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

section Algebra

/-- The norm of a product of the components by a quaternion. -/
theorem norm_valueMul_le (q : ℍ[ℝ]) (p : PairValue) : ‖valueMul q p‖ ≤ ‖q‖ * ‖p‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (le_of_eq ?_)
  simp [mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]

/-- The norm of the action of two quaternions. -/
theorem norm_valueTwist_le (a b : ℍ[ℝ]) (p : PairValue) :
    ‖valueTwist a b p‖ ≤ (‖a‖ + ‖b‖) * ‖p‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [valueTwist_apply, ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
  rw [norm_mul, norm_mul, add_mul, mul_comm (‖p k‖) ‖b‖]

end Algebra

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- A pointwise bound by two functions bounds the square mean. -/
theorem meanNorm_le_add_mul {F G G' : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    [NormedAddCommGroup G'] {f : M → F} {g : M → G} {g' : M → G'} (hg : Continuous g)
    (hg' : Continuous g') {c c' : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c')
    (h : ∀ x, ‖f x‖ ≤ c * ‖g x‖ + c' * ‖g' x‖) :
    meanNorm e.toFun f ≤ c * meanNorm e.toFun g + c' * meanNorm e.toFun g' := by
  have h1 : meanNorm e.toFun f ≤
      meanNorm e.toFun ((fun x => c * ‖g x‖) + fun x => c' * ‖g' x‖) := by
    refine (meanNorm_le_mul e.isFrame (g := (fun x => c * ‖g x‖) + fun x => c' * ‖g' x‖)
      (by fun_prop) zero_le_one fun x => ?_).trans_eq (one_mul _)
    rw [one_mul, Pi.add_apply, Real.norm_of_nonneg (by positivity)]
    exact h x
  refine h1.trans ((meanNorm_add_le e.isFrame (by fun_prop) (by fun_prop)).trans (add_le_add ?_ ?_))
  · exact meanNorm_le_mul e.isFrame hg hc fun x => by simp [abs_of_nonneg hc]
  · exact meanNorm_le_mul e.isFrame hg' hc' fun x => by simp [abs_of_nonneg hc']

/-- The square mean of a finite sum of norms. -/
theorem meanNorm_sum_norm_le {κ : Type*} {F : Type*} [NormedAddCommGroup F] (s : Finset κ)
    {f : κ → M → F} (hf : ∀ k, Continuous (f k)) :
    meanNorm e.toFun (fun x => ∑ k ∈ s, ‖f k x‖) ≤ ∑ k ∈ s, meanNorm e.toFun (f k) := by
  classical
  induction s using Finset.induction with
  | empty => simp [meanNorm]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    refine (meanNorm_add_le e.isFrame (u := fun x => ‖f a x‖)
      (v := fun x => ∑ k ∈ s, ‖f k x‖) (hf a).norm
      (continuous_finsetSum _ fun k _ => (hf k).norm)).trans (add_le_add ?_ ih)
    exact (meanNorm_le_mul e.isFrame (hf a) zero_le_one fun x => by simp).trans_eq (one_mul _)

variable [T2Space M]

/-- **The twisted operator controls one derivative**, with a constant that only depends on the
supremum of the connections. -/
theorem exists_jetNorm_one_le_twistedEnd (e : OrientedFrame o) {K : ℝ} (hK : 0 ≤ K) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {A B : Form M} (hA : IsConnection A) (hB : IsConnection B),
      (∀ i x, ‖A i x‖ ≤ K) → (∀ i x, ‖B i x‖ ≤ K) → ∀ v : QuatPairs e,
        jetNorm e.toFun 1 ⇑v ≤ c * (‖twistedEnd hA hB v‖ + ‖v‖) ∧
        ∀ i, meanNorm e.toFun (pairDeriv e A B i ⇑v) ≤
          c * (‖twistedEnd hA hB v‖ + ‖v‖) := by
  obtain ⟨D, hD0, hD⟩ := jetNorm_succ_le_of_diracType e.isFrame inner_hessianSymbol
    hessianSymbol_clifford (contMDiff_zeroOrder e (B := (0 : Form M)) fun _ => contMDiff_const) 0
  set L : ℝ := ∑ i : Fin 3, ‖hessianSymbol i‖ * (2 * K) with hL
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun i _ => by positivity
  refine ⟨D * (1 + L) + 2 * K, by positivity, fun {A B} hA hB hAK hBK v => ?_⟩
  have htw : ∀ i x, ‖valueTwist (A i x) (B i x) (v x)‖ ≤ 2 * K * ‖v x‖ := fun i x =>
    (norm_valueTwist_le _ _ _).trans
      (mul_le_mul_of_nonneg_right (by linarith [hAK i x, hBK i x]) (norm_nonneg _))
  have hs : meanNorm e.toFun (systemApply hessianSymbol (zeroOrder e (0 : Form M)) e.toFun ⇑v) ≤
      ‖twistedEnd hA hB v‖ + L * ‖v‖ := by
    rw [FrameFields.norm_eq, FrameFields.norm_eq]
    refine (meanNorm_le_add_mul (twistedEnd hA hB v).contMDiff.continuous v.contMDiff.continuous
      zero_le_one hL0 fun x => ?_).trans_eq (by rw [one_mul])
    have he : systemApply hessianSymbol (zeroOrder e (0 : Form M)) e.toFun (⇑v) x =
        twistedEnd hA hB v x - ∑ i, hessianSymbol i (valueTwist (A i x) (B i x) (v x)) := by
      rw [twistedEnd_eq_pairDeriv]
      simp only [systemApply, pairDeriv, map_add, Finset.sum_add_distrib]
      abel
    rw [he, one_mul, hL, Finset.sum_mul]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i _ => ?_)))
    rw [mul_assoc]
    exact ((hessianSymbol i).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (htw i x) (hessianSymbol i).opNorm_nonneg)
  have h1 := hD ⇑v v.contMDiff
  change _ ≤ D * (meanNorm e.toFun _ + meanNorm e.toFun _) at h1
  rw [← FrameFields.norm_eq v] at h1
  have hu0 : 0 ≤ ‖twistedEnd hA hB v‖ + ‖v‖ := by positivity
  have hj : jetNorm e.toFun 1 ⇑v ≤ D * (1 + L) * (‖twistedEnd hA hB v‖ + ‖v‖) := by
    refine (h1.trans (mul_le_mul_of_nonneg_left (add_le_add hs le_rfl) hD0)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hD0
    nlinarith [norm_nonneg v, mul_nonneg hL0 (norm_nonneg (twistedEnd hA hB v))]
  refine ⟨hj.trans (mul_le_mul_of_nonneg_right (by linarith) hu0), fun i => ?_⟩
  have hc := (Manifold.contMDiff_frameDeriv (e.contMDiff_toFun i) v.contMDiff).continuous
  refine (meanNorm_le_add_mul hc v.contMDiff.continuous zero_le_one
    (by linarith : (0 : ℝ) ≤ 2 * K) fun x => ?_).trans ?_
  · rw [one_mul]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (htw i x))
  · rw [one_mul, ← FrameFields.norm_eq v, add_mul]
    refine add_le_add ((jetNorm_frameDeriv_le 0 (⇑v) i).trans hj)
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (by linarith))

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- The commutator of the twisted operator with a twisted derivative, bounded pointwise by the
curvatures. -/
theorem exists_norm_pairDeriv_comm_le (e : OrientedFrame o) {C : ℝ} (hC : 0 ≤ C) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ {A B : Form M} (hA : IsConnection A) (hB : IsConnection B),
      (∀ b x, ‖starCurvature e A b x‖ ≤ C) → (∀ b x, ‖starCurvature e B b x‖ ≤ C) →
      ∀ (j : Fin 3) {v w : QuatPairs e}, ⇑w = pairDeriv e A B j ⇑v → ∀ x,
        ‖twistedEnd hA hB w x - pairDeriv e A B j ⇑(twistedEnd hA hB v) x‖ ≤
          a * ((∑ k, ‖pairDeriv e A B k ⇑v x‖) + ‖v x‖) := by
  have hzc : ∀ j, Continuous (Manifold.frameDeriv e.toFun j (zeroOrder e (0 : Form M))) := fun j =>
    (Manifold.contMDiff_frameDeriv (e.contMDiff_toFun j)
      (contMDiff_zeroOrder e (B := (0 : Form M)) fun _ => contMDiff_const)).continuous
  choose Z hZ using fun j => (isCompact_range
    ((continuous_norm (E := PairValue →L[ℝ] PairValue)).comp (hzc j))).bddAbove
  choose S hS using fun q : Fin 3 × Fin 3 × Fin 3 => (isCompact_range
    (Manifold.contMDiff_structureFunction e.isFrame q.1 q.2.1 q.2.2).continuous.abs).bddAbove
  set G : ℝ := (∑ j, |Z j|) + (∑ q, |S q|) + 6 * C with hG
  have hG0 : 0 ≤ G := by positivity
  set N : ℝ := ∑ i : Fin 3, ‖hessianSymbol i‖ with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun i _ => (hessianSymbol i).opNorm_nonneg
  refine ⟨N * G + G, by positivity, fun {A B} hA hB hAC hBC j {v w} hw x => ?_⟩
  rw [sum_hessianSymbol_pairDeriv_comm hA hB j hw, add_sub_assoc, add_sub_cancel_left]
  set T := ∑ k, ‖pairDeriv e A B k ⇑v x‖ with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun k _ => norm_nonneg _
  have h6 : 6 * C ≤ G := le_add_of_nonneg_left (by positivity)
  have hsf : ∀ i k, |Manifold.structureFunction e.isFrame i j k x| ≤ G := fun i k => by
    refine ((hS (i, j, k) ⟨x, rfl⟩).trans (le_abs_self _)).trans ?_
    refine (Finset.single_le_sum (f := fun q => |S q|) (fun q _ => abs_nonneg _)
      (Finset.mem_univ _)).trans ?_
    exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have hz : ‖Manifold.frameDeriv e.toFun j (zeroOrder e (0 : Form M)) x‖ ≤ G := by
    refine ((hZ j ⟨x, rfl⟩).trans (le_abs_self _)).trans ?_
    refine (Finset.single_le_sum (f := fun q => |Z q|) (fun q _ => abs_nonneg _)
      (Finset.mem_univ _)).trans ?_
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have hcur : ∀ {A : Form M}, (∀ b x, ‖starCurvature e A b x‖ ≤ C) → ∀ i,
      ‖curvaturePair e A i j x‖ ≤ 3 * C := fun {A} hF i =>
    (norm_curvaturePair_le e A i j x).trans (by
      simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) fun b _ => hF b x)
  have hi : ∀ i, ‖(∑ k, Manifold.structureFunction e.isFrame i j k x • pairDeriv e A B k ⇑v x) +
      valueTwist (curvaturePair e A i j x) (curvaturePair e B i j x) (v x)‖ ≤
        G * (T + ‖v x‖) := fun i => by
    refine (norm_add_le _ _).trans ?_
    rw [mul_add, hT, Finset.mul_sum]
    refine add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))
      ((norm_valueTwist_le _ _ _).trans
        (mul_le_mul_of_nonneg_right (by linarith [hcur hAC i, hcur hBC i]) (norm_nonneg _)))
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hsf i k) (norm_nonneg _)
  refine (norm_sub_le _ _).trans ?_
  rw [add_mul, mul_assoc, hN, Finset.sum_mul]
  refine add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)) ?_
  · exact ((hessianSymbol i).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hi i) (hessianSymbol i).opNorm_nonneg)
  · exact ((Manifold.frameDeriv e.toFun j (zeroOrder e (0 : Form M)) x).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hT0) hG0))

/-- **The square of the twisted operator controls the derivative of every twisted derivative**,
with a constant that only depends on suprema of connections and curvatures. -/
theorem exists_jetNorm_one_pairDeriv_le (e : OrientedFrame o) {K C : ℝ} (hK : 0 ≤ K)
    (hC : 0 ≤ C) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {A B : Form M} (hA : IsConnection A) (hB : IsConnection B),
      (∀ i x, ‖A i x‖ ≤ K) → (∀ i x, ‖B i x‖ ≤ K) →
      (∀ a x, ‖starCurvature e A a x‖ ≤ C) → (∀ a x, ‖starCurvature e B a x‖ ≤ C) →
      ∀ (v : QuatPairs e) (j : Fin 3), jetNorm e.toFun 1 (pairDeriv e A B j ⇑v) ≤
        c * (‖twistedEnd hA hB (twistedEnd hA hB v)‖ + ‖twistedEnd hA hB v‖ + ‖v‖) := by
  obtain ⟨c, hc0, hc⟩ := exists_jetNorm_one_le_twistedEnd e hK
  obtain ⟨a, ha0, ha⟩ := exists_norm_pairDeriv_comm_le e hC
  refine ⟨c * (c + a * (3 * c + 1) + c), by positivity,
    fun {A B} hA hB hAK hBK hAC hBC v j => ?_⟩
  let w : QuatPairs e := FrameFields.mk e.isFrame (pairDeriv e A B j ⇑v)
    (contMDiff_pairDeriv hA hB j v.contMDiff)
  set u := twistedEnd hA hB v with hu
  set S := ‖twistedEnd hA hB u‖ + ‖u‖ + ‖v‖ with hS
  have hS1 : ‖twistedEnd hA hB u‖ + ‖u‖ ≤ S := le_add_of_nonneg_right (norm_nonneg _)
  have hS2 : ‖u‖ + ‖v‖ ≤ S := by linarith [norm_nonneg (twistedEnd hA hB u)]
  have hv := (hc hA hB hAK hBK v).2
  have hw : ‖w‖ ≤ c * S := by
    rw [FrameFields.norm_eq]
    exact (hv j).trans (mul_le_mul_of_nonneg_left hS2 hc0)
  have hTc : ∀ k, Continuous (pairDeriv e A B k ⇑v) := fun k =>
    (contMDiff_pairDeriv hA hB k v.contMDiff).continuous
  have hDc : Continuous (pairDeriv e A B j ⇑u) :=
    (contMDiff_pairDeriv hA hB j u.contMDiff).continuous
  have hsum : Continuous fun x => ∑ k, ‖pairDeriv e A B k ⇑v x‖ :=
    continuous_finsetSum _ fun k _ => (hTc k).norm
  have h2 : meanNorm e.toFun (⇑(twistedEnd hA hB w) - pairDeriv e A B j ⇑u) ≤
      a * (3 * (c * S)) + a * S := by
    refine (meanNorm_le_add_mul hsum v.contMDiff.continuous ha0 ha0 fun x => ?_).trans
      (add_le_add (mul_le_mul_of_nonneg_left ?_ ha0) (mul_le_mul_of_nonneg_left ?_ ha0))
    · rw [Pi.sub_apply, Real.norm_of_nonneg (Finset.sum_nonneg fun k _ => norm_nonneg _),
        ← mul_add]
      exact ha hA hB hAC hBC j rfl x
    · refine (meanNorm_sum_norm_le _ hTc).trans ?_
      refine (Finset.sum_le_sum fun k _ =>
        (hv k).trans (mul_le_mul_of_nonneg_left hS2 hc0)).trans_eq ?_
      simp
    · rw [← FrameFields.norm_eq v]
      linarith [norm_nonneg (twistedEnd hA hB u), norm_nonneg u]
  have hDw : ‖twistedEnd hA hB w‖ ≤ c * S + (a * (3 * (c * S)) + a * S) := by
    rw [FrameFields.norm_eq]
    refine le_trans ?_ ((meanNorm_add_le e.isFrame hDc
      ((twistedEnd hA hB w).contMDiff.continuous.sub hDc)).trans (add_le_add
        (((hc hA hB hAK hBK u).2 j).trans (mul_le_mul_of_nonneg_left hS1 hc0)) h2))
    rw [add_sub_cancel]
  refine ((hc hA hB hAK hBK w).1).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((add_le_add hDw hw).trans_eq ?_) hc0
  ring

end FarTopology.InstantonClosed
