/-
The gradient of a perturbation and its derivative in the jet norms, uniformly in the connection.
-/
import Canon.InstantonFloer.Closed.Proofs.Spectral.GradientTerm
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.Embedding
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.FrameSeries
import Canon.Lemmas.InstantonFloer.Closed.GradientDerivSymmetric
import Canon.Lemmas.InstantonFloer.PerturbationLipschitz

/-!
# The gradient in the jet norms

The weights dominate the gradients and their derivatives in the norms `L²_m`, `m ≥ 2`, with
polynomial growth in the connection, and in `L³_1` with linear growth.  As `L³` lies half way
between `L²` and `L⁶`, in first order both grow like the root of the second order only.  The
bounds depend on the connection through its norms alone.

* `FarTopology.InstantonClosed.formJet`: the jet norm of a form.
* `FarTopology.InstantonClosed.exists_formJet_gradient_le`,
  `FarTopology.InstantonClosed.exists_formJet_gradientDeriv_le`: the orders `m ≥ 2`.
* `FarTopology.InstantonClosed.exists_formJet_one_gradient_le`,
  `FarTopology.InstantonClosed.exists_formJet_one_gradientDeriv_le`: the first order.
-/

open Set Module MeasureTheory InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- The jet norm of a form: the sum over the components. -/
def formJet (e : OrientedFrame o) (m : ℕ) (b : Form M) : ℝ :=
  ∑ a, jetNorm e.toFun m (b a)

variable {e : OrientedFrame o}

/-- The jet norm of a form is not negative. -/
theorem formJet_nonneg (m : ℕ) (b : Form M) : 0 ≤ formJet e m b :=
  Finset.sum_nonneg fun _ _ => jetNorm_nonneg _ _

/-- The jet norms of a form increase with the order. -/
theorem formJet_mono {m n : ℕ} (h : m ≤ n) (b : Form M) : formJet e m b ≤ formJet e n b :=
  Finset.sum_le_sum fun _ _ => jetNorm_mono h _

/-- A component is bounded by the form. -/
theorem jetNorm_le_formJet (m : ℕ) (b : Form M) (a : Fin 3) :
    jetNorm e.toFun m (b a) ≤ formJet e m b :=
  Finset.single_le_sum (f := fun a => jetNorm e.toFun m (b a)) (fun _ _ => jetNorm_nonneg _ _)
    (Finset.mem_univ a)

/-- A form is bounded by its components along all words. -/
theorem formJet_le_of_forall_word {m : ℕ} {b : Form M} {S : ℝ}
    (h : ∀ a, ∀ w : List (Fin 3), w.length ≤ m →
      meanNorm e.toFun (e.iteratedDeriv w (b a)) ≤ S) : formJet e m b ≤ 3 * (4 ^ m * S) :=
  (Finset.sum_le_sum fun a _ => jetNorm_le_of_forall_word (h a)).trans_eq (by simp)

variable [CompactSpace M]

/-- The norm `L²_m` of a form is bounded by its jet norm. -/
theorem exists_sobolevNorm_le_formJet (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ b : Form M, IsConnection b →
    sobolevNorm e m 2 b ≤ C * formJet e m b := by
  set N : ℝ := ∑ j ∈ Finset.range (m + 1), ∑ _w : Fin j → Fin 3, ∑ _a : Fin 3, (1 : ℝ)
  have hN : 0 ≤ N :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      zero_le_one
  refine ⟨√N, Real.sqrt_nonneg _, fun b hb => ?_⟩
  have hJ := formJet_nonneg (e := e) m b
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (Real.sqrt_nonneg _) hJ) ?_
  rw [sobolevNorm_two_sq hb, mul_pow, Real.sq_sqrt hN]
  simp only [N, Finset.sum_mul, one_mul]
  refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun a _ =>
    pow_le_pow_left₀ ENNReal.toReal_nonneg ?_ 2
  exact (meanNorm_iteratedDeriv_le_jetNorm (by
    simpa using Nat.le_of_lt_succ (Finset.mem_range.1 hj)) _).trans (jetNorm_le_formJet m b a)

section Cubes

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- The norm of `L³`, cubed. -/
theorem toReal_eLpNorm_three_pow {f : M → V} (hf : Continuous f) :
    (eLpNorm f 3 (Manifold.frameVolume e.toFun)).toReal ^ 3 =
      ∫ x, ‖f x‖ ^ 3 ∂Manifold.frameVolume e.toFun := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have hm : MemLp f 3 (Manifold.frameVolume e.toFun) :=
    hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI : 0 ≤ ∫ x, ‖f x‖ ^ (3 : ℝ) ∂Manifold.frameVolume e.toFun :=
    integral_nonneg fun _ => by positivity
  rw [hm.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofNat, ENNReal.toReal_ofReal (Real.rpow_nonneg hI _), ← Real.rpow_natCast,
    ← Real.rpow_mul hI]
  norm_num

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- The norm of `L³` bounds the square mean. -/
theorem exists_meanNorm_le_three : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : M → V, Continuous f →
    meanNorm e.toFun f ≤ C * (eLpNorm f 3 (Manifold.frameVolume e.toFun)).toReal := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  set μ := Manifold.frameVolume e.toFun
  set c := μ univ ^ (1 / (2 : ENNReal).toReal - 1 / (3 : ENNReal).toReal)
  have hc : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  refine ⟨c.toReal, ENNReal.toReal_nonneg, fun f hf => ?_⟩
  have hm : MemLp f 3 μ := hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [mul_comm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hm.eLpNorm_ne_top hc)
    (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) hm.1)

variable [T2Space M]

/-- **`L³` lies between `L²` and one derivative in square mean.** -/
theorem exists_three_le_sqrt : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : M → V,
    ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f → (eLpNorm f 3 (Manifold.frameVolume e.toFun)).toReal ≤
      C * √(meanNorm e.toFun f * jetNorm e.toFun 1 f) := by
  obtain ⟨C, hC, hC4⟩ := exists_l4Norm_le (V := V) e.isFrame (by simp)
  refine ⟨C + 1, by positivity, fun f hf => ?_⟩
  set μ := Manifold.frameVolume e.toFun
  set L := meanNorm e.toFun f
  set H := jetNorm e.toFun 1 f
  set G := l4Norm e.toFun f
  have hc : Continuous f := hf.continuous
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have hH : 0 ≤ H := jetNorm_nonneg _ _
  have hG : 0 ≤ G := l4Norm_nonneg _
  set T := (eLpNorm f 3 μ).toReal
  have hT : 0 ≤ T := ENNReal.toReal_nonneg
  have key : ∀ s : ℝ, 0 < s → 2 * s * T ^ 3 ≤ s ^ 2 * L ^ 2 + G ^ 4 := fun s hs => by
    rw [toReal_eLpNorm_three_pow hc, meanNorm_sq e.isFrame hc, l4Norm_pow e.isFrame hc,
      ← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrable_of_continuous e.isFrame (hc.norm.fun_pow 2)).const_mul _)
        (integrable_of_continuous e.isFrame (hc.norm.fun_pow 4))]
    refine integral_mono ((integrable_of_continuous e.isFrame (hc.norm.fun_pow 3)).const_mul _)
      (((integrable_of_continuous e.isFrame (hc.norm.fun_pow 2)).const_mul _).add
        (integrable_of_continuous e.isFrame (hc.norm.fun_pow 4))) fun x => ?_
    nlinarith [sq_nonneg (s * ‖f x‖ - ‖f x‖ ^ 2), norm_nonneg (f x)]
  have hcube : T ^ 3 ≤ L * G ^ 2 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hs : 0 < (G ^ 2 + ε) / (L + ε) := by positivity
    by_contra hlt
    push Not at hlt
    rcases hL.eq_or_lt with h0 | h0
    · have h := key ((G ^ 4 + 1) / ε) (by positivity)
      rw [← h0] at h hlt
      simp at h hlt
      have h1 : 2 * (G ^ 4 + 1) ≤ G ^ 4 := by
        refine le_trans ?_ h
        rw [mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hε]
        nlinarith [pow_nonneg hG 4]
      nlinarith [pow_nonneg hG 4]
    · rcases hG.eq_or_lt with g0 | g0
      · have h := key (ε / L ^ 2) (by positivity)
        rw [← g0] at h hlt
        simp at h hlt
        have h1 : 2 * (ε / L ^ 2) * T ^ 3 ≤ ε * (ε / L ^ 2) := h.trans_eq (by field_simp)
        nlinarith [div_pos hε (pow_pos h0 2)]
      · have h := key (G ^ 2 / L) (by positivity)
        have h1 : 2 * (G ^ 2 / L) * T ^ 3 ≤ 2 * (G ^ 2 / L) * (L * G ^ 2) :=
          h.trans_eq (by field_simp; ring)
        linarith [le_of_mul_le_mul_left h1 (by positivity)]
  have h4 : G ≤ C * (L ^ (1 / 4 : ℝ) * H ^ (3 / 4 : ℝ)) := (hC4 f hf).2
  refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) (by positivity) ?_
  have hG4 : G ^ 4 ≤ C ^ 4 * (L * H ^ 3) := by
    refine (pow_le_pow_left₀ hG h4 4).trans_eq ?_
    rw [mul_pow, mul_pow, ← Real.rpow_natCast (L ^ _), ← Real.rpow_natCast (H ^ _),
      ← Real.rpow_mul hL, ← Real.rpow_mul hH]
    norm_num
  calc T ^ 6 = (T ^ 3) ^ 2 := by ring
    _ ≤ (L * G ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hcube 2
    _ = L ^ 2 * G ^ 4 := by ring
    _ ≤ L ^ 2 * (C ^ 4 * (L * H ^ 3)) := mul_le_mul_of_nonneg_left hG4 (sq_nonneg L)
    _ = C ^ 4 * (L * H) ^ 3 := by ring
    _ ≤ (C + 1) ^ 6 * (L * H) ^ 3 := by
      refine mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ hC (by linarith) 4).trans
        (pow_le_pow_right₀ (by linarith) (by norm_num))) (by positivity)
    _ = ((C + 1) * √(L * H)) ^ 6 := by
      rw [mul_pow (C + 1), show (√(L * H)) ^ 6 = (√(L * H) ^ 2) ^ 3 by ring,
        Real.sq_sqrt (mul_nonneg hL hH)]

end Cubes

omit [CompactSpace M] in
/-- A Sobolev norm is not negative, whatever the exponent. -/
theorem sobolevNorm_nonneg (m : ℕ) (p : ℝ) (b : Form M) : 0 ≤ sobolevNorm e m p b :=
  Real.rpow_nonneg (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _

/-- The cube of the norm `L³_1` is the sum of the cubes over the words. -/
theorem sobolevNorm_three_pow {b : Form M} (hb : IsConnection b) :
    sobolevNorm e 1 3 b ^ 3 = ∑ j ∈ Finset.range 2, ∑ w : Fin j → Fin 3, ∑ a,
      (eLpNorm (e.iteratedDeriv (List.ofFn w) (b a)) 3
        (Manifold.frameVolume e.toFun)).toReal ^ 3 := by
  have hc : ∀ (w : List (Fin 3)) a, Continuous (e.iteratedDeriv w (b a)) := fun w a =>
    (e.contMDiff_iteratedDeriv w (hb a).1).continuous
  have hr : ∀ r : ℝ, r ^ (3 : ℝ) = r ^ (3 : ℕ) := fun r => by
    rw [← Real.rpow_natCast]; norm_num
  rw [sobolevNorm, ← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Real.rpow_nonneg (norm_nonneg _) _)]
  norm_num [hr]
  rw [integral_finsetSum _ fun j _ => integrable_of_continuous e.isFrame
    (continuous_finsetSum _ fun w _ => continuous_finsetSum _ fun a _ => (hc _ a).norm.fun_pow 3)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun w _ => integrable_of_continuous e.isFrame
    (continuous_finsetSum _ fun a _ => (hc _ a).norm.fun_pow 3)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [integral_finsetSum _ fun a _ => integrable_of_continuous e.isFrame ((hc _ a).norm.fun_pow 3)]
  exact Finset.sum_congr rfl fun a _ => (toReal_eLpNorm_three_pow (hc _ a)).symm

/-- The norm `L³_1` bounds the square means of the first derivatives. -/
theorem exists_meanNorm_iteratedDeriv_le_three : ∃ C : ℝ, 0 ≤ C ∧ ∀ b : Form M, IsConnection b →
    ∀ w : List (Fin 3), w.length ≤ 1 → ∀ a,
      meanNorm e.toFun (e.iteratedDeriv w (b a)) ≤ C * sobolevNorm e 1 3 b := by
  obtain ⟨C, hC, hC3⟩ := exists_meanNorm_le_three (e := e) (V := ℍ[ℝ])
  refine ⟨C, hC, fun b hb w hw a => (hC3 _
    (e.contMDiff_iteratedDeriv w (hb a).1).continuous).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
  refine le_of_pow_le_pow_left₀ three_ne_zero (sobolevNorm_nonneg _ _ _) ?_
  rw [sobolevNorm_three_pow hb]
  set c := fun (v : List (Fin 3)) i =>
    (eLpNorm (e.iteratedDeriv v (b i)) 3 (Manifold.frameVolume e.toFun)).toReal ^ 3
  have hnn : ∀ v i, 0 ≤ c v i := fun v i => pow_nonneg ENNReal.toReal_nonneg 3
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => ∑ v : Fin j → Fin 3, ∑ i,
      c (List.ofFn v) i)
    (fun j _ => Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun i _ => hnn _ i)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hw)))
  refine le_trans ?_ (Finset.single_le_sum (f := fun v : Fin w.length → Fin 3 => ∑ i,
      c (List.ofFn v) i)
    (fun v _ => Finset.sum_nonneg fun i _ => hnn _ i) (Finset.mem_univ w.get))
  refine le_trans ?_ (Finset.single_le_sum (fun i _ => hnn _ i) (Finset.mem_univ a))
  rw [List.ofFn_get]

variable [T2Space M]

/-- **The norm `L³_1` grows like the root of the second order.** -/
theorem exists_sobolevNorm_three_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ b : Form M, IsConnection b →
    sobolevNorm e 1 3 b ≤ C * √(formJet e 1 b * formJet e 2 b) := by
  obtain ⟨C, hC, hC3⟩ := exists_three_le_sqrt (e := e) (V := ℍ[ℝ])
  set N : ℝ := ∑ j ∈ Finset.range 2, ∑ _w : Fin j → Fin 3, ∑ _a : Fin 3, (1 : ℝ) with hNdef
  have hN : 0 ≤ N :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      zero_le_one
  refine ⟨(N + 1) * C, mul_nonneg (by linarith) hC, fun b hb => ?_⟩
  set X := √(formJet e 1 b * formJet e 2 b)
  refine le_of_pow_le_pow_left₀ three_ne_zero
    (mul_nonneg (mul_nonneg (by linarith) hC) (Real.sqrt_nonneg _)) ?_
  rw [sobolevNorm_three_pow hb]
  have hterm : ∀ j ∈ Finset.range 2, ∀ (w : Fin j → Fin 3) (a : Fin 3),
      (eLpNorm (e.iteratedDeriv (List.ofFn w) (b a)) 3
        (Manifold.frameVolume e.toFun)).toReal ^ 3 ≤ 1 * (C * X) ^ 3 := fun j hj w a => by
    rw [one_mul]
    refine pow_le_pow_left₀ ENNReal.toReal_nonneg ?_ 3
    refine (hC3 _ (e.contMDiff_iteratedDeriv _ (hb a).1)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hC)
    refine mul_le_mul ?_ ?_ (jetNorm_nonneg _ _) (formJet_nonneg _ _)
    · exact (meanNorm_iteratedDeriv_le_jetNorm (by
        simpa using Nat.le_of_lt_succ (Finset.mem_range.1 hj)) _).trans (jetNorm_le_formJet _ _ a)
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1
          (Nat.le_of_lt_succ (Finset.mem_range.1 hj)) with rfl | rfl
      · simpa [OrientedFrame.iteratedDeriv] using
          (jetNorm_le_formJet 1 b a).trans (formJet_mono one_le_two b)
      · simp only [List.ofFn_succ, List.ofFn_zero, OrientedFrame.iteratedDeriv, List.foldr]
        exact (jetNorm_frameDeriv_le 1 (b a) (w 0)).trans (jetNorm_le_formJet 2 b a)
  refine (Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun a _ =>
    hterm j hj w a).trans ?_
  simp only [← Finset.sum_mul]
  calc N * (C * X) ^ 3 ≤ (N + 1) ^ 3 * (C * X) ^ 3 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        nlinarith [mul_nonneg hN hN, mul_nonneg (mul_nonneg hN hN) hN]
    _ = _ := by ring

section Gradient

variable (P : PerturbationFamily e) (π : P.Element)

omit [T2Space M] [CompactSpace M] in
/-- The gradient is its derivative of order zero along a line. -/
theorem derivAlong_grad_zero (i : ℕ) (A b : Form M) : derivAlong (P.grad i) 0 A b = P.grad i A := by
  funext a x
  simp [derivAlong]

omit [T2Space M] in
/-- A series with the weights is bounded along words by the bounds of its terms. -/
theorem meanNorm_iteratedDeriv_series_le (f : ℕ → M → ℍ[ℝ])
    (hf : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (f i))
    (hsup : ∀ m : ℕ, ∃ K : ℝ, ∀ i (w : List (Fin 3)), w.length ≤ m → ∀ x,
      ‖e.iteratedDeriv w (f i) x‖ ≤ K * P.weight i) (w : List (Fin 3)) {X : ℝ}
    (hmean : ∀ i, meanNorm e.toFun (e.iteratedDeriv w (f i)) ≤ X * P.weight i) :
    meanNorm e.toFun (e.iteratedDeriv w fun x => ∑' i, π.1 i • f i x) ≤ X * P.norm π := by
  choose K hK using hsup
  have hg : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => π.1 i • f i x := fun i =>
    (contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := π.1 i)).smul (hf i)
  have heq : ∀ i (v : List (Fin 3)), e.iteratedDeriv v (fun x => π.1 i • f i x) =
      π.1 i • e.iteratedDeriv v (f i) := fun i v => e.iteratedDeriv_const_smul v _ (hf i)
  have hb : ∀ m, ∀ i (v : List (Fin 3)), v.length ≤ m → ∀ x,
      ‖e.iteratedDeriv v (fun x => π.1 i • f i x) x‖ ≤ K m * (P.weight i * |π.1 i|) :=
    fun m i v hv x => by
      rw [heq, Pi.smul_apply, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (hK m i v hv x) (abs_nonneg _)).trans_eq (by ring)
  rw [iteratedDeriv_tsum hg fun m => ⟨_, π.2.mul_left (K m), hb m⟩]
  refine (meanNorm_tsum_le (fun i => (e.contMDiff_iteratedDeriv w (hg i)).continuous)
    (π.2.mul_left (K w.length)) (fun i => hb _ i w le_rfl) (π.2.mul_left X) fun i => ?_).trans_eq
    (by rw [tsum_mul_left]; rfl)
  rw [heq]
  refine (meanNorm_le_mul e.isFrame (e.contMDiff_iteratedDeriv w (hf i)).continuous
    (abs_nonneg (π.1 i)) fun x => by rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]).trans ?_
  exact (mul_le_mul_of_nonneg_left (hmean i) (abs_nonneg _)).trans_eq (by ring)

omit [T2Space M] in
/-- A bound of the gradients along words is one of the gradient of the perturbation. -/
theorem meanNorm_gradient_word_le {A : Form M} (hA : IsConnection A) (a : Fin 3)
    (w : List (Fin 3)) {X : ℝ}
    (hmean : ∀ i, meanNorm e.toFun (e.iteratedDeriv w (P.grad i A a)) ≤ X * P.weight i) :
    meanNorm e.toFun (e.iteratedDeriv w (P.gradient π A a)) ≤ X * P.norm π := by
  refine meanNorm_iteratedDeriv_series_le P π _ (fun i => ((P.isGradient i A hA).1 a).1)
    (fun m => ?_) w hmean
  obtain ⟨R, hR0, hR⟩ := hA.exists_hasCBound e m
  obtain ⟨K, hK⟩ := P.bound_grad_smooth 0 m
  refine ⟨K * (1 + R) ^ m, fun i v hv x => ?_⟩
  have h := hK i A 0 R hA (fun _ => ⟨contMDiff_const, fun _ => by simp⟩) hR0 hR
    (PerturbationFamily.hasCBound_zero m) v hv a x
  rw [derivAlong_grad_zero] at h
  exact h.trans_eq (by ring)

omit [T2Space M] in
/-- The line derivative of one gradient is bounded in every order by the weight. -/
theorem exists_norm_iteratedDeriv_derivAlong_le {A b : Form M} (hA : IsConnection A)
    (hb : IsConnection b) (m : ℕ) : ∃ K : ℝ, ∀ i (v : List (Fin 3)), v.length ≤ m → ∀ a x,
      ‖e.iteratedDeriv v (derivAlong (P.grad i) 1 A b a) x‖ ≤ K * P.weight i := by
  obtain ⟨R, hR0, hR⟩ := hA.exists_hasCBound e m
  obtain ⟨S, hS0, hS⟩ := hb.exists_hasCBound e m
  obtain ⟨K, hK⟩ := P.bound_grad_smooth 1 m
  have hS1 : 0 < S + 1 := by linarith
  refine ⟨(S + 1) * (K * (1 + R) ^ m), fun i v hv a x => ?_⟩
  have hb' : HasCBound e m 1 ((S + 1)⁻¹ • b) := fun u hu j y => by
    rw [Pi.smul_apply, e.iteratedDeriv_const_smul u _ (hb j).1, Pi.smul_apply, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.2 hS1), inv_mul_le_iff₀ hS1, mul_one]
    exact (hS u hu j y).trans (le_add_of_nonneg_right zero_le_one)
  have h := hK i A _ R hA (hb.smul _) hR0 hR hb' v hv a x
  rw [derivAlong_grad_smul P i hA hb, Pi.smul_apply,
    e.iteratedDeriv_const_smul v _ (isConnection_derivAlong_grad P i hA hb a).1, Pi.smul_apply,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hS1), inv_mul_le_iff₀ hS1] at h
  exact h.trans_eq (by ring)

omit [T2Space M] in
/-- A bound of the line derivatives along words is one of the derivative of the gradient. -/
theorem meanNorm_gradientDeriv_word_le {A b : Form M} (hA : IsConnection A) (hb : IsConnection b)
    (a : Fin 3) (w : List (Fin 3)) {X : ℝ} (hmean : ∀ i,
      meanNorm e.toFun (e.iteratedDeriv w (derivAlong (P.grad i) 1 A b a)) ≤ X * P.weight i) :
    meanNorm e.toFun (e.iteratedDeriv w (P.gradientDeriv π A b a)) ≤ X * P.norm π := by
  rw [show P.gradientDeriv π A b a = fun x => ∑' i, π.1 i • derivAlong (P.grad i) 1 A b a x from
    funext fun x => (gradientDeriv_eq_tsum P π hA hb a x).trans
      (tsum_congr fun i => by simp [derivAlong])]
  refine meanNorm_iteratedDeriv_series_le P π _
    (fun i => (isConnection_derivAlong_grad P i hA hb a).1) (fun m => ?_) w hmean
  obtain ⟨K, hK⟩ := exists_norm_iteratedDeriv_derivAlong_le P hA hb m
  exact ⟨K, fun i v hv x => hK i v hv a x⟩

omit [T2Space M] [CompactSpace M] in
/-- The line derivatives are bounded by the weight in the norms of the bounds, linearly. -/
theorem exists_sobolevNorm_derivAlong_le (m p : ℕ) (hp : 2 ≤ p) (hmp : 2 < m * p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i A b, IsConnection A → IsConnection b →
      sobolevNorm e m p (derivAlong (P.grad i) 1 A b) ≤
        K * P.weight i * (1 + sobolevNorm e m p A) ^ m * sobolevNorm e m p b := by
  obtain ⟨K, hK⟩ := P.bound_grad_sobolev 1 m p hp hmp
  refine ⟨|K|, abs_nonneg K, fun i A b hA hb => ?_⟩
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  set B := |K| * P.weight i * (1 + sobolevNorm e m p A) ^ m
  have hSA := sobolevNorm_nonneg (e := e) m p A
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (abs_nonneg K) (P.weight_pos i).le) (by positivity)
  set S := sobolevNorm e m p b
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set t := S + ε / (B + 1)
  have hS : 0 ≤ S := sobolevNorm_nonneg _ _ _
  have ht : 0 < t := add_pos_of_nonneg_of_pos hS (by positivity)
  have h1 : sobolevNorm e m p (t⁻¹ • b) ≤ 1 := by
    rw [sobolevNorm_const_smul m hp0 _ hb, abs_of_pos (inv_pos.2 ht), inv_mul_le_iff₀ ht, mul_one]
    exact le_add_of_nonneg_right (by positivity)
  have h2 := hK i A _ hA (hb.smul t⁻¹) h1
  rw [derivAlong_grad_smul P i hA hb,
    sobolevNorm_const_smul m hp0 _ (isConnection_derivAlong_grad P i hA hb),
    abs_of_pos (inv_pos.2 ht), inv_mul_le_iff₀ ht] at h2
  calc sobolevNorm e m p (derivAlong (P.grad i) 1 A b) ≤ t * B := by
        refine h2.trans (mul_le_mul_of_nonneg_left ?_ ht.le)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self K) (P.weight_pos i).le) (by positivity)
    _ = B * S + B / (B + 1) * ε := by simp only [t]; ring
    _ ≤ B * S + ε := by
        refine add_le_add le_rfl (mul_le_of_le_one_left hε.le ?_)
        exact (div_le_one (by positivity)).2 (le_add_of_nonneg_right zero_le_one)

omit [T2Space M] [CompactSpace M] in
/-- The gradients are bounded by the weight in the norms of the bounds. -/
theorem exists_sobolevNorm_grad_le (m p : ℕ) (hp : 2 ≤ p) (hmp : 2 < m * p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i A, IsConnection A →
      sobolevNorm e m p (P.grad i A) ≤ K * P.weight i * (1 + sobolevNorm e m p A) ^ m := by
  obtain ⟨K, hK⟩ := P.bound_grad_sobolev 0 m p hp hmp
  refine ⟨|K|, abs_nonneg K, fun i A hA => ?_⟩
  have h0 : IsConnection (0 : Form M) := fun _ => ⟨contMDiff_const, fun _ => by simp⟩
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hz : sobolevNorm e m p ((0 : ℝ) • A) ≤ 1 := by
    rw [sobolevNorm_const_smul m hp0 _ hA]
    simp
  rw [zero_smul] at hz
  have h := hK i A 0 hA h0 hz
  rw [derivAlong_grad_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self K)
    (P.weight_pos i).le) (pow_nonneg (by linarith [sobolevNorm_nonneg (e := e) m p A]) _))

omit [T2Space M] in
/-- **The gradient in the orders from two on**, linearly in the perturbation. -/
theorem exists_formJet_gradient_le {m : ℕ} (hm : 2 ≤ m) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (π : P.Element) A, IsConnection A →
      formJet e m (P.gradient π A) ≤ C * P.norm π * (1 + formJet e m A) ^ m := by
  obtain ⟨K, hK0, hK⟩ := exists_sobolevNorm_grad_le P m 2 le_rfl (by omega)
  obtain ⟨D, hD0, hD⟩ := exists_sobolevNorm_le_formJet (e := e) m
  refine ⟨3 * (4 ^ m * (K * (1 + D) ^ m)), by positivity, fun π A hA => ?_⟩
  have hJ := formJet_nonneg (e := e) m A
  refine (formJet_le_of_forall_word fun a w hw => meanNorm_gradient_word_le P π hA a w
    (X := K * ((1 + D) * (1 + formJet e m A)) ^ m) fun i => ?_).trans_eq (by rw [mul_pow]; ring)
  refine (meanNorm_iteratedDeriv_le_sobolevNorm (P.isGradient i A hA).1 hw a).trans ?_
  have h := hK i A hA
  rw [Nat.cast_ofNat] at h
  refine h.trans ?_
  rw [mul_right_comm]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by linarith [sobolevNorm_two_nonneg (e := e) m A]) ?_ m) hK0) (P.weight_pos i).le
  nlinarith [hD A hA, mul_nonneg hD0 hJ]

omit [T2Space M] in
/-- **The derivative of the gradient in the orders from two on.** -/
theorem exists_formJet_gradientDeriv_le {m : ℕ} (hm : 2 ≤ m) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (π : P.Element) A b, IsConnection A → IsConnection b →
      formJet e m (P.gradientDeriv π A b) ≤
        C * P.norm π * (1 + formJet e m A) ^ m * formJet e m b := by
  obtain ⟨K, hK0, hK⟩ := exists_sobolevNorm_derivAlong_le P m 2 le_rfl (by omega)
  obtain ⟨D, hD0, hD⟩ := exists_sobolevNorm_le_formJet (e := e) m
  refine ⟨3 * (4 ^ m * (K * (1 + D) ^ m * D)), by positivity, fun π A b hA hb => ?_⟩
  have hJ := formJet_nonneg (e := e) m A
  refine (formJet_le_of_forall_word fun a w hw => meanNorm_gradientDeriv_word_le P π hA hb a w
    (X := K * ((1 + D) * (1 + formJet e m A)) ^ m * (D * formJet e m b))
      fun i => ?_).trans_eq (by rw [mul_pow]; ring)
  refine (meanNorm_iteratedDeriv_le_sobolevNorm (isConnection_derivAlong_grad P i hA hb)
    hw a).trans ?_
  have h := hK i A b hA hb
  rw [Nat.cast_ofNat] at h
  refine h.trans ?_
  calc K * P.weight i * (1 + sobolevNorm e m 2 A) ^ m * sobolevNorm e m 2 b
      ≤ K * P.weight i * ((1 + D) * (1 + formJet e m A)) ^ m * (D * formJet e m b) := by
        have := P.weight_pos i
        have hA2 := sobolevNorm_two_nonneg (e := e) m A
        refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) ?_ m)
          (by positivity)) (hD b hb) (sobolevNorm_two_nonneg m b) (by positivity)
        nlinarith [hD A hA, mul_nonneg hD0 hJ]
    _ = _ := by ring

/-- **The gradient in first order** grows like the root of the second order. -/
theorem exists_formJet_one_gradient_le : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (π : P.Element) A, IsConnection A →
      formJet e 1 (P.gradient π A) ≤
        C * P.norm π * (1 + √(formJet e 1 A * formJet e 2 A)) := by
  obtain ⟨K, hK0, hK⟩ := exists_sobolevNorm_grad_le P 1 3 (by norm_num) (by norm_num)
  obtain ⟨D, hD0, hD⟩ := exists_sobolevNorm_three_le (e := e)
  obtain ⟨W, hW0, hW⟩ := exists_meanNorm_iteratedDeriv_le_three (e := e)
  refine ⟨3 * (4 ^ 1 * (W * (K * (1 + D)))), by positivity, fun π A hA => ?_⟩
  set q := √(formJet e 1 A * formJet e 2 A)
  refine (formJet_le_of_forall_word fun a w hw => meanNorm_gradient_word_le P π hA a w
    (X := W * (K * ((1 + D) * (1 + q)))) fun i => ?_).trans_eq (by ring)
  refine (hW _ (P.isGradient i A hA).1 w hw a).trans ?_
  rw [mul_assoc W]
  refine mul_le_mul_of_nonneg_left ?_ hW0
  have h := hK i A hA
  rw [Nat.cast_ofNat, pow_one] at h
  refine h.trans ?_
  rw [mul_right_comm]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hK0) (P.weight_pos i).le
  have h2 : sobolevNorm e 1 3 A ≤ D * q := hD A hA
  nlinarith [mul_nonneg hD0 (Real.sqrt_nonneg (formJet e 1 A * formJet e 2 A)),
    Real.sqrt_nonneg (formJet e 1 A * formJet e 2 A), show 0 ≤ q from Real.sqrt_nonneg _]

/-- **The derivative of the gradient in first order.** -/
theorem exists_formJet_one_gradientDeriv_le : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (π : P.Element) A b, IsConnection A → IsConnection b →
      formJet e 1 (P.gradientDeriv π A b) ≤ C * P.norm π *
        (1 + √(formJet e 1 A * formJet e 2 A)) * √(formJet e 1 b * formJet e 2 b) := by
  obtain ⟨K, hK0, hK⟩ := exists_sobolevNorm_derivAlong_le P 1 3 (by norm_num) (by norm_num)
  obtain ⟨D, hD0, hD⟩ := exists_sobolevNorm_three_le (e := e)
  obtain ⟨W, hW0, hW⟩ := exists_meanNorm_iteratedDeriv_le_three (e := e)
  refine ⟨3 * (4 ^ 1 * (W * (K * (1 + D) * D))), by positivity,
    fun π A b hA hb => ?_⟩
  set q := √(formJet e 1 A * formJet e 2 A)
  set r := √(formJet e 1 b * formJet e 2 b)
  refine (formJet_le_of_forall_word fun a w hw => meanNorm_gradientDeriv_word_le P π hA hb a w
    (X := W * (K * ((1 + D) * (1 + q)) * (D * r))) fun i => ?_).trans_eq (by ring)
  refine (hW _ (isConnection_derivAlong_grad P i hA hb) w hw a).trans ?_
  rw [mul_assoc W]
  refine mul_le_mul_of_nonneg_left ?_ hW0
  have h := hK i A b hA hb
  rw [Nat.cast_ofNat, pow_one] at h
  refine h.trans ?_
  calc K * P.weight i * (1 + sobolevNorm e 1 3 A) * sobolevNorm e 1 3 b
      ≤ K * P.weight i * ((1 + D) * (1 + q)) * (D * r) := by
        have := P.weight_pos i
        refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (by positivity)) (hD b hb)
          (sobolevNorm_nonneg _ _ _) (by positivity)
        have h2 : sobolevNorm e 1 3 A ≤ D * q := hD A hA
        linarith [show 0 ≤ q from Real.sqrt_nonneg _, show (D : ℝ) * q ≥ 0 from
          mul_nonneg hD0 (Real.sqrt_nonneg _)]
    _ = _ := by ring

end Gradient

end FarTopology.InstantonClosed
