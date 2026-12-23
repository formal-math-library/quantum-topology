/-
Functions with an expansion in integral powers at the boundary are smooth up to it.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Polyhomogeneous.FullExpansion
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# Polyhomogeneity with integral exponents is smoothness

A function is polyhomogeneous with non-negative integers as exponents and without logarithms
exactly when it is smooth up to the boundary `y = 0`.

## Main definitions

* `Checks.IsPolyhomogeneousWith I S f`: polyhomogeneity with the exponents `I`.

## Main results

* `Checks.isPolyhomogeneousWith_natCast_iff`: the integral exponents give the smooth functions.
-/

open Set Filter Topology KapustinWitten
open scoped ContDiff

noncomputable section

namespace Checks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : Set Coord}

/-- Polyhomogeneity at `y = 0` on the set `S` with exponents in `I`. -/
def IsPolyhomogeneousWith (I : Set (ℂ × ℕ)) (S : Set Coord) (f : Coord → E) : Prop :=
  (∃ U : Set Coord, IsOpen U ∧ S = U ∩ {z | 0 ≤ z 3}) ∧
  ContDiffOn ℝ ∞ f (S ∩ {z | 0 < z 3}) ∧
  ∃ c : ℂ × ℕ → (Fin 3 → ℝ) → E × E,
    (∀ M : ℝ, {q ∈ I | q.1.re ≤ M}.Finite) ∧
    (∀ q ∈ I, ContDiffOn ℝ ∞ (c q) {x | (Fin.snoc x 0 : Coord) ∈ S}) ∧
    ∀ M : ℝ, ∀ l : List (Fin 4), ∀ z₀ ∈ S, z₀ 3 = 0 → ∃ C : ℝ, ∀ᶠ z in 𝓝[S ∩ {z | 0 < z 3}] z₀,
      ‖conormalDeriv l
          (fun w => f w - ∑ᶠ q ∈ {q ∈ I | q.1.re ≤ M}, expansionTerm q (c q) w) z‖ ≤ C * z 3 ^ M

/-- Polyhomogeneity is polyhomogeneity with some exponents. -/
theorem isPolyhomogeneousOn_iff_exists {S : Set Coord} {f : Coord → E} :
    IsPolyhomogeneousOn S f ↔ ∃ I, IsPolyhomogeneousWith I S f :=
  ⟨fun ⟨hS, hf, I, c, h⟩ => ⟨I, hS, hf, c, h⟩, fun ⟨I, hS, hf, c, h⟩ => ⟨hS, hf, I, c, h⟩⟩

/-- The function `f`, smooth for `y > 0`, has the expansion `∑ y ^ k c_k(x)` at the boundary
of `W`. -/
structure HasPowerExpansion (W : Set Coord) (f : Coord → E) (c : ℕ → (Fin 3 → ℝ) → E) : Prop where
  /-- The function is smooth for `y > 0`. -/
  smooth : ∀ z ∈ W ∩ upperPart, ContDiffAt ℝ ∞ f z
  /-- The coefficients are smooth. -/
  coeff : ∀ k, ContDiffOn ℝ ∞ (c k) (boundaryPart W)
  /-- The terms up to `y ^ N` leave a remainder of order `N`. -/
  remainder : ∀ N : ℕ, IsConormalNear W N fun z =>
    f z - ∑ k ∈ Finset.range (N + 1), z 3 ^ k • c k (Fin.init z)

/-- The derivative of a term of such an expansion. -/
theorem hasFDerivAt_pow_smul {c : (Fin 3 → ℝ) → E} {z : Coord} (k : ℕ)
    (hc : DifferentiableAt ℝ c (Fin.init z)) :
    HasFDerivAt (fun w : Coord => w 3 ^ k • c (Fin.init w))
      (z 3 ^ k • (fderiv ℝ c (Fin.init z)).comp tangentialProj +
        (((k : ℝ) * z 3 ^ (k - 1)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).smulRight
            (c (Fin.init z))) z := by
  have h2 : HasFDerivAt (fun w : Coord => c (Fin.init w))
      ((fderiv ℝ c (Fin.init z)).comp tangentialProj) z :=
    HasFDerivAt.comp z (g := c) hc.hasFDerivAt tangentialProj.hasFDerivAt
  have h3 : HasFDerivAt (fun w : Coord => w 3 ^ k) (((k : ℝ) * z 3 ^ (k - 1)) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3) z := by
    simpa using (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) (3 : Fin 4) z).pow k
  exact h3.smul h2

/-- The coefficients of the expansion of a partial derivative. -/
def derivCoeff (c : ℕ → (Fin 3 → ℝ) → E) : Fin 4 → ℕ → (Fin 3 → ℝ) → E :=
  Fin.lastCases (fun k x => ((k : ℝ) + 1) • c (k + 1) x)
    fun a k x => fderiv ℝ (c k) x (Pi.single a 1)

/-- Its values for the derivative along `y`. -/
theorem derivCoeff_three (c : ℕ → (Fin 3 → ℝ) → E) (k : ℕ) :
    derivCoeff c 3 k = fun x => ((k : ℝ) + 1) • c (k + 1) x := rfl

/-- Its values for the derivatives along the boundary. -/
theorem derivCoeff_castSucc (c : ℕ → (Fin 3 → ℝ) → E) (a : Fin 3) (k : ℕ) :
    derivCoeff c a.castSucc k = fun x => fderiv ℝ (c k) x (Pi.single a 1) := by
  simp [derivCoeff]

open Classical in
/-- The values up to the boundary: those of `f` and the leading coefficient. -/
def extendByCoeff (f : Coord → E) (c : ℕ → (Fin 3 → ℝ) → E) (z : Coord) : E :=
  if 0 < z 3 then f z else c 0 (Fin.init z)

/-- The derivative up to the boundary, from the partial derivatives. -/
def extendedDeriv (f : Coord → E) (c : ℕ → (Fin 3 → ℝ) → E) (z : Coord) : Coord →L[ℝ] E :=
  ∑ μ, ContinuousLinearMap.smulRightL ℝ Coord E (ContinuousLinearMap.proj μ)
    (extendByCoeff (fun z => fderiv ℝ f z (Pi.single μ 1)) (derivCoeff c μ) z)

/-- For `y > 0` it is the derivative. -/
theorem extendedDeriv_of_pos {f : Coord → E} {c : ℕ → (Fin 3 → ℝ) → E} {z : Coord}
    (hz : 0 < z 3) : extendedDeriv f c z = fderiv ℝ f z := by
  ext v
  conv_rhs => rw [← Finset.univ_sum_single v, map_sum]
  simp only [extendedDeriv, _root_.sum_apply, extendByCoeff, if_pos hz]
  refine Finset.sum_congr rfl fun μ _ => ?_
  show v μ • fderiv ℝ f z (Pi.single μ 1) = _
  rw [← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]

namespace HasPowerExpansion

variable {f : Coord → E} {c : ℕ → (Fin 3 → ℝ) → E}

/-- **The partial derivatives have such expansions.** -/
theorem partialDeriv (hW : IsOpen W) (h : HasPowerExpansion W f c) (μ : Fin 4) :
    HasPowerExpansion W (fun z => fderiv ℝ f z (Pi.single μ 1)) (derivCoeff c μ) := by
  have hX := isOpen_boundaryPart hW
  refine ⟨fun z hz => ((h.smooth z hz).fderiv_right le_rfl).clm_apply contDiffAt_const,
    fun k => ?_, fun N => ?_⟩
  · induction μ using Fin.lastCases with
    | last => exact (h.coeff (k + 1)).const_smul ((k : ℝ) + 1)
    | cast a =>
      rw [derivCoeff_castSucc]
      exact ((h.coeff k).fderiv_of_isOpen hX le_rfl).clm_apply contDiffOn_const
  intro U Y hU hY hUW
  have hB := isOpen_boundaryBox hU Y
  have hd : ∀ (n : ℕ), ∀ z ∈ boundaryBox U Y ∩ upperPart,
      HasFDerivAt (fun w => f w - ∑ k ∈ Finset.range n, w 3 ^ k • c k (Fin.init w))
        (fderiv ℝ f z - ∑ k ∈ Finset.range n,
          (z 3 ^ k • (fderiv ℝ (c k) (Fin.init z)).comp tangentialProj +
            (((k : ℝ) * z 3 ^ (k - 1)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).smulRight
                (c k (Fin.init z)))) z := fun n z hz =>
    ((h.smooth z ⟨hUW hz.1, hz.2⟩).differentiableAt (by simp)).hasFDerivAt.sub
      (HasFDerivAt.fun_sum fun k _ => hasFDerivAt_pow_smul k
        (((h.coeff k).contDiffAt (hX.mem_nhds (subset_boundaryPart hY hUW hz.1.1))).differentiableAt
          (by simp)))
  induction μ using Fin.lastCases with
  | last =>
    have h1 := ((h.remainder (N + 1)) U Y hU hY hUW).deriv 3
    have h2 := (isConormal_rpow hB (-1)).bilinear hB (ContinuousLinearMap.lsmul ℝ ℝ) h1
    refine (h2.congr hB fun z hz => ?_).mono (by push_cast; linarith)
    have hy : z 3 ≠ 0 := hz.2.ne'
    show z 3 ^ (-1 : ℝ) • z 3 • fderiv ℝ (fun w => f w - ∑ k ∈ Finset.range (N + 1 + 1),
      w 3 ^ k • c k (Fin.init w)) z (Pi.single 3 1) = fderiv ℝ f z (Pi.single 3 1) -
        ∑ k ∈ Finset.range (N + 1), z 3 ^ k • derivCoeff c 3 k (Fin.init z)
    rw [(hd (N + 1 + 1) z hz).fderiv, smul_smul, Real.rpow_neg_one, inv_mul_cancel₀ hy, one_smul]
    simp [derivCoeff_three, tangentialProj_apply, tangentialProj_normal, Finset.sum_range_succ']
    exact Finset.sum_congr rfl fun k _ => by rw [smul_smul, mul_comm]
  | cast a =>
    refine (((h.remainder N) U Y hU hY hUW).deriv a.castSucc).congr hB fun z hz => ?_
    have ha : a.castSucc ≠ (3 : Fin 4) := (Fin.castSucc_lt_last a).ne
    simp [conormalDeriv, (hd (N + 1) z hz).fderiv, derivCoeff_castSucc, tangentialProj_apply,
      tangentialProj_tangential, ha, ha.symm]

/-- **Continuity up to the boundary.** -/
theorem continuousOn (hW : IsOpen W) (h : HasPowerExpansion W f c) :
    ContinuousOn (extendByCoeff f c) (W ∩ closedUpperPart) := by
  intro z₀ hz₀
  rcases eq_or_lt_of_le (show 0 ≤ z₀ 3 from hz₀.2) with h0 | hpos
  swap
  · refine ContinuousAt.continuousWithinAt ?_
    refine (h.smooth z₀ ⟨hz₀.1, hpos⟩).continuousAt.congr ?_
    filter_upwards [isOpen_upperPart.mem_nhds hpos] with z hz
    exact (if_pos hz).symm
  have hx₀ : Fin.init z₀ ∈ boundaryPart W := by
    show (Fin.snoc (Fin.init z₀) 0 : Coord) ∈ W
    rw [h0, show (Fin.snoc (Fin.init z₀) (z₀ 3) : Coord) = z₀ from Fin.snoc_init_self z₀]
    exact hz₀.1
  have hX := isOpen_boundaryPart hW
  have hc : ∀ k, ContinuousAt (fun z : Coord => c k (Fin.init z)) z₀ := fun k =>
    ((h.coeff k).continuousOn.continuousAt (hX.mem_nhds hx₀)).comp
      tangentialProj.continuous.continuousAt
  obtain ⟨U, Y, hU, hY, hxU, hUW⟩ := exists_boundaryBox_subset hW hx₀
  have hB := isOpen_boundaryBox hU Y
  have hz₀B : z₀ ∈ boundaryBox U Y := ⟨hxU, by rwa [← h0, abs_zero]⟩
  obtain ⟨K, hK, hK₀, hKB⟩ := exists_compact_between isCompact_singleton hB
    (singleton_subset_iff.2 hz₀B)
  obtain ⟨C, hC⟩ := (h.remainder 1 U Y hU hY hUW 0).2 [] le_rfl K hK hKB
  have hy : Tendsto (fun z : Coord => z 3) (𝓝 z₀) (𝓝 0) := h0 ▸ (continuous_apply 3).tendsto z₀
  have hlim : Tendsto (fun z : Coord => ‖c 0 (Fin.init z) - c 0 (Fin.init z₀)‖ +
      (|C| * |z 3| + |z 3| * ‖c 1 (Fin.init z)‖)) (𝓝 z₀) (𝓝 (‖c 0 (Fin.init z₀) -
        c 0 (Fin.init z₀)‖ + (|C| * |0| + |0| * ‖c 1 (Fin.init z₀)‖))) :=
    ((hc 0).tendsto.sub_const _).norm.add
      ((hy.abs.const_mul _).add (hy.abs.mul (hc 1).tendsto.norm))
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun z => norm_nonneg _) ?_
    ((hlim.mono_left nhdsWithin_le_nhds).trans (by simp))
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 (hK₀ rfl))] with z hz hzK
  have hv₀ : extendByCoeff f c z₀ = c 0 (Fin.init z₀) := if_neg h0.not_lt
  rw [hv₀]
  by_cases hzp : 0 < z 3
  · have hr := hC z ⟨hzK, hzp⟩
    simp only [conormalDeriv, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      one_smul, pow_one, Nat.cast_one, Real.rpow_one] at hr
    rw [show extendByCoeff f c z = f z from if_pos hzp]
    calc ‖f z - c 0 (Fin.init z₀)‖ = ‖(c 0 (Fin.init z) - c 0 (Fin.init z₀)) +
          ((f z - (c 0 (Fin.init z) + z 3 • c 1 (Fin.init z))) + z 3 • c 1 (Fin.init z))‖ := by
          congr 1; abel
      _ ≤ ‖c 0 (Fin.init z) - c 0 (Fin.init z₀)‖ + (‖f z - (c 0 (Fin.init z) +
          z 3 • c 1 (Fin.init z))‖ + ‖z 3 • c 1 (Fin.init z)‖) :=
          (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
      _ ≤ _ := by
        rw [norm_smul, Real.norm_eq_abs]
        gcongr
        exact hr.trans (by rw [← abs_mul]; exact le_abs_self _)
  · rw [show extendByCoeff f c z = c 0 (Fin.init z) from if_neg hzp]
    exact le_add_of_nonneg_right (by positivity)

/-- **The function is differentiable up to the boundary.** -/
theorem hasFDerivWithinAt (hW : IsOpen W) (h : HasPowerExpansion W f c) {z₀ : Coord}
    (hz₀ : z₀ ∈ W ∩ closedUpperPart) :
    HasFDerivWithinAt (extendByCoeff f c) (extendedDeriv f c z₀) (W ∩ closedUpperPart) z₀ := by
  have hev : ∀ z ∈ upperPart, extendByCoeff f c =ᶠ[𝓝 z] f := fun z hz => by
    filter_upwards [isOpen_upperPart.mem_nhds hz] with w hw
    exact if_pos hw
  have hint : ∀ z ∈ W ∩ upperPart, HasFDerivAt (extendByCoeff f c) (extendedDeriv f c z) z :=
    fun z hz => by
      rw [extendedDeriv_of_pos hz.2]
      exact ((h.smooth z hz).differentiableAt (by simp)).hasFDerivAt.congr_of_eventuallyEq
        (hev z hz.2)
  obtain ⟨r, hr, hrW⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hW.mem_nhds hz₀.1)
  have hcl : closedUpperPart ⊆ closure upperPart := by
    have hopen : IsOpenMap fun z : Coord => z 3 := isOpenMap_eval (X := fun _ : Fin 4 => ℝ) 3
    have he := hopen.preimage_closure_eq_closure_preimage (continuous_apply 3) (Ioi 0)
    rw [closure_Ioi] at he
    exact he.subset
  have hball : Metric.ball z₀ r ∩ closedUpperPart ⊆ closure (Metric.ball z₀ r ∩ upperPart) :=
    (inter_subset_inter_right _ hcl).trans Metric.isOpen_ball.inter_closure
  have hsub : closure (Metric.ball z₀ r ∩ upperPart) ⊆ W ∩ closedUpperPart :=
    (closure_minimal (inter_subset_inter Metric.ball_subset_closedBall upperPart_subset)
      (Metric.isClosed_closedBall.inter isClosed_closedUpperPart)).trans
        (inter_subset_inter_left _ hrW)
  have hsub' : Metric.ball z₀ r ∩ upperPart ⊆ W ∩ upperPart :=
    inter_subset_inter_left _ (Metric.ball_subset_closedBall.trans hrW)
  have hcont : ContinuousOn (extendedDeriv f c) (W ∩ closedUpperPart) :=
    continuousOn_finsetSum _ fun μ _ => (ContinuousLinearMap.continuous _).comp_continuousOn
      ((h.partialDeriv hW μ).continuousOn hW)
  refine HasFDerivWithinAt.mono_of_mem_nhdsWithin
    (hasFDerivWithinAt_closure_of_tendsto_fderiv (s := Metric.ball z₀ r ∩ upperPart)
      (fun z hz => (hint z (hsub' hz)).differentiableAt.differentiableWithinAt) ?_
      (Metric.isOpen_ball.inter isOpen_upperPart)
      (fun z hz => (h.continuousOn hW z (hsub hz)).mono (subset_closure.trans hsub)) ?_) ?_
  · exact (convex_ball _ _).inter (convex_halfSpace_gt (f := fun z : Coord => z 3)
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).isLinear 0)
  · refine ((hcont z₀ hz₀).mono (subset_closure.trans hsub)).tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hint z (hsub' hz)).fderiv.symm
  · refine mem_of_superset (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds z₀ hr)) fun z hz => ?_
    exact hball ⟨hz.2, hz.1.2⟩

/-- **The function is smooth up to the boundary.** -/
theorem contDiffOn (hW : IsOpen W) (h : HasPowerExpansion W f c) :
    ContDiffOn ℝ ∞ (extendByCoeff f c) (W ∩ closedUpperPart) := by
  refine contDiffOn_infty.2 fun n => ?_
  induction n generalizing f c with
  | zero => exact contDiffOn_zero.2 (h.continuousOn hW)
  | succ n ih =>
    rw [Nat.cast_add_one]
    refine (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
      (uniqueDiffOn_inter_closedUpperPart hW)).2 ⟨by simp, extendedDeriv f c, ?_,
        fun z hz => h.hasFDerivWithinAt hW hz⟩
    exact ContDiffOn.sum fun μ _ => (ContinuousLinearMap.contDiff _).comp_contDiffOn
      (ih (h.partialDeriv hW μ))

end HasPowerExpansion

/-- Bounds near each boundary point give conormality near the boundary. -/
theorem isConormalNear_of_eventually {M : ℝ} {g : Coord → E}
    (hg : ∀ z ∈ overBoundary W ∩ upperPart, ContDiffAt ℝ ∞ g z)
    (h : ∀ l : List (Fin 4), ∀ z₀ ∈ W, z₀ 3 = 0 → ∃ C : ℝ, ∀ᶠ z in 𝓝[W ∩ upperPart] z₀,
      ‖conormalDeriv l g z‖ ≤ C * z 3 ^ M) : IsConormalNear W M g := by
  intro U Y hU hY hUW n
  have hg' : ∀ z ∈ boundaryBox U Y ∩ upperPart, ContDiffAt ℝ ∞ g z := fun z hz =>
    hg z ⟨boundaryBox_subset_overBoundary hY hUW hz.1, hz.2⟩
  refine ⟨hg', fun l _ K hK hKB => ?_⟩
  have hB := isOpen_boundaryBox hU Y
  refine hK.induction_on (p := fun A => ∃ C, ∀ z ∈ A ∩ upperPart,
      ‖conormalDeriv l g z‖ ≤ C * z 3 ^ M) ⟨0, by simp⟩
    (fun A B hAB ⟨C, hC⟩ => ⟨C, fun z hz => hC z ⟨hAB hz.1, hz.2⟩⟩)
    (fun A B ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨max C C', fun z hz => hz.1.elim
      (fun h => (hC z ⟨h, hz.2⟩).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hz.2.le _)))
      fun h => (hC' z ⟨h, hz.2⟩).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hz.2.le _))⟩)
    fun z hz => ?_
  by_cases h0 : z 3 = 0
  · obtain ⟨C, hC⟩ := h l z (hUW (hKB hz)) h0
    obtain ⟨O, hO, hzO, hOsub⟩ := mem_nhdsWithin.1 hC
    exact ⟨O ∩ boundaryBox U Y, mem_nhdsWithin_of_mem_nhds ((hO.inter hB).mem_nhds ⟨hzO, hKB hz⟩),
      C, fun w hw => hOsub ⟨hw.1.1, hUW hw.1.2, hw.2⟩⟩
  · have hV : IsOpen (boundaryBox U Y ∩ {w : Coord | w 3 ≠ 0}) :=
      hB.inter (isOpen_ne_fun (continuous_apply 3) continuous_const)
    obtain ⟨A, hA, hzA, hAV⟩ :=
      exists_compact_between isCompact_singleton hV (singleton_subset_iff.2 ⟨hKB hz, h0⟩)
    have hcon : IsConormal M (boundaryBox U Y ∩ {w : Coord | w 3 ≠ 0}) g :=
      isConormal_of_ne_zero (fun w hw => hw.2) fun w hw => hg' w ⟨hw.1.1, hw.2⟩
    exact ⟨A, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 (hzA rfl)),
      (hcon l.length).2 l le_rfl A hA hAV⟩

/-- The terms of an expansion with integral exponents. -/
theorem finsum_expansionTerm_natCast {M : ℝ} {n : ℕ} (hn : ∀ k : ℕ, k < n ↔ (k : ℝ) ≤ M)
    (c : ℂ × ℕ → (Fin 3 → ℝ) → E × E) (z : Coord) :
    ∑ᶠ q ∈ {q ∈ range fun k : ℕ => ((k : ℂ), 0) | q.1.re ≤ M}, expansionTerm q (c q) z =
      ∑ k ∈ Finset.range n, z 3 ^ k • (c ((k : ℂ), 0) (Fin.init z)).1 := by
  have hset : {q ∈ range fun k : ℕ => ((k : ℂ), 0) | q.1.re ≤ M} =
      (((Finset.range n).image fun k : ℕ => ((k : ℂ), (0 : ℕ))) : Set (ℂ × ℕ)) := by
    ext q
    constructor
    · rintro ⟨⟨k, rfl⟩, hk⟩
      exact Finset.mem_image_of_mem _ (Finset.mem_range.2 ((hn k).2 (by simpa using hk)))
    · simp only [Finset.coe_image, Finset.coe_range, Set.mem_image]
      rintro ⟨k, hk, rfl⟩
      exact ⟨⟨k, rfl⟩, by simpa using (hn k).1 hk⟩
  rw [hset, finsum_mem_coe_finset, Finset.sum_image (fun a _ b _ h => by simpa using h)]
  exact Finset.sum_congr rfl fun k _ => by simp [expansionTerm]

/-- **Integral exponents.** A function is polyhomogeneous with non-negative integers as exponents
and no logarithms exactly when it is smooth up to `y = 0`. -/
theorem isPolyhomogeneousWith_natCast_iff (hW : IsOpen W) {f : Coord → E} :
    IsPolyhomogeneousWith (range fun k : ℕ => ((k : ℂ), 0)) (W ∩ {z | 0 ≤ z 3}) f ↔
      ∃ g, ContDiffOn ℝ ∞ g (W ∩ {z | 0 ≤ z 3}) ∧ EqOn f g (W ∩ {z | 0 < z 3}) := by
  have hset : W ∩ {z : Coord | 0 ≤ z 3} ∩ {z | 0 < z 3} = W ∩ upperPart := by
    rw [inter_assoc]
    exact congrArg _ (inter_eq_right.2 upperPart_subset)
  have hO := hW.inter isOpen_upperPart
  constructor
  · rintro ⟨-, hf, c, -, hc, hexp⟩
    rw [hset] at hf hexp
    have hcoeff : ∀ k : ℕ, ContDiffOn ℝ ∞ (fun x => (c ((k : ℂ), 0) x).1) (boundaryPart W) :=
      fun k => boundaryPart_eq W ▸ (hc ((k : ℂ), 0) ⟨k, rfl⟩).fst
    have hsmooth : ∀ z ∈ W ∩ upperPart, ContDiffAt ℝ ∞ f z := fun z hz =>
      hf.contDiffAt (hO.mem_nhds hz)
    have h : HasPowerExpansion W f fun k x => (c ((k : ℂ), 0) x).1 := by
      refine ⟨hsmooth, hcoeff, fun N => ?_⟩
      have hn : ∀ k : ℕ, k < N + 1 ↔ (k : ℝ) ≤ N := fun k => by
        rw [Nat.lt_add_one_iff, Nat.cast_le]
      refine isConormalNear_of_eventually (fun z hz => ?_) fun l z₀ hz₀ h0 => ?_
      · exact (hsmooth z ⟨hz.1.1, hz.2⟩).sub (ContDiffAt.sum fun k _ =>
          ((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffAt.pow k).smul
            (ContDiffAt.comp (g := fun x => (c ((k : ℂ), 0) x).1) z
              ((hcoeff k).contDiffAt ((isOpen_boundaryPart hW).mem_nhds hz.1.2))
              tangentialProj.contDiff.contDiffAt))
      · obtain ⟨C, hC⟩ := hexp N l z₀ ⟨hz₀, h0.ge⟩ h0
        simp only [finsum_expansionTerm_natCast hn] at hC
        exact ⟨C, hC⟩
    exact ⟨_, h.contDiffOn hW, fun z hz => (if_pos hz.2).symm⟩
  · rintro ⟨g, hg, hfg⟩
    have hW' := isOpen_overBoundary hW
    have hg' : ContDiffOn ℝ ∞ g (overBoundary W ∩ closedUpperPart) :=
      hg.mono (inter_subset_inter_left _ inter_subset_left)
    refine ⟨⟨W, hW, rfl⟩, ?_, fun q x => (normalCoeff (overBoundary W) ⌊q.1.re⌋₊ g x, 0),
      fun M => ?_, ?_, fun M l z₀ hz₀ h0 => ?_⟩
    · exact hset ▸ (hg.mono (inter_subset_inter_right W upperPart_subset)).congr hfg
    · refine ((Set.finite_le_nat ⌊M⌋₊).image fun k : ℕ => ((k : ℂ), (0 : ℕ))).subset ?_
      rintro q ⟨⟨k, rfl⟩, hk⟩
      exact ⟨k, Nat.le_floor (by simpa using hk), rfl⟩
    · rintro q -
      rw [show {x : Fin 3 → ℝ | (Fin.snoc x 0 : Coord) ∈ W ∩ {z | 0 ≤ z 3}} =
        boundaryPart (overBoundary W) from
          (boundaryPart_eq W).trans (boundaryPart_overBoundary W).symm]
      exact (contDiffOn_normalCoeff hW' hg').prodMk contDiffOn_const
    obtain ⟨n, hMn, hn⟩ : ∃ n : ℕ, M ≤ n ∧ ∀ k : ℕ, k < n ↔ (k : ℝ) ≤ M := by
      by_cases hM : M < 0
      · refine ⟨0, by simpa using hM.le, fun k => ?_⟩
        simp only [Nat.not_lt_zero, false_iff, not_le]
        exact hM.trans_le k.cast_nonneg
      · refine ⟨⌊M⌋₊ + 1, by exact_mod_cast (Nat.lt_floor_add_one M).le, fun k => ?_⟩
        rw [Nat.lt_add_one_iff, Nat.le_floor_iff (not_lt.1 hM)]
    have hflat := (isFlatToOrder_sub_normalTaylor hW' (fun z hz => ?_) hg' (N := n)).isConormal hW'
    swap
    · rw [show overBoundary W = W ∩ tangentialProj ⁻¹' boundaryPart W from rfl, mem_inter_iff,
        mem_preimage, tangentialProj_apply, Fin.init_snoc]
      exact ⟨hz.2, hz.2⟩
    have hcon := (hflat.mono hMn).congr hW' (g := fun w => f w -
      ∑ᶠ q ∈ {q ∈ range fun k : ℕ => ((k : ℂ), 0) | q.1.re ≤ M}, expansionTerm q
        (fun x => (normalCoeff (overBoundary W) ⌊q.1.re⌋₊ g x, (0 : E))) w) fun z hz => by
      simp only [finsum_expansionTerm_natCast hn fun q x =>
        (normalCoeff (overBoundary W) ⌊q.1.re⌋₊ g x, (0 : E))]
      simp [normalTaylor, hfg ⟨hz.1.1, hz.2⟩]
    have hz₀' : z₀ ∈ overBoundary W := by
      refine ⟨hz₀.1, ?_⟩
      show (Fin.snoc (Fin.init z₀) 0 : Coord) ∈ W
      rw [← h0, show (Fin.snoc (Fin.init z₀) (z₀ 3) : Coord) = z₀ from Fin.snoc_init_self z₀]
      exact hz₀.1
    obtain ⟨K, hK, hK₀, hKW⟩ := exists_compact_between isCompact_singleton hW'
      (singleton_subset_iff.2 hz₀')
    obtain ⟨C, hC⟩ := (hcon l.length).2 l le_rfl K hK hKW
    refine ⟨C, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 (hK₀ rfl))] with z hz hzK
    exact hC z ⟨hzK, hz.2⟩

end Checks
