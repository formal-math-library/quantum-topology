/-
Bounded solutions of a linear equation in a Hilbert space, for every bounded right hand side.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.WindowBound
import Canon.Lemmas.SpectralFlow.CompactResolvent.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein

/-!
# Bounded solutions

Let `D` be a diagonal operator on a Hilbert space and `B` a bounded one, such that `D + B` is
bounded below on the imaginary axis.  Then `v' + D v + B v = f` has a bounded solution for every
bounded continuous `f`.  For trigonometric `f` the solution is given by the complex resolvent, and
every `f` is a limit of trigonometric polynomials, uniformly on bounded intervals.

## Main definition

* `SemilinearFlow.HasBoundedSolution b lam B f`: the equation has a bounded solution.

## Main result

* `SemilinearFlow.hasBoundedSolution`: every bounded right hand side has one.
-/

open Filter Set Topology
open FarTopology.InstantonClosed.Cylinder
open FurtherProofs.InstantonKnot
open scoped RealInnerProductSpace BoundedContinuousFunction unitInterval

noncomputable section

namespace SemilinearFlow

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {b : HilbertBasis ι ℝ H} {lam : ι → ℝ} {B : H →L[ℝ] H}

variable (b lam B) in
/-- The equation `v' + D v + B v = f` has a bounded solution. -/
def HasBoundedSolution (f : ℝ → H) : Prop :=
  ∃ v : ℝ →ᵇ H, IsSolution b lam (fun t => f t - B (v t)) v

namespace HasBoundedSolution

theorem add {f g : ℝ → H} (hf : HasBoundedSolution b lam B f) (hg : HasBoundedSolution b lam B g) :
    HasBoundedSolution b lam B fun t => f t + g t := by
  obtain ⟨v, hv⟩ := hf
  obtain ⟨w, hw⟩ := hg
  refine ⟨v + w, ?_⟩
  change IsSolution b lam _ (v + w : ℝ → H)
  convert hv.add hw using 1
  funext t
  simp only [BoundedContinuousFunction.add_apply, map_add, Pi.add_apply]
  abel

theorem smul {f : ℝ → H} (hf : HasBoundedSolution b lam B f) (r : ℝ) :
    HasBoundedSolution b lam B fun t => r • f t := by
  obtain ⟨v, hv⟩ := hf
  refine ⟨r • v, ?_⟩
  change IsSolution b lam _ (r • v : ℝ → H)
  convert hv.smul r using 1
  funext t
  simp only [BoundedContinuousFunction.smul_apply, map_smul, Pi.smul_apply, smul_sub]

theorem sum {κ : Type*} {s : Finset κ} {f : κ → ℝ → H}
    (hf : ∀ j ∈ s, HasBoundedSolution b lam B (f j)) :
    HasBoundedSolution b lam B fun t => ∑ j ∈ s, f j t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun k t => by simpa using hasDerivAt_const t (0 : ℝ)⟩
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end HasBoundedSolution

variable [CompleteSpace H]

/-- The complex resolvent of `D + B` on the imaginary axis. -/
theorem exists_isDiagonal_add_eq (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|) {ω : ℝ}
    (h : ¬ IsEigenvalueAt b lam B 0 ω) (a a' : H) : ∃ x y p q, IsDiagonal b lam x p ∧
      IsDiagonal b lam y q ∧ p + B x + ω • y = a ∧ q + B y - ω • x = a' := by
  obtain ⟨m, R, hR, hR1, -⟩ := exists_resolvent_diagonal (b := b) hfin
  set A : H →L[ℝ] H := B + m • ContinuousLinearMap.id ℝ H
  set P : H × H →L[ℝ] H :=
    A ∘L ContinuousLinearMap.fst ℝ H H + ω • ContinuousLinearMap.snd ℝ H H
  set Q : H × H →L[ℝ] H :=
    A ∘L ContinuousLinearMap.snd ℝ H H - ω • ContinuousLinearMap.fst ℝ H H
  have hP (x y : H) : P (x, y) = B x + m • x + ω • y := by simp [P, A]
  have hQ (x y : H) : Q (x, y) = B y + m • y - ω • x := by simp [Q, A]
  have hK : IsCompactOperator ((R ∘L P).prod (R ∘L Q)) := by
    have h1 : ((R ∘L P).prod (R ∘L Q) : H × H → H × H) = ContinuousLinearMap.inl ℝ H H ∘ (R ∘ P) +
      ContinuousLinearMap.inr ℝ H H ∘ (R ∘ Q) := funext fun w => Prod.ext (by simp) (by simp)
    rw [h1]
    exact ((hR.comp_clm P).clm_comp _).add ((hR.comp_clm Q).clm_comp _)
  have hU := SpectralFlow.CompactResolvent.bijective_add_of_isCompactOperator
    (ContinuousLinearEquiv.refl ℝ (H × H)) hK <| (injective_iff_map_eq_zero _).2 fun w hw => by
    obtain ⟨x, y⟩ := w
    have h1 : x + R (P (x, y)) = 0 ∧ y + R (Q (x, y)) = 0 := Prod.ext_iff.1 hw
    have hx := hR1 (-P (x, y))
    have hy := hR1 (-Q (x, y))
    rw [map_neg, ← eq_neg_of_add_eq_zero_left h1.1, hP] at hx
    rw [map_neg, ← eq_neg_of_add_eq_zero_left h1.2, hQ] at hy
    by_contra h0
    exact h ⟨x, y, _, _, fun h => h0 (Prod.ext h.1 h.2), hx, hy, by module, by module⟩
  obtain ⟨⟨x, y⟩, hxy⟩ := hU.2 (R a, R a')
  have h1 : x + R (P (x, y)) = R a ∧ y + R (Q (x, y)) = R a' := Prod.ext_iff.1 hxy
  have hx := hR1 (a - P (x, y))
  have hy := hR1 (a' - Q (x, y))
  rw [map_sub, ← eq_sub_of_add_eq h1.1, hP] at hx
  rw [map_sub, ← eq_sub_of_add_eq h1.2, hQ] at hy
  exact ⟨x, y, _, _, hx, hy, by module, by module⟩

/-- The trigonometric right hand sides. -/
theorem hasBoundedSolution_cos_add_sin (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|)
    {ω : ℝ} (h : ¬ IsEigenvalueAt b lam B 0 ω) (a a' : H) :
    HasBoundedSolution b lam B fun t => Real.cos (ω * t) • a + Real.sin (ω * t) • a' := by
  obtain ⟨x, y, p, q, hx, hy, h1, h2⟩ := exists_isDiagonal_add_eq hfin h a a'
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => Real.cos (ω * t) • x + Real.sin (ω * t) • y) (by fun_prop) (‖x‖ + ‖y‖) fun t => ?_,
      fun k t => ?_⟩
  · refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul]
    · exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
    · exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
  · have hc : HasDerivAt (fun s => Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t := by
      simpa using ((hasDerivAt_id t).const_mul ω).cos
    have hs : HasDerivAt (fun s => Real.sin (ω * s)) (Real.cos (ω * t) * ω) t := by
      simpa using ((hasDerivAt_id t).const_mul ω).sin
    simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, inner_add_right,
      inner_smul_right, inner_sub_right, map_add, map_smul]
    refine ((hc.mul_const ⟪b k, x⟫).add (hs.mul_const ⟪b k, y⟫)).congr_deriv ?_
    rw [← h1, ← h2]
    simp only [inner_add_right, inner_sub_right, inner_smul_right, hx k, hy k]
    ring

/-- Products of trigonometric right hand sides with a polynomial in one sine. -/
private theorem hasBoundedSolution_pow (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|)
    (h : ∀ ω, ¬ IsEigenvalueAt b lam B 0 ω) (κ : ℝ) (m n : ℕ) (ω : ℝ) (a a' : H) :
    HasBoundedSolution b lam B fun t => (((1 + Real.sin (κ * t)) / 2) ^ m *
      (1 - (1 + Real.sin (κ * t)) / 2) ^ n) •
        (Real.cos (ω * t) • a + Real.sin (ω * t) • a') := by
  have key {q : ℝ → ℝ} (hq : ∀ ω a a', HasBoundedSolution b lam B fun t =>
      q t • (Real.cos (ω * t) • a + Real.sin (ω * t) • a')) (r s ω : ℝ) (a a' : H) :
      HasBoundedSolution b lam B fun t => ((r + s * Real.sin (κ * t)) * q t) •
        (Real.cos (ω * t) • a + Real.sin (ω * t) • a') := by
    convert ((hq ω a a').smul r).add (((hq (κ + ω) (-a') a).add (hq (κ - ω) a' a)).smul (s / 2))
      using 2 with t
    rw [add_mul κ, sub_mul κ, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
    module
  induction m generalizing ω a a' with
  | zero =>
    induction n generalizing ω a a' with
    | zero => simpa using hasBoundedSolution_cos_add_sin hfin (h ω) a a'
    | succ n ih =>
      convert key ih (1 / 2) (-(1 / 2)) ω a a' using 3 with t
      ring
  | succ m ih =>
    convert key ih (1 / 2) (1 / 2) ω a a' using 3 with t
    ring

variable [Countable ι] {c : ℝ}

/-- Limits of right hand sides with bounded solutions, uniformly on bounded sets of times. -/
theorem HasBoundedSolution.of_forall_exists (h : IsClear b lam B c) (hc : 0 < c) {f : ℝ → H}
    {A : ℝ} (hf : ∀ n : ℕ, ∃ g : ℝ →ᵇ H, HasBoundedSolution b lam B g ∧ ‖g‖ ≤ A ∧
      ∀ t : ℝ, |t| ≤ n → ‖g t - f t‖ ≤ 1 / (n + 1)) : HasBoundedSolution b lam B f := by
  choose g hg hgA hgf using hf
  choose v hv using hg
  obtain ⟨C, hC0, hC⟩ := exists_norm_solution_le h hc
  obtain ⟨K, hK0, hK⟩ := exists_norm_sq_le_window h hc
  have hvA (n : ℕ) : ‖v n‖ ≤ C * A := (hC _ _ (hv n)).trans (mul_le_mul_of_nonneg_left (hgA n) hC0)
  have hgu (T : ℝ) : TendstoUniformlyOn (fun n t => g n t) f atTop {t | |t| ≤ T} := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε,
      eventually_ge_atTop ⌈T⌉₊] with n h1 h2 t ht
    rw [dist_comm, dist_eq_norm]
    exact (hgf n t (le_trans ht (Nat.ceil_le.1 h2))).trans_lt h1
  have hcau (T : ℝ) : UniformCauchySeqOn (fun n t => v n t) atTop {t | |t| ≤ T} := by
    refine Metric.uniformCauchySeqOn_iff.2 fun ε hε => ?_
    set V := C * A + C * A
    set R := 2 + 4 * K * V ^ 2 / ε ^ 2
    have hR : 2 ≤ R := le_add_of_nonneg_right (by positivity)
    have hR0 : 0 < R := by linarith
    have h1 : K * (V ^ 2 / R) ≤ ε ^ 2 / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ hR0 (by norm_num)]
      have e1 : ε ^ 2 * R = ε ^ 2 * 2 + 4 * K * V ^ 2 := by
        simp only [R]
        field_simp
      rw [e1]
      linarith [sq_nonneg ε]
    set δ := ε / (4 * (1 + K * R))
    have hKR : 0 < K * R := by positivity
    have hδ : 0 < δ := by positivity
    have h2 : K * (R * (δ + δ) ^ 2) ≤ ε ^ 2 / 4 := by
      have e1 : (δ + δ) * (1 + K * R) = ε / 2 := by
        simp only [δ]
        field_simp
        ring
      nlinarith [mul_pos hδ hδ, mul_pos hKR hKR, mul_pos hKR (mul_pos hδ hδ)]
    obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 (hgu (T + R)) δ hδ)
    refine ⟨N, fun m hm n hn t ht => ?_⟩
    have hs : IsSolution b lam (fun t => (g m t - g n t) - B (v m t - v n t))
        fun t => v m t - v n t := by
      convert (hv m).sub (hv n) using 1
      · funext t
        simp only [map_sub, Pi.sub_apply]
        abel
      · rfl
    have h3 := hK (by fun_prop) (by fun_prop) hs hR (t₀ := t) (η := δ + δ) (V := V)
      (fun s hs => ?_) fun s _ => (norm_sub_le _ _).trans (add_le_add
        (((v m).norm_coe_le_norm s).trans (hvA m)) (((v n).norm_coe_le_norm s).trans (hvA n)))
    · rw [dist_eq_norm]
      refine lt_of_pow_lt_pow_left₀ 2 hε.le (h3.trans_lt ?_)
      rw [mul_add]
      linarith [sq_pos_of_pos hε]
    · have hs' : |s| ≤ T + R := by
        have := abs_add_le t (s - t)
        rw [add_sub_cancel] at this
        linarith [show |t| ≤ T from ht]
      have e1 := hN m hm s hs'
      have e2 := hN n hn s hs'
      rw [dist_comm, dist_eq_norm] at e1
      rw [dist_eq_norm] at e2
      rw [← sub_add_sub_cancel (g m s) (f s) (g n s)]
      exact (norm_add_le _ _).trans (add_le_add e1.le e2.le)
  have hlim (t : ℝ) : ∃ x, Tendsto (fun n => v n t) atTop (𝓝 x) :=
    cauchySeq_tendsto_of_complete ((hcau |t|).cauchySeq (show |t| ≤ |t| from le_rfl))
  choose u hu using hlim
  have hvu (T : ℝ) : TendstoUniformlyOn (fun n t => v n t) u atTop {t | |t| ≤ T} :=
    (hcau T).tendstoUniformlyOn_of_tendsto fun t _ => hu t
  have hmem (t : ℝ) : {s : ℝ | |s| ≤ |t| + 1} ∈ 𝓝 t :=
    mem_of_superset ((isOpen_lt continuous_abs continuous_const).mem_nhds
      (show |t| < |t| + 1 from lt_add_one _)) fun s hs => le_of_lt (show |s| < |t| + 1 from hs)
  have huc : Continuous u := continuous_iff_continuousAt.2 fun t =>
    ((hvu (|t| + 1)).continuousOn (.of_forall fun n => (v n).continuous.continuousOn)).continuousAt
      (hmem t)
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup u huc (C * A) fun t =>
    le_of_tendsto (hu t).norm (.of_forall fun n => ((v n).norm_coe_le_norm t).trans (hvA n)),
      fun k t => ?_⟩
  have h1 := (innerSL ℝ (b k)).uniformContinuous.comp_tendstoUniformlyOn (hgu (|t| + 1))
  have h2 := (innerSL ℝ (b k) ∘L B +
    lam k • innerSL ℝ (b k)).uniformContinuous.comp_tendstoUniformlyOn (hvu (|t| + 1))
  have h3 := (h1.sub h2).mono (s' := {s | |s| < |t| + 1}) fun s hs =>
    le_of_lt (show |s| < |t| + 1 from hs)
  refine (hasDerivAt_of_tendstoUniformlyOn (isOpen_lt continuous_abs continuous_const) h3
    (.of_forall fun n s _ => ?_) (fun s _ => tendsto_const_nhds.inner (hu s))
      (show |t| < |t| + 1 from lt_add_one _)).congr_deriv ?_
  · refine (hv n k s).congr_deriv ?_
    simp [inner_sub_right]
    ring
  · simp [inner_sub_right]
    ring

/-- **Bounded solutions exist** for every bounded right hand side. -/
theorem hasBoundedSolution (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|)
    (h : IsClear b lam B c) (hc : 0 < c) (f : ℝ →ᵇ H) : HasBoundedSolution b lam B f := by
  refine .of_forall_exists h hc (A := ‖f‖ + 1) fun N => ?_
  have hN : (0 : ℝ) < N + 1 := by positivity
  set κ := Real.pi / (2 * (N + 1))
  have hκ : 0 < κ := by positivity
  let F : C(I, H) := ⟨fun x => f (κ⁻¹ * Real.arcsin (2 * x - 1)), by fun_prop⟩
  obtain ⟨n, hn⟩ := ((Metric.tendsto_atTop.1 (bernsteinApproximation_uniform F)) (1 / (N + 1))
    (by positivity)).imp fun n hn => hn n le_rfl
  rw [dist_eq_norm] at hn
  have hx (t : ℝ) : (1 + Real.sin (κ * t)) / 2 ∈ I :=
    ⟨by linarith [Real.neg_one_le_sin (κ * t)], by linarith [Real.sin_le_one (κ * t)]⟩
  have hg (t : ℝ) : ‖bernsteinApproximation n F ⟨_, hx t⟩ - F ⟨_, hx t⟩‖ ≤ 1 / (N + 1) :=
    ((bernsteinApproximation n F - F).norm_coe_le_norm _).trans hn.le
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => bernsteinApproximation n F ⟨_, hx t⟩) (by fun_prop) (‖f‖ + 1) fun t => ?_, ?_,
      BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _, fun t ht => ?_⟩
  · refine (norm_le_norm_add_norm_sub' _ (F ⟨_, hx t⟩)).trans
      (add_le_add (f.norm_coe_le_norm _) ((hg t).trans ?_))
    rw [div_le_one hN]
    exact le_add_of_nonneg_left N.cast_nonneg
  · change HasBoundedSolution b lam B fun t => bernsteinApproximation n F ⟨_, hx t⟩
    simp only [bernsteinApproximation.apply, bernstein_apply]
    refine .sum fun k _ => ?_
    convert (hasBoundedSolution_pow hfin (h.not_isEigenvalueAt hc) κ k (n - k) 0
      (F (bernstein.z k)) 0).smul (n.choose k) using 2 with t
    simp [mul_smul]
  · have h1 : |κ * t| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_pos hκ]
      refine (mul_le_mul_of_nonneg_left (ht.trans (le_add_of_nonneg_right zero_le_one))
        hκ.le).trans_eq ?_
      simp only [κ]
      field_simp
    have h2 : F ⟨_, hx t⟩ = f t := by
      change f (κ⁻¹ * Real.arcsin (2 * ((1 + Real.sin (κ * t)) / 2) - 1)) = f t
      rw [mul_div_cancel₀ _ two_ne_zero, add_sub_cancel_left,
        Real.arcsin_sin (abs_le.1 h1).1 (abs_le.1 h1).2, inv_mul_cancel_left₀ hκ.ne']
    exact h2 ▸ hg t

end SemilinearFlow
