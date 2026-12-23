/-
Interpolating data on a given class of paths of frames without reducible solutions.
-/
import Canon.InstantonFloer.Closed.Proofs.Generic.AbelianGap
import Canon.InstantonFloer.Closed.Proofs.Generic.RegularHomotopy
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.AbelianLyapunov
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.ScaledFrames

/-!
# Scheduled interpolating data

Given a path of frames, scale it by a large factor except near the two ends, where the cut-off of
the second perturbation changes slowly, switch the first perturbation off while the second is
still small and keep the extra coefficients small.  At reducible connections the curvature then
bounds the change in time of the instantaneous functional and, by the gaps of the two small
perturbations, is bounded by the energy; so on the scaled path, joined to the given one, every
reducible solution is gauge trivial, and this survives small extra coefficients.

## Main results

* `FarTopology.InstantonClosed.IsScheduled`: the scaled and switched data.
* `FarTopology.InstantonClosed.exists_scheduled`: they exist in the class of each path of frames.
* `FarTopology.InstantonClosed.IsSlowlySwitched`: the estimates used.
* `FarTopology.InstantonClosed.exists_isSlowlySwitched_of_scheduled`: scheduled data have them.
* `FarTopology.InstantonClosed.eq_gaugeTrivial_of_slowlySwitched`: their reducible solutions.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology Matrix
open Set Filter MeasureTheory InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

/-- The data are switched slowly: the extra coefficients form a differentiable path `c`, the
pairing of the field is bounded below by `κ` times the square mean, and at reducible connections
the change in time of the instantaneous functional is less than that. -/
def IsSlowlySwitched (H : Homotopy P π P' π') : Prop :=
  ∃ c : ℝ → P.Element, Differentiable ℝ c ∧ (∀ t, H.coeff t = (c t).1) ∧
    ∃ κ : ℝ → ℝ, (∀ t, 0 < κ t) ∧
      (∀ t B, IsConnection B → κ t * l2Inner e (starCurvature e B + H.baseGradient t B)
        (starCurvature e B + H.baseGradient t B) ≤
          l2Inner e (starCurvature e B + H.baseGradient t B) (continuationField H t B)) ∧
      ∃ q < (1 : ℝ), ∀ t B, IsConnection B → ¬ IsIrreducible e B →
        |deriv Real.smoothTransition t *
            ((P'.eval π' (matForm (e.transition e') B) - P'.eval π' 0) -
              (P.eval π B - P.eval π 0)) + (P.eval (deriv c t) B - P.eval (deriv c t) 0)| ≤
          q * κ t * l2Inner e (starCurvature e B + H.baseGradient t B)
            (starCurvature e B + H.baseGradient t B)

/-- **Reducible solutions of slowly switched data are gauge trivial.** -/
theorem eq_gaugeTrivial_of_slowlySwitched [ConnectedSpace M] {H : Homotopy P π P' π'}
    (hH : IsSlowlySwitched H) (hP : HasOnlyTrivialReducible P π)
    (hP' : HasOnlyTrivialReducible P' π') {α β : Form M} {A : ℝ → Form M}
    (hA : H.IsFlowLine α β A) (hα : α ∈ criticalSet P π) (hβ : β ∈ criticalSet P' π') {t₀ : ℝ}
    (hred : ¬ IsIrreducible (H.frame t₀) (A t₀)) :
    ∃ g ∈ gaugeGroup M, ∀ t, A t = gaugeTransform (H.frame t) g 0 := by
  obtain ⟨c, hc, hcoeff, κ, hκ, hmetric, q, hq, hdrift⟩ := hH
  simp only [InstantonFloer.Closed.IsIrreducible, not_forall, not_or] at hred
  obtain ⟨k, hk, hfix, hk1, hk2⟩ := hred
  exact eq_gaugeTrivial_of_slow H hP hP' hc hcoeff hκ hmetric hq hdrift hA hα hβ hk
    (fun h => h.elim hk1 hk2) hfix

omit [T2Space M] in
/-- Square means of sums of three forms. -/
theorem l2Inner_add_add_self_le {p q r : Form M} (hp : ∀ a, Continuous (p a))
    (hq : ∀ a, Continuous (q a)) (hr : ∀ a, Continuous (r a)) :
    l2Inner e (p + q + r) (p + q + r) ≤
      4 * l2Inner e p p + 4 * l2Inner e q q + 2 * l2Inner e r r := by
  linarith [l2Inner_add_self_le (e := e) (y := p + q) (fun a => (hp a).add (hq a)) hr,
    l2Inner_add_self_le (e := e) hp hq]

/-- A continuous function vanishing at a point is small near it. -/
theorem exists_abs_le_of_tendsto_zero {f : ℝ → ℝ} (hf : Continuous f) {a : ℝ} (ha : f a = 0)
    {η : ℝ} (hη : 0 < η) : ∃ ε > 0, ∀ t, |t - a| ≤ ε → |f t| ≤ η := by
  obtain ⟨ε, hε, h⟩ := Metric.continuous_iff.1 hf a η hη
  refine ⟨ε / 2, by positivity, fun t ht => ?_⟩
  have := h t (by rw [Real.dist_eq]; linarith)
  rw [Real.dist_eq, ha, sub_zero] at this
  exact this.le

/-- The cut-off does not move outside `(0, 1)`, and is slow near the ends. -/
theorem exists_slow_ends {η : ℝ} (hη : 0 < η) : ∃ ε ∈ Ioo (0 : ℝ) (1 / 4),
    (∀ t ≤ ε, Real.smoothTransition t ≤ η ∧ |deriv Real.smoothTransition t| ≤ η) ∧
      ∀ t, 1 - ε ≤ t → |deriv Real.smoothTransition t| ≤ η := by
  have hd : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  have hzero : ∀ t, t ≤ 0 ∨ 1 ≤ t → deriv Real.smoothTransition t = 0 := by
    have h0 : EqOn (deriv Real.smoothTransition) (fun _ => 0) (Iio 0) := fun t ht =>
      (Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs =>
        Real.smoothTransition.zero_of_nonpos (le_of_lt hs))).trans (deriv_const t _)
    have h1 : EqOn (deriv Real.smoothTransition) (fun _ => 0) (Ioi 1) := fun t ht =>
      (Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs =>
        Real.smoothTransition.one_of_one_le (le_of_lt hs))).trans (deriv_const t _)
    intro t ht
    rcases ht with ht | ht
    · exact h0.closure hd
        continuous_const (by rwa [closure_Iio])
    · exact h1.closure hd
        continuous_const (by rwa [closure_Ioi])
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_abs_le_of_tendsto_zero Real.smoothTransition.continuous
    Real.smoothTransition.zero (a := 0) hη
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_abs_le_of_tendsto_zero hd (hzero 0 (.inl le_rfl)) hη
  obtain ⟨ε₃, hε₃, h₃⟩ := exists_abs_le_of_tendsto_zero hd (hzero 1 (.inr le_rfl)) hη
  refine ⟨min (min ε₁ ε₂) (min ε₃ (1 / 8)), ⟨by positivity, ?_⟩, fun t ht => ?_, fun t ht => ?_⟩
  · exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by norm_num)
  · rcases le_or_gt t 0 with h | h
    · rw [Real.smoothTransition.zero_of_nonpos h, hzero t (.inl h), abs_zero]
      exact ⟨hη.le, hη.le⟩
    · have h' : |t - 0| = t := by rw [sub_zero, abs_of_pos h]
      refine ⟨(le_abs_self _).trans (h₁ t ?_), h₂ t ?_⟩ <;> rw [h']
      exacts [ht.trans ((min_le_left _ _).trans (min_le_left _ _)),
        ht.trans ((min_le_left _ _).trans (min_le_right _ _))]
  · rcases le_or_gt 1 t with h | h
    · rw [hzero t (.inr h), abs_zero]
      exact hη.le
    · refine h₃ t ?_
      rw [abs_of_neg (by linarith)]
      linarith [min_le_right (min ε₁ ε₂) (min ε₃ (1 / 8)), min_le_left ε₃ (1 / 8 : ℝ)]

/-- **A schedule**: switches `χ` of the first perturbation and factors `μ ≥ 1` of the frames, with
`χ` complete unless the cut-off is below `η`, and both moving slower than `η μ`. -/
theorem exists_schedule {η : ℝ} (hη : 0 < η) : ∃ χ μ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ μ ∧
    (∀ t ≤ 0, χ t = 0) ∧ (∀ t, 1 ≤ t → χ t = 1) ∧ (∀ t, χ t ∈ Icc (0 : ℝ) 1) ∧
    (∀ t, χ t = 1 ∨ Real.smoothTransition t ≤ η) ∧ (∀ t, 1 ≤ μ t) ∧
    (∀ t, t ≤ 0 ∨ 1 ≤ t → μ t = 1) ∧
      ∀ t, |deriv Real.smoothTransition t| + |deriv χ t| ≤ η * μ t := by
  obtain ⟨ε, ⟨hε0, hε4⟩, hearly, hlate⟩ := exists_slow_ends hη
  set χ : ℝ → ℝ := fun t => Real.smoothTransition (2 * t / ε - 1) with hχdef
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).div_const _).sub contDiff_const)
  have hχ0 : ∀ t ≤ ε / 2, χ t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos (by
    rw [sub_nonpos, div_le_one hε0]; linarith)
  have hχ1 : ∀ t, ε ≤ t → χ t = 1 := fun t ht => Real.smoothTransition.one_of_one_le (by
    rw [le_sub_iff_add_le, le_div_iff₀ hε0]; linarith)
  obtain ⟨Sσ, hSσ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image
    ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).norm.continuousOn
  obtain ⟨Sχ, hSχ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image
    ((hχ.of_le (m := 1) (by exact_mod_cast le_top)).continuous_deriv le_rfl).norm.continuousOn
  set N := (|Sσ| + |Sχ|) / η
  set β : ℝ → ℝ := fun t =>
    Real.smoothTransition (2 * t / ε) * Real.smoothTransition ((1 - t) / ε) with hβdef
  have hβ0 : ∀ t, 0 ≤ β t := fun t =>
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  refine ⟨χ, fun t => 1 + N * β t, hχ, contDiff_const.add (contDiff_const.mul
    ((Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)))),
    fun t ht => hχ0 t (by linarith), fun t ht => hχ1 t (by linarith),
    fun t => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun t => (le_or_gt ε t).imp (hχ1 t) fun h => (hearly t h.le).1,
    fun t => le_add_of_nonneg_right (mul_nonneg (by positivity) (hβ0 t)), fun t ht => ?_,
    fun t => ?_⟩
  · have h0 : β t = 0 := by
      simp only [hβdef]
      rcases ht with h | h
      · rw [Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hε0.le), zero_mul]
      · rw [Real.smoothTransition.zero_of_nonpos (x := (1 - t) / ε)
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hε0.le), mul_zero]
    simp [h0]
  · by_cases ht : t ∈ Icc (ε / 2) (1 - ε)
    · have h1 : β t = 1 := by
        simp only [hβdef]
        rw [Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hε0]; linarith [ht.1]),
          Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hε0]; linarith [ht.2]), one_mul]
      have hI : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have k1 : |deriv Real.smoothTransition t| ≤ |Sσ| :=
        ((Real.norm_eq_abs _).symm.trans_le (hSσ ⟨t, hI, rfl⟩)).trans (le_abs_self _)
      have k2 : |deriv χ t| ≤ |Sχ| :=
        ((Real.norm_eq_abs _).symm.trans_le (hSχ ⟨t, hI, rfl⟩)).trans (le_abs_self _)
      have k3 : η * (1 + N * β t) = η + (|Sσ| + |Sχ|) := by
        simp only [h1, N]
        field_simp
      linarith
    · have hD₂ : deriv χ t = 0 := by
        rcases not_and_or.1 ht with h | h
        · exact (Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Iio_mem_nhds (not_le.1 h))
            fun r hr => hχ0 r (le_of_lt hr))).trans (deriv_const t _)
        · exact (Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem
            (Ioi_mem_nhds (show ε < t by linarith [not_le.1 h]))
            fun r hr => hχ1 r (le_of_lt hr))).trans (deriv_const t _)
      have hD₁ : |deriv Real.smoothTransition t| ≤ η := by
        rcases not_and_or.1 ht with h | h
        · exact (hearly t (by linarith [not_le.1 h])).2
        · exact hlate t (not_le.1 h).le
      rw [hD₂, abs_zero, add_zero]
      nlinarith [mul_nonneg (mul_nonneg hη.le (show 0 ≤ N by positivity)) (hβ0 t)]

omit [T2Space M] [CompactSpace M] in
/-- The norm of a perturbation is not negative. -/
theorem perturbationNorm_nonneg (P : PerturbationFamily e) (π : P.Element) : 0 ≤ P.norm π :=
  tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)

omit [T2Space M] in
/-- The cofactors move forms boundedly between the square means of two frames. -/
theorem exists_l2Inner_matForm_cofactorField_le (e f : OrientedFrame o) :
    ∃ X : ℝ, 0 ≤ X ∧ ∀ y : Form M, (∀ a, Continuous (y a)) →
      l2Inner f (matForm (cofactorField e f) y) (matForm (cofactorField e f) y) ≤
        X * l2Inner e y y :=
  exists_l2Inner_matForm_le e f fun a b => by
    simp only [cofactorField_apply]
    exact ((((contMDiff_transition e f _ _).continuous).mul
      (contMDiff_transition e f _ _).continuous).sub
        ((contMDiff_transition e f _ _).continuous.mul (contMDiff_transition e f _ _).continuous))

/-- A bound of a square mean by the energy, up to a small multiple of itself. -/
theorem le_of_le_mul_add_small {Φ E a W : ℝ} (hΦ : 0 ≤ Φ) (hE : 0 ≤ E) (hW : 0 < W)
    (haW : 4 * a ≤ W) (h : Φ ≤ a * (4 * E + 6 * (1 / (8 * W) * Φ))) : Φ ≤ 2 * W * E := by
  have h1 : a * (1 / (8 * W)) ≤ 1 / 32 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  nlinarith [mul_le_mul_of_nonneg_right h1 hΦ, mul_le_mul_of_nonneg_right haW hE]

/-- The curvature plus the gradients of `s π`, of `σ π'` moved to the frame `e` and of `ρ`. -/
def switchedSum (P : PerturbationFamily e) (π : P.Element) {P' : PerturbationFamily e'}
    (π' : P'.Element) (s σ : ℝ) (ρ : P.Element) (B : Form M) : Form M :=
  starCurvature e B + P.gradient (s • π) B +
    σ • matForm (cofactorField e' e) (P'.gradient π' (matForm (e.transition e') B)) +
      P.gradient ρ B

omit [CompactSpace M] [T2Space M] in
/-- **At reducible connections the switched sums bound the curvature.** -/
theorem exists_curvature_le_switchedSum (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hπ : IsSmall P π) (hπ' : IsSmall P' π') :
    ∃ W η : ℝ, 0 < W ∧ 0 < η ∧ ∀ s σ : ℝ, s ∈ Icc (0 : ℝ) 1 → σ ∈ Icc (0 : ℝ) 1 →
      s = 0 ∨ σ ≤ η → ∀ ρ : P.Element, P.norm ρ ≤ η → ∀ B : Form M, IsConnection B →
        ¬ InstantonFloer.Closed.IsIrreducible e B →
          l2Inner e (starCurvature e B) (starCurvature e B) ≤
            W * l2Inner e (switchedSum P π π' s σ ρ B) (switchedSum P π π' s σ ρ B) := by
  have hM' := hM
  obtain ⟨-, _, _, -, hconn, -⟩ := hM'
  have : ConnectedSpace M := hconn
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  have hcomm := commutator_eq_top_of_isIntegralHomologySphere hM x₀
  obtain ⟨G, hG0, hGap⟩ := exists_l2Inner_starCurvature_le_of_isSmall P hM hπ
  obtain ⟨G', hG'0, hGap'⟩ := exists_l2Inner_starCurvature_le_of_isSmall P' hM hπ'
  obtain ⟨C, hC0, hC⟩ := exists_abelian_bounds P hcomm
  obtain ⟨C', hC'0, hC'⟩ := exists_abelian_bounds P' hcomm
  obtain ⟨X, hX0, hX⟩ := exists_l2Inner_matForm_cofactorField_le e e'
  obtain ⟨X', hX'0, hX'⟩ := exists_l2Inner_matForm_cofactorField_le e' e
  have hn' := perturbationNorm_nonneg P' π'
  set U := X' * ((C' * P'.norm π') ^ 2 * X) with hUdef
  set W := 4 * G + 4 * (X' * G' * X) + 1 with hWdef
  have hW : 0 < W := by positivity
  have hU : 0 ≤ U := by positivity
  refine ⟨2 * W, min (1 / (8 * W * (U + 1))) (1 / (8 * W * (C + 1))), by positivity,
    lt_min (by positivity) (by positivity), fun s σ hs hσ hsσ ρ hρ B hB hred => ?_⟩
  set T := e.transition e'
  set g := P'.gradient π' (matForm T B)
  set F₀ := starCurvature e B
  set G₂ := σ • matForm (cofactorField e' e) g
  set G₃ := P.gradient ρ B
  set Φ := l2Inner e F₀ F₀
  set Z := switchedSum P π π' s σ ρ B
  have hTB : IsConnection (matForm T B) := isConnection_matForm e e' hB
  have hred' : ¬ InstantonFloer.Closed.IsIrreducible e' (matForm T B) := fun h =>
    hred fun k hk hfix => h k hk (by rw [gaugeTransform_matForm, hfix])
  have hF' : starCurvature e' (matForm T B) = matForm (cofactorField e e') F₀ :=
    starCurvature_matForm_transition e e' hB
  have hF₀ : ∀ i, Continuous (F₀ i) := continuous_starCurvature e hB
  have hG₁ : ∀ i, Continuous (P.gradient (s • π) B i) := fun i =>
    (P.isConnection_gradient _ hB i).1.continuous
  have hG₃ : ∀ i, Continuous (G₃ i) := fun i => (P.isConnection_gradient _ hB i).1.continuous
  have hg : ∀ i, Continuous (g i) := fun i => (P'.isConnection_gradient _ hTB i).1.continuous
  have hG₂ : ∀ i, Continuous (G₂ i) := fun i => ((isConnection_matForm_cofactor e' e
    (P'.isConnection_gradient _ hTB)).smul σ i).1.continuous
  have hZ : ∀ i, Continuous (Z i) := fun i => (((hF₀ i).add (hG₁ i)).add (hG₂ i)).add (hG₃ i)
  have hΦ : 0 ≤ Φ := l2Inner_self_nonneg _
  have hE : 0 ≤ l2Inner e Z Z := l2Inner_self_nonneg _
  have hneg : ∀ p : Form M, l2Inner e (-p) (-p) = l2Inner e p p := fun p => by simp [l2Inner]
  have hΦ' : l2Inner e' (starCurvature e' (matForm T B)) (starCurvature e' (matForm T B)) ≤
      X * Φ := hF' ▸ hX F₀ hF₀
  have hb₃ : l2Inner e G₃ G₃ ≤ 1 / (8 * W) * Φ := by
    refine (hC ρ B hB hred).1.trans (mul_le_mul_of_nonneg_right ?_ hΦ)
    have h0 : 0 ≤ C * P.norm ρ := mul_nonneg hC0 (perturbationNorm_nonneg P ρ)
    have h1 : C * P.norm ρ ≤ 1 / (8 * W) := by
      have h := mul_le_mul_of_nonneg_left (hρ.trans (min_le_right _ _))
        (show 0 ≤ C + 1 by positivity)
      rw [← div_div, mul_div_cancel₀ _ (by positivity : C + 1 ≠ 0)] at h
      nlinarith [perturbationNorm_nonneg P ρ]
    have h2 : 1 / (8 * W) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg hX'0 hG'0) hX0]
    nlinarith
  refine le_trans ?_ (le_of_eq (by ring : 2 * W * l2Inner e Z Z = _))
  rcases hsσ with hs0 | hσ'
  · -- the first perturbation is switched off
    have hZeq : Z = F₀ + G₂ + G₃ := by
      simp [Z, switchedSum, hs0, show P.gradient (0 : P.Element) B = 0 by
        simpa using gradient_smul_element P (0 : ℝ) π hB, F₀, G₂, G₃, g, T]
    have hc : ∀ i, Continuous (matForm (cofactorField e e') F₀ i) := fun i =>
      hF' ▸ continuous_starCurvature e' hTB i
    have h2 : Φ ≤ X' * l2Inner e' (starCurvature e' (matForm T B))
        (starCurvature e' (matForm T B)) := by
      have h := hX' _ hc
      rw [matForm_cofactorField_symm] at h
      rw [hF']
      exact h
    have hW' : starCurvature e' (matForm T B) + P'.gradient (σ • π') (matForm T B) =
        matForm (cofactorField e e') (Z + -G₃) := by
      rw [hZeq, add_neg_cancel_right, matForm_add, ← hF', show G₂ = σ • _ from rfl, matForm_smul,
        matForm_cofactorField_symm, gradient_smul_element P' σ π' hTB]
    have h1 := hGap' σ hσ _ hTB hred'
    rw [hW'] at h1
    have h4 := l2Inner_add_self_le (e := e) hZ (z := -G₃) fun i => (hG₃ i).neg
    rw [hneg] at h4
    have h5 := h2.trans (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left
      ((hX (Z + -G₃) fun i => (hZ i).add (hG₃ i).neg).trans
        (mul_le_mul_of_nonneg_left h4 hX0)) hG'0)) hX'0)
    refine le_of_le_mul_add_small (a := X' * G' * X) hΦ hE hW
      (by simp only [hWdef]; linarith [hG0]) (h5.trans ?_)
    rw [← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg hX'0 hG'0) hX0)
    have : 0 ≤ 1 / (8 * W) * Φ := by positivity
    linarith
  · -- the cut-off is small
    have hb₂ : l2Inner e G₂ G₂ ≤ 1 / (8 * W) * Φ := by
      have hscale : l2Inner e G₂ G₂ = σ ^ 2 * l2Inner e (matForm (cofactorField e' e) g)
          (matForm (cofactorField e' e) g) := by
        simp only [G₂, l2Inner, Pi.smul_apply, real_inner_smul_left, real_inner_smul_right,
          ← Finset.mul_sum, integral_const_mul]
        ring
      have h := (hX' g hg).trans (mul_le_mul_of_nonneg_left ((hC' π' _ hTB hred').1.trans
        (mul_le_mul_of_nonneg_left hΦ' (sq_nonneg _))) hX'0)
      rw [hscale]
      refine (mul_le_mul_of_nonneg_left h (sq_nonneg σ)).trans ?_
      rw [show σ ^ 2 * (X' * ((C' * P'.norm π') ^ 2 * (X * Φ))) = σ ^ 2 * U * Φ by
        simp only [hUdef]; ring]
      refine mul_le_mul_of_nonneg_right ?_ hΦ
      have h' := mul_le_mul_of_nonneg_right (hσ'.trans (min_le_left _ _))
        (show 0 ≤ U + 1 by positivity)
      rw [← div_div, div_mul_cancel₀ _ (by positivity : U + 1 ≠ 0)] at h'
      nlinarith [mul_nonneg hU (mul_nonneg hσ.1 (sub_nonneg.2 hσ.2)), hσ.1]
    have h1 := hGap s hs B hB hred
    rw [show starCurvature e B + P.gradient (s • π) B = Z + -G₂ + -G₃ by
      simp only [Z, switchedSum, G₂, G₃, g, T]; abel] at h1
    have h2 := l2Inner_add_add_self_le (e := e) hZ (q := -G₂) (fun i => (hG₂ i).neg)
      (r := -G₃) fun i => (hG₃ i).neg
    rw [hneg, hneg] at h2
    refine le_of_le_mul_add_small hΦ hE hW
      (by simp only [hWdef]; nlinarith [mul_nonneg (mul_nonneg hX'0 hG'0) hX0])
      ((h1.trans (mul_le_mul_of_nonneg_left h2 hG0)).trans (mul_le_mul_of_nonneg_left ?_ hG0))
    linarith

omit [CompactSpace M] [T2Space M] in
/-- **At reducible connections the drift is bounded by the curvature.** -/
theorem exists_drift_le (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (π : P.Element)
    (π' : P'.Element) : ∃ D : ℝ, 0 ≤ D ∧ ∀ (a b : ℝ) (ρ : P.Element) (B : Form M),
      IsConnection B → ¬ InstantonFloer.Closed.IsIrreducible e B →
        |a * (P'.eval π' (matForm (e.transition e') B) - P'.eval π' 0) +
            b * (P.eval π B - P.eval π 0) + (P.eval ρ B - P.eval ρ 0)| ≤
          D * (|a| + |b| + P.norm ρ) * l2Inner e (starCurvature e B) (starCurvature e B) := by
  have hM' := hM
  obtain ⟨-, _, _, -, hconn, -⟩ := hM'
  have : ConnectedSpace M := hconn
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  have hcomm := commutator_eq_top_of_isIntegralHomologySphere hM x₀
  obtain ⟨C, hC0, hC⟩ := exists_abelian_bounds P hcomm
  obtain ⟨C', hC'0, hC'⟩ := exists_abelian_bounds P' hcomm
  obtain ⟨X, hX0, hX⟩ := exists_l2Inner_matForm_cofactorField_le e e'
  have hn := perturbationNorm_nonneg P π
  have hn' := perturbationNorm_nonneg P' π'
  refine ⟨C' * P'.norm π' * X + C * P.norm π + C, by positivity, fun a b ρ B hB hred => ?_⟩
  set T := e.transition e'
  set Φ := l2Inner e (starCurvature e B) (starCurvature e B)
  have hTB : IsConnection (matForm T B) := isConnection_matForm e e' hB
  have hred' : ¬ InstantonFloer.Closed.IsIrreducible e' (matForm T B) := fun h =>
    hred fun k hk hfix => h k hk (by rw [gaugeTransform_matForm, hfix])
  have hF : l2Inner e' (starCurvature e' (matForm T B)) (starCurvature e' (matForm T B)) ≤
      X * Φ := by
    rw [starCurvature_matForm_transition e e' hB]
    exact hX _ (continuous_starCurvature e hB)
  have e1 := mul_le_mul_of_nonneg_left ((hC' π' _ hTB hred').2.trans
    (mul_le_mul_of_nonneg_left hF (mul_nonneg hC'0 hn'))) (abs_nonneg a)
  have e2 := mul_le_mul_of_nonneg_left (hC π B hB hred).2 (abs_nonneg b)
  have e3 := (hC ρ B hB hred).2
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_mul]
  have hΦ : 0 ≤ Φ := l2Inner_self_nonneg _
  have hρ := perturbationNorm_nonneg P ρ
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hC'0 hn') hX0) (mul_nonneg (abs_nonneg b) hΦ),
    mul_nonneg (mul_nonneg (mul_nonneg hC'0 hn') hX0) (mul_nonneg hρ hΦ),
    mul_nonneg (mul_nonneg hC0 hn) (mul_nonneg (abs_nonneg a) hΦ),
    mul_nonneg (mul_nonneg hC0 hn) (mul_nonneg hρ hΦ),
    mul_nonneg hC0 (mul_nonneg (abs_nonneg a) hΦ), mul_nonneg hC0 (mul_nonneg (abs_nonneg b) hΦ)]

/-- The data `K` are those of the path of frames of `H` scaled by `μ ≥ 1`, with the first
perturbation switched off by `χ` while the second is below `η`, and the cut-offs moving slower
than `η μ`. -/
structure IsScheduled (H : Homotopy P π P' π') (η : ℝ) (χ μ : ℝ → ℝ) (K : Homotopy P π P' π') :
    Prop where
  /-- The switch is smooth. -/
  smooth_switch : ContDiff ℝ ∞ χ
  /-- The switch takes values in `[0, 1]`. -/
  switch_mem : ∀ t, χ t ∈ Icc (0 : ℝ) 1
  /-- The switch is complete unless the cut-off is small. -/
  switched : ∀ t, χ t = 1 ∨ Real.smoothTransition t ≤ η
  /-- The factor is smooth. -/
  smooth_factor : ContDiff ℝ ∞ μ
  /-- The factor is at least one. -/
  one_le_factor : ∀ t, 1 ≤ μ t
  /-- The frames are the scaled ones. -/
  transition_eq : ∀ t x, e.transition (K.frame t) x = μ t • e.transition (H.frame t) x
  /-- The extra coefficients switch the first perturbation off. -/
  coeff_eq : ∀ t, K.coeff t = ((Real.smoothTransition t - χ t) • π : P.Element).1
  /-- The cut-offs move slowly. -/
  slow : ∀ t, |deriv Real.smoothTransition t| + |deriv χ t| ≤ η * μ t

omit [CompactSpace M] [T2Space M] in
/-- A slower schedule is scheduled. -/
theorem IsScheduled.mono {H K : Homotopy P π P' π'} {η η' : ℝ} {χ μ : ℝ → ℝ}
    (hK : IsScheduled H η χ μ K) (h : η ≤ η') : IsScheduled H η' χ μ K :=
  { hK with
    switched := fun t => (hK.switched t).imp_right fun ht => ht.trans h
    slow := fun t => (hK.slow t).trans
      (mul_le_mul_of_nonneg_right h (zero_le_one.trans (hK.one_le_factor t))) }

omit [T2Space M] in
/-- **Scheduled data exist in the class of every path of frames.** -/
theorem exists_scheduled (H : Homotopy P π P' π') {η : ℝ} (hη : 0 < η) :
    ∃ (K : Homotopy P π P' π') (χ μ : ℝ → ℝ),
      IsScheduled H η χ μ K ∧ AreFramesJoined e e' K.frame H.frame := by
  obtain ⟨χ, μ, hχ, hμs, hχ0, hχ1, hχI, hcase, hμ1, hμout, hslow⟩ := exists_schedule hη
  obtain ⟨F, hF, hFl, hFr, hjoin, hFμ⟩ := exists_joined_scaled H.smooth_frame H.frame_left
    H.frame_right hμs (fun t => lt_of_lt_of_le one_pos (hμ1 t)) hμout
  let K₀ : Homotopy P π P' π' :=
    { frame := F
      coeff := fun _ _ => 0
      frame_left := hFl
      frame_right := hFr
      smooth_frame := hF
      smooth_coeff := fun _ => contDiff_const
      coeff_support := fun _ _ => rfl
      coeff_bound := fun k => ⟨0, fun t => by simp [summable_zero]⟩ }
  set c₀ : ℝ → P.Element := fun t => (Real.smoothTransition t - χ t) • π with hc₀def
  have hc₀ : ContDiff ℝ ∞ c₀ := (Real.smoothTransition.contDiff.sub hχ).smul contDiff_const
  have hc₀supp : ∀ t, t ∉ Icc (0 : ℝ) 1 → c₀ t = 0 := fun t ht => by
    rcases not_and_or.1 ht with h | h
    · simp [hc₀def, Real.smoothTransition.zero_of_nonpos (not_le.1 h).le, hχ0 t (not_le.1 h).le]
    · simp [hc₀def, Real.smoothTransition.one_of_one_le (not_le.1 h).le, hχ1 t (not_le.1 h).le]
  exact ⟨addPath K₀ c₀ hc₀ hc₀supp, χ, μ, ⟨hχ, hχI, hcase, hμs, hμ1, hFμ,
    fun t => funext fun i => zero_add _, hslow⟩, hjoin⟩

/-- **Scheduled data are slowly switched**, for slow schedules and with all small extra
coefficient paths added. -/
theorem exists_isSlowlySwitched_of_scheduled (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hπ : IsSmall P π) (hπ' : IsSmall P' π') (H : Homotopy P π P' π') :
    ∃ η > 0, ∃ δ > 0, ∀ (K : Homotopy P π P' π') (χ μ : ℝ → ℝ), IsScheduled H η χ μ K →
      ∀ a : lp (fun _ : ℕ => P.Element) 1, ‖a‖ < δ → IsSlowlySwitched (withPath K a) := by
  have := P.completeSpace_element
  obtain ⟨W, η₁, hW, hη₁, hcurv⟩ := exists_curvature_le_switchedSum hM hπ hπ'
  obtain ⟨D, hD0, hdrift⟩ := exists_drift_le hM π π'
  obtain ⟨κ₀, hκ₀, hlow⟩ := exists_metric_lower H
  obtain ⟨-, hpath⟩ := contDiff_coefficientPath P
  obtain ⟨L₀, hL₀, hpath₀⟩ := hpath 0
  obtain ⟨L₁, hL₁, hpath₁⟩ := hpath 1
  set η₂ := κ₀ / (4 * (D * W + 1)) with hη₂def
  have hη₂ : 0 < η₂ := by positivity
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, min (η₁ / (L₀ + 1)) (η₂ / (L₁ + 1)),
    lt_min (by positivity) (by positivity), fun K χ μ hK a ha => ?_⟩
  obtain ⟨hχ, hχI, hcase, -, hμ1, hFμ, hcoeff, hslow⟩ := hK
  set c₀ : ℝ → P.Element := fun t => (Real.smoothTransition t - χ t) • π
  have hc₀ : ContDiff ℝ ∞ c₀ := (Real.smoothTransition.contDiff.sub hχ).smul contDiff_const
  have hga := (contDiff_coefficientPath P).1 a
  refine ⟨fun t => c₀ t + coefficientPath P a t,
    (hc₀.differentiable (by simp)).add (hga.differentiable (by simp)), fun t => funext fun i => ?_,
    fun t => κ₀ * μ t, fun t => mul_pos hκ₀ (lt_of_lt_of_le one_pos (hμ1 t)), fun t B hB => ?_,
    1 / 2, by norm_num, fun t B hB hred => ?_⟩
  · show K.coeff t i + (coefficientPath P a t).1 i = _
    rw [hcoeff]
    rfl
  · rw [continuationField_of_scaled H (withPath K a)
      (fun t => lt_of_lt_of_le one_pos (hμ1 t)) hFμ t B]
    set Z := starCurvature e B + (withPath K a).baseGradient t B
    have hZ : ∀ i, Continuous (Z i) := fun i =>
      (continuous_starCurvature e hB i).add (continuous_baseGradient _ t hB i)
    refine le_of_le_of_eq (le_of_eq_of_le (by ring)
      (mul_le_mul_of_nonneg_left (hlow t Z hZ) (zero_le_one.trans (hμ1 t)))) ?_
    simp only [l2Inner, Pi.smul_apply, real_inner_smul_right, ← Finset.mul_sum,
      integral_const_mul]
  have hsum : starCurvature e B + (withPath K a).baseGradient t B =
      switchedSum P π π' (1 - χ t) (Real.smoothTransition t) (coefficientPath P a t) B := by
    have hcof : (fun x => (e.transition e' x).det⁻¹ • (e.transition e' x)ᵀ) = cofactorField e' e :=
      funext fun x => (cofactorField_symm_eq e e' x).symm
    have hz : K.baseGradient t B = (1 - Real.smoothTransition t) • P.gradient π B +
        Real.smoothTransition t •
          matForm (cofactorField e' e) (P'.gradient π' (matForm (e.transition e') B)) +
            P.gradient ((Real.smoothTransition t - χ t) • π) B := by
      unfold Homotopy.baseGradient
      rw [hcof, hcoeff]
      rfl
    rw [withPath, baseGradient_addPath _ _ _ _ t hB, hz, switchedSum,
      gradient_smul_element P _ π hB, gradient_smul_element P _ π hB]
    module
  rw [hsum]
  have hd : deriv (fun r => c₀ r + coefficientPath P a r) t =
      (deriv Real.smoothTransition t - deriv χ t) • π + deriv (coefficientPath P a) t := by
    have h1 : HasDerivAt c₀ ((deriv Real.smoothTransition t - deriv χ t) • π) t :=
      (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) t).hasDerivAt.fun_sub
        ((hχ.differentiable (by simp)) t).hasDerivAt).smul_const π
    exact (h1.fun_add ((hga.differentiable (by simp)) t).hasDerivAt).deriv
  rw [hd, eval_add_element P _ _ hB, eval_add_element P _ _ isConnection_trivial,
    eval_smul_element, eval_smul_element]
  have hρ₀ : P.norm (coefficientPath P a t) ≤ η₁ := by
    refine ((norm_iteratedFDeriv_zero (f := coefficientPath P a) (x := t)).symm.trans_le
      (hpath₀ a t)).trans ?_
    have h := mul_le_mul_of_nonneg_left (ha.trans_le (min_le_left _ _)).le
      (show 0 ≤ L₀ + 1 by positivity)
    rw [mul_div_cancel₀ _ (by positivity : L₀ + 1 ≠ 0)] at h
    nlinarith [norm_nonneg a]
  have hρ₁ : P.norm (deriv (coefficientPath P a) t) ≤ η₂ := by
    have h1 : P.norm (deriv (coefficientPath P a) t) ≤ L₁ * ‖a‖ := by
      refine le_of_eq_of_le ?_ (hpath₁ a t)
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one]
      rfl
    have h := mul_le_mul_of_nonneg_left (ha.trans_le (min_le_right _ _)).le
      (show 0 ≤ L₁ + 1 by positivity)
    rw [mul_div_cancel₀ _ (by positivity : L₁ + 1 ≠ 0)] at h
    nlinarith [norm_nonneg a]
  have hs : 1 - χ t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 (hχI t).2, sub_le_self _ (hχI t).1⟩
  have hσ : Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hkey := hcurv _ _ hs hσ ((hcase t).imp (fun h => by rw [h, sub_self])
    fun h => h.trans (min_le_left _ _)) _ hρ₀ B hB hred
  have hdb := hdrift (deriv Real.smoothTransition t) (-deriv χ t)
    (deriv (coefficientPath P a) t) B hB hred
  set E := l2Inner e (switchedSum P π π' (1 - χ t) (Real.smoothTransition t)
    (coefficientPath P a t) B) (switchedSum P π π' (1 - χ t) (Real.smoothTransition t)
    (coefficientPath P a t) B)
  have hE : 0 ≤ E := l2Inner_self_nonneg _
  set d := |deriv Real.smoothTransition t| + |(-deriv χ t)| +
    P.norm (deriv (coefficientPath P a) t) with hddef
  have hd0 : 0 ≤ d := by
    have := perturbationNorm_nonneg P (deriv (coefficientPath P a) t)
    positivity
  refine (le_of_eq ?_).trans ((hdb.trans (mul_le_mul_of_nonneg_left hkey
    (mul_nonneg hD0 hd0))).trans ?_)
  · exact congrArg abs (by ring)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hE
  have hd2 : d ≤ 2 * η₂ * μ t := by
    have h1 := (hslow t).trans (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (zero_le_one.trans (hμ1 t)))
    have h2 : η₂ ≤ η₂ * μ t := le_mul_of_one_le_right hη₂.le (hμ1 t)
    rw [hddef, abs_neg]
    linarith
  have h4 : (D * W + 1) * η₂ = κ₀ / 4 := by
    rw [hη₂def]
    field_simp
  nlinarith [mul_le_mul_of_nonneg_left hd2 (mul_nonneg hD0 hW.le),
    mul_nonneg hη₂.le (zero_le_one.trans (hμ1 t))]

end FarTopology.InstantonClosed

end
