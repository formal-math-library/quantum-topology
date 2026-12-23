/-
The limit triangles and the five chains of flipped rectangles of height tending to zero.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleFlippedSquares
import Canon.Lemmas.FloerAnalysis.TRI.RectangleNeckSubsequence

/-!
# Rectangles of height tending to zero converge to two triangles

Holomorphic rectangles of flipped families with bounded energy, little of it on small squares,
and heights tending to zero have a subsequence that converges on compact sets to a
holomorphic triangle of the second family and, magnified at the first middle vertex, to one of
the first, and breaks into chains of strips at the four vertices and in the neck between the
triangles (Ozsváth and Szabó, §8.4.3).

## Main results

* `FloerAnalysis.MultiAnalyticData.exists_subseq_rectangle_flipped_chains`: the subsequence.
* `FloerAnalysis.MultiAnalyticData.hasSmallFlippedSquares_of_flipped`: small squares carry little
  without winding about the basepoints.
-/

open Bundle Set Filter Metric MeasureTheory Complex HeegaardFloer
open scoped Manifold ContDiff Topology Real NNReal ENNReal

noncomputable section

namespace FloerAnalysis

open CornerBreaking
open FamilySpace (Family)

/-- A quarter turn of a point of the strip is in an end at the other side when the two moduli
allow it. -/
theorem I_mul_stripMap_mem_outgoingEnd {K : ℝ} {w : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1)
    (h : Real.exp (π * K) * ‖cexp (π * I * w) + 1‖ < ‖cexp (π * I * w) - 1‖) :
    I * stripMap w ∈ outgoingEnd K := by
  have hE := exp_pi_I_mul_add_I_ne_zero hw.1 hw.2
  set E := cexp (π * I * w)
  have hS : stripMap w = -I * (E - I) / (E + I) := rfl
  have ep : 1 + I * (I * stripMap w) = (1 + I) * (E + 1) / (E + I) := by
    rw [hS, eq_div_iff hE]
    field_simp
    linear_combination (-(E - I) * I - 1) * I_mul_I
  have em : 1 - I * (I * stripMap w) = (1 - I) * (E - 1) / (E + I) := by
    rw [hS, eq_div_iff hE]
    field_simp
    linear_combination ((E - I) * I + 1) * I_mul_I
  have hn : ‖(1 : ℂ) - I‖ = ‖(1 : ℂ) + I‖ := by simp [norm_def, normSq_apply]
  have hpos : 0 < ‖(1 : ℂ) + I‖ := norm_pos_iff.2 fun e => by simpa using congrArg Complex.re e
  show Real.exp (π * K) * _ < _
  rw [ep, em, norm_div, norm_div, norm_mul, norm_mul, hn, ← mul_div_assoc]
  refine div_lt_div_of_pos_right ?_ (norm_pos_iff.2 hE)
  rw [mul_left_comm]
  exact mul_lt_mul_of_pos_left h hpos

/-- Deep in either end of the strip a quarter turn has bounded time. -/
theorem I_mul_stripMap_mem_outgoingEnd_of_time {K : ℝ} (hK : K ≤ -1) {w : ℂ}
    (hw : w.re ∈ Icc (0 : ℝ) 1) (ht : 1 ≤ |w.im|) : I * stripMap w ∈ outgoingEnd K := by
  refine I_mul_stripMap_mem_outgoingEnd hw ?_
  set E := cexp (π * I * w)
  have hE : ‖E‖ = Real.exp (-(π * w.im)) := by rw [norm_exp]; simp
  have h4 : 4 ≤ Real.exp π := by linarith [Real.add_one_le_exp π, Real.pi_gt_three]
  have hexp : Real.exp (π * K) ≤ 1 / 4 := by
    refine (Real.exp_le_exp.2 (show π * K ≤ -π by nlinarith [Real.pi_pos])).trans ?_
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h4
  have h1 := norm_add_le E 1
  rw [norm_one] at h1
  have hbd : ‖E‖ + 1 < 4 * ‖E - 1‖ := by
    have h2 := norm_sub_norm_le E 1
    have h3 := norm_sub_norm_le (1 : ℂ) E
    rw [norm_one] at h2 h3
    rw [norm_sub_rev] at h3
    rcases le_abs.1 ht with h' | h'
    · have : ‖E‖ ≤ 1 / 4 := by
        rw [hE]
        refine (Real.exp_le_exp.2 (show -(π * w.im) ≤ -π by nlinarith [Real.pi_pos])).trans ?_
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (by norm_num) h4
      linarith
    · have : Real.exp π ≤ ‖E‖ := by
        rw [hE]
        exact Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
      linarith
  nlinarith [norm_nonneg (E + 1), Real.exp_pos (π * K)]

/-- On the cores the ratio of the moduli is bounded. -/
theorem exists_le_mul_of_mem_cores {β : ℝ} (hβ : 0 < β) :
    ∃ M : ℝ, 0 < M ∧ ∀ p ∈ (upperCore β ∪ lowerCore β) ∩ Icc (0 : ℝ) 1 ×ˢ univ,
      0 < ‖cexp (π * I * (p.1 + p.2 * I)) - 1‖ ∧
      ‖cexp (π * I * (p.1 + p.2 * I)) + 1‖ ≤ M * ‖cexp (π * I * (p.1 + p.2 * I)) - 1‖ := by
  set K : Set (ℝ × ℝ) := (Icc (0 : ℝ) 1 ×ˢ Icc (-β) β) ∩
    {p | β⁻¹ ≤ p.1 ∨ β⁻¹ ≤ p.2 ∨ p.2 ≤ -β⁻¹}
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_le continuous_const continuous_fst).union
      ((isClosed_le continuous_const continuous_snd).union
        (isClosed_le continuous_snd continuous_const)))
  have hne : ∀ p ∈ K, cexp (π * I * ((p.1 : ℂ) + p.2 * I)) - 1 ≠ 0 := by
    rintro p ⟨⟨hp1, -⟩, hp⟩ h0
    rw [sub_eq_zero] at h0
    have h1 := congrArg norm h0
    rw [norm_exp, norm_one, Real.exp_eq_one_iff] at h1
    have ht : p.2 = 0 := by simpa [Real.pi_ne_zero] using h1
    rw [ht, ofReal_zero, zero_mul, add_zero] at h0
    have h2 := congrArg Complex.re h0
    rw [exp_re] at h2
    simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, zero_mul,
      mul_im, zero_add, add_zero, one_re, Real.exp_zero, one_mul] at h2
    have hb : 0 < β⁻¹ := inv_pos.2 hβ
    have h3 : 0 < p.1 := by
      rcases hp with h' | h' | h' <;> linarith
    have h4 := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
      (mul_le_of_le_one_right Real.pi_pos.le hp1.2) (mul_pos Real.pi_pos h3)
    rw [h2, Real.cos_zero] at h4
    exact lt_irrefl _ h4
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (f := fun p : ℝ × ℝ => ‖cexp (π * I * ((p.1 : ℂ) + p.2 * I)) + 1‖ /
      ‖cexp (π * I * ((p.1 : ℂ) + p.2 * I)) - 1‖)
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => (norm_pos_iff.2 (hne p hp)).ne')
  refine ⟨|M| + 1, by positivity, fun p hp => ?_⟩
  obtain ⟨hc, hp1, -⟩ := hp
  have hpK : p ∈ K := by
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨⟨hp1, h2.1.le, h2.2.le⟩, h1.imp le_of_lt fun h => Or.inl h.le⟩
    · exact ⟨⟨hp1, h2.1.le, h2.2.le⟩, h1.imp le_of_lt fun h => Or.inr h.le⟩
  have hpos := norm_pos_iff.2 (hne p hpK)
  refine ⟨hpos, (div_le_iff₀ hpos).1 ?_⟩
  exact ((le_abs_self _).trans (hM p hpK)).trans (by linarith [le_abs_self M])

/-- The first chart shifted by `R` and magnified is the chart at `-1`. -/
theorem flippedPoint_discChart_one_add (R : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    flippedPoint R (discChart 1 (((p + (0, R)).1 : ℂ) + ((p + (0, R)).2 : ℂ) * I)) =
      discChart (-I) (p.1 + p.2 * I) := by
  rw [discChart, one_mul, flippedPoint_stripMap R (by simpa using hp.1), discChart]
  congr 2
  push_cast [Prod.fst_add, Prod.snd_add]
  ring

/-- The modulus of the flipped model tends to infinity as the height tends to zero. -/
theorem tendsto_two_mul_dualModulus :
    Tendsto (fun h => 2 * dualModulus (h / 2)) (𝓝[>] 0) atTop := by
  refine Tendsto.const_mul_atTop two_pos ((Tendsto.atTop_div_const (by positivity))
    (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩))))
  · have h : Continuous fun h : ℝ => Real.tanh (π * (h / 2)) := by
      simp only [Real.tanh_eq_sinh_div_cosh]
      exact (by fun_prop : Continuous fun h : ℝ => Real.sinh (π * (h / 2))).div₀ (by fun_prop)
        fun h => (Real.cosh_pos _).ne'
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact tanh_pos_of_pos (mul_pos Real.pi_pos (half_pos hh))

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  (G : ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
    fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
  {P : Fin 4 → D.PathOn}
  (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
  {Pm : D.PathOn}
  (hPm : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Pm) {T : ℝ}
  {F₃ F₄ : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hF₃ : IsTriangleFamily (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o) Δ.marked
    Δ.nearDiagonal Δ.metric (P 1) (P 2) Pm T F₃)
  (hF₄ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o) Δ.marked
    Δ.nearDiagonal Δ.metric (P 0) Pm (P 3) T F₄)
  {h : ℕ → ℝ} (hpos : ∀ n, 0 < h n) (hsmall : ∀ n, h n ≤ 1)
  {R : ℕ → ℝ} (hbig : ∀ n, 2 * |T| + 10 ≤ R n)
  {J : ℕ → ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  (hu : ∀ n, IsHolomorphicRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) (h n) (J n) (diskExtension (u n)))
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}
  (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
    (torus (range ∘ D.curve a)) e)

include hP hPm hF₃ hF₄ hpos hbig hu he in
/-- Taming, the structures of the two parts, and bounds on the Dirichlet integrals. -/
theorem exists_flipped_estimates (hij : i ≠ j) (hR : ∀ n, R n = 2 * dualModulus (h n / 2))
    (hJ : ∀ n z, (h n, z) ∈ rectangleDomain → J n z = flippedFamily (h n) F₃ F₄ z)
    {A : ℝ≥0} (hA : ∀ n, energy G (ball 0 1) (diskExtension (u n)) ≤ A) :
    ∃ C A' : ℝ, 0 ≤ C ∧
      (∀ n, ∀ z ∈ ball (0 : ℂ) 1, IsTamedField Δ.metric G Δ.nearDiagonal C (J n z) ∧
        ∀ x ∈ Δ.nearDiagonal, ∀ a : Fin D.d → ℂ, J n z x a = I • a) ∧
      (∀ n, ∀ z ∈ ball (0 : ℂ) 1, z ∈ incomingEnd (T - R n) →
        J n (flippedPoint (R n) z) = F₃ z) ∧
      (∀ n, ∀ z ∈ ball (0 : ℂ) 1, I * z ∈ outgoingEnd (T - R n) → J n z = F₄ z) ∧
      (∀ n, 1 / Real.cosh (π * R n) = Real.tanh (π * h n)) ∧
      ∀ n (r : Circle), dirichletIntegral
          (e ∘ cornerForm (r : ℂ) (diskExtension ((u n).comp (flippedShift (R n))))) univ ≤
            ENNReal.ofReal A' ∧
        dirichletIntegral (e ∘ cornerForm (r : ℂ) (diskExtension (u n))) univ ≤
          ENNReal.ofReal A' := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨hV, hdiag, -, hg⟩ := Δ.data_conditions
  have hdom : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, (h n, z) ∈ rectangleDomain := fun n z hz =>
    ⟨hpos n, ball_subset_closedBall hz, disjoint_left.1 (disjoint_ball_rectangleCorners _) hz⟩
  have hplumb := isPlumbable_secondPair hF₃ hF₄
  have hTd : ∀ n, T < dualModulus (h n / 2) := fun n => by
    linarith [hR n, hbig n, le_abs_self T]
  -- taming
  obtain ⟨K₃, hK₃⟩ := hF₃.exists_isTamedField (G := G) hg (hP 1) (hP 2) hPm hV hdiag
  obtain ⟨K₄, hK₄⟩ := hF₄.exists_isTamedField (G := G) hg (hP 0) hPm (hP 3) hV hdiag
  have htame : ∀ n, ∀ z ∈ ball (0 : ℂ) 1,
      IsTamedField Δ.metric G Δ.nearDiagonal ((K₃ + K₄ : ℝ≥0) : ℝ) (J n z) ∧
        ∀ x ∈ Δ.nearDiagonal, ∀ a : Fin D.d → ℂ, J n z x a = I • a := fun n z hz => by
    rw [hJ n z (hdom n z hz)]
    exact flippedFamily_induction (q := (h n, z)) (T := T)
      (p := fun L => IsTamedField Δ.metric G Δ.nearDiagonal ((K₃ + K₄ : ℝ≥0) : ℝ) L ∧
        ∀ x ∈ Δ.nearDiagonal, ∀ a : Fin D.d → ℂ, L x a = I • a)
      (hTd n)
      (fun ζ hζ => ⟨(hK₃ ζ hζ).mono (by exact_mod_cast le_self_add),
        (hF₃.2.1 ζ hζ).1.2.2.1 0 (left_mem_Icc.2 zero_le_one)⟩)
      (fun ζ hζ => ⟨(hK₄ ζ hζ).mono (by exact_mod_cast le_add_self),
        (hF₄.2.1 ζ hζ).1.2.2.1 0 (left_mem_Icc.2 zero_le_one)⟩) (hdom n z hz)
  -- Dirichlet integrals
  obtain ⟨B, hB⟩ := exists_forall_dirichletIntegral_cornerForm_le G (he i j hij).contMDiff
  have hsm : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (diskExtension (u n)) (ball 0 1) :=
    fun n => (hu n).smooth.mono fun z hz =>
      ⟨ball_subset_closedBall hz, disjoint_left.1 (disjoint_ball_rectangleCorners _) hz⟩
  refine ⟨((K₃ + K₄ : ℝ≥0) : ℝ), ((B * A : ℝ≥0) : ℝ), NNReal.coe_nonneg _, htame,
    fun n z hz hin => ?_, fun n z hz hout => ?_, fun n => ?_, fun n r => ?_⟩
  · have hz' : flippedPoint (R n) z ∈ ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.2 (norm_flippedPoint_lt _ (mem_ball_zero_iff.1 hz))
    rw [hJ n _ (hdom n _ hz')]
    rw [hR] at hz' hin ⊢
    exact flippedFamily_eq_lower (hTd n) hplumb (mem_ball_zero_iff.1 hz).le (hdom n _ hz') hin
  · rw [hJ n _ (hdom n _ hz)]
    rw [hR] at hout
    exact flippedFamily_eq_upper (hTd n) hplumb (hdom n _ hz) hout
  · rw [hR]
    exact one_div_cosh_two_dualModulus (hpos n)
  · rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul]
    obtain ⟨hs, hle⟩ := energy_comp_flippedShift_le G (u n) (R n) (hsm n)
    exact ⟨(hB r _ hs).trans (mul_le_mul_right (hle.trans (hA n)) _),
      (hB r _ (hsm n)).trans (mul_le_mul_right (hA n) _)⟩

variable (hagree₃ : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, z ∈ incomingEnd (T - R n) →
    J n (flippedPoint (R n) z) = F₃ z)
  (hagree₄ : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, I * z ∈ outgoingEnd (T - R n) → J n z = F₄ z)
  (hdual : ∀ n, 1 / Real.cosh (π * R n) = Real.tanh (π * h n))
  {A' : ℝ}
  (hen : ∀ n (r : Circle), dirichletIntegral
      (e ∘ cornerForm (r : ℂ) (diskExtension ((u n).comp (flippedShift (R n))))) univ ≤
        ENNReal.ofReal A' ∧
    dirichletIntegral (e ∘ cornerForm (r : ℂ) (diskExtension (u n))) univ ≤ ENNReal.ofReal A')
  (hsq : HasSmallFlippedSquares e h R u)

include hP hF₃ hF₄ hsmall hbig hu he hagree₃ hagree₄ hdual hen hsq in
/-- The ends at the four vertices. -/
theorem isBoundedEnd_flipped_vertices (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o) :
    let _ : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
    IsBoundedEnd (E := Fin D.d → ℂ) (torus (range ∘ D.curve l)) (torus (range ∘ D.curve j)) e
        {p | |T| + 3 < -1 * p.2} (-1) (|T| + 3 + 2) A' (fun _ p => P 1 p.1) (fun p => P 1 p.1)
        (P 1) (fun n => cornerForm ((1 : Circle) : ℂ)
          (diskExtension ((u n).comp (flippedShift (R n))))) ∧
      IsBoundedEnd (E := Fin D.d → ℂ) (torus (range ∘ D.curve o)) (torus (range ∘ D.curve l)) e
        {p | |T| + 3 < -1 * p.2} (-1) (|T| + 3 + 2) A' (fun _ p => P 2 p.1) (fun p => P 2 p.1)
        (P 2) (fun n => cornerForm (circleNegI : ℂ)
          (diskExtension ((u n).comp (flippedShift (R n))))) ∧
      IsBoundedEnd (E := Fin D.d → ℂ) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i)) e
        {p | |T| + 3 < -1 * p.2} (-1) (|T| + 3 + 2) A' (fun _ p => P 0 p.1) (fun p => P 0 p.1)
        (P 0) (fun n => cornerForm ((1 : Circle) : ℂ) (diskExtension (u n))) ∧
      IsBoundedEnd (E := Fin D.d → ℂ) (torus (range ∘ D.curve o)) (torus (range ∘ D.curve i)) e
        {p | |T| + 3 < 1 * p.2} 1 (|T| + 3 + 2) A' (fun _ p => P 3 p.1) (fun p => P 3 p.1)
        (P 3) (fun n => cornerForm ((1 : Circle) : ℂ) (diskExtension (u n))) := by
  intro inst
  set T' : ℝ := |T| + 3 with hT'def
  have hT' : 3 ≤ T' ∧ T + 3 ≤ T' ∧ -T + 3 ≤ T' :=
    ⟨by linarith [abs_nonneg T], by linarith [le_abs_self T], by linarith [neg_abs_le T]⟩
  have hb : ∀ n, 2 * T' + 4 ≤ R n := fun n => by linarith [hbig n]
  have hIcc : ∀ {p : ℝ × ℝ}, p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) →
      p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun hp => ⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩
  have hopen : ∀ σ : ℝ, IsOpen {p : ℝ × ℝ | T' < σ * p.2} := fun σ =>
    isOpen_lt continuous_const (continuous_const.mul continuous_snd)
  have hcoe : (circleNegI : ℂ) = -I := by simp [circleNegI]
  have hball : ∀ {p : ℝ × ℝ}, p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) →
      discChart 1 (p.1 + p.2 * I) ∈ ball (0 : ℂ) 1 := fun hp => by
    simpa using discChart_mem_ball 1 hp
  have hg : ∀ n (r : Circle), EqOn
      (cornerForm (r : ℂ) (diskExtension ((u n).comp (flippedShift (R n)))))
      (fun p => diskExtension (u n) (flippedPoint (R n) (discChart r (p.1 + p.2 * I))))
      (Icc (0 : ℝ) 1 ×ˢ univ) := fun n r p hp =>
    diskExtension_comp_flippedShift _ _ (norm_discChart_le (Circle.norm_coe r) (re_coord_mem hp))
  -- the magnified ends
  have hE₁ := Δ.isBoundedEnd_chart he (J := J) (u := u) (c₀ := j) (c₁ := l) hjl (σ := -1)
    (Or.inr rfl) (T := T') (Q := P 1) (A := A')
    (κ := fun n w => flippedPoint (R n) (discChart 1 w))
    (v := fun n => cornerForm ((1 : Circle) : ℂ) (diskExtension ((u n).comp (flippedShift (R n)))))
    ((hsq.magnified.mono fun n p (hp : T' < -1 * p.2) =>
      ⟨Or.inr ⟨by linarith, by linarith [hb n]⟩, Or.inr (by linarith [hb n])⟩).congr
      fun n p hp => by
        simpa using (hg n 1 hp).symm)
    (fun n p hp => by simpa using hg n 1 hp) (hP 1)
    (fun n => (hu n).isStripSolution_flipped (hdual n) (hopen (-1))
      (fun t ht => Or.inl ⟨by linarith [show T' < -1 * t from ht], by linarith [hb n], rfl⟩)
      fun t ht => by linarith [show T' < -1 * t from ht, hb n])
    (fun n p hp => by
      have ht : T' < -1 * p.2 := hp.1
      rw [hagree₃ n _ (hball hp.2) (by
        rw [discChart, one_mul]
        exact stripMap_mem_incomingEnd (re_coord_mem (hIcc hp.2))
          (by rw [im_coord]; linarith [hb n]))]
      exact (Δ.eq_path_of_mem_ends hF₃ (hIcc hp.2)).1 (by linarith) (by linarith))
    (fun n => (hen n 1).1)
  have hE₂ := Δ.isBoundedEnd_chart he (J := J) (u := u) (c₀ := l) (c₁ := o) hlo (σ := -1)
    (Or.inr rfl) (T := T') (Q := P 2) (A := A')
    (κ := fun n w => flippedPoint (R n) (discChart (-I) w))
    (v := fun n => cornerForm (circleNegI : ℂ) (diskExtension ((u n).comp (flippedShift (R n)))))
    ((hsq.corner.mono fun n p (hp : T' < -1 * p.2) => show (1 : ℝ) < -1 * p.2 by linarith).congr
      fun n p hp => by
        show diskExtension (u n) _ = _
        rw [← hcoe]
        exact (hg n circleNegI hp).symm)
    (fun n p hp => by
      show _ = diskExtension (u n) _
      rw [← hcoe]
      exact hg n circleNegI hp) (hP 2)
    (fun n => (hu n).isStripSolution_flipped_corner (hdual n) (by linarith [hb n])
      (by linarith))
    (fun n p hp => by
      have ht : T' < -1 * p.2 := hp.1
      have hre := re_coord_mem (hIcc hp.2)
      have hbd := abs_im_stripInv_negI_mul_stripMap_lt hre (by rw [im_coord]; linarith)
      have hn : discChart (-I) (p.1 + p.2 * I) ∈ ball (0 : ℂ) 1 := by
        rw [← hcoe]
        exact discChart_mem_ball circleNegI hp.2
      have hlt := mem_ball_zero_iff.1 hn
      rw [hagree₃ n _ hn ?_]
      · exact (Δ.eq_path_of_mem_ends hF₃ (hIcc hp.2)).2.1 (by linarith) (by linarith)
      have h₁ : discChart (-I) (p.1 + p.2 * I) ≠ -I := fun e => by simp [e] at hlt
      have h₂ : discChart (-I) (p.1 + p.2 * I) ≠ I := fun e => by simp [e] at hlt
      rw [← stripMap_stripInv_of_ne hlt.le h₁ h₂]
      exact stripMap_mem_incomingEnd (re_stripInv_mem hlt.le h₁ h₂)
        (lt_of_lt_of_le (abs_lt.1 hbd).2 (by linarith [hb n])))
    (fun n => (hen n circleNegI).1)
  -- the ends of the rectangles
  have hE₀ := Δ.isBoundedEnd_chart he (J := J) (u := u) (c₀ := i) (c₁ := j) hij (σ := -1)
    (Or.inr rfl) (T := T') (Q := P 0) (A := A') (κ := fun _ w => discChart 1 w)
    (v := fun n => cornerForm ((1 : Circle) : ℂ) (diskExtension (u n)))
    ((hsq.strip.mono fun n p (hp : T' < -1 * p.2) => Or.inr (Or.inl (by linarith))).congr
      fun n p hp => by simp [cornerForm])
    (fun n p hp => by simp [cornerForm]) (hP 0)
    (fun n => (hu n).isStripSolution (hopen (-1)) fun t ht => by
      have ht' : t < 0 := by linarith [show T' < -1 * t from ht]
      exact ⟨ht'.ne, by linarith [(hu n).height_nonneg], (hu n).edge_lower t ht'.le⟩)
    (fun n p hp => by
      have ht : T' < -1 * p.2 := hp.1
      rw [hagree₄ n _ (hball hp.2) (by
        rw [discChart, one_mul]
        exact I_mul_stripMap_mem_outgoingEnd_of_time (by linarith [hb n])
          (re_coord_mem (hIcc hp.2)) (by rw [im_coord]; exact le_abs.2 (Or.inr (by linarith))))]
      exact (Δ.eq_path_of_mem_ends hF₄ (hIcc hp.2)).1 (by linarith) (by linarith))
    (fun n => (hen n 1).2)
  have hE₃ := Δ.isBoundedEnd_chart he (J := J) (u := u) (c₀ := i) (c₁ := o) hio (σ := 1)
    (Or.inl rfl) (T := T') (Q := P 3) (A := A') (κ := fun _ w => discChart 1 w)
    (v := fun n => cornerForm ((1 : Circle) : ℂ) (diskExtension (u n)))
    ((hsq.strip.mono fun n p (hp : T' < 1 * p.2) =>
      Or.inr (Or.inr (by linarith [hsmall n]))).congr fun n p hp => by simp [cornerForm])
    (fun n p hp => by simp [cornerForm]) (hP 3)
    (fun n => (hu n).isStripSolution (hopen 1) fun t ht => by
      have ht' : T' < 1 * t := ht
      exact ⟨by linarith, by linarith [hsmall n], (hu n).edge_upper t (by linarith [hsmall n])⟩)
    (fun n p hp => by
      have ht : T' < 1 * p.2 := hp.1
      rw [hagree₄ n _ (hball hp.2) (by
        rw [discChart, one_mul]
        exact I_mul_stripMap_mem_outgoingEnd_of_time (by linarith [hb n])
          (re_coord_mem (hIcc hp.2)) (by rw [im_coord]; exact le_abs.2 (Or.inl (by linarith))))]
      exact (Δ.eq_path_of_mem_ends hF₄ (hIcc hp.2)).2.2 (by linarith) (by linarith))
    (fun n => (hen n 1).2)
  exact ⟨hE₁, hE₂, hE₀, hE₃⟩

include hF₃ hbig hu he hagree₃ hdual hen hPm hsq in
/-- The neck in the two coordinates. -/
theorem isBoundedNeck_flipped_middle (hjo : j ≠ o) :
    let _ : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he j o hjo).isClosedEmbedding.isEmbedding.comapMetricSpace e
    (∀ ψ : ℕ → ℕ, IsBoundedNeck (E := Fin D.d → ℂ) (torus (range ∘ D.curve o))
      (torus (range ∘ D.curve j)) e A' (fun _ => |T| + 3 + 2)
      (fun n => R (ψ n) - (|T| + 3 + 2)) Pm
      fun n => cornerForm 1 (diskExtension ((u (ψ n)).comp (flippedShift (R (ψ n)))))) ∧
    ∀ ψ : ℕ → ℕ, IsBoundedNeck (E := Fin D.d → ℂ) (torus (range ∘ D.curve o))
      (torus (range ∘ D.curve j)) e A' (fun n => |T| + 3 + 2 - R (ψ n))
      (fun _ => -(|T| + 3 + 2)) Pm
      fun n => cornerForm (circleNegI : ℂ) (diskExtension (u (ψ n))) := by
  intro inst
  set T' : ℝ := |T| + 3 with hT'def
  have hT' : 3 ≤ T' ∧ T + 3 ≤ T' ∧ -T + 3 ≤ T' :=
    ⟨by linarith [abs_nonneg T], by linarith [le_abs_self T], by linarith [neg_abs_le T]⟩
  have hb : ∀ n, 2 * T' + 4 ≤ R n := fun n => by linarith [hbig n]
  have hIcc : ∀ {p : ℝ × ℝ}, p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) →
      p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun hp => ⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩
  have hband : ∀ a b : ℝ, IsOpen (neckDomain a b) := fun a b =>
    (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)
  have hcoe : (circleNegI : ℂ) = -I := by simp [circleNegI]
  have hsol : ∀ n a b, 0 < a - 1 → b + 1 < R n →
      IsStripSolution (torus (range ∘ D.curve o)) (torus (range ∘ D.curve j))
        (fun p => J n (flippedPoint (R n) (discChart 1 (p.1 + p.2 * I)))) (neckDomain a b)
        fun p => diskExtension (u n) (flippedPoint (R n) (discChart 1 (p.1 + p.2 * I))) :=
    fun n a b ha hb' => (hu n).isStripSolution_flipped (hdual n) (hband _ _)
      (fun t ht => Or.inr ⟨by linarith [ht.1], by linarith [ht.2], rfl⟩)
      fun t ht => by linarith [ht.2]
  have hpath : ∀ n, ∀ p : ℝ × ℝ, p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) → T' - 1 < p.2 →
      p.2 < R n - T' + 1 → J n (flippedPoint (R n) (discChart 1 (p.1 + p.2 * I))) = Pm p.1 :=
    fun n p hp h1 h2 => by
      rw [hagree₃ n _ (by simpa using discChart_mem_ball 1 hp) (by
        rw [discChart, one_mul]
        exact stripMap_mem_incomingEnd (re_coord_mem (hIcc hp))
          (by rw [im_coord]; linarith))]
      exact (Δ.eq_path_of_mem_ends hF₃ (hIcc hp)).2.2 (by linarith) (by linarith)
  refine ⟨fun ψ => ?_, fun ψ => ?_⟩
  · exact Δ.isBoundedNeck_chart he (J := fun n => J (ψ n)) (u := fun n => u (ψ n))
      (c₀ := j) (c₁ := o) hjo (Q := Pm) (A := A')
      (b := fun _ => T' + 2) (c := fun n => R (ψ n) - (T' + 2))
      (fun n => by linarith [hb (ψ n)])
      (κ := fun n w => flippedPoint (R (ψ n)) (discChart 1 w))
      (v := fun n => cornerForm 1 (diskExtension ((u (ψ n)).comp (flippedShift (R (ψ n))))))
      (((hsq.magnified.comp ψ).mono fun n p hp =>
        ⟨Or.inr ⟨by linarith [hp.1], by linarith [hp.2]⟩, Or.inr (by linarith [hp.2])⟩).congr
          fun n p hp => (diskExtension_comp_flippedShift _ _
            (norm_discChart_le norm_one (re_coord_mem hp))).symm)
      (fun n p hp => diskExtension_comp_flippedShift _ _
        (norm_discChart_le norm_one (re_coord_mem hp)))
      hPm (fun n => hsol _ _ _ (by linarith) (by linarith [hb (ψ n)]))
      (fun n p hp => hpath _ p hp.2 (by linarith [hp.1.1]) (by linarith [hp.1.2]))
      (fun n => by simpa using (hen (ψ n) 1).1)
  · refine Δ.isBoundedNeck_chart he (J := fun n => J (ψ n)) (u := fun n => u (ψ n))
      (c₀ := j) (c₁ := o) hjo (Q := Pm) (A := A')
      (b := fun n => T' + 2 - R (ψ n)) (c := fun _ => -(T' + 2))
      (fun n => by linarith [hb (ψ n)]) (κ := fun _ w => discChart (-I) w)
      (v := fun n => cornerForm (circleNegI : ℂ) (diskExtension (u (ψ n))))
      ((((hsq.magnified.comp ψ).translate fun n => R (ψ n)).mono fun n p hp => by
        simp only [mem_preimage]
        exact ⟨Or.inr ⟨by simp; linarith [hp.1], by simp; linarith [hp.2]⟩,
          Or.inr (by simp; linarith [hp.2])⟩).congr fun n p hp => by
        show diskExtension (u (ψ n)) _ = cornerForm 1 _ (p + (0, R (ψ n)))
        rw [← flippedPoint_discChart_one_add _ hp, cornerForm,
          diskExtension_comp_flippedShift _ _ (norm_discChart_le norm_one (re_coord_mem
            (p := p + (0, R (ψ n))) ⟨by simpa using hp.1, mem_univ _⟩))])
      (fun n p hp => by simp [cornerForm, hcoe]) hPm (fun n => ?_) (fun n p hp => ?_)
      (fun n => (hen (ψ n) circleNegI).2)
    · have h' := (hsol (ψ n) (T' + 1) (R (ψ n) - (T' + 1)) (by linarith)
        (by linarith [hb (ψ n)])).translate_preimage (R (ψ n))
      have hset : (fun z : ℝ × ℝ => z + (0, R (ψ n))) ⁻¹'
          neckDomain (T' + 1) (R (ψ n) - (T' + 1)) =
            neckDomain (T' + 2 - R (ψ n) - 1) (-(T' + 2) + 1) := by
        ext p
        simp [neckDomain]
        constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
      rw [hset] at h'
      refine (h'.congr_strip fun p hp => ?_).congr_structure fun p hp => ?_
      · show _ = diskExtension (u (ψ n)) _
        rw [flippedPoint_discChart_one_add _ hp.2]
      · rw [flippedPoint_discChart_one_add _ (hIcc hp.2)]
    · have h' := hpath (ψ n) (p + (0, R (ψ n))) ⟨by simpa using hp.2.1, mem_univ _⟩
        (by simp; linarith [hp.1.1]) (by simp; linarith [hp.1.2])
      rw [flippedPoint_discChart_one_add _ (hIcc hp.2)] at h'
      simpa using h'

variable [FiniteDimensional ℝ W]

include hP hPm hF₃ hF₄ hsmall hbig hu he hagree₃ hagree₄ hdual hen hsq in
/-- The two limit triangles. -/
theorem exists_subseq_flipped_triangles (hh : Tendsto h atTop (𝓝 0)) (hRT : Tendsto R atTop atTop)
    (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o) (hjo : j ≠ o) :
    let _ : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
    ∃ (φ : ℕ → ℕ) (U₁ U₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (y' z' w₁ x' w₂ v' : SymmetricProductSpace D.Surface D.d), StrictMono φ ∧
      y' ∈ torus (range ∘ D.curve j) ∩ torus (range ∘ D.curve l) ∧
      z' ∈ torus (range ∘ D.curve l) ∩ torus (range ∘ D.curve o) ∧
      w₁ ∈ torus (range ∘ D.curve j) ∩ torus (range ∘ D.curve o) ∧
      x' ∈ torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve j) ∧
      w₂ ∈ torus (range ∘ D.curve j) ∩ torus (range ∘ D.curve o) ∧
      v' ∈ torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve o) ∧
      (∃ hW : IsWhitneyTriangle (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
          (torus (range ∘ D.curve o)) y' z' w₁ U₁, U₁ ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₃
          (Quot.mk _ ⟨U₁, hW⟩ : TriangleClass (torus (range ∘ D.curve j))
            (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) y' z' w₁)) ∧
      (∃ hW : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
          (torus (range ∘ D.curve o)) x' w₂ v' U₂, U₂ ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₄
          (Quot.mk _ ⟨U₂, hW⟩ : TriangleClass (torus (range ∘ D.curve i))
            (torus (range ∘ D.curve j)) (torus (range ∘ D.curve o)) x' w₂ v')) ∧
      (∀ K : Set (closedBall (0 : ℂ) 1), IsCompact K →
        Disjoint K {q | (q : ℂ) ∈ triangleVertices} →
          TendstoUniformlyOn (fun n => ⇑((u (φ n)).comp (flippedShift (R (φ n))))) U₁ atTop K) ∧
      ∀ K : Set (closedBall (0 : ℂ) 1), IsCompact K →
        Disjoint K {q | (q : ℂ) ∈ triangleVertices} →
          TendstoUniformlyOn (fun n => ⇑(u (φ n))) U₂ atTop K := by
  intro inst
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨hE₁, hE₂, hE₀, hE₃⟩ := Δ.isBoundedEnd_flipped_vertices hP hF₃ hF₄ hsmall hbig hu he
    hagree₃ hagree₄ hdual hen hsq hij hjl hlo hio
  obtain ⟨hN₁, hN₂⟩ := Δ.isBoundedNeck_flipped_middle hPm hF₃ hbig hu he hagree₃ hdual
    hen hsq hjo
  set T' : ℝ := |T| + 3 with hT'def
  have hT' : 3 ≤ T' ∧ T + 3 ≤ T' ∧ -T + 3 ≤ T' :=
    ⟨by linarith [abs_nonneg T], by linarith [le_abs_self T], by linarith [neg_abs_le T]⟩
  have hIcc : ∀ {p : ℝ × ℝ}, p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) →
      p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun hp => ⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩
  have hcoe : (circleNegI : ℂ) = -I := by simp [circleNegI]
  have hball : ∀ {p : ℝ × ℝ}, p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) →
      discChart 1 (p.1 + p.2 * I) ∈ ball (0 : ℂ) 1 := fun hp => by
    simpa using discChart_mem_ball 1 hp
  set g : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
    fun n => (u n).comp (flippedShift (R n)) with hgdef
  -- the magnified triangle
  obtain ⟨hup₁, hlow₁⟩ := Δ.exists_isBoundedPiece_cores hF₃ he (J := J)
    (A := fun n => flippedPoint (R n))
    (hsq.magnified.congr fun n p hp => (diskExtension_comp_flippedShift _ _
      (norm_discChart_le norm_one (re_coord_mem hp))).symm)
    (fun β hβ => (hRT.eventually_ge_atTop β).mono fun n hn => by
      have : (0 : ℝ) < β⁻¹ := inv_pos.2 (by linarith)
      rintro p (⟨h1, -, h3⟩ | ⟨h1, -, h3⟩)
      · exact ⟨h1.imp (fun h4 => this.trans h4) fun h4 => ⟨(this.trans h4).ne', by linarith⟩,
          Or.inr (by linarith)⟩
      · exact ⟨h1.imp (fun h4 => this.trans h4) fun h4 => ⟨(by linarith : p.2 < 0).ne,
          by linarith⟩, Or.inr (by linarith)⟩)
    (g := g)
    (fun n z => by
      rw [hgdef, ← diskExtension_comp_flippedShift (u n) (R n) (mem_closedBall_zero_iff.1 z.2),
        StripDisc.diskExtension_apply z.2])
    hjl hjo
    (fun β hβ => (hRT.eventually_ge_atTop (β + T' + 4)).mono fun n hn =>
      ⟨(hu n).isStripSolution_flipped (hdual n) (isOpen_cores β).1
        (fun t ht => Or.inr ⟨(inv_pos.2 (by linarith)).trans (ht.1.resolve_left
          (not_lt.2 (inv_nonneg.2 (by linarith)))), by linarith [ht.2.2], rfl⟩)
        (fun t ht => by linarith [ht.2.2]),
      fun p hp => hagree₃ n _ (hball hp.2) (by
        rw [discChart, one_mul]
        exact stripMap_mem_incomingEnd (re_coord_mem (hIcc hp.2))
          (by rw [im_coord]; linarith [hp.1.2.2]))⟩)
    (fun β hβ => (hRT.eventually_ge_atTop (β + T' + 4)).mono fun n hn =>
      ⟨(hu n).isStripSolution_flipped (hdual n) (isOpen_cores β).2
        (fun t ht => Or.inl ⟨(ht.1.resolve_left (not_lt.2 (inv_nonneg.2 (by linarith)))).trans
          (neg_neg_of_pos (inv_pos.2 (by linarith))), by linarith, rfl⟩)
        (fun t ht => by linarith [ht.2.2]),
      fun p hp => hagree₃ n _ (hball hp.2) (by
        rw [discChart, one_mul]
        exact stripMap_mem_incomingEnd (re_coord_mem (hIcc hp.2))
          (by rw [im_coord]; linarith [hp.1.2.2]))⟩)
  obtain ⟨φ₁, U₁, y', z', w₁, hφ₁, hy', hz', hw₁, hU₁, -, hloc₁⟩ :=
    exists_subseq_triangle_of_cores (g := g) hup₁ hlow₁
      (fun z hz => (hF₃.2.1 z ⟨ball_subset_closedBall hz, fun hv => by
        rcases hv with rfl | rfl | rfl <;> simp at hz⟩).1.2.1.1 0 (left_mem_Icc.2 zero_le_one))
      (fun φ hφ f hf => by
        simpa only [Circle.coe_one] using hE₁.exists_end hφ.tendsto_atTop fun p hp =>
          tendsto_cornerForm_of_tendsto hf 1 hp.2 ((discChart_notMem_of_time hp.2).1 fun h0 => by
            have := show T' < -1 * p.2 from hp.1
            rw [h0] at this; linarith))
      (fun φ hφ f hf => hE₂.exists_end hφ.tendsto_atTop fun p hp =>
        tendsto_cornerForm_of_tendsto hf circleNegI hp.2
          ((discChart_notMem_of_time hp.2).2
            (by linarith [show T' < -1 * p.2 from hp.1])))
      (fun φ hφ f hf => by
        obtain ⟨Cd, hCd⟩ := (hN₁ id).exists_bounds
        refine exists_end_of_tendsto_bands (hN₁ id).target (hN₁ id).path_continuous
          (fun n => (hN₁ id).solution (φ n)) (fun r hr k n => hCd r hr k (φ n))
          (fun n => (hN₁ id).energy (φ n)) (σ := 1) (Or.inl rfl) (R := T' + 3)
          (fun B => ((hRT.comp hφ.tendsto_atTop).eventually_ge_atTop (B + T' + 1)).mono
            fun n hn z h1 h2 => ?_) fun p hp hR => ?_
        · have hn' : B + T' + 1 ≤ R (φ n) := hn
          exact ⟨by linarith, by show z.2 < R (φ n) - (T' + 2) + 1; linarith⟩
        · simpa only [Circle.coe_one, id_eq] using
            tendsto_cornerForm_of_tendsto hf 1 hp ((discChart_notMem_of_time hp).1
              fun h0 => absurd (h0 ▸ hR) (by linarith [hT'.1])))
  -- the triangle of the rectangles
  have hout : ∀ β : ℝ, 0 < β → ∀ᶠ n in atTop,
      ∀ p ∈ (upperCore β ∪ lowerCore β) ∩ Icc (0 : ℝ) 1 ×ˢ univ,
        I * discChart 1 (p.1 + p.2 * I) ∈ outgoingEnd (T - R (φ₁ n)) := fun β hβ => by
    obtain ⟨M, hM, hle⟩ := exists_le_mul_of_mem_cores hβ
    have hev := (Real.tendsto_exp_atBot.comp ((tendsto_atBot_add_const_left _ T
      (tendsto_neg_atTop_atBot.comp (hRT.comp hφ₁.tendsto_atTop))).const_mul_atBot
      Real.pi_pos)).eventually_lt_const (inv_pos.2 hM)
    filter_upwards [hev] with n hn p hp
    simp only [Function.comp_apply, ← sub_eq_add_neg] at hn
    rw [discChart, one_mul]
    refine I_mul_stripMap_mem_outgoingEnd (re_coord_mem hp.2) ?_
    obtain ⟨h1, h2⟩ := hle p hp
    calc Real.exp (π * (T - R (φ₁ n))) * ‖cexp (π * I * (p.1 + p.2 * I)) + 1‖
        ≤ Real.exp (π * (T - R (φ₁ n))) * (M * ‖cexp (π * I * (p.1 + p.2 * I)) - 1‖) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ < M⁻¹ * (M * ‖cexp (π * I * (p.1 + p.2 * I)) - 1‖) := by gcongr
      _ = _ := by field_simp
  obtain ⟨hup₂, hlow₂⟩ := Δ.exists_isBoundedPiece_cores hF₄ he
    (J := fun n => J (φ₁ n)) (u := fun n => u (φ₁ n)) (A := fun _ z => z)
    ((hsq.strip.comp φ₁).congr fun n p hp => rfl)
    (fun β hβ => ((hh.comp hφ₁.tendsto_atTop).eventually_lt_const
      (inv_pos.2 (show 0 < β by linarith))).mono fun n hn => by
      have hn' : h (φ₁ n) < β⁻¹ := hn
      have : (0 : ℝ) < β⁻¹ := inv_pos.2 (by linarith)
      rintro p (⟨h1, -, -⟩ | ⟨h1, -, -⟩)
      · exact h1.imp (fun h4 => this.trans h4) fun h4 => Or.inr (by linarith)
      · exact h1.imp (fun h4 => this.trans h4) fun h4 => Or.inl (by linarith))
    (g := fun n => u (φ₁ n))
    (fun n z => by rw [StripDisc.diskExtension_apply z.2])
    hij hio
    (fun β hβ => ((hout β (by linarith)).and ((hh.comp hφ₁.tendsto_atTop).eventually_lt_const
      (inv_pos.2 (show 0 < β by linarith)))).mono fun n hn =>
      ⟨(hu (φ₁ n)).isStripSolution (isOpen_cores β).1 fun t ht => by
        have ht' := ht.1.resolve_left (not_lt.2 (inv_nonneg.2 (by linarith)))
        have hn' : h (φ₁ n) < β⁻¹ := hn.2
        have h0 := (hu (φ₁ n)).height_nonneg
        exact ⟨by linarith, by linarith, (hu (φ₁ n)).edge_upper t (by linarith)⟩,
      fun p hp => hagree₄ _ _ (hball hp.2) (hn.1 p ⟨Or.inl hp.1, hIcc hp.2⟩)⟩)
    (fun β hβ => (hout β (by linarith)).mono fun n hn =>
      ⟨(hu (φ₁ n)).isStripSolution (isOpen_cores β).2 fun t ht => by
        have ht' := ht.1.resolve_left (not_lt.2 (inv_nonneg.2 (by linarith)))
        have h0 := (hu (φ₁ n)).height_nonneg
        have : 0 < β⁻¹ := inv_pos.2 (by linarith)
        exact ⟨by linarith, by linarith, (hu (φ₁ n)).edge_lower t (by linarith)⟩,
      fun p hp => hagree₄ _ _ (hball hp.2) (hn p ⟨Or.inr hp.1, hIcc hp.2⟩)⟩)
  obtain ⟨φ₂, U₂, x', w₂, v', hφ₂, hx', hw₂, hv', hU₂, -, hloc₂⟩ :=
    exists_subseq_triangle_of_cores (g := fun n => u (φ₁ n)) hup₂ hlow₂
      (fun z hz => (hF₄.2.1 z ⟨ball_subset_closedBall hz, fun hv => by
        rcases hv with rfl | rfl | rfl <;> simp at hz⟩).1.2.1.1 0 (left_mem_Icc.2 zero_le_one))
      (fun φ hφ f hf => by
        simpa only [Circle.coe_one] using hE₀.exists_end (φ := φ₁ ∘ φ)
          (hφ₁.comp hφ).tendsto_atTop fun p hp => tendsto_cornerForm_of_tendsto hf 1 hp.2
            ((discChart_notMem_of_time hp.2).1 fun h0 => by
              have := show T' < -1 * p.2 from hp.1
              rw [h0] at this; linarith))
      (fun φ hφ f hf => by
        obtain ⟨Cd, hCd⟩ := (hN₂ φ₁).exists_bounds
        refine exists_end_of_tendsto_bands (hN₂ φ₁).target (hN₂ φ₁).path_continuous
          (fun n => (hN₂ φ₁).solution (φ n)) (fun r hr k n => hCd r hr k (φ n))
          (fun n => (hN₂ φ₁).energy (φ n)) (σ := -1) (Or.inr rfl) (R := T' + 3)
          (fun B => (((hRT.comp hφ₁.tendsto_atTop).comp hφ.tendsto_atTop).eventually_ge_atTop
            (B + T' + 1)).mono fun n hn z h1 h2 => ?_) fun p hp hR => ?_
        · have hn' : B + T' + 1 ≤ R (φ₁ (φ n)) := hn
          exact ⟨by show T' + 2 - R (φ₁ (φ n)) - 1 < z.2; linarith, by linarith⟩
        · exact tendsto_cornerForm_of_tendsto hf circleNegI hp
            ((discChart_notMem_of_time hp).2 (by linarith [hT'.1])))
      (fun φ hφ f hf => by
        simpa only [Circle.coe_one] using hE₃.exists_end (φ := φ₁ ∘ φ)
          (hφ₁.comp hφ).tendsto_atTop fun p hp => tendsto_cornerForm_of_tendsto hf 1 hp.2
            ((discChart_notMem_of_time hp.2).1 fun h0 => by
            have := show T' < 1 * p.2 from hp.1
            rw [h0] at this; linarith))
  exact ⟨φ₁ ∘ φ₂, U₁, U₂, y', z', w₁, x', w₂, v', hφ₁.comp hφ₂, hy', hz', hw₁, hx', hw₂, hv',
    hU₁, hU₂, fun K hK hd u' hu' => hφ₂.tendsto_atTop.eventually (hloc₁ K hK hd u' hu'), hloc₂⟩

end MultiAnalyticData

/-- In the neck the magnified map is the map read backwards from the time `R`. -/
theorem endPoint_flippedShift (R : ℝ) (s : Icc (0 : ℝ) 1) (t : ℝ) :
    flippedShift R (endPoint 1 1 (s, t)) = endPoint circleNegI (-1) (s, R - t) := by
  refine Subtype.ext ?_
  rw [coe_flippedShift]
  simp only [endPoint, Circle.coe_one, one_mul]
  rw [flippedPoint_stripMap R (by simp),
    show (circleNegI : ℂ) = -I by simp [circleNegI]]
  congr 2
  push_cast
  ring

/-- The magnification carries two vertices of the triangle to the middle vertices. -/
theorem flippedShift_endVertex {h R : ℝ} (hR : 0 < R)
    (hdual : 1 / Real.cosh (π * R) = Real.tanh (π * h)) :
    flippedShift R (endVertex 1 (-1) (Or.inr rfl)) = heightPoint 0 ∧
      flippedShift R (endVertex circleNegI (-1) (Or.inr rfl)) = heightPoint h := by
  obtain ⟨h1, h2⟩ := flippedPoint_vertices hR hdual
  refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
  · rw [coe_flippedShift, coe_heightPoint_zero, ← h1]
    simp [endVertex]
  · rw [coe_flippedShift, ← h2]
    simp [endVertex, circleNegI, I_mul_I]

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  (G : ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
    fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)

/-- **Rectangles of height tending to zero.**  A subsequence converges in the two parts to
triangles of the two families and breaks into five chains. -/
theorem exists_subseq_rectangle_flipped_chains (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o)
    (hio : i ≠ o) (hjo : j ≠ o) {P : Fin 4 → D.PathOn}
    (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
    {Pm : D.PathOn}
    (hPm : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Pm) {T : ℝ}
    {F₃ F₄ : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hF₃ : IsTriangleFamily (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o) Δ.marked
      Δ.nearDiagonal Δ.metric (P 1) (P 2) Pm T F₃)
    (hF₄ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o) Δ.marked
      Δ.nearDiagonal Δ.metric (P 0) Pm (P 3) T F₄)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0)) (hpos : ∀ n, 0 < h n) (hsmall : ∀ n, h n ≤ 1)
    (hbig : ∀ n, 2 * |T| + 10 ≤ 2 * dualModulus (h n / 2))
    {J : ℕ → ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hJ : ∀ n z, (h n, z) ∈ rectangleDomain → J n z = flippedFamily (h n) F₃ F₄ z)
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, IsHolomorphicRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) (h n) (J n) (diskExtension (u n)))
    {val : Fin 4 → SymmetricProductSpace D.Surface D.d}
    (hval : ∀ n m, u n (rectangleVertex (h n) m) = val m)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    {A : ℝ≥0} (hA : ∀ n, energy G (ball 0 1) (diskExtension (u n)) ≤ A)
    (hsq : HasSmallFlippedSquares e h (fun n => 2 * dualModulus (h n / 2)) u) :
    let _ : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
    ∃ (φ : ℕ → ℕ) (U₁ U₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (y' z' w₁ x' w₂ v' : SymmetricProductSpace D.Surface D.d) (A' a : ℝ)
      (C₁ C₂ C₃ C₄ C₅ : ℕ → ℝ) (d : ℕ → ℝ), StrictMono φ ∧ 0 < a ∧
      y' ∈ torus (range ∘ D.curve j) ∩ torus (range ∘ D.curve l) ∧
      z' ∈ torus (range ∘ D.curve l) ∩ torus (range ∘ D.curve o) ∧
      w₁ ∈ torus (range ∘ D.curve j) ∩ torus (range ∘ D.curve o) ∧
      x' ∈ torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve j) ∧
      w₂ ∈ torus (range ∘ D.curve j) ∩ torus (range ∘ D.curve o) ∧
      v' ∈ torus (range ∘ D.curve i) ∩ torus (range ∘ D.curve o) ∧
      (∃ hW : IsWhitneyTriangle (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
          (torus (range ∘ D.curve o)) y' z' w₁ U₁, U₁ ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₃
          (Quot.mk _ ⟨U₁, hW⟩ : TriangleClass (torus (range ∘ D.curve j))
            (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) y' z' w₁)) ∧
      (∃ hW : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
          (torus (range ∘ D.curve o)) x' w₂ v' U₂, U₂ ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₄
          (Quot.mk _ ⟨U₂, hW⟩ : TriangleClass (torus (range ∘ D.curve i))
            (torus (range ∘ D.curve j)) (torus (range ∘ D.curve o)) x' w₂ v')) ∧
      (∀ K : Set (closedBall (0 : ℂ) 1), IsCompact K →
        Disjoint K {q | (q : ℂ) ∈ triangleVertices} →
          TendstoUniformlyOn (fun n => ⇑((u (φ n)).comp
            (flippedShift (2 * dualModulus (h (φ n) / 2))))) U₁ atTop K) ∧
      (∀ K : Set (closedBall (0 : ℂ) 1), IsCompact K →
        Disjoint K {q | (q : ℂ) ∈ triangleVertices} →
          TendstoUniformlyOn (fun n => ⇑(u (φ n))) U₂ atTop K) ∧
      Tendsto d atTop atTop ∧
      Tendsto (fun n => 2 * dualModulus (h (φ n) / 2) - d n) atTop atTop ∧
      (∀ δ > 0, ∃ L, ∀ᶠ n in atTop,
        ∀ t ∈ Icc (d n) (2 * dualModulus (h (φ n) / 2) - L),
        dist (endSlice 1 1 ((u (φ n)).comp (flippedShift (2 * dualModulus (h (φ n) / 2)))) t)
          (ContinuousMap.const _ w₂) ≤ δ) ∧
      Chain (IsEndLine (torus (range ∘ D.curve l)) (torus (range ∘ D.curve j)) e (P 1) A' C₁ (-1))
        (fun n => endSlice 1 (-1) ((u (φ n)).comp (flippedShift (2 * dualModulus (h (φ n) / 2)))))
        (fun _ => a) (ContinuousMap.const _ y') (ContinuousMap.const _ (val 1)) ∧
      Chain (IsEndLine (torus (range ∘ D.curve o)) (torus (range ∘ D.curve l)) e (P 2) A' C₂ (-1))
        (fun n => endSlice circleNegI (-1)
          ((u (φ n)).comp (flippedShift (2 * dualModulus (h (φ n) / 2)))))
        (fun _ => a) (ContinuousMap.const _ z') (ContinuousMap.const _ (val 2)) ∧
      Chain (IsEndLine (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i)) e (P 0) A' C₃ (-1))
        (fun n => endSlice 1 (-1) (u (φ n))) (fun _ => a)
        (ContinuousMap.const _ x') (ContinuousMap.const _ (val 0)) ∧
      Chain (IsEndLine (torus (range ∘ D.curve o)) (torus (range ∘ D.curve i)) e (P 3) A' C₄ 1)
        (fun n => endSlice 1 1 (u (φ n))) (fun _ => a)
        (ContinuousMap.const _ v') (ContinuousMap.const _ (val 3)) ∧
      Chain (IsEndLine (torus (range ∘ D.curve o)) (torus (range ∘ D.curve j)) e Pm A' C₅ 1)
        (fun n t => endSlice 1 1 ((u (φ n)).comp (flippedShift (2 * dualModulus (h (φ n) / 2))))
          (min t (d n))) (fun _ => a)
        (ContinuousMap.const _ w₁) (ContinuousMap.const _ w₂) := by
  intro inst
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  set R : ℕ → ℝ := fun n => 2 * dualModulus (h n / 2) with hRdef
  have hRT : Tendsto R atTop atTop :=
    tendsto_two_mul_dualModulus.comp (tendsto_nhdsWithin_iff.2 ⟨hh, Eventually.of_forall hpos⟩)
  obtain ⟨-, A', -, -, hagree₃, hagree₄, hdual, hen⟩ :=
    Δ.exists_flipped_estimates G hP hPm hF₃ hF₄ hpos (R := R) hbig hu he hij (fun _ => rfl) hJ hA
  obtain ⟨φ, U₁, U₂, y', z', w₁, x', w₂, v', hφ, hy', hz', hw₁, hx', hw₂, hv', hU₁, hU₂, hloc₁,
      hloc₂⟩ := Δ.exists_subseq_flipped_triangles hP hPm hF₃ hF₄ hsmall hbig hu he
    hagree₃ hagree₄ hdual hen hsq hh hRT hij hjl hlo hio hjo
  obtain ⟨hE₁, hE₂, hE₀, hE₃⟩ := Δ.isBoundedEnd_flipped_vertices hP hF₃ hF₄ hsmall hbig hu he
    hagree₃ hagree₄ hdual hen hsq hij hjl hlo hio
  obtain ⟨hN₁, -⟩ := Δ.isBoundedNeck_flipped_middle hPm hF₃ hbig hu he hagree₃ hdual
    hen hsq hjo
  set T' : ℝ := |T| + 3 with hT'def
  have hT' : 3 ≤ T' := by linarith [abs_nonneg T]
  set g : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
    fun n => (u n).comp (flippedShift (R n)) with hgdef
  -- the chains at the vertices
  set a : ℝ := T' + 2 with hadef
  have ha : 0 < a := by linarith
  obtain ⟨C₁, ε₁, κ₁, hI₁⟩ := hE₁.exists_input (le_refl a)
    (γ := fun n => endSlice 1 (-1) (g n)) (fun n t q => endSlice_apply 1 (-1) (g n) t q)
    fun n => continuous_endSlice _ _ _
  obtain ⟨C₂, ε₂, κ₂, hI₂⟩ := hE₂.exists_input (le_refl a)
    (γ := fun n => endSlice circleNegI (-1) (g n))
    (fun n t q => endSlice_apply circleNegI (-1) (g n) t q)
    fun n => continuous_endSlice _ _ _
  obtain ⟨C₃, ε₃, κ₃, hI₃⟩ := hE₀.exists_input (le_refl a)
    (γ := fun n => endSlice 1 (-1) (u n)) (fun n t q => endSlice_apply 1 (-1) (u n) t q)
    fun n => continuous_endSlice _ _ _
  obtain ⟨C₄, ε₄, κ₄, hI₄⟩ := hE₃.exists_input (le_refl a)
    (γ := fun n => endSlice 1 1 (u n)) (fun n t q => endSlice_apply 1 1 (u n) t q)
    fun n => continuous_endSlice _ _ _
  obtain ⟨hW₁, hU₁mem⟩ := hU₁
  obtain ⟨hW₂, hU₂mem⟩ := hU₂
  have hy : U₁ (endVertex 1 (-1) (Or.inr rfl)) = y' := hW₁.1 _ (by simp [endVertex])
  have hz : U₁ (endVertex circleNegI (-1) (Or.inr rfl)) = z' :=
    hW₁.2.1 _ (by simp [endVertex, circleNegI])
  have hw1 : U₁ (endVertex 1 1 (Or.inl rfl)) = w₁ := hW₁.2.2.1 _ (by simp [endVertex])
  have hx : U₂ (endVertex 1 (-1) (Or.inr rfl)) = x' := hW₂.1 _ (by simp [endVertex])
  have hw2 : U₂ (endVertex circleNegI (-1) (Or.inr rfl)) = w₂ :=
    hW₂.2.1 _ (by simp [endVertex, circleNegI])
  have hv : U₂ (endVertex 1 1 (Or.inl rfl)) = v' := hW₂.2.2.1 _ (by simp [endVertex])
  have hRpos : ∀ n, 0 < R n := fun n => by
    linarith [abs_nonneg T, show 2 * |T| + 10 ≤ R n from hbig n]
  have hvert := fun n => flippedShift_endVertex (hRpos n) (hdual n)
  have hsub : ∀ {F : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
      {U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {ψ : ℕ → ℕ},
      StrictMono ψ → (∀ K : Set (closedBall (0 : ℂ) 1), IsCompact K →
        Disjoint K {q | (q : ℂ) ∈ triangleVertices} →
          TendstoUniformlyOn (fun n => ⇑(F n)) U atTop K) →
      ∀ K : Set (closedBall (0 : ℂ) 1), IsCompact K →
        Disjoint K {q | (q : ℂ) ∈ triangleVertices} →
          TendstoUniformlyOn (fun n => ⇑(F (ψ n))) U atTop K :=
    fun hψ hl K hK hd u' hu' => hψ.tendsto_atTop.eventually (hl K hK hd u' hu')
  obtain ⟨ψ₁, hψ₁, hc₁⟩ := exists_subseq_chain (f := fun n => g (φ n)) hloc₁
    (Or.inl Circle.coe_one) (Or.inr rfl) (G := ContinuousMap.const _ ''
      (torus (range ∘ D.curve l) ∩ torus (range ∘ D.curve j)))
    (mem_image_of_mem _ (by rw [hy]; exact ⟨hy'.2, hy'.1⟩)) (v := val 1)
    (fun n => by rw [hgdef, ContinuousMap.comp_apply, (hvert _).1, ← hval (φ n) 1]; rfl)
    ha (hI₁.comp hφ) (fun n => hE₁.endEnergy_le (φ n) a)
  set φa := φ ∘ ψ₁ with hφadef
  have hφa : StrictMono φa := hφ.comp hψ₁
  obtain ⟨ψ₂, hψ₂, hc₂⟩ := exists_subseq_chain (f := fun n => g (φa n))
    (hsub (F := fun n => g (φ n)) (ψ := ψ₁) hψ₁ hloc₁) (Or.inr (by simp [circleNegI]))
    (Or.inr rfl) (G := ContinuousMap.const _ ''
      (torus (range ∘ D.curve o) ∩ torus (range ∘ D.curve l)))
    (mem_image_of_mem _ (by rw [hz]; exact ⟨hz'.2, hz'.1⟩)) (v := val 2)
    (fun n => by rw [hgdef, ContinuousMap.comp_apply, (hvert _).2, ← hval (φa n) 2]; rfl)
    ha (hI₂.comp hφa) (fun n => hE₂.endEnergy_le (φa n) a)
  set φb := φa ∘ ψ₂ with hφbdef
  have hφb : StrictMono φb := hφa.comp hψ₂
  obtain ⟨ψ₃, hψ₃, hc₃⟩ := exists_subseq_chain (f := fun n => u (φb n))
    (hsub (F := fun n => u (φ n)) (ψ := ψ₁ ∘ ψ₂) (hψ₁.comp hψ₂) hloc₂) (Or.inl Circle.coe_one)
    (Or.inr rfl) (G := ContinuousMap.const _ ''
      (torus (range ∘ D.curve j) ∩ torus (range ∘ D.curve i)))
    (mem_image_of_mem _ (by rw [hx]; exact ⟨hx'.2, hx'.1⟩)) (v := val 0)
    (fun n => by rw [← hval (φb n) 0]; rfl)
    ha (hI₃.comp hφb) (fun n => hE₀.endEnergy_le (φb n) a)
  set φc := φb ∘ ψ₃ with hφcdef
  have hφc : StrictMono φc := hφb.comp hψ₃
  obtain ⟨ψ₄, hψ₄, hc₄⟩ := exists_subseq_chain (f := fun n => u (φc n))
    (hsub (F := fun n => u (φ n)) (ψ := ψ₁ ∘ ψ₂ ∘ ψ₃) (hψ₁.comp (hψ₂.comp hψ₃)) hloc₂)
    (Or.inl Circle.coe_one) (Or.inl rfl) (G := ContinuousMap.const _ ''
      (torus (range ∘ D.curve o) ∩ torus (range ∘ D.curve i)))
    (mem_image_of_mem _ (by rw [hv]; exact ⟨hv'.2, hv'.1⟩)) (v := val 3)
    (fun n => by rw [← hval (φc n) 3]; rfl)
    ha (hI₄.comp hφc) (fun n => hE₃.endEnergy_le (φc n) a)
  set φd := φc ∘ ψ₄ with hφddef
  have hφd : StrictMono φd := hφc.comp hψ₄
  -- the neck
  obtain ⟨C₅, ε₅, κ₅, hI₅⟩ := (hN₁ φd).exists_input
    (γ := fun n => endSlice 1 1 (g (φd n)))
    (fun n t q => by simpa [hgdef] using endSlice_apply 1 1 (g (φd n)) t q)
    fun n => continuous_endSlice _ _ _
  obtain ⟨ψ₅, d, hψ₅, hd, hd', hnear, hc₅⟩ := exists_subseq_two_sided_neck
    (h := fun n => R (φd n)) (f := fun n => g (φd n)) (g := fun n => u (φd n))
    (U₁ := U₁) (U₂ := U₂) (hRT.comp hφd.tendsto_atTop)
    (hsub (F := fun n => g (φ n)) (ψ := ψ₁ ∘ ψ₂ ∘ ψ₃ ∘ ψ₄)
      (hψ₁.comp (hψ₂.comp (hψ₃.comp hψ₄))) hloc₁)
    (hsub (F := fun n => u (φ n)) (ψ := ψ₁ ∘ ψ₂ ∘ ψ₃ ∘ ψ₄)
      (hψ₁.comp (hψ₂.comp (hψ₃.comp hψ₄))) hloc₂)
    (r := circleNegI) (Or.inr (by simp [circleNegI]))
    (fun n t => ContinuousMap.ext fun s => by
      show u (φd n) (endPoint circleNegI (-1) (s, t)) = g (φd n) (endPoint 1 1 (s, R (φd n) - t))
      rw [hgdef, ContinuousMap.comp_apply, endPoint_flippedShift, sub_sub_cancel])
    (G := torus (range ∘ D.curve o) ∩ torus (range ∘ D.curve j))
    (by rw [hw1]; exact ⟨hw₁.2, hw₁.1⟩) (by rw [hw2]; exact ⟨hw₂.2, hw₂.1⟩) ha hI₅
    fun n => (hN₁ φd).endEnergy_le n a
  rw [hw1, hw2] at hc₅
  rw [hw2] at hnear
  rw [hy] at hc₁
  rw [hz] at hc₂
  rw [hx] at hc₃
  rw [hv] at hc₄
  exact ⟨φd ∘ ψ₅, U₁, U₂, y', z', w₁, x', w₂, v', A', a, C₁, C₂, C₃, C₄, C₅, d,
    hφd.comp hψ₅, ha, hy', hz', hw₁, hx', hw₂, hv', ⟨hW₁, hU₁mem⟩, ⟨hW₂, hU₂mem⟩,
    hsub (F := fun n => g (φ n)) (ψ := ψ₁ ∘ ψ₂ ∘ ψ₃ ∘ ψ₄ ∘ ψ₅)
      (hψ₁.comp (hψ₂.comp (hψ₃.comp (hψ₄.comp hψ₅)))) hloc₁,
    hsub (F := fun n => u (φ n)) (ψ := ψ₁ ∘ ψ₂ ∘ ψ₃ ∘ ψ₄ ∘ ψ₅)
      (hψ₁.comp (hψ₂.comp (hψ₃.comp (hψ₄.comp hψ₅)))) hloc₂,
    hd, hd', hnear, hc₁.comp (hψ₂.comp (hψ₃.comp (hψ₄.comp hψ₅))),
    hc₂.comp (hψ₃.comp (hψ₄.comp hψ₅)), hc₃.comp (hψ₄.comp hψ₅), hc₄.comp hψ₅, hc₅⟩

/-- Rectangles of height tending to zero that do not wind about the basepoints carry little
energy on small squares of the three charts. -/
theorem hasSmallFlippedSquares_of_flipped (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o)
    (hio : i ≠ o) (hjo : j ≠ o) {P : Fin 4 → D.PathOn}
    (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
    {Pm : D.PathOn}
    (hPm : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Pm) {T : ℝ}
    {F₃ F₄ : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hF₃ : IsTriangleFamily (range ∘ D.curve j) (range ∘ D.curve l) (range ∘ D.curve o) Δ.marked
      Δ.nearDiagonal Δ.metric (P 1) (P 2) Pm T F₃)
    (hF₄ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve o) Δ.marked
      Δ.nearDiagonal Δ.metric (P 0) Pm (P 3) T F₄)
    {h : ℕ → ℝ} (hpos : ∀ n, 0 < h n)
    (hbig : ∀ n, 2 * |T| + 10 ≤ 2 * dualModulus (h n / 2))
    {J : ℕ → ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hJ : ∀ n z, (h n, z) ∈ rectangleDomain → J n z = flippedFamily (h n) F₃ F₄ z)
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, IsHolomorphicRectangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) (h n) (J n) (diskExtension (u n)))
    (hw : ∀ n m, HasDiscWinding SymmetricProductSpace.mk (D.w m) (diskExtension (u n)) 0)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    {A : ℝ≥0} (hA : ∀ n, energy G (ball 0 1) (diskExtension (u n)) ≤ A) :
    HasSmallFlippedSquares e h (fun n => 2 * dualModulus (h n / 2)) u := by
  obtain ⟨C, -, hC, htame, -, -, hdual, -⟩ := Δ.exists_flipped_estimates G hP hPm hF₃ hF₄ hpos
    (R := fun n => 2 * dualModulus (h n / 2)) hbig hu he hij (fun _ => rfl) hJ hA
  exact Δ.hasSmallFlippedSquares_of_winding G hu hw hC htame he hij hjl hlo hio hjo hpos
    (fun n => by linarith [hbig n, abs_nonneg T]) hdual

end MultiAnalyticData

end FloerAnalysis
