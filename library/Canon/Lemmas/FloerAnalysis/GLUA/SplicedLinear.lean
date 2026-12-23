/-
Uniform invertibility of the spliced linearised operator.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.CutCommutator
import Canon.Lemmas.FloerAnalysis.GLUA.PointwiseOperator
import Canon.Lemmas.FloerAnalysis.GLUB.AugmentedOperator

/-!
# The spliced linearised operator

Finitely many quasilinear equations, moved into place along a gluing parameter, agree with the
spliced one on the supports of cut-offs of slope tending to zero, and their linearisations at the
pieces, completed by functionals, are invertible with a common bound.  When the spliced section
approaches the pieces there, in the values uniformly and in the derivative in the second variable
in `L^p`, the spliced linearisation completed by all the functionals is invertible for late
parameters, with a bound that does not depend on the parameter.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

noncomputable section

namespace FloerAnalysis.GLUA

open GLUB

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  {κ : Type*} [Fintype κ] {F : κ → Type*} [∀ k, NormedAddCommGroup (F k)]
  [∀ k, NormedSpace ℝ (F k)] [∀ k, CompleteSpace (F k)]

omit [Fact (1 ≤ p)] [CompleteSpace V] in
/-- Multiplication by a scalar cut-off with values in `[-1, 1]` is a bounded field. -/
theorem isBoundedField_cutoff {χ : Ω → ℝ} (hm : AEStronglyMeasurable χ μ)
    (hχ : ∀ᵐ ω ∂μ, |χ ω| ≤ 1) :
    IsBoundedField μ fun ω => χ ω • ContinuousLinearMap.id ℝ V := by
  refine ⟨hm.smul_const (ContinuousLinearMap.id ℝ V), 1, hχ.mono fun ω hω => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  simp only [smul_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hω (norm_nonneg v)

/-- Multiplication of `L^p` sections by a cut-off with values in `[-1, 1]`. -/
abbrev cutoffOperator {χ : Ω → ℝ} (hm : AEStronglyMeasurable χ μ)
    (hχ : ∀ᵐ ω ∂μ, |χ ω| ≤ 1) : Lp V p μ →L[ℝ] Lp V p μ :=
  pointwiseOperator _ (isBoundedField_cutoff hm hχ)

/-- Uniform invertibility of a spliced linearisation for given cut-offs, in one frame: `cut k` and
`res k` are the cut-offs by `χ k` and by the partition `φ k` on sections, `η` bounds their slopes,
`ε` and `e k` the distance of the spliced section to the pieces where `χ k` does not vanish. -/
theorem exists_inverse_spliced (J : Jets μ p V W) (c : GLUB.Coefficients μ p V) {ξ : W}
    (h : c.InBall J ξ) (c' : κ → GLUB.Coefficients μ p V) {ξ' : κ → W}
    (h' : ∀ k, (c' k).InBall J (ξ' k)) (hr : ∀ k, (c' k).radius = c.radius)
    (L : ∀ k, W →L[ℝ] F k) (a : ∀ k, W ≃L[ℝ] Lp V p μ × F k)
    (ha : ∀ k w, a k w = ((c' k).deriv J (h' k) w, L k w))
    {χ χ' φ φ' : κ → Ω → ℝ} (hχm : ∀ k, AEStronglyMeasurable (χ k) μ)
    (hφm : ∀ k, AEStronglyMeasurable (φ k) μ) {η : ℝ} (hη : 0 ≤ η)
    (hχ : ∀ k, ∀ᵐ ω ∂μ, |χ k ω| ≤ 1 ∧ |χ' k ω| ≤ η)
    (hφ : ∀ k, ∀ᵐ ω ∂μ, |φ k ω| ≤ 1 ∧ |φ' k ω| ≤ η ∧ χ k ω * φ k ω = φ k ω)
    (hsum : ∀ᵐ ω ∂μ, ∑ k, φ k ω = 1)
    (cut res : κ → W →L[ℝ] W)
    (hcut : ∀ k x, ∀ᵐ ω ∂μ, J.val (cut k x) ω = χ k ω • J.val x ω ∧
      J.ds (cut k x) ω = χ k ω • J.ds x ω ∧
      J.dt (cut k x) ω = χ k ω • J.dt x ω + χ' k ω • J.val x ω)
    (hres : ∀ k x, ∀ᵐ ω ∂μ, J.val (res k x) ω = φ k ω • J.val x ω ∧
      J.ds (res k x) ω = φ k ω • J.ds x ω ∧
      J.dt (res k x) ω = φ k ω • J.dt x ω + φ' k ω • J.val x ω)
    (hW : ∀ w, ∑ k, cut k (res k w) = w)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hagree : ∀ k, ∀ᵐ ω ∂μ, χ k ω ≠ 0 → c.a ω = (c' k).a ω ∧ c.Da ω = (c' k).Da ω ∧
      c.Db ω = (c' k).Db ω ∧ ‖J.val ξ ω - J.val (ξ' k) ω‖ ≤ ε)
    {e : κ → Lp V p μ}
    (he : ∀ k, ∀ᵐ ω ∂μ, χ k ω ≠ 0 → ‖J.dt ξ ω - J.dt (ξ' k) ω‖ ≤ ‖e k ω‖)
    (hLcut : ∀ k x, L k (cut k x) = L k x) (hLne : ∀ j k x, j ≠ k → L k (cut j x) = 0)
    (hLres : ∀ k w, L k (res k w) = L k w)
    {C M B A δ : ℝ} (hC : 1 ≤ C) (hM : 0 ≤ M) (hcutC : ∀ k, ‖cut k‖ ≤ C)
    (haM : ∀ k, ‖((a k).symm : Lp V p μ × F k →L[ℝ] W)‖ ≤ M)
    (hB : c.bound ≤ B) (hB' : ∀ k, (c' k).bound ≤ B)
    (hA : ‖J.dt ξ‖ ≤ A) (hA' : ∀ k, ‖J.dt (ξ' k)‖ ≤ A) (hδ : ∀ k, ‖e k‖ ≤ δ) (hδ₀ : 0 ≤ δ)
    (hsmall : Fintype.card κ * C * M * (B * (η * ‖J.val‖ + (ε * ‖J.dt‖ + ε * J.supConst * A +
      ε * ‖J.val‖ + J.supConst * δ))) ≤ 1 / 2) :
    ∃ E : W ≃L[ℝ] Lp V p μ × (∀ k, F k), (∀ w, E w = (c.deriv J h w, fun k => L k w)) ∧
      ‖(E.symm : Lp V p μ × (∀ k, F k) →L[ℝ] W)‖ ≤ 2 * Fintype.card κ * C * C * M := by
  have hS := J.supConst_nonneg
  have hB₀ : 0 ≤ B := c.bound_nonneg.trans hB
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans hA
  have hχ1 : ∀ k, ∀ᵐ ω ∂μ, |χ k ω| ≤ 1 := fun k => (hχ k).mono fun _ h => h.1
  have hφ1 : ∀ k, ∀ᵐ ω ∂μ, |φ k ω| ≤ 1 := fun k => (hφ k).mono fun _ h => h.1
  have happ : ∀ {ψ : Ω → ℝ} (hm : AEStronglyMeasurable ψ μ) (hψ : ∀ᵐ ω ∂μ, |ψ ω| ≤ 1)
      (f : Lp V p μ), cutoffOperator hm hψ f =ᵐ[μ] fun ω => ψ ω • f ω := fun hm hψ f =>
    (coeFn_pointwiseOperator _ (isBoundedField_cutoff hm hψ) f).mono fun ω hω => by simp [hω]
  refine exists_inverse_of_augmented_patching (X := fun _ : κ => W) (Z := fun _ : κ => Lp V p μ)
    (c.deriv J h) L (fun k => (c' k).deriv J (h' k)) L a ha cut res
    (fun k => cutoffOperator (hχm k) (hχ1 k)) (fun k => cutoffOperator (hφm k) (hφ1 k))
    hC hM (by positivity) hW ?_ haM hcutC
    (fun k => (norm_pointwiseOperator_le _ _ zero_le_one ((hφ1 k).mono fun ω hω => ?_)).trans hC)
    ?_ ?_ hLcut hLne hLres hsmall
  · intro y
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_finsetSum Finset.univ fun k => cutoffOperator (hχm k) (hχ1 k)
        (cutoffOperator (hφm k) (hφ1 k) y),
      ae_all_iff.2 fun k => happ (hχm k) (hχ1 k) (cutoffOperator (hφm k) (hφ1 k) y),
      ae_all_iff.2 fun k => happ (hφm k) (hφ1 k) y, hsum, ae_all_iff.2 hφ] with ω h₁ h₂ h₃ h₄ h₅
    rw [h₁, Finset.sum_apply]
    calc ∑ k, cutoffOperator (hχm k) (hχ1 k) (cutoffOperator (hφm k) (hφ1 k) y) ω
        = ∑ k, φ k ω • y ω := Finset.sum_congr rfl fun k _ => by
          rw [h₂, h₃, smul_smul, (h₅ k).2.2]
      _ = y ω := by rw [← Finset.sum_smul, h₄, one_smul]
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    simp only [smul_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hω (norm_nonneg v)
  · intro k x
    have hg : cutoffOperator (hχm k) (hχ1 k) ((c' k).deriv J (h' k) x) =ᵐ[μ]
        fun ω => χ k ω • (c' k).derivFun J (ξ' k) x ω := by
      filter_upwards [happ (hχm k) (hχ1 k) ((c' k).deriv J (h' k) x),
        (c' k).coeFn_deriv J (h' k) x] with ω h₁ h₂
      rw [h₁, h₂]
    refine (norm_deriv_cut_sub_le J c (c' k) h (h' k) (hr k).le (hχm k) hη hε (hχ k) (hcut k x)
      (hagree k) (he k) hg).trans ?_
    gcongr
    exact hδ k
  · intro k w
    have hg : cutoffOperator (hφm k) (hφ1 k) (c.deriv J h w) =ᵐ[μ]
        fun ω => φ k ω • c.derivFun J ξ w ω := by
      filter_upwards [happ (hφm k) (hφ1 k) (c.deriv J h w), c.coeFn_deriv J h w] with ω h₁ h₂
      rw [h₁, h₂]
    have hne : ∀ᵐ ω ∂μ, φ k ω ≠ 0 → χ k ω ≠ 0 := (hφ k).mono fun ω hω h0 hc => h0 <| by
      simpa [hc] using hω.2.2.symm
    rw [norm_sub_rev]
    refine (norm_deriv_cut_sub_le J (c' k) c (h' k) h (hr k).ge (hφm k) hη hε
      ((hφ k).mono fun _ h => ⟨h.1, h.2.1⟩) (hres k w)
      (((hagree k).and hne).mono fun ω hω h0 => ?_)
      (((he k).and hne).mono fun ω hω h0 => by rw [norm_sub_rev]; exact hω.1 (hω.2 h0))
      hg).trans ?_
    · obtain ⟨q₁, q₂, q₃, q₄⟩ := hω.1 (hω.2 h0)
      exact ⟨q₁.symm, q₂.symm, q₃.symm, by rwa [norm_sub_rev]⟩
    · gcongr
      · exact hB' k
      · exact hA' k
      · exact hδ k

/-- For late parameters the spliced linearisation, completed by the functionals of the pieces, is
invertible with one bound: the slopes `η`, the uniform distances `ε` and the `L^p` distances `e`
to the pieces on the supports of the cut-offs tend to zero. -/
theorem eventually_exists_inverse_spliced {ι : Type*} {l : Filter ι} (J : Jets μ p V W)
    (c : ι → GLUB.Coefficients μ p V) (ξ : ι → W) (c' : ι → κ → GLUB.Coefficients μ p V)
    (ξ' : ι → κ → W) (L : ι → ∀ k, W →L[ℝ] F k) {χ χ' φ φ' : ι → κ → Ω → ℝ}
    (hm : ∀ i k, AEStronglyMeasurable (χ i k) μ ∧ AEStronglyMeasurable (φ i k) μ)
    {η ε : ι → ℝ} (hη : Tendsto η l (𝓝 0)) (hε : Tendsto ε l (𝓝 0))
    (hcutoff : ∀ᶠ i in l, 0 ≤ η i ∧ 0 ≤ ε i ∧ (∀ᵐ ω ∂μ, ∑ k, φ i k ω = 1) ∧
      ∀ k, (∀ᵐ ω ∂μ, |χ i k ω| ≤ 1 ∧ |χ' i k ω| ≤ η i) ∧
        ∀ᵐ ω ∂μ, |φ i k ω| ≤ 1 ∧ |φ' i k ω| ≤ η i ∧ χ i k ω * φ i k ω = φ i k ω)
    (cut res : ι → κ → W →L[ℝ] W)
    (hjets : ∀ᶠ i in l, ∀ k x, (∀ᵐ ω ∂μ, J.val (cut i k x) ω = χ i k ω • J.val x ω ∧
        J.ds (cut i k x) ω = χ i k ω • J.ds x ω ∧
        J.dt (cut i k x) ω = χ i k ω • J.dt x ω + χ' i k ω • J.val x ω) ∧
      ∀ᵐ ω ∂μ, J.val (res i k x) ω = φ i k ω • J.val x ω ∧
        J.ds (res i k x) ω = φ i k ω • J.ds x ω ∧
        J.dt (res i k x) ω = φ i k ω • J.dt x ω + φ' i k ω • J.val x ω)
    (hW : ∀ᶠ i in l, ∀ w, ∑ k, cut i k (res i k w) = w)
    (hagree : ∀ᶠ i in l, ∀ k, (c' i k).radius = (c i).radius ∧ ∀ᵐ ω ∂μ, χ i k ω ≠ 0 →
      (c i).a ω = (c' i k).a ω ∧ (c i).Da ω = (c' i k).Da ω ∧ (c i).Db ω = (c' i k).Db ω ∧
        ‖J.val (ξ i) ω - J.val (ξ' i k) ω‖ ≤ ε i)
    {e : ι → κ → Lp V p μ} (he₀ : ∀ k, Tendsto (fun i => e i k) l (𝓝 0))
    (he : ∀ᶠ i in l, ∀ k, ∀ᵐ ω ∂μ, χ i k ω ≠ 0 →
      ‖J.dt (ξ i) ω - J.dt (ξ' i k) ω‖ ≤ ‖e i k ω‖)
    (hL : ∀ᶠ i in l, ∀ k x, L i k (cut i k x) = L i k x ∧ L i k (res i k x) = L i k x ∧
      ∀ j, j ≠ k → L i k (cut i j x) = 0)
    {C M B A : ℝ} (hbd : ∀ᶠ i in l, (c i).bound ≤ B ∧ ‖J.dt (ξ i)‖ ≤ A ∧
      ∀ k, (c' i k).bound ≤ B ∧ ‖J.dt (ξ' i k)‖ ≤ A ∧ ‖cut i k‖ ≤ C)
    (hball : ∀ᶠ i in l, (c i).InBall J (ξ i))
    (hpieces : ∀ᶠ i in l, ∀ k, ∃ (h : (c' i k).InBall J (ξ' i k))
      (a : W ≃L[ℝ] Lp V p μ × F k), (∀ w, a w = ((c' i k).deriv J h w, L i k w)) ∧
        ‖(a.symm : Lp V p μ × F k →L[ℝ] W)‖ ≤ M) :
    ∀ᶠ i in l, ∃ (h : (c i).InBall J (ξ i)) (E : W ≃L[ℝ] Lp V p μ × (∀ k, F k)),
      (∀ w, E w = ((c i).deriv J h w, fun k => L i k w)) ∧
        ‖(E.symm : Lp V p μ × (∀ k, F k) →L[ℝ] W)‖ ≤
          2 * Fintype.card κ * max C 1 * max C 1 * max M 0 := by
  have hδ : Tendsto (fun i => ∑ k, ‖e i k‖) l (𝓝 0) := by
    simpa using tendsto_finsetSum (s := Finset.univ) (fun k _ => (he₀ k).norm)
  have hlim : Tendsto (fun i => Fintype.card κ * max C 1 * max M 0 * (B * (η i * ‖J.val‖ +
      (ε i * ‖J.dt‖ + ε i * J.supConst * A + ε i * ‖J.val‖ + J.supConst * ∑ k, ‖e i k‖))))
      l (𝓝 0) := by
    have := ((((hη.mul_const ‖J.val‖).add ((((hε.mul_const ‖J.dt‖).add
      ((hε.mul_const J.supConst).mul_const A)).add (hε.mul_const ‖J.val‖)).add
        (hδ.const_mul J.supConst))).const_mul B).const_mul
          ((Fintype.card κ : ℝ) * max C 1 * max M 0))
    simpa using this
  filter_upwards [hcutoff, hjets, hW, hagree, he, hL, hbd, hball, hpieces,
    hlim.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)]
    with i hcu hj hWi hag hei hLi hb hin hp hsm
  obtain ⟨hη₀, hε₀, hs, hk⟩ := hcu
  choose h' a ha haM using hp
  refine ⟨hin, exists_inverse_spliced J (c i) hin (c' i) h' (fun k => (hag k).1) (L i) a ha
    (fun k => (hm i k).1) (fun k => (hm i k).2) hη₀ (fun k => (hk k).1) (fun k => (hk k).2) hs
    (cut i) (res i) (fun k x => (hj k x).1) (fun k x => (hj k x).2) hWi hε₀
    (fun k => (hag k).2) hei (fun k x => (hLi k x).1) (fun j k x hjk => (hLi k x).2.2 j hjk)
    (fun k x => (hLi k x).2.1) (le_max_right C 1) (le_max_right M 0)
    (fun k => (hb.2.2 k).2.2.trans (le_max_left _ _))
    (fun k => (haM k).trans (le_max_left _ _)) hb.1 (fun k => (hb.2.2 k).1) hb.2.1
    (fun k => (hb.2.2 k).2.1)
    (fun k => Finset.single_le_sum (fun j _ => norm_nonneg (e i j)) (Finset.mem_univ k))
    (Finset.sum_nonneg fun j _ => norm_nonneg (e i j)) hsm⟩

omit [CompleteSpace V] [CompleteSpace W] in
/-- A linearisation moved by a measure preserving change of variable `θ`, for coefficients and
jets that are moved by it. -/
theorem deriv_comp_ae (J : Jets μ p V W) (c c' : GLUB.Coefficients μ p V) {ξ ξ' δ δ' : W}
    (h : c.InBall J ξ) (h' : c'.InBall J ξ') {θ : Ω → Ω} (hθ : MeasurePreserving θ μ μ)
    (hc : ∀ᵐ ω ∂μ, c'.a ω = c.a (θ ω) ∧ c'.Da ω = c.Da (θ ω) ∧ c'.Db ω = c.Db (θ ω))
    (hξ : ∀ᵐ ω ∂μ, J.val ξ' ω = J.val ξ (θ ω) ∧ J.dt ξ' ω = J.dt ξ (θ ω))
    (hδ : ∀ᵐ ω ∂μ, J.val δ' ω = J.val δ (θ ω) ∧ J.ds δ' ω = J.ds δ (θ ω) ∧
      J.dt δ' ω = J.dt δ (θ ω)) :
    c'.deriv J h' δ' =ᵐ[μ] fun ω => c.deriv J h δ (θ ω) := by
  filter_upwards [c'.coeFn_deriv J h' δ',
    hθ.quasiMeasurePreserving.ae_eq (c.coeFn_deriv J h δ), hc, hξ, hδ]
    with ω h₁ h₂ ⟨q₁, q₂, q₃⟩ ⟨x₁, x₂⟩ ⟨d₁, d₂, d₃⟩
  have h₂' : c.deriv J h δ (θ ω) = c.derivFun J ξ δ (θ ω) := h₂
  simp only [h₁, h₂', GLUB.Coefficients.derivFun, q₁, q₂, q₃, x₁, x₂, d₁, d₂, d₃]

omit [CompleteSpace V] [CompleteSpace W] in
/-- An augmented operator that linear isometries of source and target carry to another one: the
bound of the inverse is kept. -/
theorem exists_augmented_equiv_conj {Y G : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (D D' : W →L[ℝ] Y) (L L' : W →L[ℝ] G) (a : W ≃L[ℝ] Y × G) (ha : ∀ w, a w = (D w, L w))
    (sW : W ≃ₗᵢ[ℝ] W) (sY : Y ≃ₗᵢ[ℝ] Y) (hD : ∀ w, D' (sW w) = sY (D w))
    (hL : ∀ w, L' (sW w) = L w) {M : ℝ} (hM : ‖(a.symm : Y × G →L[ℝ] W)‖ ≤ M) :
    ∃ a' : W ≃L[ℝ] Y × G, (∀ w, a' w = (D' w, L' w)) ∧
      ‖(a'.symm : Y × G →L[ℝ] W)‖ ≤ M := by
  refine ⟨(sW.symm.toContinuousLinearEquiv.trans a).trans
    (sY.toContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ G)), fun w => ?_, ?_⟩
  · conv_rhs => rw [← sW.apply_symm_apply w, hD, hL]
    simp [ha]
  · refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hM) fun y => ?_
    have := (a.symm : Y × G →L[ℝ] W).le_of_opNorm_le hM (sY.symm y.1, y.2)
    simpa [Prod.norm_def] using this

end FloerAnalysis.GLUA
