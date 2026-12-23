/-
Solutions along a segment of coefficients near a solution without kernel are that solution.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.IsolatedSolutions
import Canon.InstantonFloer.Closed.Proofs.Gluing.MovingParameterUnique
import Canon.InstantonFloer.Closed.Proofs.Gluing.TwoGradientSliceData
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.ExceptionalSolutions

/-!
# Isolation along a segment of coefficients

Along fixed frames let the gradient at the parameter `r` be at connections that of the elements
`σ r` of a family (for two families: of their sum), whose change from `r₀` is `(r - r₀) η` up to
second order, `η` in a window.  Let solutions at parameters
tending to `r₀`, with the start of a solution `L` at `r₀`, converge to it uniformly with uniformly
decaying velocity.  Where the adjoint equation along `L` has solutions of bounded integral and a
path without function in its kernel pairs to one with the column of the parameter, late solutions
are `L` at the parameter `r₀`.

* `FarTopology.InstantonClosed.segmentColumn`: the column of the parameter.
* `FarTopology.InstantonClosed.deriv_pathField_segment`: it is the derivative of the field.
* `FarTopology.InstantonClosed.continuous_segmentColumn`: it is continuous along a solution.
* `FarTopology.InstantonClosed.exists_density_mem_Icc`: the bounds of the density.
* `FarTopology.InstantonClosed.eventually_eq_of_segment_adjoint`: the isolation.
* `FarTopology.InstantonClosed.eventually_eq_of_segment_jets`: isolation from all jets.
-/

open Set Filter Topology MeasureTheory InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {P : PerturbationFamily e}
  {F : ℝ → OrientedFrame o} {α β : Form M} {L : ℝ → Form M}

/-- The column of the parameter along connections: the gradient of the change of the element, in
the moving frame, as a field. -/
def segmentColumn (hL : ∀ t, IsConnection (L t)) (η : ℝ → P.Element) (t : ℝ) : formFields e :=
  toFormFields e (matForm (cofactorField e (F t))
      (P.gradient (η t) (matForm ((F t).transition e) (L t))))
    (isConnection_matForm_cofactor e _
      (P.isConnection_gradient (η t) (isConnection_matForm (F t) e (hL t))))

variable {G : ℝ → ℝ → Form M → Form M} {σ : ℝ → ℝ → P.Element} {η : ℝ → P.Element} {r₀ N : ℝ}

omit [CompactSpace M] in
/-- **The column is the derivative of the field in the parameter**, when the coefficients move by
`η` to first order. -/
theorem deriv_pathField_segment (hG : ∀ r t B, IsConnection B → G r t B = P.gradient (σ r t) B)
    (hL : ∀ t, IsConnection (L t)) {t : ℝ} (hη : HasDerivAt (fun r => σ r t) (η t) r₀)
    (a : Fin 3) (x : M) :
    deriv (fun r => pathField e F (G r) t (L t) a x) r₀ =
      (toPair (segmentColumn (F := F) hL η t : PairFields e)).2 a x := by
  rw [segmentColumn, toPair_toFormFields]
  have hB := isConnection_matForm (F t) e (hL t)
  have h := fun k => hasDerivAt_gradient_element hη hB k x
  refine HasDerivAt.deriv ?_
  simp only [pathField, pathGradient_eq, fun r => hG r t _ hB, Pi.add_apply]
  refine ((HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun k _ =>
    (h k).const_smul (cofactorField e (F t) x a k)).const_add _).congr_deriv ?_
  simp [matForm]

omit [CompactSpace M] in
/-- The column vanishes where the elements do not move. -/
theorem segmentColumn_eq_zero (hL : ∀ t, IsConnection (L t)) {t : ℝ} (h : η t = 0) :
    segmentColumn (F := F) hL η t = 0 := by
  refine formFields_ext ?_
  rw [segmentColumn, toPair_toFormFields]
  funext i x
  simp [h, PerturbationFamily.gradient, matForm, show ((0 : P.Element).1 : ℕ → ℝ) = 0 from rfl]

/-- The column is continuous along a solution. -/
theorem continuous_segmentColumn (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
    {G : ℝ → Form M → Form M} (hL : IsPathSolution e F G α β L) (hη : Continuous η) :
    Continuous (segmentColumn (F := F) hL.1 η) := by
  refine continuous_induced_rng.2 (continuous_fields ?_ fun i => ?_)
  · exact (continuous_const (y := (0 : ℍ[ℝ]))).congr fun p =>
      (congrFun (mem_formFields.1 (segmentColumn (F := F) hL.1 η p.1).2) p.2).symm
  have hU := isSmoothPath_matForm (contMDiff_transition_path_inv hF) hL.2.1
  refine (continuous_finsetSum (Finset.univ : Finset (Fin 3)) fun j _ =>
    (contMDiff_cofactorField_family e hF i j).continuous.smul
      (continuous_gradient_paths (P := P) hη hU
        (fun t => isConnection_matForm (F t) e (hL.1 t)) j)).congr fun p => ?_
  simp [segmentColumn, matForm]

variable [T2Space M] {lo hi R : ℝ} (hF : ∀ a b, IsSmoothFamily fun t x => e.transition (F t) x a b)
  (hFe : ∀ t, R ≤ |t| → F t = e)

omit [T2Space M] in
include hF hFe in
/-- The density of frames that rest at the first has positive bounds. -/
theorem exists_density_mem_Icc {G : ℝ → Form M → Form M} {K : ℝ} (hD : IsSliceData e F G K) :
    ∃ a C, 0 < a ∧ 0 ≤ C ∧ ∀ t x, density hD t x ∈ Icc a C := by
  obtain ⟨Cf, hCf, hCfb⟩ := exists_abs_frame_entries_le hF hFe
  have hpos := fun t x => det_transition_pos e (F t) x
  refine ⟨(6 * Cf ^ 3 + 1)⁻¹, 6 * Cf ^ 3, by positivity, by positivity, fun t x => ⟨?_, ?_⟩⟩
  · exact inv_anti₀ (hpos t x) ((le_abs_self _).trans
      ((Matrix.det_le (abv := AbsoluteValue.abs) fun i j => (hCfb t x i j).1).trans
        (by simp [Nat.factorial])))
  · show ((e.transition (F t) x).det)⁻¹ ≤ _
    have h : |((F t).transition e x).det| ≤ 6 * Cf ^ 3 :=
      (Matrix.det_le (abv := AbsoluteValue.abs) fun i j => (hCfb t x i j).2.1).trans_eq
        (by simp [Nat.factorial])
    rw [← congrFun (inv_transition e (F t)) x, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv'] at h
    exact (le_abs_self _).trans h

include hF hFe in
/-- **A solution without kernel in the parameter and the path is isolated** along the segment,
among the solutions with the same start and uniformly decaying velocity. -/
theorem eventually_eq_of_segment_adjoint
    (hG : ∀ r t B, IsConnection B → G r t B = P.gradient (σ r t) B)
    (hσ : ∀ r, Continuous (σ r)) (hN : 0 ≤ N) (hσN : ∀ r t, P.norm (σ r t) ≤ N)
    (hη : Continuous η) (hηN : ∀ t, P.norm (η t) ≤ N) (hηw : ∀ t, t ∉ Icc lo hi → η t = 0)
    (hlh : lo ≤ hi) {K₄ : ℝ} (hK₄ : 0 ≤ K₄)
    (hηd : ∀ s, |s| ≤ 1 → ∀ t, P.norm (σ (r₀ + s) t - σ r₀ t - s • η t) ≤ K₄ * |s| ^ 2)
    (hL : IsPathSolution e F (G r₀) α β L) {r : ℕ → ℝ} {A : ℕ → ℝ → Form M} {γ : ℕ → Form M}
    (hr : Tendsto r atTop (𝓝 r₀)) (hA : ∀ n, IsPathSolution e F (G (r n)) α (γ n) (A n))
    {K₂ : ℝ} (hK₂ : 0 ≤ K₂) (hD : IsSliceData e F (G r₀) K₂)
    {κ : ℝ} (hκ : 0 < κ)
    (hκd : ∀ t (ψ : functionFields e), κ * ‖ψ‖ ≤ ‖frameGauge (F t) (hL.1 t) ψ‖)
    (hadj : ∃ c, 0 ≤ c ∧ HasTestAdjoint hD hL.1 0 c)
    (hker : ∃ (u₀ u₀' : ℝ → formFields e) (c₀ : ℝ), (∀ t, HasDerivAt u₀ (u₀' t) t) ∧
      (∀ t x, ⟪u₀' t, x⟫ + ⟪u₀ t, movingHessian hD.smooth hD.slope t (hL.1 t) x⟫ = 0) ∧
      (∀ t ψ, ⟪u₀ t, frameGauge (F t) (hL.1 t) ψ⟫ = 0) ∧
      Tendsto (fun t => ‖u₀ t‖) (cocompact ℝ) (𝓝 0) ∧
      (∀ R, 0 ≤ R → ∫ t in -R..R, ‖u₀ t‖ ≤ c₀) ∧
      ∫ t in min lo (-R)..max hi R, ⟪u₀ t, segmentColumn (F := F) hL.1 η t⟫ = 1)
    {δ C : ℝ} (hδ : 0 < δ)
    (hdec : ∀ t a x, ‖formVelocity L t a x‖ ≤ C * Real.exp (-δ * |t|) ∧
      ∀ n, ‖formVelocity (A n) t a x‖ ≤ C * Real.exp (-δ * |t|))
    (huni : ∀ a, TendstoUniformly (fun n (p : ℝ × M) => A n p.1 a p.2)
      (fun p => L p.1 a p.2) atTop) :
    ∀ᶠ n in atTop, r n = r₀ ∧ A n = L := by
  obtain ⟨c, hc, hadj⟩ := hadj
  obtain ⟨u₀, u₀', c₀, hu₀, hrow₀, horth₀, hu₀0, hc₀, hone⟩ := hker
  set lo' := min lo (-R)
  set hi' := max hi R
  have hlh' : lo' ≤ hi' := (min_le_left _ _).trans (hlh.trans (le_max_left _ _))
  have hwin : ∀ t, t ∉ Icc lo' hi' → pathVelocity e F t = 0 := fun t ht => by
    have hR : R < |t| := by
      rcases not_and_or.1 ht with h | h
      · rw [not_le] at h
        exact lt_of_lt_of_le (by linarith [h.trans_le (min_le_right lo (-R))]) (neg_le_abs t)
      · rw [not_le] at h
        exact lt_of_lt_of_le ((le_max_right hi R).trans_lt h) (le_abs_self t)
    exact (pathVelocity_congr ((continuous_abs.tendsto t).eventually (eventually_gt_nhds hR)
      |>.mono fun s hs => hFe s hs.le)).trans (pathVelocity_const t)
  -- the bounds of the frames
  choose Bv hBv using fun i j => ((isCompact_Icc (a := lo') (b := hi')).prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn
      (f := fun p : ℝ × M => pathVelocity e F p.1 p.2 i j) (by
        simp only [pathVelocity, Matrix.mul_apply, Matrix.of_apply,
          fun t : ℝ => congrFun (inv_transition e (F t))]
        exact (continuous_finsetSum _ fun k _ => (contMDiff_timeDeriv (hF i k)).continuous.mul
          (contMDiff_transition_path_inv hF k j).continuous).continuousOn)
  set Cv := ∑ i, ∑ j, |Bv i j|
  have hVb : ∀ t x i j, |pathVelocity e F t x i j| ≤ Cv := fun t x i j => by
    by_cases ht : t ∈ Icc lo' hi'
    · exact ((hBv i j (t, x) ⟨ht, trivial⟩).trans (le_abs_self _)).trans
        ((Finset.single_le_sum (f := fun l => |Bv i l|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun l => ∑ k, |Bv l k|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
    · rw [hwin t ht]
      simpa using Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg (Bv i j)
  choose Sb hSb using fun i => ((isCompact_Icc (a := lo') (b := hi')).prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn
      (f := fun p : ℝ × M => L p.1 i p.2) (hL.2.1 i).continuous.continuousOn
  set S₀ := ∑ i, |Sb i| + 1
  have hLb : ∀ t ∈ Icc lo' hi', ∀ i x, ‖L t i x‖ ≤ S₀ - 1 := fun t ht i x =>
    ((hSb i (t, x) ⟨ht, trivial⟩).trans (le_abs_self _)).trans <| by
      simpa [S₀] using Finset.single_le_sum (f := fun k => |Sb k|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)
  obtain ⟨ν, Nn, K, hν, hν0, hn, hnK, hV, hmover⟩ :=
    exists_rate_of_decay (S₀ := S₀) hwin (Cv := Cv) (by positivity) hVb (by positivity) hδ C
  obtain ⟨a, C₀, ha, hC₀, hw⟩ := exists_density_mem_Icc hF hFe hD
  -- the column
  obtain ⟨Kc, hKc, hcolb⟩ := exists_norm_moverField_sub_le (P := P) hF hFe
  obtain ⟨K₁, -, hslice⟩ := exists_isSliceData_gradientPath (P := P) hF hFe hN
  have hvc : Continuous (segmentColumn (F := F) hL.1 η) := continuous_segmentColumn hF hL hη
  have hv0 : ∀ t, t ∉ Icc lo' hi' → segmentColumn (F := F) hL.1 η t = 0 := fun t ht =>
    segmentColumn_eq_zero hL.1 (hηw t fun h =>
      ht ⟨(min_le_left _ _).trans h.1, h.2.trans (le_max_left _ _)⟩)
  obtain ⟨V, hV'⟩ := (isCompact_Icc (a := lo') (b := hi')).exists_bound_of_continuousOn
    hvc.continuousOn
  have hvV : ∀ t, ‖segmentColumn (F := F) hL.1 η t‖ ≤ max V 0 := fun t => by
    by_cases ht : t ∈ Icc lo' hi'
    · exact (hV' t ht).trans (le_max_left _ _)
    · rw [hv0 t ht, norm_zero]
      exact le_max_right _ _
  obtain ⟨ρ₀, hρ₀, huniq⟩ := exists_radius_eq_of_parameter_path (K := K) hD hK₂
    (K₃ := Kc * (K₄ + N)) (by positivity) ha hκ hc
    ((le_trans (by simp) (hc₀ 0 le_rfl)) : 0 ≤ c₀) (le_max_right V 0) hC₀ hw hlh' hwin
  have hadj' : ∀ (ρ : ℝ → ℝ) (f : formFields e) (l r : ℝ), l ≤ r → ContDiff ℝ ∞ ρ →
      (∀ t, t ∉ Icc l r → ρ t = 0) →
      ∃ (u : PairPath M) (hu : IsBddPairPath e u),
        Tendsto (fun t => ‖hu.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
        Tendsto (fun t => ‖hu.timeDeriv.fieldPath t‖) (cocompact ℝ) (𝓝 0) ∧
        (∀ t ψ, ⟪formProj (hu.fieldPath t), frameGauge (F t) (hL.1 t) ψ⟫ =
          -⟪scaleFunctions e (density hD t) (funProj (hu.timeDeriv.fieldPath t)), ψ⟫) ∧
        (∀ t x, ⟪formProj (hu.timeDeriv.fieldPath t) + scaleForms e (density hD t)
              (frameGauge (F t) (hL.1 t) (funProj (hu.fieldPath t))) + ρ t • f, x⟫ +
            ⟪formProj (hu.fieldPath t), movingHessian hD.smooth hD.slope t (hL.1 t) x⟫ = 0) ∧
        ∀ R', 0 ≤ R' → ∫ t in -R'..R', ‖formProj (hu.fieldPath t)‖ ≤
          c * ∫ t in l..r, ‖ρ t • f‖ := fun ρ f l r hlr hρ hρs => by
    obtain ⟨u, hu, m, h0, h0', hrow, hrow', hint⟩ := hadj ρ f l r hlr hρ hρs
    exact ⟨u, hu, h0, h0', hrow, fun t x => by simpa using hrow' t x, hint⟩
  filter_upwards [eventually_all.2 fun i =>
    Metric.tendstoUniformly_iff.1 (huni i) (min ρ₀ 1) (lt_min hρ₀ one_pos),
    Metric.tendsto_nhds.1 hr (min ρ₀ 1) (lt_min hρ₀ one_pos)] with n hn' hrn
  set s := r n - r₀
  have hs : |s| ≤ min ρ₀ 1 := by
    rw [← Real.dist_eq]
    exact hrn.le
  have hclose : ∀ t i x, ‖A n t i x - L t i x‖ ≤ min ρ₀ 1 := fun t i x => by
    rw [← dist_eq_norm, dist_comm]
    exact (hn' i (t, x)).le
  have hD' : IsSliceData e F (G (r n)) K₁ :=
    (hslice _ (hσ _) (hσN _)).congr fun t B hB => (hG (r n) t B hB).symm
  refine And.imp_left sub_eq_zero.1 (huniq hD' hL (hA n) (s := s) hκd hadj' _ u₀ u₀' hu₀ hrow₀
    horth₀ hu₀0 hc₀ hvc hvV hv0 hone (fun t => ?_) ν Nn hν hν0 hn hnK hV
    (fun t i x => ⟨hmover hL (fun t i x => (hdec t i x).1)
      (fun t ht i x => (hLb t ht i x).trans (by linarith)) t i x,
      hmover (hA n) (fun t i x => (hdec t i x).2 n) (fun t ht i x => ?_) t i x⟩)
    (hs.trans (min_le_left _ _)) fun t i x => (hclose t i x).trans (min_le_left _ _))
  · have hc : IsConnection (pathGradient e F (fun _ => P.gradient (η t)) t (L t)) := by
      rw [pathGradient_eq]
      exact isConnection_matForm_cofactor e _
        (P.isConnection_gradient (η t) (isConnection_matForm (F t) e (hL.1 t)))
    have hD₀ : IsSliceData e F (fun t => P.gradient (σ r₀ t)) K₂ := hD.congr (hG r₀)
    have h := hcolb (σ := σ r₀) (σ' := σ (r n)) hD₀
      (hslice _ (hσ _) (hσN _)) t s (η t) (hL.1 t) ((hA n).1 t) hc
      fun i x => (hclose t i x).trans (min_le_right _ _)
    have he : toFormFields e _ hc = segmentColumn (F := F) hL.1 η t :=
      formFields_ext <| by simp [segmentColumn, pathGradient_eq]
    simp only [he] at h
    have hm : moverField hD' t ((hA n).1 t) - moverField hD t ((hA n).1 t) =
        moverField (hslice _ (hσ (r n)) (hσN (r n))) t ((hA n).1 t) -
        moverField hD₀ t ((hA n).1 t) := formFields_ext <| by
      simp [moverField, moverForm, pathGradient_congr_isConnection (hG _) t ((hA n).1 t)]
    rw [hm]
    refine h.trans ?_
    rw [mul_assoc Kc, mul_assoc Kc]
    refine mul_le_mul_of_nonneg_left ?_ hKc
    have h₁ := hηd s (hs.trans (min_le_right _ _)) t
    rw [show r₀ + s = r n by simp [s]] at h₁
    have h₂ : |s| * P.norm (η t) * ‖diffField e (hL.1 t) ((hA n).1 t)‖ ≤
        |s| * N * ‖diffField e (hL.1 t) ((hA n).1 t)‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hηN t) (abs_nonneg s))
        (norm_nonneg _)
    nlinarith [abs_nonneg s, mul_nonneg (mul_nonneg hK₄ (abs_nonneg s))
      (norm_nonneg (diffField e (hL.1 t) ((hA n).1 t))), mul_nonneg hN (mul_self_nonneg (|s|))]
  · have h1 := hLb t ht i x
    have h2 := (hclose t i x).trans (min_le_right _ _)
    linarith [norm_le_norm_add_norm_sub' (A n t i x) (L t i x)]

include hF hFe in
/-- **Isolation along the segment from convergence of all jets**, with uniform exponential decay of
the jets of the velocities. -/
theorem eventually_eq_of_segment_jets
    (hG : ∀ r t B, IsConnection B → G r t B = P.gradient (σ r t) B)
    (hσ : ∀ r, Continuous (σ r)) (hN : 0 ≤ N) (hσN : ∀ r t, P.norm (σ r t) ≤ N)
    (hη : Continuous η) (hηN : ∀ t, P.norm (η t) ≤ N) (hηw : ∀ t, t ∉ Icc lo hi → η t = 0)
    (hlh : lo ≤ hi) {K₄ : ℝ} (hK₄ : 0 ≤ K₄)
    (hηd : ∀ s, |s| ≤ 1 → ∀ t, P.norm (σ (r₀ + s) t - σ r₀ t - s • η t) ≤ K₄ * |s| ^ 2)
    (hL : IsPathSolution e F (G r₀) α β L) {r : ℕ → ℝ} {A : ℕ → ℝ → Form M} {γ : ℕ → Form M}
    (hr : Tendsto r atTop (𝓝 r₀)) (hA : ∀ n, IsPathSolution e F (G (r n)) α (γ n) (A n))
    {K₂ : ℝ} (hK₂ : 0 ≤ K₂) (hD : IsSliceData e F (G r₀) K₂)
    {κ : ℝ} (hκ : 0 < κ)
    (hκd : ∀ t (ψ : functionFields e), κ * ‖ψ‖ ≤ ‖frameGauge (F t) (hL.1 t) ψ‖)
    (hadj : ∃ c, 0 ≤ c ∧ HasTestAdjoint hD hL.1 0 c)
    (hker : ∃ (u₀ u₀' : ℝ → formFields e) (c₀ : ℝ), (∀ t, HasDerivAt u₀ (u₀' t) t) ∧
      (∀ t x, ⟪u₀' t, x⟫ + ⟪u₀ t, movingHessian hD.smooth hD.slope t (hL.1 t) x⟫ = 0) ∧
      (∀ t ψ, ⟪u₀ t, frameGauge (F t) (hL.1 t) ψ⟫ = 0) ∧
      Tendsto (fun t => ‖u₀ t‖) (cocompact ℝ) (𝓝 0) ∧
      (∀ R, 0 ≤ R → ∫ t in -R..R, ‖u₀ t‖ ≤ c₀) ∧
      ∫ t in min lo (-R)..max hi R, ⟪u₀ t, segmentColumn (F := F) hL.1 η t⟫ = 1)
    (hdec : ∃ δ > 0, ∃ C : ℕ → List (Fin 3) → ℝ, ∀ n j w t i x,
      ‖e.iteratedDeriv w (formVelocity^[j + 1] (A n) t i) x‖ ≤ C j w * Real.exp (-δ * |t|))
    (huni : ∀ j w i, TendstoUniformly
      (fun n (p : ℝ × M) => e.iteratedDeriv w (formVelocity^[j] (A n) p.1 i) p.2)
      (fun p => e.iteratedDeriv w (formVelocity^[j] L p.1 i) p.2) atTop) :
    ∀ᶠ n in atTop, (r n, A n) = (r₀, L) := by
  obtain ⟨δ, hδ, C, hC⟩ := hdec
  have hvel : ∀ n t i x, ‖formVelocity (A n) t i x‖ ≤ C 0 [] * Real.exp (-δ * |t|) :=
    fun n t i x => by simpa [OrientedFrame.iteratedDeriv] using hC n 0 [] t i x
  refine (eventually_eq_of_segment_adjoint hF hFe hG hσ hN hσN hη hηN hηw hlh hK₄ hηd hL hr hA hK₂
    hD hκ hκd hadj hker hδ (fun t i x => ⟨?_, fun n => hvel n t i x⟩) fun i => by
      simpa [OrientedFrame.iteratedDeriv] using huni 0 [] i).mono fun n h => Prod.ext h.1 h.2
  refine le_of_tendsto ((?_ : Tendsto (fun n => formVelocity (A n) t i x) atTop
    (𝓝 (formVelocity L t i x))).norm) (Eventually.of_forall fun n => hvel n t i x)
  simpa [OrientedFrame.iteratedDeriv] using (huni 1 [] i).tendsto_at (t, x)

end FarTopology.InstantonClosed

end
