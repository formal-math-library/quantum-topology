import Canon.CobordismGeneral.FramedFunctions.Proofs.Engine.Engine
import Canon.CobordismGeneral.FramedFunctions.Proofs.Euclidean.AxisJets
import Canon.CobordismGeneral.FramedFunctions.Proofs.Euclidean.FiniteOrder
import Canon.CobordismLow.DimensionTwo.Proofs.Generic.CutOff
import Canon.Lemmas.CobordismLow.Generic.FiniteOrder
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.UrysohnsLemma

/-!
# Validity along the axis in one box

A family on an open set of fibres over a simplex gets, by a change small with its derivative and
supported in a box, derivatives along the axis valid on a smaller box,
and keeps a compact set of valid points.  A small polynomial in the axis first gives the derivative
along the axis finite order on the box, so that its zeros on each line are null and the engine
applies.

## Main results

* `CobordismGeneral.FramedFunctions.exists_finiteOrder_box`: finite order in a box.
* `CobordismGeneral.FramedFunctions.exists_eq_near_box`: cutting off outside a box.
* `CobordismGeneral.FramedFunctions.volume_zeros_line_eq_zero`: zeros on lines are null.
* `CobordismGeneral.FramedFunctions.exists_axisBox`: validity in a box.
-/

open Set Filter Metric MeasureTheory Canon.Bordism
open CobordismGeneral.Engine (linePoint lineParam IsValidPoint)
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.FramedFunctions

variable {p l : ℕ}

/-- The change of a family by finitely many fixed functions with coefficients depending on the
parameter is smooth, and small with its derivative for small coefficients. -/
theorem exists_bound_sum {ι : Type} [Fintype ι] {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Type} [TopologicalSpace P] {Φ : ι → E → ℝ}
    (hΦ : ∀ j, ContDiff ℝ ∞ (Φ j)) (hc : ∀ j, HasCompactSupport (Φ j)) :
    ∃ M, 0 ≤ M ∧ ∀ c : P → ι → ℝ, Continuous c →
      IsSmoothAlongFibres (fun q : E × P ↦ ∑ j, c q.2 j * Φ j q.1) univ ∧
      ∀ δ, (∀ s, ‖c s‖ ≤ δ) → ∀ q : E × P, |∑ j, c q.2 j * Φ j q.1| ≤ δ * M ∧
        ‖fibreDeriv (fun q : E × P ↦ ∑ j, c q.2 j * Φ j q.1) q‖ ≤ δ * M := by
  choose A hA using fun j ↦ (hΦ j).continuous.bounded_above_of_compact_support (hc j)
  choose B hB using fun j ↦ ((hΦ j).continuous_fderiv (by simp)).bounded_above_of_compact_support
    ((hc j).fderiv ℝ)
  refine ⟨∑ j, (|A j| + |B j|), Finset.sum_nonneg fun j _ ↦ by positivity, fun c hcont ↦ ⟨?_, ?_⟩⟩
  · exact IsSmoothAlongFibres.of_contDiff_param (g := fun w : E × (ι → ℝ) ↦ ∑ j, w.2 j * Φ j w.1)
      (ContDiff.sum fun j _ ↦ ((contDiff_apply ℝ ℝ j).comp contDiff_snd).mul
        ((hΦ j).comp contDiff_fst)) hcont univ
  intro δ hδ q
  have hcj : ∀ j, |c q.2 j| ≤ δ := fun j ↦
    (Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm _ j).trans (hδ _))
  have hδ₀ : 0 ≤ δ := (norm_nonneg _).trans (hδ q.2)
  constructor
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [abs_mul]
    refine mul_le_mul (hcj j) ?_ (abs_nonneg _) hδ₀
    linarith [(Real.norm_eq_abs _).symm.trans_le (hA j q.1), le_abs_self (A j), abs_nonneg (B j)]
  · have h : HasFDerivAt (fun e ↦ ∑ j, c q.2 j * Φ j e) (∑ j, c q.2 j • fderiv ℝ (Φ j) q.1) q.1 :=
      HasFDerivAt.fun_sum fun j _ ↦
        (((hΦ j).differentiable (by simp)) q.1).hasFDerivAt.const_mul (c q.2 j)
    rw [show fibreDeriv (fun q : E × P ↦ ∑ j, c q.2 j * Φ j q.1) q = _ from h.fderiv]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul (hcj j) ?_ (norm_nonneg _) hδ₀
    linarith [hB j q.1, le_abs_self (B j), abs_nonneg (A j)]

variable {U V : Set ((ℝ × (Fin p → ℝ)) × stdSimplex ℝ (Fin (l + 1)))}
  {f g : (ℝ × (Fin p → ℝ)) × stdSimplex ℝ (Fin (l + 1)) → ℝ}

/-- **Finite order in a box.** A change of a family, small with its derivative and supported in a
larger box, keeps a compact set valid along the axis and makes some
derivative along the axis of order between one and `d + 1` nonzero at each point of the box. -/
theorem exists_finiteOrder_box (hU : IsOpen U) (hf : IsSmoothAlongFibres f U)
    (hg : ContinuousOn g U) (hV : IsCompact V) (hVU : V ⊆ U)
    (hv : ∀ q ∈ V, IsAxisValid f g q) {R R' : ℝ} (hR : 0 < R) (hRR' : R < R')
    {O P₁ : Set (stdSimplex ℝ (Fin (l + 1)))} (hO : IsOpen O) (hP₁ : IsCompact P₁) (hP₁O : P₁ ⊆ O)
    (hbox : closedBall (0 : ℝ × (Fin p → ℝ)) R' ×ˢ O ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ (h : (ℝ × (Fin p → ℝ)) × stdSimplex ℝ (Fin (l + 1)) → ℝ)
      (Z : Set ((ℝ × (Fin p → ℝ)) × stdSimplex ℝ (Fin (l + 1)))) (d : ℕ),
      IsSmoothAlongFibres h univ ∧ IsCompact Z ∧ Z ⊆ closedBall 0 R' ×ˢ O ∧
      (∀ q ∉ Z, h q = 0) ∧ (∀ q, |h q| ≤ ε ∧ ‖fibreDeriv h q‖ ≤ ε) ∧
      (∀ q ∈ V, IsAxisValid (fun q ↦ f q + h q) g q) ∧
      ∀ q ∈ closedBall (0 : ℝ × (Fin p → ℝ)) R ×ˢ P₁, ∃ i ≤ d, iteratedFDeriv ℝ i
        (fun e ↦ axisDeriv (fun q ↦ f q + h q) (e, q.2)) q.1 (fun _ ↦ (1, 0)) ≠ 0 := by
  obtain ⟨R₁, hRR₁, hR₁R'⟩ := exists_between hRR'
  let χ : ContDiffBump (0 : ℝ × (Fin p → ℝ)) := ⟨R₁, R', hR.trans hRR₁, hR₁R'⟩
  obtain ⟨ψ, hψs, hψ₁, hψ01⟩ := exists_tsupport_one_of_isOpen_isClosed hO
    isClosed_closure.isCompact hP₁.isClosed hP₁O
  let d := Module.finrank ℝ (ℝ × (Fin p → ℝ)) + l + 1
  let Φ : Fin (d + 1) → ℝ × (Fin p → ℝ) → ℝ := fun j e ↦
    χ e * (e.1 ^ ((j : ℕ) + 1) / ((j : ℕ) + 1))
  have hΦ : ∀ j, ContDiff ℝ ∞ (Φ j) := fun j ↦
    χ.contDiff.mul ((contDiff_fst.pow _).div_const _)
  have hΦc : ∀ j, HasCompactSupport (Φ j) := fun j ↦ χ.hasCompactSupport.mul_right
  obtain ⟨M, hM₀, hM⟩ := exists_bound_sum (P := stdSimplex ℝ (Fin (l + 1))) hΦ hΦc
  obtain ⟨δ, hδ, hδV⟩ := eventually_forall_isAxisValid_add hU hf hg
    (Φ := fun (j : Fin (d + 1)) q ↦ Φ j q.1)
    (fun j ↦ (IsSmoothAlongFibres.of_contDiff (hΦ j)).mono (subset_univ _)) hV hVU hv
  have hF := isSmoothAlongFibres_axisDeriv hU hf
  obtain ⟨c, hc, hcC⟩ := exists_finiteOrder_closed (v := ((1 : ℝ), (0 : Fin p → ℝ)))
    (φ := ContinuousLinearMap.fst ℝ ℝ (Fin p → ℝ)) hU hF
    ((isCompact_closedBall (0 : ℝ × (Fin p → ℝ)) R).prod hP₁)
    ((Set.prod_mono (closedBall_subset_closedBall hRR'.le) hP₁O).trans hbox) rfl
    (Nat.lt_succ_self _)
    (lt_min hδ (div_pos hε (by linarith : 0 < M + 1)))
  let c' : stdSimplex ℝ (Fin (l + 1)) → Fin (d + 1) → ℝ := fun s j ↦ ψ s * c s j
  have hc' : ∀ s, ‖c' s‖ ≤ ‖c s‖ := fun s ↦ (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j ↦ by
    rw [norm_mul, Real.norm_eq_abs (ψ s), abs_of_nonneg (hψ01 s).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hψ01 s).2).trans (norm_le_pi_norm (c s) j)
  have hc'c : Continuous c' := continuous_pi fun j ↦
    ψ.continuous.mul ((continuous_apply j).comp c.continuous)
  obtain ⟨hh, hsmall⟩ := hM c' hc'c
  refine ⟨fun q ↦ ∑ j, c' q.2 j * Φ j q.1, closedBall 0 R' ×ˢ tsupport ψ, d, hh,
    (isCompact_closedBall _ _).prod (isClosed_tsupport ψ).isCompact, Set.prod_mono le_rfl hψs,
    fun q hq ↦ Finset.sum_eq_zero fun j _ ↦ ?_, fun q ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · rcases not_and_or.1 hq with h | h
    · have h0 : χ q.1 = 0 := χ.zero_of_le_dist (by
        simpa [dist_zero_right] using (not_le.1 fun h' ↦ h (mem_closedBall_zero_iff.2 h')).le)
      simp [Φ, h0]
    · simp [c', image_eq_zero_of_notMem_tsupport h]
  · have hs : ∀ s, ‖c' s‖ ≤ ε / (M + 1) := fun s ↦
      (hc' s).trans ((hc s).le.trans (min_le_right _ _))
    have hle : ε / (M + 1) * M ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    exact ⟨(hsmall _ hs q).1.trans hle, (hsmall _ hs q).2.trans hle⟩
  · exact hδV c' (fun s ↦ (hc' s).trans_lt ((hc s).trans_le (min_le_left _ _))) q hq
  obtain ⟨i, hi, hne⟩ := hcC q hq
  refine ⟨i, hi, ?_⟩
  have he : (fun e ↦ axisDeriv (fun q ↦ f q + ∑ j, c' q.2 j * Φ j q.1) (e, q.2)) =ᶠ[𝓝 q.1]
      fun e ↦ axisDeriv f (e, q.2) +
        ∑ j, c q.2 j * ContinuousLinearMap.fst ℝ ℝ (Fin p → ℝ) e ^ (j : ℕ) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2
      ((mem_closedBall_zero_iff.1 hq.1).trans_lt hRR₁))] with e he
    have heU : (e, q.2) ∈ U := hbox ⟨mem_closedBall_zero_iff.2
      ((mem_ball_zero_iff.1 he).le.trans hR₁R'.le), hP₁O hq.2⟩
    rw [axisDeriv_add_sum hf (Φ := fun (j : Fin (d + 1)) q ↦ Φ j q.1)
      (fun j ↦ (IsSmoothAlongFibres.of_contDiff (hΦ j)).mono (subset_univ _)) c' heU]
    have hψq : ψ q.2 = 1 := hψ₁ hq.2
    refine congrArg (axisDeriv f (e, q.2) + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    have hd : HasFDerivAt (Φ j) (((j : ℕ) + 1 : ℝ)⁻¹ • ((((j : ℕ) + 1 : ℕ) • e.1 ^ (j : ℕ)) •
        ContinuousLinearMap.fst ℝ ℝ (Fin p → ℝ))) e := by
      have h₀ := (HasFDerivAt.pow (hasFDerivAt_fst (𝕜 := ℝ) (p := e)) ((j : ℕ) + 1)).const_mul
        (((j : ℕ) + 1 : ℝ)⁻¹)
      refine h₀.congr_of_eventuallyEq ((isOpen_ball.eventually_mem he).mono fun y hy ↦ ?_)
      simp [Φ, χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 hy).le),
        div_eq_inv_mul]
    change c' q.2 j * fderiv ℝ (Φ j) e (1, 0) = _
    rw [hd.fderiv]
    simp [c', hψq, field]
  rw [(he.iteratedFDeriv ℝ i).eq_of_nhds]
  exact hne

/-- Cut off outside a larger box, a family on an open set becomes one on all fibres which is
unchanged near a box, and so does a continuous label. -/
theorem exists_eq_near_box (hU : IsOpen U) (hf : IsSmoothAlongFibres f U)
    (hg : ContinuousOn g U) {R R' : ℝ} (hR : 0 < R) (hRR' : R < R')
    {O P₁ : Set (stdSimplex ℝ (Fin (l + 1)))} (hO : IsOpen O) (hP₁ : IsCompact P₁) (hP₁O : P₁ ⊆ O)
    (hbox : closedBall (0 : ℝ × (Fin p → ℝ)) R' ×ˢ O ⊆ U) :
    ∃ F G : (ℝ × (Fin p → ℝ)) × stdSimplex ℝ (Fin (l + 1)) → ℝ,
      IsSmoothAlongFibres F univ ∧ Continuous G ∧
      ∀ q ∈ closedBall (0 : ℝ × (Fin p → ℝ)) R ×ˢ P₁,
        (∀ᶠ e in 𝓝 q.1, F (e, q.2) = f (e, q.2)) ∧ G q = g q := by
  obtain ⟨R₁, hRR₁, hR₁R'⟩ := exists_between hRR'
  let χ : ContDiffBump (0 : ℝ × (Fin p → ℝ)) := ⟨R₁, R', hR.trans hRR₁, hR₁R'⟩
  obtain ⟨ψ, hψs, hψ₁, -⟩ := exists_tsupport_one_of_isOpen_isClosed hO
    isClosed_closure.isCompact hP₁.isClosed hP₁O
  let D : Set ((ℝ × (Fin p → ℝ)) × stdSimplex ℝ (Fin (l + 1))) :=
    closedBall 0 R' ×ˢ tsupport ψ
  have hD : IsClosed D := isClosed_closedBall.prod (isClosed_tsupport ψ)
  have hDU : D ⊆ U := (Set.prod_mono le_rfl hψs).trans hbox
  let w : (ℝ × (Fin p → ℝ)) × stdSimplex ℝ (Fin (l + 1)) → ℝ := fun q ↦ χ q.1 * ψ q.2
  have hw₀ : ∀ q ∉ D, w q = 0 := fun q hq ↦ by
    rcases not_and_or.1 hq with h | h
    · exact mul_eq_zero_of_left (χ.zero_of_le_dist (by
        simpa [dist_zero_right] using (not_le.1 fun h' ↦ h (mem_closedBall_zero_iff.2 h')).le)) _
    · exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport h)
  have hws : IsSmoothAlongFibres w univ :=
    IsSmoothAlongFibres.of_contDiff_param (g := fun v : (ℝ × (Fin p → ℝ)) × ℝ ↦ χ v.1 * v.2)
      ((χ.contDiff.comp contDiff_fst).mul contDiff_snd) ψ.continuous univ
  have hw₁ : ∀ e s, ‖e‖ < R₁ → s ∈ P₁ → w (e, s) = 1 := fun e s he hs ↦ by
    simp only [w, χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 he.le), hψ₁ hs, Pi.one_apply,
      mul_one]
  refine ⟨fun q ↦ 1 + w q * (f q - 1), fun q ↦ w q * g q, ?_,
    continuous_iff_continuousAt.2 fun q ↦ ?_, fun q hq ↦ ⟨?_, ?_⟩⟩
  · exact CobordismLow.DimensionTwo.isSmoothAlongFibres_cutoff (a := fun _ ↦ 1) hU hD hDU hws hw₀
      (IsSmoothAlongFibres.of_contDiff (g := fun _ : ℝ × (Fin p → ℝ) ↦ (1 : ℝ)) contDiff_const) hf
  · by_cases hq : q ∈ D
    · exact ((continuousOn_univ.1 hws.continuousOn).continuousAt).mul
        (hg.continuousAt (hU.mem_nhds (hDU hq)))
    · exact continuousAt_const.congr (eventually_of_mem (hD.isOpen_compl.mem_nhds hq)
        fun q' hq' ↦ by simp [hw₀ q' hq'] : (fun _ ↦ (0 : ℝ)) =ᶠ[𝓝 q] fun q ↦ w q * g q)
  · exact (isOpen_ball.eventually_mem (mem_ball_zero_iff.2
      ((mem_closedBall_zero_iff.1 hq.1).trans_lt hRR₁))).mono fun e he ↦ by
        simp [hw₁ e q.2 (mem_ball_zero_iff.1 he) hq.2]
  · simp [hw₁ q.1 q.2 ((mem_closedBall_zero_iff.1 hq.1).trans_lt hRR₁) hq.2]

/-- The zeros on a segment of a line of a family on all fibres are null when it is, near the
segment, equal to one which has finite order at each of its points. -/
theorem volume_zeros_line_eq_zero {R : ℝ} {F : (ℝ × (Fin p → ℝ)) × stdSimplex ℝ (Fin (l + 1)) → ℝ}
    (hF : IsSmoothAlongFibres F univ) (z : (Fin p → ℝ) × stdSimplex ℝ (Fin (l + 1))) (d : ℕ)
    (hFf : ∀ s ∈ Icc (-R) R, ∀ᶠ e in 𝓝 (linePoint s z).1, F (e, z.2) = f (e, z.2))
    (hord : ∀ s ∈ Icc (-R) R, ∃ i ≤ d,
      iteratedFDeriv ℝ i (fun e ↦ f (e, z.2)) (linePoint s z).1 (fun _ ↦ (1, 0)) ≠ 0) :
    volume {s | s ∈ Icc (-R) R ∧ F (linePoint s z) = 0} = 0 := by
  have hs2 : ∀ e, ContDiffAt ℝ ∞ (fun e ↦ F (e, z.2)) e := fun e ↦ hF.1 (e, z.2) trivial
  have hφ : ContDiff ℝ ∞ fun u ↦ F (linePoint u z) :=
    (contDiff_iff_contDiffAt.2 hs2).comp (contDiff_id.prodMk contDiff_const)
  refine Set.Finite.measure_zero (Finite.subset
    (CobordismLow.finite_zeros_of_exists_iteratedDeriv_ne_zero (r := d)
      (hφ.of_le (mod_cast le_top)) isCompact_Icc fun s hs _ ↦ ?_) fun s hs ↦ hs) _
  obtain ⟨i, hi, hne⟩ := hord s hs
  refine ⟨i, hi, ?_⟩
  have h := iteratedDeriv_line ((1 : ℝ), (0 : Fin p → ℝ)) isOpen_univ (fun e _ ↦ hs2 e) i
    (x := ((0 : ℝ), z.1)) (s := s) trivial
  rw [show (fun u : ℝ ↦ F (((0 : ℝ), z.1) + u • ((1 : ℝ), (0 : Fin p → ℝ)), z.2)) =
    fun u ↦ F (linePoint u z) from funext fun u ↦ by simp [linePoint]] at h
  rw [h, show ((0 : ℝ), z.1) + s • ((1 : ℝ), (0 : Fin p → ℝ)) = (s, z.1) by simp,
    (Filter.EventuallyEq.iteratedFDeriv ℝ (show (fun e ↦ F (e, z.2)) =ᶠ[𝓝 (s, z.1)]
      fun e ↦ f (e, z.2) from hFf s hs) i).eq_of_nhds]
  exact hne

/-- **Validity in a box.** A change of a family small with its derivative, and of the label,
supported in a larger box, makes the family valid along the axis on a
box and keeps a compact set of valid points. -/
theorem exists_axisBox (hU : IsOpen U) (hf : IsSmoothAlongFibres f U)
    (hg : ContinuousOn g U) (hV : IsCompact V) (hVU : V ⊆ U)
    (hv : ∀ q ∈ V, IsAxisValid f g q) {r R R' : ℝ} (hr : 0 < r) (hrR : r < R) (hRR' : R < R')
    {O P₁ K₀ : Set (stdSimplex ℝ (Fin (l + 1)))} (hO : IsOpen O) (hP₁ : IsCompact P₁)
    (hP₁O : P₁ ⊆ O) (hK₀ : IsCompact K₀) (hKP : K₀ ⊆ interior P₁)
    (hbox : closedBall (0 : ℝ × (Fin p → ℝ)) R' ×ˢ O ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ (h dg : (ℝ × (Fin p → ℝ)) × stdSimplex ℝ (Fin (l + 1)) → ℝ)
      (Z : Set ((ℝ × (Fin p → ℝ)) × stdSimplex ℝ (Fin (l + 1)))),
      IsSmoothAlongFibres h univ ∧ Continuous dg ∧ IsCompact Z ∧
      Z ⊆ closedBall 0 R' ×ˢ O ∧ (∀ q ∉ Z, h q = 0 ∧ dg q = 0) ∧
      (∀ q, |h q| ≤ ε ∧ ‖fibreDeriv h q‖ ≤ ε) ∧
      ∀ q ∈ V ∪ closedBall 0 r ×ˢ K₀,
        IsAxisValid (fun q ↦ f q + h q) (fun q ↦ g q + dg q) q := by
  have hR : 0 < R := hr.trans hrR
  obtain ⟨h₁, Z₁, d, hh₁, hZ₁, hZ₁O, h₁0, h₁s, h₁v, hord⟩ :=
    exists_finiteOrder_box hU hf hg hV hVU hv hR hRR' hO hP₁ hP₁O hbox (half_pos hε)
  set f₁ : (ℝ × (Fin p → ℝ)) × stdSimplex ℝ (Fin (l + 1)) → ℝ := fun q ↦ f q + h₁ q
  have hf₁ : IsSmoothAlongFibres f₁ U := hf.add (hh₁.mono (subset_univ _))
  obtain ⟨F₂, g₂, hF₂, hg₂, heq⟩ := exists_eq_near_box hU
    (isSmoothAlongFibres_axisDeriv hU hf₁) hg hR hRR' hO hP₁ hP₁O hbox
  have hline : ∀ q ∈ closedBall (0 : ℝ × (Fin p → ℝ)) R ×ˢ P₁,
      ∀ᶠ u in 𝓝 q.1.1, F₂ (linePoint u (lineParam q)) = axisDeriv f₁ (linePoint u (lineParam q)) :=
    fun q hq ↦ ((continuous_id.prodMk continuous_const :
      Continuous fun u : ℝ ↦ (u, q.1.2)).tendsto' q.1.1 q.1 rfl).eventually (heq q hq).1
  let Oz : Set ((Fin p → ℝ) × stdSimplex ℝ (Fin (l + 1))) := closedBall 0 R ×ˢ P₁
  have hbox₁ : ∀ {s : ℝ} {z}, s ∈ Icc (-R) R → z ∈ Oz →
      linePoint s z ∈ closedBall (0 : ℝ × (Fin p → ℝ)) R ×ˢ P₁ := fun hs hz ↦
    ⟨mem_closedBall_zero_iff.2 (max_le (abs_le.2 hs) (mem_closedBall_zero_iff.1 hz.1)), hz.2⟩
  have hnull : ∀ z ∈ Oz, volume {s | s ∈ Icc (-R) R ∧ F₂ (linePoint s z) = 0} = 0 := fun z hz ↦
    volume_zeros_line_eq_zero hF₂ z d
      (fun s hs ↦ (heq (linePoint s z) (hbox₁ hs hz)).1)
      fun s hs ↦ hord (linePoint s z) (hbox₁ hs hz)
  obtain ⟨h₂, g', Z₂, hh₂, hg', hZ₂, hZ₂O, hoff, h₂s, hval⟩ := Engine.exists_engine hF₂ hg₂
    (V := V ∩ closedBall 0 R ×ˢ P₁)
    (hV.inter_right (isClosed_closedBall.prod hP₁.isClosed))
    (fun q hq ↦ CobordismLow.DimensionTwo.IsValidAt.congr
      ((isValidPoint_axisDeriv_iff hU hf₁ (hVU hq.1)).2 (h₁v q hq.1))
      (hline q hq.2) (heq q hq.2).2)
    ((isCompact_closedBall (0 : Fin p → ℝ) R).prod hP₁)
    ((isCompact_closedBall (0 : Fin p → ℝ) r).prod hK₀)
    (by
      rw [interior_prod_eq]
      exact Set.prod_mono ((closedBall_subset_ball hrR).trans
        (interior_maximal ball_subset_closedBall isOpen_ball)) hKP)
    hr.le hrR hnull (half_pos hε)
  have hZ₂R : Z₂ ⊆ closedBall 0 R ×ˢ P₁ := fun q hq ↦ by
    obtain ⟨hs, hz⟩ := hZ₂O q hq
    exact hbox₁ (Ioo_subset_Icc_self hs) (interior_subset hz)
  have hf₂ : IsSmoothAlongFibres (fun q ↦ f₁ q + h₂ q) U := hf₁.add (hh₂.mono (subset_univ _))
  refine ⟨fun q ↦ h₁ q + h₂ q, fun q ↦ g' q - g₂ q, Z₁ ∪ Z₂, hh₁.add hh₂,
    hg'.sub hg₂, hZ₁.union hZ₂,
    union_subset hZ₁O (hZ₂R.trans (Set.prod_mono (closedBall_subset_closedBall hRR'.le) hP₁O)),
    fun q hq ↦ ?_, fun q ↦ ?_, fun q hq ↦ ?_⟩
  · obtain ⟨e₁, e₂⟩ := hoff q fun h ↦ hq (.inr h)
    simp [h₁0 q fun h ↦ hq (.inl h), e₁, e₂]
  · have hd : fibreDeriv (fun q ↦ h₁ q + h₂ q) q = fibreDeriv h₁ q + fibreDeriv h₂ q :=
      ((hh₁.hasFDerivAt (q := q) trivial).fun_add (hh₂.hasFDerivAt trivial)).fderiv
    refine ⟨(abs_add_le _ _).trans ?_, hd ▸ (norm_add_le _ _).trans ?_⟩
    · linarith [(h₁s q).1, (h₂s q).1]
    · linarith [(h₁s q).2, (h₂s q).2]
  have hfun : (fun q ↦ f q + (h₁ q + h₂ q)) = fun q ↦ f₁ q + h₂ q :=
    funext fun q ↦ (add_assoc _ _ _).symm
  rw [hfun]
  by_cases hin : q ∈ closedBall (0 : ℝ × (Fin p → ℝ)) R ×ˢ P₁
  · have hqU : q ∈ U := hbox ⟨closedBall_subset_closedBall hRR'.le hin.1, hP₁O hin.2⟩
    refine (isValidPoint_axisDeriv_iff hU hf₂ hqU).1
      (CobordismLow.DimensionTwo.IsValidAt.congr (hval q ?_) ?_ ?_)
    · refine hq.imp (fun h ↦ ⟨h, hin⟩) fun h ↦ ?_
      have hn := mem_closedBall_zero_iff.1 h.1
      exact ⟨abs_le.1 ((norm_fst_le q.1).trans hn),
        mem_closedBall_zero_iff.2 ((norm_snd_le q.1).trans hn), h.2⟩
    · have hc : Continuous fun u : ℝ ↦ linePoint u (lineParam q) := by
        unfold linePoint lineParam
        fun_prop
      filter_upwards [hline q hin,
        (hU.preimage hc).eventually_mem (show q.1.1 ∈ _ from hqU)] with u hu huU
      show _ = F₂ _ + fibreDeriv h₂ _ (1, 0)
      rw [hu]
      exact DFunLike.congr_fun
        ((hf₁.hasFDerivAt huU).fun_add (hh₂.hasFDerivAt trivial)).fderiv (1, 0)
    · change g q + (g' q - g₂ q) = g' q
      rw [(heq q hin).2]
      ring
  · have hqV : q ∈ V := hq.resolve_right fun h ↦ hin
      ⟨closedBall_subset_closedBall hrR.le h.1, interior_subset (hKP h.2)⟩
    have hqZ : q ∉ Z₂ := fun h ↦ hin (hZ₂R h)
    refine (h₁v q hqV).congr hZ₂.isClosed.isOpen_compl hqZ (fun y hy ↦ ?_) ?_
    · simp [f₁, (hoff y hy).1]
    · simp [(hoff q hqZ).2]

end CobordismGeneral.FramedFunctions
