import Canon.CobordismLow.DimensionTwo.Proofs.Engine.Simplex
import Canon.CobordismLow.DimensionTwo.Proofs.Generic.CutOff
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The engine on a box over a simplex

A family on the squares of an open set of parameters of a simplex, with null zeros on the lines of
the second variable, becomes valid over a smaller square and a compact set of parameters by the
derivative of a small function supported inside, which keeps a compact set of valid points.

## Main results

* `CobordismLow.DimensionTwo.exists_boxShift`: the change on a box.
-/

open Set Filter Function Canon.Bordism MeasureTheory Metric
open scoped ContDiff Topology

noncomputable section

namespace CobordismLow.DimensionTwo

/-- **The engine on a box.** A family smooth along fibres on the squares over an open set of
parameters becomes valid over a smaller square and a compact set of parameters by the derivative
in the first variable of a small function supported inside, keeping given valid points. -/
theorem exists_boxShift {l : ℕ} {ρ : ℝ} {U : Set (stdSimplex ℝ (Fin (l + 1)))} (hU : IsOpen U)
    {F g : (ℝ × ℝ) × stdSimplex ℝ (Fin (l + 1)) → ℝ}
    (hF : IsSmoothAlongFibres F (ball 0 ρ ×ˢ U)) (hg : ContinuousOn g (ball 0 ρ ×ˢ U)) {r R : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (hRρ : R < ρ) {K₀ P₁ : Set (stdSimplex ℝ (Fin (l + 1)))}
    (hK₀ : IsCompact K₀) (hP₁ : IsCompact P₁) (hKP : K₀ ⊆ interior P₁) (hPU : P₁ ⊆ U)
    {V : Set ((ℝ × ℝ) × stdSimplex ℝ (Fin (l + 1)))} (hV : IsCompact V)
    (hVsub : V ⊆ closedBall 0 R ×ˢ P₁) (hvalid : ∀ q ∈ V, IsValidPoint F g q)
    (hnull : ∀ y ∈ Icc (-R) R, ∀ p ∈ P₁,
      volume {s | s ∈ Icc (-R) R ∧ F ((s, y), p) = 0} = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (h g' : (ℝ × ℝ) × stdSimplex ℝ (Fin (l + 1)) → ℝ)
      (Z : Set ((ℝ × ℝ) × stdSimplex ℝ (Fin (l + 1)))),
      IsSmoothAlongFibres h univ ∧ ContinuousOn g' (ball 0 ρ ×ˢ U) ∧ IsCompact Z ∧
      Z ⊆ ball 0 R ×ˢ interior P₁ ∧ (∀ q ∉ Z, h q = 0 ∧ g' q = g q) ∧
      (∀ q, |h q| ≤ ε ∧ ‖fibreDeriv h q‖ ≤ ε) ∧
      ∀ q ∈ V ∪ closedBall 0 r ×ˢ K₀,
        IsValidPoint (fun q ↦ F q + fibreDeriv h q (1, 0)) g' q := by
  -- cut-offs
  obtain ⟨R₁, hRR₁, hR₁ρ⟩ := exists_between hRρ
  obtain ⟨R₂, hR₁₂, hR₂ρ⟩ := exists_between hR₁ρ
  let χ : ContDiffBump (0 : ℝ × ℝ) := ⟨R₁, R₂, by linarith, hR₁₂⟩
  obtain ⟨ψ, hψs, hψ₁, -⟩ := exists_tsupport_one_of_isOpen_isClosed hU isClosed_closure.isCompact
    hP₁.isClosed hPU
  let D : Set ((ℝ × ℝ) × stdSimplex ℝ (Fin (l + 1))) := closedBall 0 R₂ ×ˢ tsupport ψ
  have hD : IsClosed D := isClosed_closedBall.prod (isClosed_tsupport ψ)
  have hDU : D ⊆ ball 0 ρ ×ˢ U := prod_mono (closedBall_subset_ball hR₂ρ) hψs
  let w : (ℝ × ℝ) × stdSimplex ℝ (Fin (l + 1)) → ℝ := fun q ↦ χ q.1 * ψ q.2
  have hw₀ : ∀ q ∉ D, w q = 0 := fun q hq ↦ by
    rcases not_and_or.1 hq with h | h
    · exact mul_eq_zero_of_left (χ.zero_of_le_dist (by
        simpa [dist_zero_right] using (not_le.1 fun h' ↦ h (mem_closedBall_zero_iff.2 h')).le)) _
    · exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport h)
  have hopen : IsOpen (ball (0 : ℝ × ℝ) ρ ×ˢ U) := isOpen_ball.prod hU
  let f₁ : (ℝ × ℝ) × stdSimplex ℝ (Fin (l + 1)) → ℝ := fun q ↦ 1 + w q * (F q - 1)
  let g₁ : (ℝ × ℝ) × stdSimplex ℝ (Fin (l + 1)) → ℝ := fun q ↦ w q * g q
  have hwc : Continuous w :=
    (χ.continuous.comp continuous_fst).mul (ψ.continuous.comp continuous_snd)
  have hf₁ : IsSmoothAlongFibres f₁ univ := isSmoothAlongFibres_cutoff (a := fun _ ↦ 1) hopen hD
    hDU (IsSmoothAlongFibres.of_contDiff_param (g := fun v : (ℝ × ℝ) × ℝ ↦ χ v.1 * v.2)
      ((χ.contDiff.comp contDiff_fst).mul contDiff_snd) ψ.continuous univ) hw₀
    (IsSmoothAlongFibres.of_contDiff (g := fun _ : ℝ × ℝ ↦ (1 : ℝ)) contDiff_const) hF
  have hg₁ : Continuous g₁ := continuous_iff_continuousAt.2 fun q ↦ by
    by_cases hq : q ∈ D
    · exact hwc.continuousAt.mul (hg.continuousAt (hopen.mem_nhds (hDU hq)))
    · exact continuousAt_const.congr (eventually_of_mem (hD.isOpen_compl.mem_nhds hq)
        fun q' hq' ↦ by simp [g₁, hw₀ q' hq'] : (fun _ ↦ (0 : ℝ)) =ᶠ[𝓝 q] g₁)
  -- nothing has changed on the smaller squares
  have hw₁ : ∀ s x, ∀ p ∈ P₁, (s, x) ∈ closedBall (0 : ℝ × ℝ) R₁ → w ((s, x), p) = 1 :=
    fun s x p hp he ↦ by
      simp only [w, χ.one_of_mem_closedBall he, hψ₁ hp, Pi.one_apply, mul_one]
  have heq : ∀ q ∈ closedBall (0 : ℝ × ℝ) R ×ˢ P₁,
      (fun u ↦ f₁ ((u, q.1.2), q.2)) =ᶠ[𝓝 q.1.1] (fun u ↦ F ((u, q.1.2), q.2)) ∧ g₁ q = g q := by
    rintro ⟨⟨s, x⟩, p⟩ ⟨he, hp⟩
    simp only [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs] at he
    refine ⟨eventually_of_mem ((isOpen_lt continuous_abs continuous_const).mem_nhds
      (show |s| < R₁ by linarith [he.1])) fun u hu ↦ ?_, ?_⟩
    · simp only [mem_ofPred_eq] at hu
      have := hw₁ u x p hp (mem_closedBall_zero_iff.2 (max_le hu.le (he.2.trans hRR₁.le)))
      simp [f₁, this]
    · have := hw₁ s x p hp
        (mem_closedBall_zero_iff.2 (max_le (he.1.trans hRR₁.le) (he.2.trans hRR₁.le)))
      simp [g₁, this]
  obtain ⟨h, g', Z, hh, hg', hZ, hZO, hoff, hsmall, hval⟩ := exists_engine_stdSimplex hf₁ hg₁ hV
    (fun q hq ↦ IsValidAt.congr (hvalid q hq) (heq q (hVsub hq)).1 (heq q (hVsub hq)).2)
    ((isCompact_Icc (a := -R) (b := R)).prod hP₁) ((isCompact_Icc (a := -r) (b := r)).prod hK₀)
    (by
      rw [interior_prod_eq, interior_Icc]
      exact prod_mono (Icc_subset_Ioo (by linarith) hrR) hKP) hr hrR
    (fun z hz ↦ measure_mono_null (fun s hs ↦ by
      refine ⟨hs.1, ?_⟩
      have := (heq (linePoint s z) ⟨mem_closedBall_zero_iff.2
        (max_le (abs_le.2 hs.1) (abs_le.2 hz.1)), hz.2⟩).1.eq_of_nhds
      exact this.symm.trans hs.2) (hnull z.1 hz.1 z.2 hz.2)) hε
  have hZ' : Z ⊆ ball 0 R ×ˢ interior P₁ := fun q hq ↦ by
    obtain ⟨h₁, h₂⟩ := hZO q hq
    rw [interior_prod_eq, interior_Icc] at h₂
    exact ⟨mem_ball_zero_iff.2 (max_lt (abs_lt.2 h₁) (abs_lt.2 h₂.1)), h₂.2⟩
  refine ⟨h, fun q ↦ g q + (g' q - g₁ q), Z, hh, hg.add (hg'.sub hg₁).continuousOn, hZ, hZ',
    fun q hq ↦ ⟨(hoff q hq).1, by simp [(hoff q hq).2]⟩, hsmall, fun q hq ↦ ?_⟩
  have hq' : q ∈ closedBall (0 : ℝ × ℝ) R ×ˢ P₁ :=
    hq.elim (fun hq ↦ hVsub hq) fun hq ↦
      ⟨closedBall_subset_closedBall hrR.le hq.1, interior_subset (hKP hq.2)⟩
  refine IsValidAt.congr (hval q (hq.imp id fun hq ↦ ?_))
    ((heq q hq').1.mono fun u hu ↦ ?_) (by simp [(heq q hq').2])
  · have := mem_closedBall_zero_iff.1 hq.1
    simp only [Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le] at this
    exact ⟨this.1, this.2, hq.2⟩
  · show F _ + _ = f₁ _ + _
    rw [show f₁ ((u, q.1.2), q.2) = F ((u, q.1.2), q.2) from hu]

end CobordismLow.DimensionTwo
