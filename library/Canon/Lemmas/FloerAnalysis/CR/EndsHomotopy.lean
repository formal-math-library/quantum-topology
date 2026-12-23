/-
The index of Cauchy-Riemann operators with real boundary values and general ends, by homotopy.
-/
import Canon.Lemmas.FloerAnalysis.CR.EquicontinuousReps
import Canon.Lemmas.FloerAnalysis.CR.ModelFredholm
import Canon.Lemmas.FloerAnalysis.LP.StripComplete

/-!
# The index by homotopy of the ends

When the limit terms at the two ends of the strip are joined to diagonal ones through terms whose
translation invariant operators are all bounded below, the operator is Fredholm and its index is
that of the diagonal model: the operators along the homotopy are semi-Fredholm and depend
continuously on the parameter.

## Main results

* `FloerAnalysis.CR.norm_zeroOrder_le_of_le`: a bound on a term of order zero bounds its operator.
* `FloerAnalysis.CR.isFredholm_index_eq_of_ends_homotopy`: the index.
-/

open scoped ENNReal ContDiff Topology
open MeasureTheory Set

noncomputable section

namespace FloerAnalysis.CR

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The operator of a term of order zero is bounded by the size of the term. -/
theorem norm_zeroOrder_le_of_le {F₀ F₁ : ℝ → Submodule ℝ (Fin d → ℂ)}
    {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : ContinuousOn A (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖A x‖ ≤ K) :
    ‖zeroOrder (F₀ := F₀) (F₁ := F₁) (p := p) A‖ ≤ K := by
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun ξ => Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [zeroOrder_ae_eq hA ⟨K, hb⟩ ξ, rep_ae_eq ξ, ae_mem_strip] with x h₁ h₂ hx
  rw [h₁, ← h₂]
  exact ((A x).le_of_opNorm_le (hb x hx) _).trans
    (mul_le_mul_of_nonneg_left (norm_fst_le _) hK)

/-- **The index with general ends.**  For real boundary values, limit terms `P 1` and `M 1` joined
to `i diag b` and `i diag a` through terms with translation invariant operators bounded below give
the index of the diagonal model. -/
theorem isFredholm_index_eq_of_ends_homotopy (hp : 2 < p) (hp' : p ≠ ⊤)
    {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hS : ContinuousOn S (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))
    (hSb : ∃ C, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖S x‖ ≤ C)
    {P M : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hPc : ContinuousOn (fun z : ℝ × ℝ => P z.1 z.2) (Icc 0 1 ×ˢ Icc 0 1))
    (hMc : ContinuousOn (fun z : ℝ × ℝ => M z.1 z.2) (Icc 0 1 ×ˢ Icc 0 1))
    (htop : ∀ ε > 0, ∃ R, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), R ≤ x.2 →
      ‖S x - P 1 x.1‖ ≤ ε)
    (hbot : ∀ ε > 0, ∃ R, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), x.2 ≤ R →
      ‖S x - M 1 x.1‖ ≤ ε)
    {a b : Fin d → ℝ} (ha : ∀ k, ∀ n : ℤ, a k ≠ n * Real.pi)
    (hb : ∀ k, ∀ n : ℤ, b k ≠ n * Real.pi)
    (hP0 : ∀ s ∈ Icc (0 : ℝ) 1, P 0 s = diagTerm (fun k _ => b k) (0, 0))
    (hM0 : ∀ s ∈ Icc (0 : ℝ) 1, M 0 s = diagTerm (fun k _ => a k) (0, 0))
    (hPbd : ∀ τ ∈ Icc (0 : ℝ) 1, ∃ C, ∀ ξ : stripBoundarySpace (fun _ => realSubspace d)
      (fun _ => realSubspace d) p, ‖ξ‖ ≤ C * ‖crOperator (fun x => P τ x.1) ξ‖)
    (hMbd : ∀ τ ∈ Icc (0 : ℝ) 1, ∃ C, ∀ ξ : stripBoundarySpace (fun _ => realSubspace d)
      (fun _ => realSubspace d) p, ‖ξ‖ ≤ C * ‖crOperator (fun x => M τ x.1) ξ‖) :
    (crOperator (F₀ := fun _ => realSubspace d) (F₁ := fun _ => realSubspace d) (p := p)
        S).IsFredholm ∧
      (crOperator (F₀ := fun _ => realSubspace d) (F₁ := fun _ => realSubspace d) (p := p)
        S).toLinearMap.index = ∑ k, ⌊b k / Real.pi⌋ - ∑ k, ⌊a k / Real.pi⌋ := by
  have := completeSpace_stripBoundarySpace (p := p) hp hp'
    (fun _ => realSubspace d) fun _ => realSubspace d
  have hrep := hasEquicontinuousReps (d := d) hp hp'
    (fun _ => realSubspace d) fun _ => realSubspace d
  set θ : ℝ → ℝ := fun t => Real.smoothTransition ((t + 1) / 2) with hθ
  have hθc : Continuous θ := Real.smoothTransition.continuous.comp (by fun_prop)
  have hθ1 : ∀ t, |θ t| ≤ 1 ∧ |1 - θ t| ≤ 1 := fun t => by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _),
      abs_of_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one _))]
    exact ⟨Real.smoothTransition.le_one _, sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  have hθp : ∀ t ≥ (1 : ℝ), θ t = 1 := fun t ht =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hθm : ∀ t ≤ (-1 : ℝ), θ t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  set A : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    fun τ x => (1 - θ x.2) • M τ x.1 + θ x.2 • P τ x.1 with hA
  have hA1 : ∀ τ (x : ℝ × ℝ), 1 ≤ x.2 → A τ x = P τ x.1 := fun τ x hx => by
    ext v
    simp [hA, hθp _ hx]
  have hA0 : ∀ τ (x : ℝ × ℝ), x.2 ≤ -1 → A τ x = M τ x.1 := fun τ x hx => by
    ext v
    simp [hA, hθm _ hx]
  have hslice : ∀ {Q : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
      ContinuousOn (fun z : ℝ × ℝ => Q z.1 z.2) (Icc 0 1 ×ˢ Icc 0 1) → ∀ τ ∈ Icc (0 : ℝ) 1,
      ContinuousOn (Q τ) (Icc 0 1) := fun hQ τ hτ =>
    hQ.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs => ⟨hτ, hs⟩
  have hAc : ∀ τ ∈ Icc (0 : ℝ) 1, ContinuousOn (A τ) (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
    fun τ hτ => ((continuous_const.sub (hθc.comp continuous_snd)).continuousOn.smul
      ((hslice hMc τ hτ).comp continuous_fst.continuousOn fun x hx => hx.1)).add
      ((hθc.comp continuous_snd).continuousOn.smul
        ((hslice hPc τ hτ).comp continuous_fst.continuousOn fun x hx => hx.1))
  have hAb : ∀ τ ∈ Icc (0 : ℝ) 1,
      ∃ C, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖A τ x‖ ≤ C := fun τ hτ => by
    obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image (hslice hMc τ hτ).norm
    obtain ⟨K', hK'⟩ := isCompact_Icc.bddAbove_image (hslice hPc τ hτ).norm
    refine ⟨K + K', fun x hx => (norm_add_le _ _).trans (add_le_add ?_ ?_)⟩
    · rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hθ1 x.2).2).trans (hK ⟨x.1, hx.1, rfl⟩)
    · rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hθ1 x.2).1).trans (hK' ⟨x.1, hx.1, rfl⟩)
  have hsemi : ∀ τ ∈ Icc (0 : ℝ) 1,
      FiniteDimensional ℝ (crOperator (F₀ := fun _ => realSubspace d)
        (F₁ := fun _ => realSubspace d) (p := p) (A τ)).ker ∧
      IsClosed ((crOperator (F₀ := fun _ => realSubspace d) (F₁ := fun _ => realSubspace d)
        (p := p) (A τ)).range : Set (Lp (Fin d → ℂ) p
          (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))))) := fun τ hτ =>
    semiFredholm_of_ends (hAc τ hτ) (hAb τ hτ) (hslice hPc τ hτ) (hslice hMc τ hτ)
      (fun ε hε => ⟨1, fun x _ hx => by simp [hA1 τ x hx, hε.le]⟩)
      (fun ε hε => ⟨-1, fun x _ hx => by simp [hA0 τ x hx, hε.le]⟩)
      (exists_norm_le_dbar_add hp.le hp') (hPbd τ hτ) (hMbd τ hτ)
      fun B hB hBb hB0 => isCompactOperator_zeroOrder hrep hB hBb hB0
  -- the diagonal model
  set κ : Fin d → ℝ → ℝ := fun k t => a k + θ t * (b k - a k) with hκ
  have hend : ∀ k, HasEndValues (κ k) (a k) (b k) 1 := fun k =>
    { continuous := continuous_const.add (hθc.mul continuous_const)
      nonneg := zero_le_one
      left := fun t ht => by simp [hκ, hθm t ht]
      right := fun t ht => by simp [hκ, hθp t ht] }
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hdiag : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), diagTerm κ x = A 0 x := fun x hx => by
    refine ContinuousLinearMap.ext fun v => funext fun k => ?_
    simp only [hA, hκ, add_apply, smul_apply, hP0 _ hx.1, hM0 _ hx.1, diagTerm_apply,
      Pi.add_apply, Pi.smul_apply, Complex.real_smul]
    push_cast
    ring
  obtain ⟨hκc, hκb⟩ := diagTerm_props hend
  have hsame : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), R ≤ |x.2| →
      ‖diagTerm κ x - A 0 x‖ ≤ ε := fun ε hε => ⟨0, fun x hx _ => by simp [hdiag x hx, hε.le]⟩
  have hclosed : IsClosed ((crOperator (F₀ := fun _ => realSubspace d)
      (F₁ := fun _ => realSubspace d) (p := p) (diagTerm κ)).range : Set (Lp (Fin d → ℂ) p
        (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))))) := by
    refine (semiFredholm_of_ends hκc hκb (hslice hPc 0 h0) (hslice hMc 0 h0)
      (fun ε hε => ⟨1, fun x hx hxt => ?_⟩) (fun ε hε => ⟨-1, fun x hx hxt => ?_⟩)
      (exists_norm_le_dbar_add hp.le hp') (hPbd 0 h0) (hMbd 0 h0)
      fun B hB hBb hB0 => isCompactOperator_zeroOrder hrep hB hBb hB0).2
    · simp [hdiag x hx, hA1 0 x hxt, hε.le]
    · simp [hdiag x hx, hA0 0 x hxt, hε.le]
  have hκs : ∀ k, ContDiff ℝ ∞ (κ k) := fun k =>
    contDiff_const.add ((Real.smoothTransition.contDiff.comp
      ((contDiff_id.add contDiff_const).div_const 2)).mul contDiff_const)
  obtain ⟨hF, hI⟩ :=
    isFredholm_index_diagTerm_of_isClosed_range hp' hrep hκs hend ha hb hclosed
  obtain ⟨hF0, hI0⟩ := isFredholm_index_eq_of_sub_tendsto hrep (hAc 0 h0) (hAb 0 h0) hκc hκb
    (fun ε hε => ⟨0, fun x hx _ => by simp [hdiag x hx, hε.le]⟩) hF
  -- continuity along the homotopy
  have hcont : Continuous fun τ : Icc (0 : ℝ) 1 => crOperator (F₀ := fun _ => realSubspace d)
      (F₁ := fun _ => realSubspace d) (p := p) (A τ) := by
    refine continuous_iff_continuousAt.2 fun τ => ?_
    refine (tendsto_iff_norm_sub_tendsto_zero (E :=
      stripBoundarySpace (fun _ => realSubspace d) (fun _ => realSubspace d) p →L[ℝ]
        Lp (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))))).2 ?_
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hu := fun {Q : ℝ → ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
        (hQ : ContinuousOn (fun z : ℝ × ℝ => Q z.1 z.2) (Icc 0 1 ×ˢ Icc 0 1)) =>
      Metric.uniformContinuousOn_iff.1
        ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hQ) (ε / 3)
        (by positivity)
    obtain ⟨δ, hδ, hδP⟩ := hu hPc
    obtain ⟨δ', hδ', hδM⟩ := hu hMc
    filter_upwards [Metric.ball_mem_nhds τ (lt_min hδ hδ')] with σ hσ
    rw [Metric.mem_ball] at hσ
    rw [Real.dist_0_eq_abs]
    refine (abs_of_nonneg (ContinuousLinearMap.opNorm_nonneg _)).trans_lt ?_
    rw [crOperator_eq_add_zeroOrder (hAc σ σ.2) (hAb σ σ.2) (hAc τ τ.2) (hAb τ τ.2),
      add_sub_cancel_left]
    refine (norm_zeroOrder_le_of_le ((hAc σ σ.2).sub (hAc τ τ.2))
      (show 0 ≤ 2 * ε / 3 by positivity) fun x hx => ?_).trans_lt (by linarith)
    have hd : ∀ (r : ℝ) (s : Icc (0 : ℝ) 1), dist ((s : ℝ), r) ((τ : ℝ), r) = dist s τ :=
      fun r s => by simp [Prod.dist_eq, Subtype.dist_eq]
    have e1 := hδP ((σ : ℝ), x.1) ⟨σ.2, hx.1⟩ ((τ : ℝ), x.1) ⟨τ.2, hx.1⟩
      (by rw [hd]; exact hσ.trans_le (min_le_left _ _))
    have e2 := hδM ((σ : ℝ), x.1) ⟨σ.2, hx.1⟩ ((τ : ℝ), x.1) ⟨τ.2, hx.1⟩
      (by rw [hd]; exact hσ.trans_le (min_le_right _ _))
    rw [dist_eq_norm] at e1 e2
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    simp only [Pi.sub_apply, hA, sub_apply, add_apply, smul_apply, add_sub_add_comm, ← smul_sub]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine (add_le_add (mul_le_of_le_one_left (norm_nonneg _) (hθ1 x.2).2)
      (mul_le_of_le_one_left (norm_nonneg _) (hθ1 x.2).1)).trans ?_
    rw [← sub_apply, ← sub_apply]
    have := (M σ x.1 - M τ x.1).le_of_opNorm_le e2.le v
    have := (P σ x.1 - P τ x.1).le_of_opNorm_le e1.le v
    linarith
  obtain ⟨hF1, hI1⟩ := isFredholm_index_eq_of_preconnected hcont (fun τ => hsemi τ τ.2)
    (t₀ := ⟨0, h0⟩) hF0 ⟨1, right_mem_Icc.2 zero_le_one⟩
  have h1 : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), R ≤ |x.2| →
      ‖S x - A 1 x‖ ≤ ε := fun ε hε => by
    obtain ⟨R, hR⟩ := htop ε hε
    obtain ⟨R', hR'⟩ := hbot ε hε
    refine ⟨max 1 (max R (-R')), fun x hx hxt => ?_⟩
    rcases le_or_gt 0 x.2 with h | h
    · rw [abs_of_nonneg h] at hxt
      rw [hA1 1 x ((le_max_left _ _).trans hxt)]
      exact hR x hx (((le_max_left _ _).trans (le_max_right _ _)).trans hxt)
    · rw [abs_of_neg h] at hxt
      rw [hA0 1 x (by linarith [(le_max_left _ _).trans hxt])]
      exact hR' x hx (by linarith [((le_max_right _ _).trans (le_max_right _ _)).trans hxt])
  obtain ⟨hFS, hIS⟩ := isFredholm_index_eq_of_sub_tendsto hrep hS hSb
    (hAc 1 (right_mem_Icc.2 zero_le_one)) (hAb 1 (right_mem_Icc.2 zero_le_one)) h1 hF1
  exact ⟨hFS, by rw [hIS, hI1, hI0, hI]⟩

end FloerAnalysis.CR
