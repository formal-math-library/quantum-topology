/-
The right hand sides of a linear flow equation as an annihilator.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.EndGap
import Canon.Lemmas.Analysis.SemilinearFlow.Weak
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.AdjointKernel

/-!
# The cokernel of a linear flow equation

Let `D` be a diagonal operator on a Hilbert space whose eigenvalues leave every bounded set, and let
the operators `B(t)`, symmetric or not, converge exponentially to `B₀` and `B₁`.  If `D + B₀` and
`D + B₁` have no imaginary eigenvalues, then a linear functional on the bounded paths which kills
the right hand sides of `v' + D v + B(t) v = f` is the pairing with a decaying solution of the
adjoint equation `g' = D g + B(t)ᵀ g`.

## Main results

* `SemilinearFlow.isTransposedEnd`: the Green operator of the adjoint end is the transpose in
  reversed time.
* `SemilinearFlow.exists_adjoint_of_annihilates`: the functionals.
-/

open MeasureTheory
open FarTopology.InstantonClosed.Cylinder
open FurtherProofs.InstantonKnot
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace SemilinearFlow

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H}
  {lam : ι → ℝ}

/-- **The transposed end.**  The Green operators of two ends with transposed terms of order zero are
transposed in reversed time. -/
theorem isTransposedEnd (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|) {B B' : H →L[ℝ] H}
    (hB : ∀ x y, ⟪B x, y⟫ = ⟪x, B' y⟫) {μ κ : ℝ} {G G' : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)}
    (hκ : 0 < κ) (hκμ : κ < μ)
    (hg : IsEndGap (Finsupp.linearCombination ℝ b)
      (Finsupp.linearCombination ℝ fun k => lam k • b k) B μ)
    (hG : IsEndOperator (Finsupp.linearCombination ℝ b)
      (Finsupp.linearCombination ℝ fun k => lam k • b k) B G)
    (hG' : IsEndOperator (Finsupp.linearCombination ℝ b)
      (Finsupp.linearCombination ℝ fun k => lam k • b k) B' G') :
    IsTransposedEnd (Finsupp.linearCombination ℝ b)
      (Finsupp.linearCombination ℝ fun k => lam k • b k) κ B B' G G' := by
  have := countable_of_eigenvalues hfin
  have hdec {f : ℝ →ᵇ H} := hg.isDecayingPath hG hκ.le hκμ (f := f)
  refine ⟨hG, hdec, hB, fun {f} hf h => ?_⟩
  set v := G f
  set u := reverseTime H (G' (reverseTime H h))
  set Bv := mulOp (BoundedContinuousFunction.const ℝ B) v
  set Bu := mulOp (BoundedContinuousFunction.const ℝ B') u
  have h1 : IsSolution b lam (f - Bv : ℝ →ᵇ H) v := isWeak_iff_isSolution.1 (hG.isWeak f)
  have h2 : IsSolution b (-lam) (Bu - h : ℝ →ᵇ H) u := fun k t =>
    ((isWeak_iff_isSolution.1 (hG'.isWeak (reverseTime H h)) k (-t)).comp t
      (hasDerivAt_neg t)).congr_deriv (by simp [Bu, u, inner_sub_right]; ring)
  have hint {x : ℝ →ᵇ H} (hx : IsDecayingPath κ x) (y : ℝ →ᵇ H) :
      Integrable fun t => ⟪x t, y t⟫ := by
    simpa only [real_inner_comm] using hx.integrable_inner hκ x.continuous y
  have hBv : IsDecayingPath κ Bv := (hdec hf).of_norm_le (norm_nonneg B) fun t => B.le_opNorm _
  have h3 := h1.integral_inner hκ h2 (by
    rw [BoundedContinuousFunction.coe_sub, sub_eq_add_neg]
    exact hf.add (hBv.of_norm_le zero_le_one fun t => by simp)) (hdec hf)
  have h4 : ∫ t, ⟪Bv t, u t⟫ = ∫ t, ⟪v t, Bu t⟫ := by simp [Bv, Bu, hB]
  simp only [BoundedContinuousFunction.sub_apply, inner_sub_left, inner_sub_right] at h3
  rw [integral_sub (hint hf u) (hint hBv u), integral_sub (hint (hdec hf) Bu) (hint (hdec hf) h),
    h4] at h3
  linarith

variable [CompleteSpace H]

/-- The adjoint has no imaginary eigenvalues either. -/
theorem not_isEigenvalueAt_adjoint (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|)
    {B : H →L[ℝ] H} (hB : ∀ τ, ¬ IsEigenvalueAt b lam B 0 τ) (τ : ℝ) :
    ¬ IsEigenvalueAt b lam (ContinuousLinearMap.adjoint B) 0 τ := by
  obtain ⟨c, hc, h⟩ := exists_isClear hfin (isCompact_singleton (x := 0)) (by simpa using hB)
  have h' := h 0 rfl
  rw [zero_smul, sub_zero] at h'
  exact (h'.adjoint hfin hc).not_isEigenvalueAt hc τ

/-- An end without imaginary eigenvalues and its adjoint are transposed. -/
private theorem exists_isTransposedEnd (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|)
    {B : H →L[ℝ] H} (hB : ∀ τ, ¬ IsEigenvalueAt b lam B 0 τ) : ∃ μ > 0, ∀ κ > 0, κ < μ → ∃ G G',
      IsTransposedEnd (Finsupp.linearCombination ℝ b)
        (Finsupp.linearCombination ℝ fun k => lam k • b k) κ B (ContinuousLinearMap.adjoint B)
          G G' ∧
      IsTransposedEnd (Finsupp.linearCombination ℝ b)
        (Finsupp.linearCombination ℝ fun k => lam k • b k) κ (ContinuousLinearMap.adjoint B) B
          G' G := by
  obtain ⟨μ, hμ⟩ := exists_isEndGap hfin hB
  obtain ⟨μ', hμ'⟩ := exists_isEndGap hfin (not_isEigenvalueAt_adjoint hfin hB)
  obtain ⟨G, hG⟩ := hμ.exists_end 0 (by simpa using hμ.pos)
  obtain ⟨G', hG'⟩ := hμ'.exists_end 0 (by simpa using hμ'.pos)
  rw [zero_smul, add_zero] at hG hG'
  exact ⟨min μ μ', lt_min hμ.pos hμ'.pos, fun κ hκ hκμ => ⟨G, G',
    isTransposedEnd hfin (fun x y => (ContinuousLinearMap.adjoint_inner_right B x y).symm) hκ
      (hκμ.trans_le (min_le_left _ _)) hμ hG hG',
    isTransposedEnd hfin (fun x y => ContinuousLinearMap.adjoint_inner_left B y x) hκ
      (hκμ.trans_le (min_le_right _ _)) hμ' hG' hG⟩⟩

/-- **The cokernel.**  What is missing from the image is a decaying solution of the adjoint
equation. -/
theorem exists_adjoint_of_annihilates (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|)
    {B : ℝ →ᵇ (H →L[ℝ] H)} {B₀ B₁ : H →L[ℝ] H} (hB₀ : ∀ τ, ¬ IsEigenvalueAt b lam B₀ 0 τ)
    (hB₁ : ∀ τ, ¬ IsEigenvalueAt b lam B₁ 0 τ) {C δ : ℝ} (hδ : 0 < δ)
    (h₀ : ∀ t ≤ 0, ‖B t - B₀‖ ≤ C * Real.exp (-δ * |t|))
    (h₁ : ∀ t, 0 ≤ t → ‖B t - B₁‖ ≤ C * Real.exp (-δ * |t|)) :
    ∃ κ > 0, ∀ φ : (ℝ →ᵇ H) →ₗ[ℝ] ℝ,
      (∀ f v : ℝ →ᵇ H, IsSolution b lam (fun t => f t - B t (v t)) v → φ f = 0) →
      ∃ g : ℝ →ᵇ H, IsDecayingPath κ g ∧
        IsSolution b (-lam) (fun t => ContinuousLinearMap.adjoint (B t) (g t)) g ∧
        ∀ f, φ f = ∫ t, ⟪f t, g t⟫ := by
  obtain ⟨μ₀, hμ₀, hend₀⟩ := exists_isTransposedEnd hfin hB₀
  obtain ⟨μ₁, hμ₁, hend₁⟩ := exists_isTransposedEnd hfin hB₁
  set κ := min δ (min μ₀ μ₁ / 2)
  have hμ : min μ₀ μ₁ / 2 < min μ₀ μ₁ := half_lt_self (lt_min hμ₀ hμ₁)
  have hκ : 0 < κ := lt_min hδ (half_pos (lt_min hμ₀ hμ₁))
  obtain ⟨G₀, G₀', hG₀, hG₀'⟩ := hend₀ κ hκ
    ((min_le_right _ _).trans_lt (hμ.trans_le (min_le_left _ _)))
  obtain ⟨G₁, G₁', hG₁, hG₁'⟩ := hend₁ κ hκ
    ((min_le_right _ _).trans_lt (hμ.trans_le (min_le_right _ _)))
  have hexp (t : ℝ) : C * Real.exp (-δ * |t|) ≤ max C 0 * Real.exp (-κ * |t|) :=
    mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 (by
      nlinarith [abs_nonneg t, min_le_left δ (min μ₀ μ₁ / 2)])) (Real.exp_pos _).le
        (le_max_right _ _)
  have hdiag (φ : ι →₀ ℝ) : IsDiagonal b lam (Finsupp.linearCombination ℝ b φ)
      (Finsupp.linearCombination ℝ (fun k => lam k • b k) φ) := fun k => by
    classical
    have h := orthonormal_iff_ite.1 b.orthonormal
    simp [Finsupp.linearCombination_apply, Finsupp.sum, inner_sum, inner_smul_right, h, mul_comm]
  refine ⟨κ, hκ, fun φ hφ => ?_⟩
  obtain ⟨g, hg, hgw, hgφ⟩ := exists_adjoint_of_endOperators
    (B' := B.comp _ (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := H) (F := H)).lipschitz)
    (fun φ ψ => (hdiag φ).inner_eq (hdiag ψ))
    (fun t x y => (ContinuousLinearMap.adjoint_inner_right (B t) x y).symm) hG₁ hG₁' hG₀ hG₀' hκ
    (fun t ht => (h₁ t ht).trans (hexp t)) (fun t ht => (h₀ t ht).trans (hexp t))
    fun f v h => hφ f v (isWeak_iff_isSolution.1 h)
  refine ⟨g, hg, fun k t => ?_, hgφ⟩
  have h := (isWeak_iff_isSolution.1 hgw k (-t)).comp t (hasDerivAt_neg t)
  simpa [Function.comp_def, inner_neg_right, sub_eq_add_neg, add_comm] using h

end SemilinearFlow
