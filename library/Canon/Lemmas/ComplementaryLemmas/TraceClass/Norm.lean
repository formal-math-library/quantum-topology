/-
The Hilbert–Schmidt norm, and an operator that has an eigenbasis of its range and is not
Hilbert–Schmidt.
-/
import Canon.Lemmas.ComplementaryLemmas.TraceClass.HilbertSchmidt
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The Hilbert–Schmidt norm

The root of the sum `∑ ‖T eᵢ‖²` along any Hilbert basis is a norm on the Hilbert–Schmidt operators.
It is at least the operator norm and is the same for the adjoint.  A bounded operator whose range
has an orthonormal eigenbasis with summable eigenvalues need not be Hilbert–Schmidt, unless it is
normal.

## Main statements

* `ComplementaryLemmas.TraceClass.norm_le_sqrt_tsum`.
* `ComplementaryLemmas.TraceClass.sqrt_tsum_add_le`.
* `ComplementaryLemmas.TraceClass.exists_eigenbasis_not_isHilbertSchmidt`.
-/

open scoped InnerProductSpace lp

namespace ComplementaryLemmas.TraceClass

open ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] {ι κ : Type*} {T S : E →L[𝕜] F}

/-- The Hilbert–Schmidt norm of a multiple, also when the sum diverges. -/
theorem sqrt_tsum_smul (b : HilbertBasis ι 𝕜 E) (c : 𝕜) :
    √(∑' i, ‖(c • T) (b i)‖ ^ 2) = ‖c‖ * √(∑' i, ‖T (b i)‖ ^ 2) := by
  simp only [smul_apply, norm_smul, mul_pow, tsum_mul_left]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg c)]

variable [CompleteSpace E]

/-- The sum `∑ ‖T eᵢ‖²` is the same for the adjoint, also when it diverges. -/
theorem tsum_norm_sq_adjoint [CompleteSpace F] (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 F) :
    ∑' j, ‖adjoint T (c j)‖ ^ 2 = ∑' i, ‖T (b i)‖ ^ 2 := by
  by_cases h : IsHilbertSchmidt T
  · have hb := (isHilbertSchmidt_iff_summable b).1 h
    have hc := (isHilbertSchmidt_iff_summable c).1 (isHilbertSchmidt_adjoint_iff.2 h)
    have := tsum_enorm_sq_adjoint b c T
    rw [tsum_enorm_sq_eq_ofReal hb, tsum_enorm_sq_eq_ofReal hc] at this
    exact ((ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ => by positivity)
      (tsum_nonneg fun _ => by positivity)).1 this).symm
  · rw [tsum_eq_zero_of_not_summable fun hs => h ((isHilbertSchmidt_iff_summable b).2 hs),
      tsum_eq_zero_of_not_summable fun hs =>
        h (isHilbertSchmidt_adjoint_iff.1 ((isHilbertSchmidt_iff_summable c).2 hs))]

/-- **The operator norm is at most the Hilbert–Schmidt norm.** -/
theorem norm_le_sqrt_tsum (b : HilbertBasis ι 𝕜 E) (hT : IsHilbertSchmidt T) :
    ‖T‖ ≤ √(∑' i, ‖T (b i)‖ ^ 2) := by
  refine T.opNorm_le_bound (Real.sqrt_nonneg _) fun x => ?_
  rw [← Real.sqrt_sq (norm_nonneg (T x)), ← Real.sqrt_sq (norm_nonneg x),
    ← Real.sqrt_mul (tsum_nonneg fun _ => by positivity)]
  exact Real.sqrt_le_sqrt (norm_apply_sq_le b ((isHilbertSchmidt_iff_summable b).1 hT) x)

/-- The Hilbert–Schmidt norm of a Hilbert–Schmidt operator is `0` only for the operator `0`. -/
theorem sqrt_tsum_eq_zero_iff (b : HilbertBasis ι 𝕜 E) (hT : IsHilbertSchmidt T) :
    √(∑' i, ‖T (b i)‖ ^ 2) = 0 ↔ T = 0 := by
  constructor
  · intro h
    exact norm_le_zero_iff.1 (h ▸ norm_le_sqrt_tsum b hT)
  · rintro rfl
    simp

/-- **The triangle inequality for the Hilbert–Schmidt norm.** -/
theorem sqrt_tsum_add_le (b : HilbertBasis ι 𝕜 E) (hT : IsHilbertSchmidt T)
    (hS : IsHilbertSchmidt S) : √(∑' i, ‖(T + S) (b i)‖ ^ 2) ≤
      √(∑' i, ‖T (b i)‖ ^ 2) + √(∑' i, ‖S (b i)‖ ^ 2) := by
  have h := Real.Lp_add_le_tsum_of_nonneg one_le_two (fun i => norm_nonneg (T (b i)))
    (fun i => norm_nonneg (S (b i)))
    (by simpa only [Real.rpow_two] using (isHilbertSchmidt_iff_summable b).1 hT)
    (by simpa only [Real.rpow_two] using (isHilbertSchmidt_iff_summable b).1 hS)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  refine le_trans (Real.sqrt_le_sqrt (Summable.tsum_le_tsum (fun i => ?_)
    ((isHilbertSchmidt_iff_summable b).1 (isHilbertSchmidt_add hT hS)) h.1)) h.2
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2

/-- **A bounded operator that is not Hilbert–Schmidt though its range has an orthonormal eigenbasis
with summable eigenvalues**: on `ℓ² × ℓ²` the operator `(x, y) ↦ (D x + y, 0)` for the diagonal
operator `D` with entries `2⁻ⁿ`. -/
theorem exists_eigenbasis_not_isHilbertSchmidt :
    ∃ (T : WithLp 2 (ℓ²(ℕ, ℂ) × ℓ²(ℕ, ℂ)) →L[ℂ] WithLp 2 (ℓ²(ℕ, ℂ) × ℓ²(ℕ, ℂ)))
      (v : ℕ → WithLp 2 (ℓ²(ℕ, ℂ) × ℓ²(ℕ, ℂ))), Orthonormal ℂ v ∧
      (∀ n, T (v n) = ((2 : ℂ)⁻¹ ^ n) • v n) ∧ (Summable fun n => ‖(2 : ℂ)⁻¹ ^ n‖) ∧
      (Submodule.span ℂ (Set.range v)).topologicalClosure = T.range.topologicalClosure ∧
      ¬ IsHilbertSchmidt T := by
  let b : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ) := ⟨LinearIsometryEquiv.refl ℂ _⟩
  have hs : Summable fun n : ℕ => ‖(2 : ℂ)⁻¹ ^ n‖ := by
    simpa using summable_geometric_two
  have h0 : Summable fun n : ℕ => ((2 : ℂ)⁻¹ ^ n) • InnerProductSpace.rankOne ℂ (b n) (b n) :=
    .of_norm (by simpa [norm_smul, b.orthonormal.1] using hs)
  let D : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) :=
    ∑' n, ((2 : ℂ)⁻¹ ^ n) • InnerProductSpace.rankOne ℂ (b n) (b n)
  have hD : ∀ n, D (b n) = ((2 : ℂ)⁻¹ ^ n) • b n := fun n => by
    have h1 := hasSum_single (f := fun m => ((2 : ℂ)⁻¹ ^ m) • ⟪b m, b n⟫_ℂ • b m) n fun m hm => by
      simp [b.orthonormal.2 hm]
    have h2 : ⟪b n, b n⟫_ℂ = 1 := by simp [inner_self_eq_norm_sq_to_K, b.orthonormal.1 n]
    rw [h2, one_smul] at h1
    exact (h0.hasSum.mapL (ContinuousLinearMap.apply ℂ _ (b n))).unique h1
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ ℓ²(ℕ, ℂ) ℓ²(ℕ, ℂ)
  let T : WithLp 2 (ℓ²(ℕ, ℂ) × ℓ²(ℕ, ℂ)) →L[ℂ] WithLp 2 (ℓ²(ℕ, ℂ) × ℓ²(ℕ, ℂ)) :=
    e.symm.toContinuousLinearMap ∘L ContinuousLinearMap.inl ℂ _ _ ∘L
      (D.coprod (ContinuousLinearMap.id ℂ _)) ∘L e.toContinuousLinearMap
  have hT : ∀ x, T x = WithLp.toLp 2 (D x.fst + x.snd, 0) := fun x => rfl
  have hc : ¬ IsCompactOperator T := fun h => by
    -- the operator is the inclusion on the second factor
    have h1 := (h.comp_clm (e.symm.toContinuousLinearMap ∘L .inr ℂ _ _)).clm_comp
      (ContinuousLinearMap.fst ℂ _ _ ∘L e.toContinuousLinearMap)
    have h2 : (ContinuousLinearMap.fst ℂ _ _ ∘L e.toContinuousLinearMap) ∘ T ∘
        (e.symm.toContinuousLinearMap ∘L .inr ℂ _ _) = (_root_.id : ℓ²(ℕ, ℂ) → ℓ²(ℕ, ℂ)) :=
      funext fun y => by simp [T]
    have := (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ)).1 (h2 ▸ h1)
    have : Finite ℕ := b.orthonormal.linearIndependent.finite
    exact not_finite ℕ
  refine ⟨T, fun n => WithLp.toLp 2 (b n, 0), ?_, fun n => ?_, hs, ?_, fun h =>
    hc (isCompactOperator_of_isHilbertSchmidt h)⟩
  · rw [orthonormal_iff_ite]
    intro m n
    simp [WithLp.prod_inner_apply, orthonormal_iff_ite.1 b.orthonormal m n]
  · rw [hT]
    refine (WithLp.ofLp_injective 2) ?_
    simp [hD]
  · refine le_antisymm (Submodule.topologicalClosure_mono (Submodule.span_le.2 ?_))
      (Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _))
    · rintro _ ⟨n, rfl⟩
      exact ⟨WithLp.toLp 2 (0, b n), (hT _).trans (by simp)⟩
    · rintro _ ⟨x, rfl⟩
      let J := e.symm.toContinuousLinearMap ∘L ContinuousLinearMap.inl ℂ _ _
      have h1 := Submodule.topologicalClosure_map J (Submodule.span ℂ (Set.range b))
      rw [b.dense_span, Submodule.map_span, ← Set.range_comp] at h1
      exact h1 ⟨D x.fst + x.snd, Submodule.mem_top, rfl⟩

end ComplementaryLemmas.TraceClass
