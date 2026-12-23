/-
Hilbert–Schmidt operators: independence of the basis, and the usual properties.
-/
import Canon.Analysis.InnerProductSpace.QuantumMechanics
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Hilbert–Schmidt operators

The sum `∑ ‖T eᵢ‖²` over a Hilbert basis does not depend on the basis and is the same for the
adjoint.  So the Hilbert–Schmidt operators are a two-sided ideal that is closed under adjoints; they
are compact, and every operator on a finite-dimensional space is one.

## Main statements

* `ComplementaryLemmas.TraceClass.tsum_enorm_sq_eq`: independence of the basis.
* `ComplementaryLemmas.TraceClass.isHilbertSchmidt_iff_summable`: any Hilbert basis may be used.
* `ComplementaryLemmas.TraceClass.isCompactOperator_of_isHilbertSchmidt`.
-/

open scoped InnerProductSpace ENNReal

namespace ComplementaryLemmas.TraceClass

open ContinuousLinearMap

variable {𝕜 E F G : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
  {ι κ : Type*}

/-- Parseval's formula: `∑ |⟨eᵢ, x⟩|² = ‖x‖²`. -/
theorem hasSum_norm_inner_sq (b : HilbertBasis ι 𝕜 E) (x : E) :
    HasSum (fun i => ‖⟪b i, x⟫_𝕜‖ ^ 2) (‖x‖ ^ 2) := by
  have h := (b.hasSum_inner_mul_inner x x).mapL (RCLike.reCLM : StrongDual ℝ 𝕜)
  have e : (fun i => ‖⟪b i, x⟫_𝕜‖ ^ 2) =
      fun i => RCLike.reCLM (⟪x, b i⟫_𝕜 * ⟪b i, x⟫_𝕜) := funext fun i => by
    rw [RCLike.reCLM_apply, ← inner_conj_symm x (b i), RCLike.conj_mul]
    norm_cast
  rw [e, ← inner_self_eq_norm_sq (𝕜 := 𝕜)]
  exact h

/-- Parseval's formula with values in the extended non-negative numbers. -/
theorem tsum_enorm_inner_sq (b : HilbertBasis ι 𝕜 E) (x : E) :
    ∑' i, ‖⟪b i, x⟫_𝕜‖ₑ ^ 2 = ‖x‖ₑ ^ 2 := by
  have h := hasSum_norm_inner_sq b x
  have h2 := ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) h.summable
  rw [h.tsum_eq] at h2
  simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using h2.symm

/-- The sum `∑ ‖T eᵢ‖²` is the sum `∑ ‖T* fⱼ‖²`, for any Hilbert bases of the two spaces. -/
theorem tsum_enorm_sq_adjoint [CompleteSpace E] [CompleteSpace F] (b : HilbertBasis ι 𝕜 E)
    (c : HilbertBasis κ 𝕜 F) (T : E →L[𝕜] F) :
    ∑' i, ‖T (b i)‖ₑ ^ 2 = ∑' j, ‖adjoint T (c j)‖ₑ ^ 2 := by
  simp_rw [← tsum_enorm_inner_sq c, ← tsum_enorm_inner_sq b]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun j => tsum_congr fun i => ?_
  rw [adjoint_inner_right, ← inner_conj_symm]
  simp only [← ofReal_norm, RCLike.norm_conj]

/-- **Independence of the basis**: the sum `∑ ‖T eᵢ‖²` is the same for any two Hilbert bases. -/
theorem tsum_enorm_sq_eq [CompleteSpace E] (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 E)
    (T : E →L[𝕜] F) : ∑' i, ‖T (b i)‖ₑ ^ 2 = ∑' j, ‖T (c j)‖ₑ ^ 2 := by
  let e : F →ₗᵢ[𝕜] UniformSpace.Completion F := UniformSpace.Completion.toComplₗᵢ
  obtain ⟨w, d, -⟩ := exists_hilbertBasis 𝕜 (UniformSpace.Completion F)
  have h : ∀ x, ‖T x‖ₑ = ‖(e.toContinuousLinearMap ∘L T) x‖ₑ := fun x => (e.enorm_map _).symm
  simp_rw [h]
  rw [tsum_enorm_sq_adjoint b d, tsum_enorm_sq_adjoint c d]

/-- A family of squares of norms is summable exactly when its sum in the extended numbers is
finite. -/
theorem summable_norm_sq_iff {v : ι → F} : (Summable fun i => ‖v i‖ ^ 2) ↔
    ∑' i, ‖v i‖ₑ ^ 2 ≠ ∞ := by
  have h : ∀ i, ‖v i‖ₑ ^ 2 = ((‖v i‖₊ ^ 2 : NNReal) : ℝ≥0∞) := fun i => by
    rw [ENNReal.coe_pow, enorm_eq_nnnorm]
  simp_rw [h]
  rw [ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
  simp

/-- The sum in the extended numbers is the real sum, if that converges. -/
theorem tsum_enorm_sq_eq_ofReal {v : ι → F} (h : Summable fun i => ‖v i‖ ^ 2) :
    ∑' i, ‖v i‖ₑ ^ 2 = ENNReal.ofReal (∑' i, ‖v i‖ ^ 2) := by
  rw [ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) h]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

variable [CompleteSpace E] {T S : E →L[𝕜] F}

/-- Any Hilbert basis may be used to see that an operator is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_iff_summable (b : HilbertBasis ι 𝕜 E) :
    IsHilbertSchmidt T ↔ Summable fun i => ‖T (b i)‖ ^ 2 := by
  constructor
  · rintro ⟨w, c, h⟩
    rw [summable_norm_sq_iff, tsum_enorm_sq_eq b c, ← summable_norm_sq_iff]
    exact h
  · intro h
    obtain ⟨w, c, -⟩ := exists_hilbertBasis 𝕜 E
    refine ⟨w, c, ?_⟩
    rw [summable_norm_sq_iff, tsum_enorm_sq_eq c b, ← summable_norm_sq_iff]
    exact h

/-- The real sum `∑ ‖T eᵢ‖²` does not depend on the basis (it is `0` by convention when it
diverges, and then it diverges for every basis). -/
theorem tsum_norm_sq_eq (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 E) :
    ∑' i, ‖T (b i)‖ ^ 2 = ∑' j, ‖T (c j)‖ ^ 2 := by
  by_cases h : IsHilbertSchmidt T
  · have hb := (isHilbertSchmidt_iff_summable b).1 h
    have hc := (isHilbertSchmidt_iff_summable c).1 h
    have := tsum_enorm_sq_eq b c T
    rw [tsum_enorm_sq_eq_ofReal hb, tsum_enorm_sq_eq_ofReal hc] at this
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ => by positivity)
      (tsum_nonneg fun _ => by positivity)).1 this
  · rw [tsum_eq_zero_of_not_summable fun hs => h ((isHilbertSchmidt_iff_summable b).2 hs),
      tsum_eq_zero_of_not_summable fun hs => h ((isHilbertSchmidt_iff_summable c).2 hs)]

/-- The adjoint of a Hilbert–Schmidt operator is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_adjoint_iff [CompleteSpace F] :
    IsHilbertSchmidt (adjoint T) ↔ IsHilbertSchmidt T := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis 𝕜 E
  obtain ⟨z, c, -⟩ := exists_hilbertBasis 𝕜 F
  rw [isHilbertSchmidt_iff_summable b, isHilbertSchmidt_iff_summable c, summable_norm_sq_iff,
    summable_norm_sq_iff, tsum_enorm_sq_adjoint b c]

/-- An operator with `‖T x‖ ≤ C ‖S x‖` is Hilbert–Schmidt if `S` is. -/
theorem isHilbertSchmidt_of_norm_le {S : E →L[𝕜] G} {C : ℝ} (hS : IsHilbertSchmidt S)
    (h : ∀ x, ‖T x‖ ≤ C * ‖S x‖) : IsHilbertSchmidt T := by
  obtain ⟨w, b, hb⟩ := hS
  refine ⟨w, b, (hb.mul_left (C ^ 2)).of_nonneg_of_le (fun _ => by positivity) fun i => ?_⟩
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h _) 2

/-- A bounded operator after a Hilbert–Schmidt operator is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_comp_left (A : F →L[𝕜] G) (hT : IsHilbertSchmidt T) :
    IsHilbertSchmidt (A ∘L T) :=
  isHilbertSchmidt_of_norm_le hT fun x => A.le_opNorm (T x)

/-- A Hilbert–Schmidt operator after a bounded operator is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_comp_right [CompleteSpace F] [CompleteSpace G] {T : F →L[𝕜] G}
    (hT : IsHilbertSchmidt T) (A : E →L[𝕜] F) : IsHilbertSchmidt (T ∘L A) := by
  rw [← isHilbertSchmidt_adjoint_iff, adjoint_comp]
  exact isHilbertSchmidt_comp_left _ (isHilbertSchmidt_adjoint_iff.2 hT)

/-- The sum of two Hilbert–Schmidt operators is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_add (hT : IsHilbertSchmidt T) (hS : IsHilbertSchmidt S) :
    IsHilbertSchmidt (T + S) := by
  obtain ⟨w, b, hb⟩ := hT
  refine ⟨w, b, ((hb.add ((isHilbertSchmidt_iff_summable b).1 hS)).mul_left 2).of_nonneg_of_le
    (fun _ => by positivity) fun i => ?_⟩
  have := norm_add_le (T (b i)) (S (b i))
  have h0 := norm_nonneg (T (b i) + S (b i))
  simp only [add_apply]
  nlinarith [sq_nonneg (‖T (b i)‖ - ‖S (b i)‖)]

/-- A multiple of a Hilbert–Schmidt operator is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_smul (c : 𝕜) (hT : IsHilbertSchmidt T) : IsHilbertSchmidt (c • T) :=
  isHilbertSchmidt_of_norm_le (C := ‖c‖) hT fun x => by rw [smul_apply, norm_smul]

/-- On a finite-dimensional space every operator is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_of_finiteDimensional [FiniteDimensional 𝕜 E] (T : E →L[𝕜] F) :
    IsHilbertSchmidt T :=
  (isHilbertSchmidt_iff_summable (stdOrthonormalBasis 𝕜 E).toHilbertBasis).2 Summable.of_finite

/-- The operator norm is at most the Hilbert–Schmidt norm. -/
theorem norm_apply_sq_le (b : HilbertBasis ι 𝕜 E) (h : Summable fun i => ‖T (b i)‖ ^ 2) (x : E) :
    ‖T x‖ ^ 2 ≤ (∑' i, ‖T (b i)‖ ^ 2) * ‖x‖ ^ 2 := by
  classical
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx' : (‖x‖ : 𝕜) ≠ 0 := by simpa using hx
  have hv : Orthonormal 𝕜 ((↑) : ({(‖x‖⁻¹ : 𝕜) • x} : Set E) → E) := by
    rw [orthonormal_subtype_iff_ite]
    simp [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K]
    field_simp
  obtain ⟨w, c, hw, hc⟩ := hv.exists_hilbertBasis_extension
  have hs := (isHilbertSchmidt_iff_summable c).1 ((isHilbertSchmidt_iff_summable b).2 h)
  have := hs.le_tsum ⟨_, hw rfl⟩ fun j _ => by positivity
  rw [tsum_norm_sq_eq b c]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right this (by positivity))
  rw [hc, map_smul, norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm]
  field_simp

/-- **Hilbert–Schmidt operators are compact.** -/
theorem isCompactOperator_of_isHilbertSchmidt [CompleteSpace F] (hT : IsHilbertSchmidt T) :
    IsCompactOperator T := by
  classical
  obtain ⟨w, b, hb⟩ := hT
  let A : Finset w → E →L[𝕜] F := fun s =>
    ∑ i ∈ s, InnerProductSpace.rankOne 𝕜 (T (b i)) (b i)
  have hA : ∀ s j, ‖(A s - T) (b j)‖ ^ 2 = if j ∈ s then 0 else ‖T (b j)‖ ^ 2 := fun s j => by
    simp only [A, sub_apply, sum_apply, InnerProductSpace.rankOne_apply,
      orthonormal_iff_ite.1 b.orthonormal, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq']
    split_ifs <;> simp
  have hsum : ∀ s, Summable fun j => ‖(A s - T) (b j)‖ ^ 2 := fun s =>
    hb.of_nonneg_of_le (fun _ => by positivity) fun j => by
      rw [hA]; split_ifs <;> simp
  have htail : ∀ s, ∑' j, ‖(A s - T) (b j)‖ ^ 2 = ∑' j : {j // j ∉ s}, ‖T (b j)‖ ^ 2 := fun s => by
    rw [← tsum_subtype_eq_of_support_subset (s := {j | j ∉ s})]
    · exact tsum_congr fun j => by rw [hA, if_neg j.2]
    · intro j hj hjs
      exact hj ((hA s j).trans (if_pos hjs))
  refine isCompactOperator_of_tendsto (F := A) (l := Filter.atTop) ?_
    (Filter.Eventually.of_forall fun s => ?_)
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 := (Real.continuous_sqrt.tendsto 0).comp
      (tendsto_tsum_compl_atTop_zero fun j => ‖T (b j)‖ ^ 2)
    rw [Real.sqrt_zero] at h0
    refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) h0
    refine opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    have := norm_apply_sq_le b (hsum s) x
    rw [htail] at this
    simpa using Real.sqrt_le_sqrt this
  · exact (compactOperator (RingHom.id 𝕜) E F).sum_mem fun i _ =>
      (isCompactOperator_of_locallyCompactSpace_dom (innerSL 𝕜 (b i))).clm_comp
        (toSpanSingleton 𝕜 (T (b i)))

end ComplementaryLemmas.TraceClass
