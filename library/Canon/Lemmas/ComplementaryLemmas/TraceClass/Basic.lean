/-
Trace class operators: products of two Hilbert–Schmidt operators, and their trace.
-/
import Canon.Lemmas.ComplementaryLemmas.TraceClass.HilbertSchmidt
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Trace class operators

An operator is of trace class if and only if it is a product of two Hilbert–Schmidt operators.  So
the trace class operators are a two-sided ideal that is closed under adjoints, and for each of them
the trace `∑ ⟨eᵢ, T eᵢ⟩` converges and does not depend on the Hilbert basis.

## Main statements

* `ComplementaryLemmas.TraceClass.isTraceClass_iff_exists_comp`.
* `ComplementaryLemmas.TraceClass.isTraceClass_iff_summable`: any Hilbert basis may be used.
* `ComplementaryLemmas.TraceClass.summable_inner_of_isTraceClass`,
  `ComplementaryLemmas.TraceClass.tsum_inner_eq_of_isTraceClass`: the trace.
* `ComplementaryLemmas.TraceClass.tsum_inner_eq_trace`: in finite dimension it is the trace of linear
  algebra.
-/

open scoped InnerProductSpace ENNReal

namespace ComplementaryLemmas.TraceClass

open ContinuousLinearMap

section Factor

variable {𝕜 E F G : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]

/-- If `‖T x‖ ≤ C ‖S x‖` for all `x` then `T` is `S` followed by a bounded operator. -/
theorem exists_comp_eq_of_norm_le (S : E →L[𝕜] F) (T : E →L[𝕜] G) {C : ℝ}
    (h : ∀ x, ‖T x‖ ≤ C * ‖S x‖) : ∃ W : F →L[𝕜] G, W ∘L S = T := by
  let K : Submodule 𝕜 F := S.range.topologicalClosure
  have hS : ∀ x, S x ∈ K := fun x => S.range.le_topologicalClosure (LinearMap.mem_range_self _ x)
  let e : E →ₗ[𝕜] K := (S : E →ₗ[𝕜] F).codRestrict K hS
  have he : DenseRange e := Topology.IsInducing.subtypeVal.dense_iff.2 fun x => by
    have : Subtype.val '' Set.range e = (S.range : Set F) := by
      rw [← Set.range_comp]
      rfl
    exact (congrArg (fun s => (x : F) ∈ closure s) this).mpr x.2
  refine ⟨(T : E →ₗ[𝕜] G).extendOfNorm e ∘L K.orthogonalProjectionOnto,
    ContinuousLinearMap.ext fun x => ?_⟩
  have hx : K.orthogonalProjectionOnto (S x) = e x :=
    K.orthogonalProjectionOnto_mem_subspace_eq_self (e x)
  rw [comp_apply, comp_apply, hx]
  exact LinearMap.extendOfNorm_eq he ⟨C, h⟩ x

end Factor

section Polarization

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] {X Y : E →L[ℂ] F} {ι κ : Type*}

/-- The sum `∑ ⟨X eᵢ, Y eᵢ⟩` of two Hilbert–Schmidt operators converges. -/
theorem summable_inner_of_isHilbertSchmidt (b : HilbertBasis ι ℂ E) (hX : IsHilbertSchmidt X)
    (hY : IsHilbertSchmidt Y) : Summable fun i => ⟪X (b i), Y (b i)⟫_ℂ := by
  refine (((isHilbertSchmidt_iff_summable b).1 hX).add
    ((isHilbertSchmidt_iff_summable b).1 hY)).of_norm_bounded fun i => ?_
  refine (norm_inner_le_norm _ _).trans ?_
  nlinarith [sq_nonneg (‖X (b i)‖ - ‖Y (b i)‖), sq_nonneg (‖X (b i)‖ + ‖Y (b i)‖)]

/-- The polarization identity for the sum `∑ ⟨X eᵢ, Y eᵢ⟩` of two Hilbert–Schmidt operators. -/
theorem tsum_inner_eq_polarization (b : HilbertBasis ι ℂ E) (hX : IsHilbertSchmidt X)
    (hY : IsHilbertSchmidt Y) : ∑' i, ⟪X (b i), Y (b i)⟫_ℂ =
      (((∑' i, ‖(X + Y) (b i)‖ ^ 2 : ℝ) - (∑' i, ‖(X - Y) (b i)‖ ^ 2 : ℝ) : ℂ) +
        ((∑' i, ‖(X - Complex.I • Y) (b i)‖ ^ 2 : ℝ) -
          (∑' i, ‖(X + Complex.I • Y) (b i)‖ ^ 2 : ℝ)) * Complex.I) / 4 := by
  have hY' := isHilbertSchmidt_smul Complex.I hY
  have hn : ∀ {Z : E →L[ℂ] F}, IsHilbertSchmidt Z → IsHilbertSchmidt (X - Z) := fun hZ => by
    simpa [sub_eq_add_neg] using isHilbertSchmidt_add hX (isHilbertSchmidt_smul (-1) hZ)
  have h : ∀ {Z : E →L[ℂ] F}, IsHilbertSchmidt Z →
      HasSum (fun i => ((‖Z (b i)‖ : ℂ)) ^ 2) ((∑' i, ‖Z (b i)‖ ^ 2 : ℝ) : ℂ) := fun hZ => by
    simpa using Complex.hasSum_ofReal.2 ((isHilbertSchmidt_iff_summable b).1 hZ).hasSum
  have := ((((h (isHilbertSchmidt_add hX hY)).sub (h (hn hY))).add
    (((h (hn hY')).sub (h (isHilbertSchmidt_add hX hY'))).mul_right Complex.I)).div_const 4).tsum_eq
  rw [← this]
  exact tsum_congr fun i => by
    simpa [RCLike.I_to_complex] using inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (X (b i)) (Y (b i))

/-- The sum `∑ ⟨X eᵢ, Y eᵢ⟩` of two Hilbert–Schmidt operators does not depend on the basis. -/
theorem tsum_inner_eq_of_isHilbertSchmidt (b : HilbertBasis ι ℂ E) (c : HilbertBasis κ ℂ E)
    (hX : IsHilbertSchmidt X) (hY : IsHilbertSchmidt Y) :
    ∑' i, ⟪X (b i), Y (b i)⟫_ℂ = ∑' j, ⟪X (c j), Y (c j)⟫_ℂ := by
  rw [tsum_inner_eq_polarization b hX hY, tsum_inner_eq_polarization c hX hY]
  simp only [tsum_norm_sq_eq b c]

end Polarization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T S : H →L[ℂ] H} {ι κ : Type*}

/-- The absolute value has the norms of the operator: `‖|T| x‖ = ‖T x‖`. -/
theorem norm_abs_apply (T : H →L[ℂ] H) (x : H) : ‖CFC.abs T x‖ = ‖T x‖ := by
  have h : ⟪CFC.abs T x, CFC.abs T x⟫_ℂ = ⟪T x, T x⟫_ℂ := by
    have h1 : star (CFC.abs T) = CFC.abs T := (CFC.abs_nonneg T).isSelfAdjoint
    have h2 : CFC.abs T (CFC.abs T x) = adjoint T (T x) := congrArg (· x) (CFC.abs_mul_abs T)
    rw [← adjoint_inner_right, ← star_eq_adjoint, h1, h2, adjoint_inner_right]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖CFC.abs T x‖ ^ 2 = ‖T x‖ ^ 2 := by exact_mod_cast h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h'

/-- The number `⟨x, |T| x⟩` is the square of the norm of `|T|^(1/2) x`. -/
theorem inner_abs_eq (T : H →L[ℂ] H) (x : H) :
    ⟪x, CFC.abs T x⟫_ℂ = ((‖CFC.sqrt (CFC.abs T) x‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : star (CFC.sqrt (CFC.abs T)) = CFC.sqrt (CFC.abs T) :=
    (CFC.sqrt_nonneg (CFC.abs T)).isSelfAdjoint
  have h2 : CFC.abs T x = CFC.sqrt (CFC.abs T) (CFC.sqrt (CFC.abs T) x) :=
    congrArg (· x) (CFC.sqrt_mul_sqrt_self _ (CFC.abs_nonneg T)).symm
  rw [h2]
  nth_rw 1 [← h1]
  rw [star_eq_adjoint, adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- An operator is of trace class if and only if `|T|^(1/2)` is Hilbert–Schmidt. -/
theorem isTraceClass_iff_isHilbertSchmidt_sqrt :
    IsTraceClass T ↔ IsHilbertSchmidt (CFC.sqrt (CFC.abs T)) := by
  simp only [IsTraceClass, IsHilbertSchmidt, inner_abs_eq, Complex.summable_ofReal]

/-- Any Hilbert basis may be used to see that an operator is of trace class. -/
theorem isTraceClass_iff_summable (b : HilbertBasis ι ℂ H) :
    IsTraceClass T ↔ Summable fun i => ⟪b i, CFC.abs T (b i)⟫_ℂ := by
  rw [isTraceClass_iff_isHilbertSchmidt_sqrt, isHilbertSchmidt_iff_summable b]
  simp only [inner_abs_eq, Complex.summable_ofReal]

/-- The product of two Hilbert–Schmidt operators is of trace class. -/
theorem isTraceClass_comp {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {A : F →L[ℂ] H} {B : H →L[ℂ] F} (hA : IsHilbertSchmidt A)
    (hB : IsHilbertSchmidt B) : IsTraceClass (A ∘L B) := by
  obtain ⟨W, hW⟩ := exists_comp_eq_of_norm_le (A ∘L B) (CFC.abs (A ∘L B)) (C := 1) fun x => by
    rw [norm_abs_apply, one_mul]
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  rw [isTraceClass_iff_summable b, ← hW]
  convert summable_inner_of_isHilbertSchmidt b
    (isHilbertSchmidt_adjoint_iff.2 (isHilbertSchmidt_comp_left W hA)) hB using 2 with i
  rw [adjoint_inner_left]
  rfl

/-- **An operator is of trace class if and only if it is a product of two Hilbert–Schmidt
operators.** -/
theorem isTraceClass_iff_exists_comp : IsTraceClass T ↔
    ∃ A B : H →L[ℂ] H, IsHilbertSchmidt A ∧ IsHilbertSchmidt B ∧ A ∘L B = T := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨W, hW⟩ := exists_comp_eq_of_norm_le (CFC.abs T) T (C := 1) fun x => by
      rw [norm_abs_apply, one_mul]
    have hS := isTraceClass_iff_isHilbertSchmidt_sqrt.1 h
    refine ⟨W ∘L CFC.sqrt (CFC.abs T), CFC.sqrt (CFC.abs T), isHilbertSchmidt_comp_left W hS, hS,
      ?_⟩
    rw [comp_assoc]
    exact (congrArg (W ∘L ·) (CFC.sqrt_mul_sqrt_self _ (CFC.abs_nonneg T))).trans hW
  · rintro ⟨A, B, hA, hB, rfl⟩
    exact isTraceClass_comp hA hB

/-- A trace class operator is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_of_isTraceClass (h : IsTraceClass T) : IsHilbertSchmidt T := by
  obtain ⟨A, B, -, hB, rfl⟩ := isTraceClass_iff_exists_comp.1 h
  exact isHilbertSchmidt_comp_left A hB

/-- A trace class operator is compact. -/
theorem isCompactOperator_of_isTraceClass (h : IsTraceClass T) : IsCompactOperator T :=
  isCompactOperator_of_isHilbertSchmidt (isHilbertSchmidt_of_isTraceClass h)

/-- A bounded operator after a trace class operator is of trace class. -/
theorem isTraceClass_comp_left (A : H →L[ℂ] H) (h : IsTraceClass T) : IsTraceClass (A ∘L T) := by
  obtain ⟨X, Y, hX, hY, rfl⟩ := isTraceClass_iff_exists_comp.1 h
  rw [← comp_assoc]
  exact isTraceClass_comp (isHilbertSchmidt_comp_left A hX) hY

/-- A trace class operator after a bounded operator is of trace class. -/
theorem isTraceClass_comp_right (h : IsTraceClass T) (A : H →L[ℂ] H) : IsTraceClass (T ∘L A) := by
  obtain ⟨X, Y, hX, hY, rfl⟩ := isTraceClass_iff_exists_comp.1 h
  rw [comp_assoc]
  exact isTraceClass_comp hX (isHilbertSchmidt_comp_right hY A)

/-- The adjoint of a trace class operator is of trace class. -/
theorem isTraceClass_adjoint_iff : IsTraceClass (adjoint T) ↔ IsTraceClass T := by
  have h : ∀ {T : H →L[ℂ] H}, IsTraceClass T → IsTraceClass (adjoint T) := fun h => by
    obtain ⟨X, Y, hX, hY, rfl⟩ := isTraceClass_iff_exists_comp.1 h
    rw [adjoint_comp]
    exact isTraceClass_comp (isHilbertSchmidt_adjoint_iff.2 hY) (isHilbertSchmidt_adjoint_iff.2 hX)
  exact ⟨fun h' => adjoint_adjoint T ▸ h h', h⟩

/-- The sum `∑ ⟨eᵢ, A T eᵢ⟩` converges for `T` of trace class and `A` bounded; in particular so does
the trace `∑ ⟨eᵢ, T eᵢ⟩`. -/
theorem summable_inner_of_isTraceClass (b : HilbertBasis ι ℂ H) (h : IsTraceClass T) :
    Summable fun i => ⟪b i, T (b i)⟫_ℂ := by
  obtain ⟨X, Y, hX, hY, rfl⟩ := isTraceClass_iff_exists_comp.1 h
  convert summable_inner_of_isHilbertSchmidt b (isHilbertSchmidt_adjoint_iff.2 hX) hY using 2
  rw [adjoint_inner_left]
  rfl

/-- **The trace does not depend on the Hilbert basis.** -/
theorem tsum_inner_eq_of_isTraceClass (b : HilbertBasis ι ℂ H) (c : HilbertBasis κ ℂ H)
    (h : IsTraceClass T) : ∑' i, ⟪b i, T (b i)⟫_ℂ = ∑' j, ⟪c j, T (c j)⟫_ℂ := by
  obtain ⟨X, Y, hX, hY, rfl⟩ := isTraceClass_iff_exists_comp.1 h
  have := tsum_inner_eq_of_isHilbertSchmidt b c (isHilbertSchmidt_adjoint_iff.2 hX) hY
  simpa only [adjoint_inner_left, comp_apply] using this

/-- The sum of two trace class operators is of trace class. -/
theorem isTraceClass_add (hT : IsTraceClass T) (hS : IsTraceClass S) : IsTraceClass (T + S) := by
  obtain ⟨W, hW⟩ := exists_comp_eq_of_norm_le (T + S) (CFC.abs (T + S)) (C := 1) fun x => by
    rw [norm_abs_apply, one_mul]
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  rw [isTraceClass_iff_summable b, ← hW]
  simpa [inner_add_right] using
    (summable_inner_of_isTraceClass b (isTraceClass_comp_left W hT)).add
      (summable_inner_of_isTraceClass b (isTraceClass_comp_left W hS))

/-- A multiple of a trace class operator is of trace class. -/
theorem isTraceClass_smul (c : ℂ) (hT : IsTraceClass T) : IsTraceClass (c • T) := by
  simpa using isTraceClass_comp_left (c • ContinuousLinearMap.id ℂ H) hT

/-- On a finite-dimensional space every operator is of trace class. -/
theorem isTraceClass_of_finiteDimensional [FiniteDimensional ℂ H] (T : H →L[ℂ] H) :
    IsTraceClass T :=
  isTraceClass_iff_isHilbertSchmidt_sqrt.2 (isHilbertSchmidt_of_finiteDimensional _)

/-- On a finite-dimensional space the trace is the trace of linear algebra. -/
theorem tsum_inner_eq_trace [FiniteDimensional ℂ H] (b : HilbertBasis ι ℂ H) (T : H →L[ℂ] H) :
    ∑' i, ⟪b i, T (b i)⟫_ℂ = LinearMap.trace ℂ H T := by
  rw [tsum_inner_eq_of_isTraceClass b (stdOrthonormalBasis ℂ H).toHilbertBasis
    (isTraceClass_of_finiteDimensional T), tsum_fintype,
    LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℂ H)]
  simp

end ComplementaryLemmas.TraceClass
