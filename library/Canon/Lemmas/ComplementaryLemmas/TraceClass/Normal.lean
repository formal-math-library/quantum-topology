/-
Hilbert–Schmidt and trace class normal operators in terms of their eigenvalues.
-/
import Canon.Lemmas.ComplementaryLemmas.TraceClass.Basic

/-!
# Normal operators with an eigenbasis

For a normal operator with an orthonormal family of eigenvectors that spans the closure of the range
the Hilbert–Schmidt norm is the root of the sum of the squares of the absolute values of the
eigenvalues, the operator is of trace class exactly if the eigenvalues are absolutely summable, and
the trace is their sum.

## Main statements

* `ComplementaryLemmas.TraceClass.isHilbertSchmidt_iff_summable_eigenvalue`.
* `ComplementaryLemmas.TraceClass.isTraceClass_iff_summable_eigenvalue`.
* `ComplementaryLemmas.TraceClass.tsum_inner_eq_tsum_eigenvalue`.
-/

open scoped InnerProductSpace

namespace ComplementaryLemmas.TraceClass

open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T : H →L[ℂ] H} {ι κ : Type*} {v : ι → H} {lam : ι → ℂ}

/-- An orthonormal basis of the closure of the range of a normal operator extends to a Hilbert basis
by vectors that the operator kills. -/
theorem exists_hilbertBasis_of_isStarNormal (hT : IsStarNormal T) (hv : Orthonormal ℂ v)
    (hs : (Submodule.span ℂ (Set.range v)).topologicalClosure = T.range.topologicalClosure) :
    ∃ (w : Set T.ker) (b : HilbertBasis (ι ⊕ w) ℂ H), (∀ i, b (.inl i) = v i) ∧
      ∀ j, T (b (.inr j)) = 0 := by
  obtain ⟨w, d, -⟩ := exists_hilbertBasis ℂ T.ker
  have hker : T.ker = T.rangeᗮ := hT.orthogonal_range.symm
  have hvK : ∀ i, v i ∈ T.rangeᗮᗮ := fun i => by
    rw [Submodule.orthogonal_orthogonal_eq_closure, ← hs]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)
  have hvd : ∀ i (x : T.ker), ⟪v i, (x : H)⟫_ℂ = 0 := fun i x =>
    Submodule.inner_left_of_mem_orthogonal (hker ▸ x.2) (hvK i)
  have ho : Orthonormal ℂ (Sum.elim v fun j => (d j : H)) := by
    refine ⟨?_, ?_⟩
    · rintro (i | j)
      · exact hv.1 i
      · exact d.orthonormal.1 j
    · rintro (i | i) (j | j) hij
      · exact hv.2 fun h => hij (congrArg _ h)
      · exact hvd i (d j)
      · exact inner_eq_zero_symm.1 (hvd j (d i))
      · exact d.orthonormal.2 fun h => hij (congrArg _ h)
  suffices h : (Submodule.span ℂ (Set.range (Sum.elim v fun j => (d j : H))))ᗮ = ⊥ from
    ⟨w, HilbertBasis.mkOfOrthogonalEqBot ho h, fun i => by simp, fun j => by simp⟩
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  have hx' : ∀ k, ⟪Sum.elim v (fun j => (d j : H)) k, x⟫_ℂ = 0 := fun k =>
    Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self k)) hx
  have hxT : x ∈ T.ker := by
    rw [hker, ← Submodule.orthogonal_closure, ← hs, Submodule.orthogonal_closure,
      Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i, rfl⟩ := hu
      exact hx' (.inl i)
    | zero => exact inner_zero_left _
    | add u u' _ _ h h' => rw [inner_add_left, h, h', add_zero]
    | smul c u _ h => rw [inner_smul_left, h, mul_zero]
  have h0 := hasSum_norm_inner_sq d ⟨x, hxT⟩
  have h1 : ∀ j, ‖⟪d j, (⟨x, hxT⟩ : T.ker)⟫_ℂ‖ ^ 2 = 0 := fun j => by
    have : ⟪d j, (⟨x, hxT⟩ : T.ker)⟫_ℂ = 0 := hx' (.inr j)
    simp [this]
  simp only [h1] at h0
  simpa using h0.unique hasSum_zero

/-- An eigenvector of a normal operator is one of the adjoint, for the conjugate eigenvalue. -/
theorem adjoint_apply_eq_of_isStarNormal (hT : IsStarNormal T) {x : H} {c : ℂ} (h : T x = c • x) :
    adjoint T x = star c • x := by
  have hn : IsStarNormal (T - c • (1 : H →L[ℂ] H)) := ⟨by
    rw [star_sub, star_smul, star_one]
    exact (hT.star_comm_self.sub_right ((Commute.one_right _).smul_right c)).sub_left
      ((Commute.one_left _).smul_left _)⟩
  have := (hn.adjoint_apply_eq_zero_iff x).2 (by simp [h])
  rw [← star_eq_adjoint, star_sub, star_smul, star_one, star_eq_adjoint] at this
  simpa [sub_eq_zero] using this

/-- An eigenvector of a normal operator is an eigenvector of its absolute value, for the absolute
value of the eigenvalue. -/
theorem abs_apply_eq_of_isStarNormal (hT : IsStarNormal T) {x : H} {c : ℂ} (h : T x = c • x) :
    CFC.abs T x = (‖c‖ : ℂ) • x := by
  rcases eq_or_ne c 0 with rfl | hc
  · have : ‖CFC.abs T x‖ = 0 := by rw [norm_abs_apply, h, zero_smul, norm_zero]
    simpa using this
  have h2 : CFC.abs T (CFC.abs T x) = ((‖c‖ : ℂ) ^ 2) • x := by
    have : CFC.abs T (CFC.abs T x) = adjoint T (T x) := congrArg (· x) (CFC.abs_mul_abs T)
    rw [this, h, map_smul, adjoint_apply_eq_of_isStarNormal hT h, smul_smul]
    congr 1
    exact Complex.mul_conj' c
  set u := CFC.abs T x - (‖c‖ : ℂ) • x with hu
  have h3 : CFC.abs T u = -((‖c‖ : ℂ) • u) := by
    rw [hu, map_sub, map_smul, h2, smul_sub, smul_smul, sq]
    abel
  have h4 := ((nonneg_iff_isPositive _).1 (CFC.abs_nonneg T)).re_inner_nonneg_right u
  rw [h3, inner_neg_right, inner_smul_right, inner_self_eq_norm_sq_to_K] at h4
  have h5 : 0 ≤ -(‖c‖ * ‖u‖ ^ 2) := by
    have h6 : (-((‖c‖ : ℂ) * (‖u‖ : ℂ) ^ 2)).re = -(‖c‖ * ‖u‖ ^ 2) := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_neg, Complex.ofReal_re]
    exact h6 ▸ h4
  have h6 : ‖u‖ = 0 := by
    by_contra h0
    have := mul_pos (norm_pos_iff.2 hc) (pow_pos ((norm_nonneg u).lt_of_ne' h0) 2)
    linarith
  exact sub_eq_zero.1 (norm_eq_zero.1 h6)

variable (hT : IsStarNormal T) (hv : Orthonormal ℂ v) (he : ∀ i, T (v i) = lam i • v i)
  (hs : (Submodule.span ℂ (Set.range v)).topologicalClosure = T.range.topologicalClosure)
include hT hv he hs

/-- **The Hilbert–Schmidt sum of a normal operator** is the sum of the squares of the absolute
values of the eigenvalues, with values in the extended numbers. -/
theorem tsum_enorm_sq_eq_tsum_eigenvalue (b : HilbertBasis κ ℂ H) :
    ∑' j, ‖T (b j)‖ₑ ^ 2 = ∑' i, ‖lam i‖ₑ ^ 2 := by
  obtain ⟨w, c, hc, hc0⟩ := exists_hilbertBasis_of_isStarNormal hT hv hs
  rw [tsum_enorm_sq_eq b c]
  have h1 : HasSum (fun i => ‖T (c (.inl i))‖ₑ ^ 2) (∑' i, ‖lam i‖ₑ ^ 2) := by
    have : ∀ i, ‖T (c (.inl i))‖ₑ = ‖lam i‖ₑ := fun i => by
      rw [hc, he, enorm_smul, ← ofReal_norm (v i), hv.1, ENNReal.ofReal_one, mul_one]
    simp_rw [this]
    exact ENNReal.summable.hasSum
  have h2 : HasSum (fun j => ‖T (c (.inr j))‖ₑ ^ 2) 0 := by simp [hc0, hasSum_zero]
  rw [(HasSum.sum (f := fun k => ‖T (c k)‖ₑ ^ 2) h1 h2).tsum_eq, add_zero]

/-- A normal operator with an eigenbasis of its range is Hilbert–Schmidt exactly if the squares of
the absolute values of the eigenvalues are summable. -/
theorem isHilbertSchmidt_iff_summable_eigenvalue :
    IsHilbertSchmidt T ↔ Summable fun i => ‖lam i‖ ^ 2 := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  rw [isHilbertSchmidt_iff_summable b, summable_norm_sq_iff, summable_norm_sq_iff,
    tsum_enorm_sq_eq_tsum_eigenvalue hT hv he hs]

/-- The real Hilbert–Schmidt sum of a normal operator is the sum of the squares of the absolute
values of the eigenvalues. -/
theorem tsum_norm_sq_eq_tsum_eigenvalue (b : HilbertBasis κ ℂ H) :
    ∑' j, ‖T (b j)‖ ^ 2 = ∑' i, ‖lam i‖ ^ 2 := by
  by_cases h : IsHilbertSchmidt T
  · have h1 := (isHilbertSchmidt_iff_summable b).1 h
    have h2 := (isHilbertSchmidt_iff_summable_eigenvalue hT hv he hs).1 h
    have h3 := tsum_enorm_sq_eq_tsum_eigenvalue hT hv he hs b
    rw [tsum_enorm_sq_eq_ofReal h1, tsum_enorm_sq_eq_ofReal h2] at h3
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ => by positivity)
      (tsum_nonneg fun _ => by positivity)).1 h3
  · rw [tsum_eq_zero_of_not_summable fun hs => h ((isHilbertSchmidt_iff_summable b).2 hs),
      tsum_eq_zero_of_not_summable fun h' =>
        h ((isHilbertSchmidt_iff_summable_eigenvalue hT hv he hs).2 h')]

/-- **A normal operator with an eigenbasis of its range is of trace class exactly if the eigenvalues
are absolutely summable.** -/
theorem isTraceClass_iff_summable_eigenvalue : IsTraceClass T ↔ Summable fun i => ‖lam i‖ := by
  obtain ⟨w, c, hc, hc0⟩ := exists_hilbertBasis_of_isStarNormal hT hv hs
  have h1 : ∀ i, ⟪c (.inl i), CFC.abs T (c (.inl i))⟫_ℂ = (‖lam i‖ : ℂ) := fun i => by
    rw [hc, abs_apply_eq_of_isStarNormal hT (he i), inner_smul_right, inner_self_eq_norm_sq_to_K,
      hv.1]
    simp
  have h2 : ∀ j, ⟪c (.inr j), CFC.abs T (c (.inr j))⟫_ℂ = 0 := fun j => by
    have : ‖CFC.abs T (c (.inr j))‖ = 0 := by rw [norm_abs_apply, hc0, norm_zero]
    rw [norm_eq_zero.1 this, inner_zero_right]
  rw [isTraceClass_iff_summable c]
  constructor
  · intro h
    have := h.comp_injective Sum.inl_injective
    simpa only [Function.comp_def, h1, Complex.summable_ofReal] using this
  · intro h
    refine (HasSum.sum (f := fun k => ⟪c k, CFC.abs T (c k)⟫_ℂ) (a := ∑' i, (‖lam i‖ : ℂ)) (b := 0)
      ?_ ?_).summable
    · simpa only [Function.comp_def, h1] using (Complex.summable_ofReal.2 h).hasSum
    · simpa only [Function.comp_def, h2] using hasSum_zero

/-- **The trace of a normal operator of trace class is the sum of its eigenvalues.** -/
theorem tsum_inner_eq_tsum_eigenvalue (h : IsTraceClass T) (b : HilbertBasis κ ℂ H) :
    ∑' j, ⟪b j, T (b j)⟫_ℂ = ∑' i, lam i := by
  obtain ⟨w, c, hc, hc0⟩ := exists_hilbertBasis_of_isStarNormal hT hv hs
  rw [tsum_inner_eq_of_isTraceClass b c h]
  have h0 := summable_inner_of_isTraceClass c h
  have h1 : ∀ i, ⟪c (.inl i), T (c (.inl i))⟫_ℂ = lam i := fun i => by
    rw [hc, he, inner_smul_right, inner_self_eq_norm_sq_to_K, hv.1]
    simp
  have h2 : HasSum (fun i => ⟪c (.inl i), T (c (.inl i))⟫_ℂ) (∑' i, lam i) := by
    have := (h0.comp_injective Sum.inl_injective).hasSum
    simpa only [Function.comp_def, h1] using this
  have h3 : HasSum (fun j => ⟪c (.inr j), T (c (.inr j))⟫_ℂ) 0 := by simp [hc0, hasSum_zero]
  rw [(HasSum.sum (f := fun k => ⟪c k, T (c k)⟫_ℂ) h2 h3).tsum_eq, add_zero]

end ComplementaryLemmas.TraceClass
