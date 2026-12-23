/-
The spectral theorem for compact normal operators.
-/
import Canon.Lemmas.ComplementaryLemmas.TraceClass.Normal
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Compact normal operators have an eigenbasis

The range of a compact normal operator has an orthonormal basis of eigenvectors.  So a normal
operator is Hilbert–Schmidt, or of trace class, exactly if its range has such a basis whose
eigenvalues are square summable, or absolutely summable.

## Main statements

* `ComplementaryLemmas.TraceClass.exists_eigenbasis_of_isCompactOperator`.
* `ComplementaryLemmas.TraceClass.isHilbertSchmidt_iff_exists_eigenbasis`.
* `ComplementaryLemmas.TraceClass.isTraceClass_iff_exists_eigenbasis`.
* `ComplementaryLemmas.TraceClass.tsum_inner_eq_tsum_finrank`: the trace, with the multiplicities of the
  eigenvalues.
-/

open scoped InnerProductSpace
open Module.End

namespace ComplementaryLemmas.TraceClass

open ContinuousLinearMap

universe u

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {T : H →L[ℂ] H}

/-- A compact self-adjoint operator has an eigenvector in each closed invariant subspace that is not
zero. -/
theorem exists_eigenvector_mem {S : H →L[ℂ] H} (hS : IsCompactOperator S) (hS' : S.IsSymmetric)
    {M : Submodule ℂ H} (hM : IsClosed (M : Set H)) (hM0 : M ≠ ⊥) (hMS : ∀ x ∈ M, S x ∈ M) :
    ∃ x ∈ M, x ≠ 0 ∧ ∃ c : ℂ, S x = c • x := by
  have : CompleteSpace M := hM.completeSpace_coe
  have hc : IsCompactOperator (S.restrict hMS) := hS.restrict' hMS
  have hs : (S.restrict hMS).IsSymmetric := hS'.restrict_invariant hMS
  by_contra! h
  have h0 : ∀ c, eigenspace (S.restrict hMS : Module.End ℂ M) c = ⊥ := fun c => by
    refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
    by_contra hx0
    exact h x x.2 (by simpa using hx0) c (congrArg Subtype.val (mem_eigenspace_iff.1 hx))
  have h1 := orthogonalComplement_iSup_eigenspaces_eq_bot hc hs
  simp only [h0, iSup_bot, Submodule.bot_orthogonal_eq_top] at h1
  exact hM0 ((Submodule.eq_bot_iff _).2 fun x hx => by
    have : (⟨x, hx⟩ : M) ∈ (⊥ : Submodule ℂ M) := h1 ▸ Submodule.mem_top
    simpa using this)

/-- **The spectral theorem for compact normal operators**: the eigenspaces have trivial orthogonal
complement. -/
theorem orthogonal_iSup_eigenspace_eq_bot (hT : IsStarNormal T) (hc : IsCompactOperator T) :
    (⨆ c, eigenspace (T : Module.End ℂ H) c)ᗮ = ⊥ := by
  set M := (⨆ c, eigenspace (T : Module.End ℂ H) c)ᗮ with hM
  have hmem : ∀ x, x ∈ M ↔ ∀ (c : ℂ) (y : H), T y = c • y → ⟪y, x⟫_ℂ = 0 := fun x => by
    rw [hM, ← Submodule.iInf_orthogonal]
    simp [Submodule.mem_orthogonal]
  have hMT : ∀ x ∈ M, T x ∈ M := fun x hx => (hmem _).2 fun c y hy => by
    rw [← adjoint_inner_left, adjoint_apply_eq_of_isStarNormal hT hy, inner_smul_left,
      (hmem x).1 hx c y hy, mul_zero]
  have hMT' : ∀ x ∈ M, adjoint T x ∈ M := fun x hx => (hmem _).2 fun c y hy => by
    rw [adjoint_inner_right, hy, inner_smul_left, (hmem x).1 hx c y hy, mul_zero]
  by_contra h0
  let A : H →L[ℂ] H := T + adjoint T
  let B : H →L[ℂ] H := Complex.I • (T - adjoint T)
  have hc' : IsCompactOperator (adjoint T) := by
    obtain ⟨W, hW⟩ := exists_comp_eq_of_norm_le T (adjoint T) (C := 1) fun x => by
      rw [one_mul, isStarNormal_iff_norm_eq_adjoint.1 hT x]
    exact hW ▸ hc.clm_comp W
  have hA : A.IsSymmetric := fun x y => by
    simp [A, inner_add_left, inner_add_right, adjoint_inner_left, adjoint_inner_right, add_comm]
  have hB : B.IsSymmetric := fun x y => by
    simp [B, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      adjoint_inner_left, adjoint_inner_right]
    ring
  have hTT : ∀ x, adjoint T (T x) = T (adjoint T x) := fun x =>
    congrArg (· x) hT.star_comm_self.eq
  have hAB : ∀ x, A (B x) = B (A x) := fun x => by
    simp [A, B, hTT, smul_sub]
    abel
  obtain ⟨x, hx, hx0, a, ha⟩ := exists_eigenvector_mem (hc.add hc') hA
    (Submodule.isClosed_orthogonal _) h0 fun x hx => M.add_mem (hMT x hx) (hMT' x hx)
  let F : Submodule ℂ H := M ⊓ (A - a • ContinuousLinearMap.id ℂ H).ker
  have hF : ∀ y, y ∈ F ↔ y ∈ M ∧ A y = a • y := fun y => by
    simp [F, sub_eq_zero]
  obtain ⟨y, hy, hy0, b, hb⟩ := exists_eigenvector_mem (M := F) ((hc.sub hc').smul Complex.I) hB
    ((Submodule.isClosed_orthogonal _).inter (ContinuousLinearMap.isClosed_ker _))
    (fun h => hx0 ((Submodule.eq_bot_iff _).1 h x ((hF x).2 ⟨hx, ha⟩))) fun y hy => by
      obtain ⟨h1, h2⟩ := (hF y).1 hy
      exact (hF _).2 ⟨M.smul_mem _ (M.sub_mem (hMT y h1) (hMT' y h1)), by
        rw [hAB, h2, map_smul]⟩
  obtain ⟨h1, h2⟩ := (hF y).1 hy
  -- a common eigenvector of both parts is one of the operator
  have h3 : T y = ((a - Complex.I * b) / 2) • y := by
    have h4 : (2 : ℂ) • T y = A y - Complex.I • B y := by
      simp [A, B, smul_smul, two_smul]
      abel
    have h5 : T y = (2⁻¹ : ℂ) • (2 : ℂ) • T y := by simp [smul_smul]
    rw [h5, h4, h2, hb, smul_smul, ← sub_smul, smul_smul]
    congr 1
    ring
  exact hy0 (inner_self_eq_zero.1 ((hmem y).1 h1 _ y h3))

/-- Eigenvectors of a normal operator for different eigenvalues are orthogonal. -/
theorem inner_eq_zero_of_isStarNormal (hT : IsStarNormal T) {x y : H} {c d : ℂ} (hcd : c ≠ d)
    (hx : T x = c • x) (hy : T y = d • y) : ⟪x, y⟫_ℂ = 0 := by
  have h : ⟪adjoint T x, y⟫_ℂ = ⟪x, T y⟫_ℂ := adjoint_inner_left T y x
  rw [adjoint_apply_eq_of_isStarNormal hT hx, hy, inner_smul_left, inner_smul_right] at h
  have h' : (c - d) * ⟪x, y⟫_ℂ = 0 := by
    rw [sub_mul, ← h]
    simp
  exact (mul_eq_zero.1 h').resolve_left (sub_ne_zero.2 hcd)

/-- A generalised eigenvector of a normal operator is an eigenvector. -/
theorem maxGenEigenspace_eq_eigenspace (hT : IsStarNormal T) (c : ℂ) :
    maxGenEigenspace (T : Module.End ℂ H) c = eigenspace (T : Module.End ℂ H) c := by
  refine le_antisymm (fun x hx => ?_) eigenspace_le_maxGenEigenspace
  obtain ⟨k, hk⟩ := (mem_maxGenEigenspace _ _ _).1 hx
  refine mem_eigenspace_iff.2 ?_
  induction k generalizing x with
  | zero => simp [show x = 0 from hk]
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply] at hk
    set u := ((T : Module.End ℂ H) - c • 1) x
    have h1 : T u = c • u := ih u ((mem_maxGenEigenspace _ _ _).2 ⟨k, hk⟩) hk
    have h2 : u = T x - c • x := rfl
    have h3 : ⟪u, u⟫_ℂ = 0 := by
      nth_rw 2 [h2]
      rw [inner_sub_right, ← adjoint_inner_left, adjoint_apply_eq_of_isStarNormal hT h1,
        inner_smul_left, inner_smul_right]
      simp
    rw [inner_self_eq_zero, h2, sub_eq_zero] at h3
    exact h3

/-- The eigenvectors of an eigenbasis of the range for one eigenvalue span its eigenspace. -/
theorem span_eq_eigenspace {ι : Type*} {v : ι → H} {lam : ι → ℂ} (hT : IsStarNormal T)
    (he : ∀ i, T (v i) = lam i • v i)
    (hs : (Submodule.span ℂ (Set.range v)).topologicalClosure = T.range.topologicalClosure)
    {c : ℂ} (hc : c ≠ 0) [Finite {i // lam i = c}] :
    Submodule.span ℂ (Set.range fun i : {i // lam i = c} => v i) =
      eigenspace (T : Module.End ℂ H) c := by
  set K := Submodule.span ℂ (Set.range fun i : {i // lam i = c} => v i)
  have hK : K ≤ eigenspace (T : Module.End ℂ H) c := Submodule.span_le.2 <| by
    rintro _ ⟨⟨i, rfl⟩, rfl⟩
    exact mem_eigenspace_iff.2 (he i)
  refine le_antisymm hK fun x hx => ?_
  have : FiniteDimensional ℂ K := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  obtain ⟨p, hp, q, hq, rfl⟩ := K.exists_add_mem_mem_orthogonal x
  have hq' : T q = c • q := mem_eigenspace_iff.1 ((Submodule.add_mem_iff_right _ (hK hp)).1 hx)
  have h1 : q ∈ (Submodule.span ℂ (Set.range v))ᗮ := by
    refine (Submodule.mem_orthogonal _ _).2 fun u hu => ?_
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i, rfl⟩ := hu
      by_cases hi : lam i = c
      · exact hq _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
      · exact inner_eq_zero_of_isStarNormal hT hi (he i) hq'
    | zero => exact inner_zero_left _
    | add u u' _ _ h h' => rw [inner_add_left, h, h', add_zero]
    | smul c u _ h => rw [inner_smul_left, h, mul_zero]
  have h2 : q ∈ (Submodule.span ℂ (Set.range v)).topologicalClosure := by
    rw [hs]
    exact T.range.le_topologicalClosure ⟨c⁻¹ • q, by simp [hq', hc]⟩
  rw [← Submodule.orthogonal_orthogonal_eq_closure] at h2
  have h3 : q = 0 := inner_self_eq_zero.1 (h2 q h1)
  rw [h3, add_zero]
  exact hp

/-- **The range of a compact normal operator has an eigenbasis**: orthonormal eigenvectors with
nonzero eigenvalues whose closed span is the closure of the range. -/
theorem exists_eigenbasis_of_isCompactOperator {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsStarNormal T)
    (hc : IsCompactOperator T) :
    ∃ (ι : Type u) (v : ι → H) (lam : ι → ℂ), Orthonormal ℂ v ∧
      (∀ i, T (v i) = lam i • v i) ∧ (∀ i, lam i ≠ 0) ∧
      (Submodule.span ℂ (Set.range v)).topologicalClosure = T.range.topologicalClosure := by
  let E : ℂ → Submodule ℂ H := fun c => (T - c • ContinuousLinearMap.id ℂ H).ker
  have hE : ∀ c x, x ∈ E c ↔ T x = c • x := fun c x => by simp [E, sub_eq_zero]
  have : ∀ c, CompleteSpace (E c) := fun c =>
    (ContinuousLinearMap.isClosed_ker (T - c • ContinuousLinearMap.id ℂ H)).completeSpace_coe
  choose w d hd using fun c => exists_hilbertBasis ℂ (E c)
  have hv : ∀ i : Σ c : {c : ℂ // c ≠ 0}, w c, T (d i.1 i.2 : H) = (i.1 : ℂ) • (d i.1 i.2 : H) :=
    fun i => (hE _ _).1 (d i.1 i.2).2
  refine ⟨Σ c : {c : ℂ // c ≠ 0}, w c, fun i => (d i.1 i.2 : H), fun i => i.1, ⟨fun i => ?_, ?_⟩,
    hv, fun i => i.1.2, ?_⟩
  · exact (d i.1).orthonormal.1 i.2
  · rintro ⟨c, i⟩ ⟨c', j⟩ hij
    by_cases h : c = c'
    · subst h
      exact (d c).orthonormal.2 fun h => hij (congrArg _ h)
    · exact inner_eq_zero_of_isStarNormal hT (fun h' => h (Subtype.ext h')) (hv ⟨c, i⟩) (hv ⟨c', j⟩)
  · rw [← Submodule.orthogonal_orthogonal_eq_closure, ← Submodule.orthogonal_orthogonal_eq_closure,
      hT.orthogonal_range]
    congr 1
    refine le_antisymm (fun x hx => ?_) fun x hx => ?_
    · -- a vector orthogonal to the basis is orthogonal to each eigenspace that is not the kernel
      have h1 : ∀ c : ℂ, c ≠ 0 → x ∈ (E c)ᗮ := fun c h0 => by
        have h2 := (d c).hasSum_orthogonalProjectionOnto x
        have h3 : ∀ i, ⟪(d c i : H), x⟫_ℂ = 0 := fun i =>
          Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span
            (Set.mem_range_self (⟨⟨c, h0⟩, i⟩ : Σ c : {c : ℂ // c ≠ 0}, w c))) hx
        simp only [h3, zero_smul] at h2
        exact Submodule.orthogonalProjectionOnto_eq_zero_iff.1 (h2.unique hasSum_zero)
      obtain ⟨p, hp, q, hq, rfl⟩ := (E 0).exists_add_mem_mem_orthogonal x
      have h4 : q ∈ (⨆ c, eigenspace (T : Module.End ℂ H) c)ᗮ := by
        rw [← Submodule.iInf_orthogonal]
        refine (Submodule.mem_iInf _).2 fun c y hy => ?_
        have hy : T y = c • y := mem_eigenspace_iff.1 hy
        rcases eq_or_ne c 0 with rfl | h0
        · exact hq y ((hE _ _).2 hy)
        · have := h1 c h0 y ((hE _ _).2 hy)
          rwa [inner_add_right, inner_eq_zero_of_isStarNormal hT h0 hy ((hE _ _).1 hp),
            zero_add] at this
      rw [orthogonal_iSup_eigenspace_eq_bot hT hc, Submodule.mem_bot] at h4
      simpa [h4] using (hE _ _).1 hp
    · refine (Submodule.mem_orthogonal _ _).2 fun u hu => ?_
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨i, rfl⟩ := hu
        exact inner_eq_zero_of_isStarNormal hT i.1.2 (hv i) (d := 0) (by simpa using hx)
      | zero => exact inner_zero_left _
      | add u u' _ _ h h' => rw [inner_add_left, h, h', add_zero]
      | smul c u _ h => rw [inner_smul_left, h, mul_zero]

/-- **A normal operator is Hilbert–Schmidt exactly if its range has an orthonormal eigenbasis with
square summable eigenvalues.** -/
theorem isHilbertSchmidt_iff_exists_eigenbasis {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsStarNormal T) :
    IsHilbertSchmidt T ↔ ∃ (ι : Type u) (v : ι → H) (lam : ι → ℂ), Orthonormal ℂ v ∧
      (∀ i, T (v i) = lam i • v i) ∧ (Summable fun i => ‖lam i‖ ^ 2) ∧
      (Submodule.span ℂ (Set.range v)).topologicalClosure = T.range.topologicalClosure := by
  constructor
  · intro h
    obtain ⟨ι, v, lam, hv, he, -, hs⟩ :=
      exists_eigenbasis_of_isCompactOperator hT (isCompactOperator_of_isHilbertSchmidt h)
    exact ⟨ι, v, lam, hv, he, (isHilbertSchmidt_iff_summable_eigenvalue hT hv he hs).1 h, hs⟩
  · rintro ⟨ι, v, lam, hv, he, h, hs⟩
    exact (isHilbertSchmidt_iff_summable_eigenvalue hT hv he hs).2 h

/-- **A normal operator is of trace class exactly if its range has an orthonormal eigenbasis with
absolutely summable eigenvalues.** -/
theorem isTraceClass_iff_exists_eigenbasis {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsStarNormal T) :
    IsTraceClass T ↔ ∃ (ι : Type u) (v : ι → H) (lam : ι → ℂ), Orthonormal ℂ v ∧
      (∀ i, T (v i) = lam i • v i) ∧ (Summable fun i => ‖lam i‖) ∧
      (Submodule.span ℂ (Set.range v)).topologicalClosure = T.range.topologicalClosure := by
  constructor
  · intro h
    obtain ⟨ι, v, lam, hv, he, -, hs⟩ := exists_eigenbasis_of_isCompactOperator hT
      (isCompactOperator_of_isHilbertSchmidt (isHilbertSchmidt_of_isTraceClass h))
    exact ⟨ι, v, lam, hv, he, (isTraceClass_iff_summable_eigenvalue hT hv he hs).1 h, hs⟩
  · rintro ⟨ι, v, lam, hv, he, h, hs⟩
    exact (isTraceClass_iff_summable_eigenvalue hT hv he hs).2 h

/-- **The trace of a normal operator of trace class**, with each eigenvalue counted as often as its
eigenspace has dimensions. -/
theorem tsum_inner_eq_tsum_finrank {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} {κ : Type*} (hT : IsStarNormal T) (h : IsTraceClass T)
    (b : HilbertBasis κ ℂ H) : ∑' j, ⟪b j, T (b j)⟫_ℂ =
      ∑' c : ℂ, (Module.finrank ℂ (maxGenEigenspace (T : Module.End ℂ H) c) : ℂ) * c := by
  obtain ⟨ι, v, lam, hv, he, h0, hs⟩ :=
    exists_eigenbasis_of_isCompactOperator hT (isCompactOperator_of_isTraceClass h)
  have hsum := (isTraceClass_iff_summable_eigenvalue hT hv he hs).1 h
  rw [tsum_inner_eq_tsum_eigenvalue hT hv he hs h b, ← (Equiv.sigmaFiberEquiv lam).tsum_eq,
    Summable.tsum_sigma (f := fun p => lam (Equiv.sigmaFiberEquiv lam p))
      ((Equiv.sigmaFiberEquiv lam).summable_iff.2 hsum.of_norm)]
  refine tsum_congr fun c => ?_
  rcases eq_or_ne c 0 with rfl | hc
  · have : IsEmpty {i // lam i = 0} := ⟨fun i => h0 i i.2⟩
    simp
  have : Finite {i // lam i = c} := by
    by_contra hi
    have := not_finite_iff_infinite.1 hi
    have h1 := hsum.comp_injective (Subtype.val_injective (p := fun i => lam i = c))
    have h2 : ((fun i => ‖lam i‖) ∘ Subtype.val : {i // lam i = c} → ℝ) = fun _ => ‖c‖ :=
      funext fun i => congrArg norm i.2
    rw [h2, summable_const_iff, norm_eq_zero] at h1
    exact hc h1
  have := Fintype.ofFinite {i // lam i = c}
  rw [maxGenEigenspace_eq_eigenspace hT, ← span_eq_eigenspace hT he hs hc,
    finrank_span_eq_card (b := fun i : {i // lam i = c} => v i)
      (hv.linearIndependent.comp _ Subtype.val_injective), tsum_fintype]
  exact (Finset.sum_congr rfl fun i _ => i.2).trans (by simp)

end ComplementaryLemmas.TraceClass
