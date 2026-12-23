import Canon.Lemmas.MarkedSurface.Basis.DiagramModule

/-!
# The skein algebra of a marked surface as a quotient of the free module on diagrams

Thurston, *A positive basis for surface skein algebras*, Definition 3.2, defines the skein algebra
of a marked surface as the free abelian group on the curve diagrams, taken up to ambient isotopy,
modulo the skein reductions (C), (U), (P) and (M).  The ring `MarkedSurface.SkeinAlgebra M` is
presented by the diagrams and these relations, together with the rule that the product of two
transverse diagrams is their union.  For every marked surface the two are the same.

## Main results

* `MarkedSurface.SkeinAlgebra.exists_linearEquiv_isotopyClasses`: the free abelian group on the
  isotopy classes of diagrams modulo the skein reductions is the skein algebra.
-/

open Finsupp
open scoped Manifold ContDiff

namespace MarkedSurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [T2Space S]
  [SecondCountableTopology S] [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}

/-- **The skein algebra as Thurston defines it.**  On a marked surface take the free abelian group
on the curve diagrams up to ambient isotopy, and write `c K` for the class of the diagram `K` in it.
Its quotient by the differences of the two sides of the skein reductions (C), (U), (P) and (M) is
the skein algebra, the class of each diagram being its class there.  The product of two transverse
diagrams is their union, and any two diagrams become transverse by an ambient isotopy of the
second. -/
theorem SkeinAlgebra.exists_linearEquiv_isotopyClasses (hS : IsMarkedSurface I S M)
    (c : Diagram M → (Quot fun K K' : Diagram M => AmbientIsotopic M (K : Set S) K') →₀ ℤ)
    (hc : ∀ K, c K = single (Quot.mk _ K) 1) :
    ∃ e : (_ ⧸ Submodule.span ℤ
        ({f | ∃ (K K₁ K₂ : Diagram M) (p : S), IsResolution M K p K₁ K₂ ∧ f = c K - c K₁ - c K₂} ∪
          {f | ∃ K K' : Diagram M, IsLoopRemoval M K K' ∅ ∧ f = c K + 2 • c K'} ∪
          {f | ∃ (K K' : Diagram M) (p : S), IsLoopRemoval M K K' {p} ∧ f = c K - 2 • c K'} ∪
          {f | ∃ K : Diagram M, HasMonogon M K ∧ f = c K})) ≃ₗ[ℤ] SkeinAlgebra M,
      (∀ K : Diagram M, e (Submodule.Quotient.mk (c K)) = SkeinAlgebra.mk M K) ∧
      (∀ K L J : Diagram M, Transverse M (K : Set S) L → (J : Set S) = (K : Set S) ∪ L →
        e (Submodule.Quotient.mk (c K)) * e (Submodule.Quotient.mk (c L)) =
          e (Submodule.Quotient.mk (c J))) ∧
      ∀ K L : Diagram M, ∃ L' : Set S, AmbientIsotopic M (L : Set S) L' ∧
        Transverse M (K : Set S) L' ∧ IsCurveDiagram M ((K : Set S) ∪ L') := by
  let D := Quot fun K K' : Diagram M => AmbientIsotopic M (K : Set S) K'
  set φ : (D →₀ ℤ) →ₗ[ℤ] SkeinAlgebra M := linearCombination ℤ (Quot.lift
    (fun K : Diagram M => SkeinAlgebra.mk M (K : Set S))
    fun K K' h => mk_eq_of_ambientIsotopic K.2 K'.2 h) with hφ
  set π : (Diagram M →₀ ℤ) →ₗ[ℤ] (D →₀ ℤ) := lmapDomain ℤ ℤ (Quot.mk _) with hπ
  have hφc (K : Diagram M) : φ (c K) = SkeinAlgebra.mk M (K : Set S) := by
    simp [hφ, hc]
  have hπc (K : Diagram M) : π (single K 1) = c K := by simp [hπ, hc]
  have h2π (K : Diagram M) : π (single K 2) = 2 • c K := by simp [hπ, hc]
  have hφπ : φ ∘ₗ π = linearCombination ℤ fun K : Diagram M => SkeinAlgebra.mk M (K : Set S) := by
    refine lhom_ext' fun K => LinearMap.ext_ring ?_
    change φ (π (single K 1)) = linearCombination ℤ _ (single K 1)
    rw [hπc, hφc, linearCombination_single, one_smul]
  have hπs : Function.Surjective π := mapDomain_surjective Quot.mk_surjective
  have hφs : Function.Surjective φ := by
    obtain ⟨e, he⟩ := SkeinAlgebra.exists_linearEquiv hS
    intro x
    obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ (e.symm x)
    have h : e.toLinearMap ∘ₗ (localRelations M).mkQ = φ ∘ₗ π := by
      rw [hφπ]
      refine lhom_ext' fun K => LinearMap.ext_ring ?_
      change e (DiagramModule.mk K) = linearCombination ℤ _ (single K 1)
      rw [he, linearCombination_single, one_smul]
    exact ⟨π z, (LinearMap.congr_fun h z).symm.trans ((e.symm_apply_eq.1 hz.symm).symm)⟩
  set N : Submodule ℤ (D →₀ ℤ) := Submodule.span ℤ
    ({f | ∃ (K K₁ K₂ : Diagram M) (p : S), IsResolution M K p K₁ K₂ ∧ f = c K - c K₁ - c K₂} ∪
      {f | ∃ K K' : Diagram M, IsLoopRemoval M K K' ∅ ∧ f = c K + 2 • c K'} ∪
      {f | ∃ (K K' : Diagram M) (p : S), IsLoopRemoval M K K' {p} ∧ f = c K - 2 • c K'} ∪
      {f | ∃ K : Diagram M, HasMonogon M K ∧ f = c K}) with hN
  have hker : N = φ.ker := by
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro f (((⟨K, K₁, K₂, p, h, rfl⟩ | ⟨K, K', h, rfl⟩) | ⟨K, K', p, h, rfl⟩) | ⟨K, h, rfl⟩)
      · simp [hφc, mk_eq_add_of_isResolution K.2 K₁.2 K₂.2 h]
      · simp [hφc, mk_eq_neg_two_mul_of_isLoopRemoval K.2 K'.2 h]
      · simp [hφc, mk_eq_two_mul_of_isLoopRemoval K.2 K'.2 h]
      · simp [hφc, mk_eq_zero_of_hasMonogon K.2 h]
    · intro z hz
      obtain ⟨z, rfl⟩ := hπs z
      have h1 : z ∈ localRelations M := by
        rw [← SkeinAlgebra.linearCombination_eq_zero_iff hS, ← hφπ]
        exact hz
      have h2 : localRelations M ≤ N.comap π := by
        refine Submodule.span_le.2 ?_
        rintro f ((((⟨K, K', h, rfl⟩ | ⟨K, K₁, K₂, p, h, rfl⟩) | ⟨K, K', h, rfl⟩) |
          ⟨K, K', p, h, rfl⟩) | ⟨K, h, rfl⟩)
        · have h0 : c K = c K' := by
            have h1 : (Quot.mk _ K : D) = Quot.mk _ K' := Quot.sound h
            rw [hc, hc]
            exact congrArg (single · 1) h1
          simp [hπc, h0]
        · refine Submodule.subset_span (Or.inl (Or.inl (Or.inl ⟨K, K₁, K₂, p, h, ?_⟩)))
          rw [map_sub, map_sub, hπc, hπc, hπc]
        · refine Submodule.subset_span (Or.inl (Or.inl (Or.inr ⟨K, K', h, ?_⟩)))
          rw [map_add, hπc, h2π]
        · refine Submodule.subset_span (Or.inl (Or.inr ⟨K, K', p, h, ?_⟩))
          rw [map_sub, hπc, h2π]
        · exact Submodule.subset_span (Or.inr ⟨K, h, hπc K⟩)
      exact h2 h1
  refine ⟨(Submodule.quotEquivOfEq _ _ hker).trans (φ.quotKerEquivOfSurjective hφs),
    fun K => hφc K, fun K L J hKL hJ => ?_, fun K L => ?_⟩
  · change φ (c K) * φ (c L) = φ (c J)
    rw [hφc, hφc, hφc, hJ, SkeinAlgebra.mk_union_of_transverse K.2 L.2 (hJ ▸ J.2) hKL]
  · obtain ⟨L', h, h'⟩ := exists_ambientIsotopic_inGeneralPosition hS.finite K.2 L.2
    exact ⟨L', h, h'.1, h'.2⟩

end MarkedSurface
