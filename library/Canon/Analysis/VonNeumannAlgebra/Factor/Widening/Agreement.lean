import Canon.Analysis.VonNeumannAlgebra.Factor
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space


universe u v

namespace VonNeumannAlgebra

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem exists_starAlgEquiv_of_starAlgEquiv (M : VonNeumannAlgebra H)
    {K' : Type v} [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']
    (e : M.toStarSubalgebra ≃⋆ₐ[ℂ] (K' →L[ℂ] K')) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K), Nonempty (M.toStarSubalgebra ≃⋆ₐ[ℂ] (K →L[ℂ] K)) := by
  have hsmall : Small.{u} K' := by
    rcases subsingleton_or_nontrivial K' with hK | hK
    · exact small_of_injective (β := H →L[ℂ] H) (f := fun _ => 0)
        (Function.injective_of_subsingleton _)
    · obtain ⟨w, hw⟩ := exists_norm_eq K' (zero_le_one (α := ℝ))
      let f : K' → H →L[ℂ] H := fun x =>
        ((e.symm ((innerSL ℂ w).smulRight x) : M.toStarSubalgebra) : H →L[ℂ] H)
      refine small_of_injective (f := f) ?_
      intro x y hxy
      have h1 := e.symm.injective (Subtype.val_injective hxy)
      have h2 := congrArg (fun T : K' →L[ℂ] K' => T w) h1
      simpa [hw] using h2
  obtain ⟨s, b, -⟩ := exists_hilbertBasis ℂ K'
  let eι : s ≃ Shrink.{u} s := equivShrink s
  have hortho : Orthonormal ℂ (b ∘ eι.symm) := b.orthonormal.comp _ eι.symm.injective
  have hspan : ⊤ ≤ (Submodule.span ℂ (Set.range (b ∘ eι.symm))).topologicalClosure := by
    rw [eι.symm.surjective.range_comp, b.dense_span]
  let b' : HilbertBasis (Shrink.{u} s) ℂ K' := HilbertBasis.mk hortho hspan
  exact ⟨lp (fun _ : Shrink.{u} s => ℂ) 2, inferInstance, inferInstance, inferInstance,
    ⟨e.trans b'.repr.conjStarAlgEquiv⟩⟩

theorem isTypeI_iff_exists_starAlgEquiv (M : VonNeumannAlgebra H) :
    M.IsTypeI ↔ M.IsFactor ∧ ∃ (K' : Type (max u v)) (_ : NormedAddCommGroup K')
      (_ : InnerProductSpace ℂ K') (_ : CompleteSpace K'),
        Nonempty (M.toStarSubalgebra ≃⋆ₐ[ℂ] (K' →L[ℂ] K')) := by
  constructor
  · rintro ⟨hF, K, _, _, _, ⟨e⟩⟩
    obtain ⟨s, b, -⟩ := exists_hilbertBasis ℂ K
    let eι : s ≃ ULift.{v} s := Equiv.ulift.symm
    have hortho : Orthonormal ℂ (b ∘ eι.symm) := b.orthonormal.comp _ eι.symm.injective
    have hspan : ⊤ ≤ (Submodule.span ℂ (Set.range (b ∘ eι.symm))).topologicalClosure := by
      rw [eι.symm.surjective.range_comp, b.dense_span]
    let b' : HilbertBasis (ULift.{v} s) ℂ K := HilbertBasis.mk hortho hspan
    exact ⟨hF, lp (fun _ : ULift.{v} s => ℂ) 2, inferInstance, inferInstance, inferInstance,
      ⟨e.trans b'.repr.conjStarAlgEquiv⟩⟩
  · rintro ⟨hF, K', _, _, _, ⟨e⟩⟩
    exact ⟨hF, exists_starAlgEquiv_of_starAlgEquiv M e⟩

end VonNeumannAlgebra
