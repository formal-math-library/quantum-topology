/-
Irreducible representations with a common vector functional.
-/
import Canon.Lemmas.Analysis.CStarAlgebra.Implementers

/-!
# Common vector functionals

Every nonzero vector of an irreducible representation is cyclic, so two irreducible
representations with a common vector functional are quasi-equivalent. An isomorphism of the
algebras of all bounded operators carrying one representation to another makes them
quasi-equivalent, also after restriction to any subalgebra.

## Main results

* `StarAlgHom.IsIrreducibleRep.denseRange_apply`.
* `StarAlgHom.IsIrreducibleRep.isQuasiEquivalent_of_inner_eq`.
* `StarAlgHom.isQuasiEquivalent_of_starAlgEquiv`.
-/

open scoped InnerProductSpace

universe u v w

namespace StarAlgHom

variable {B : Type u} [Ring B] [Algebra ℂ B] [StarRing B]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {π : B →⋆ₐ[ℂ] (H →L[ℂ] H)} {ρ : B →⋆ₐ[ℂ] (K →L[ℂ] K)}

/-- A nonzero vector of an irreducible representation is cyclic. -/
theorem IsIrreducibleRep.denseRange_apply (hπ : π.IsIrreducibleRep) {x : H} (hx : x ≠ 0) :
    DenseRange fun b => π b x := by
  let f : B →ₗ[ℂ] H := (ContinuousLinearMap.apply ℂ H x).toLinearMap.comp π.toAlgHom.toLinearMap
  rcases hπ.2 (LinearMap.range f).topologicalClosure (Submodule.isClosed_topologicalClosure _)
    (fun b y hy => map_mem_closure (π b).continuous hy (by
      rintro _ ⟨a, rfl⟩
      exact ⟨b * a, by simp [f]⟩)) with h | h
  · exact absurd ((Submodule.eq_bot_iff _).1 h x
      (Submodule.le_topologicalClosure _ ⟨1, by simp [f]⟩)) hx
  · exact Submodule.dense_iff_topologicalClosure_eq_top.2 h

/-- Irreducible representations with a common vector functional are quasi-equivalent. -/
theorem IsIrreducibleRep.isQuasiEquivalent_of_inner_eq (hπ : π.IsIrreducibleRep)
    (hρ : ρ.IsIrreducibleRep) {x : H} {y : K} (hx : x ≠ 0)
    (h : ∀ b, ⟪x, π b x⟫_ℂ = ⟪y, ρ b y⟫_ℂ) : π.IsQuasiEquivalent ρ := by
  let φ : B →ₗ[ℂ] ℂ := (innerSL ℂ x).toLinearMap.comp
    ((ContinuousLinearMap.apply ℂ H x).toLinearMap.comp π.toAlgHom.toLinearMap)
  have hy : y ≠ 0 := fun hy => hx (by simpa [hy] using h 1)
  exact IsGNSTriple.isQuasiEquivalent (φ := φ) ⟨fun b => rfl, hπ.denseRange_apply hx⟩
    ⟨fun b => (h b).symm, hρ.denseRange_apply hy⟩

/-- Representations carried into one another by an isomorphism of the algebras of all bounded
operators are quasi-equivalent. -/
theorem isQuasiEquivalent_of_starAlgEquiv (F : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (K →L[ℂ] K))
    (hF : ∀ b, F (π b) = ρ b) : π.IsQuasiEquivalent ρ := by
  let M := π.generatedVonNeumannAlgebra.toStarSubalgebra
  let N := ρ.generatedVonNeumannAlgebra.toStarSubalgebra
  have hmem : ∀ T, F T ∈ ρ.generatedVonNeumannAlgebra ↔ T ∈ π.generatedVonNeumannAlgebra := by
    intro T
    simp only [← SetLike.mem_coe, coe_generatedVonNeumannAlgebra]
    refine ⟨fun hT y hy => EquivLike.injective F ?_, fun hT y hy => ?_⟩
    · rw [map_mul, map_mul]
      refine hT _ ?_
      rintro _ ⟨b, rfl⟩
      rw [← hF, ← map_mul, ← map_mul, hy _ ⟨b, rfl⟩]
    · obtain ⟨y', rfl⟩ := EquivLike.surjective F y
      rw [← map_mul, ← map_mul, hT y' ?_]
      rintro _ ⟨b, rfl⟩
      apply EquivLike.injective F
      rw [map_mul, map_mul, hF]
      exact hy _ ⟨b, rfl⟩
  exact ⟨StarAlgEquiv.ofStarAlgHom
    ((F.toStarAlgHom.comp M.subtype).codRestrict N fun x => (hmem _).2 x.2)
    ((F.symm.toStarAlgHom.comp N.subtype).codRestrict M fun y => (hmem _).1 (by
      show F (F.symm _) ∈ _
      rw [StarAlgEquiv.apply_symm_apply]
      exact y.2))
    (StarAlgHom.ext fun x => Subtype.ext (F.symm_apply_apply _))
    (StarAlgHom.ext fun y => Subtype.ext (F.apply_symm_apply _)),
    fun b x hx => (congrArg F hx).trans (hF b)⟩

end StarAlgHom
