import Canon.Lemmas.StatementNotions.EtaleCohomology.Covers.BaseChange
import Canon.Lemmas.StatementNotions.EtaleCohomology.StrictlyLocal.Integral

/-!
# Étale covers of integral algebras

An étale cover of an integral `A`-algebra has a section after an étale base change of `A`.
-/

universe u

open CategoryTheory Limits TensorProduct StatementNotions StatementNotions.EtaleCohomology

namespace ComplementaryLemmas

/-- Let `B` be integral over `A` and `C` an étale cover of `B`. Then near every prime ideal of `A`
the ring `A` has an étale algebra `E` such that the cover has a section over `B ⊗ E`. -/
theorem exists_etale_algHom_tensor {A : Type u} [CommRing A] (B C : Type u) [CommRing B]
    [CommRing C] [Algebra A B] [Algebra.IsIntegral A B] [Algebra B C] [Algebra.Etale B C]
    [Module.FaithfullyFlat B C] (p : PrimeSpectrum A) :
    ∃ (E : Type u) (_ : CommRing E) (_ : Algebra A E), Algebra.Etale A E ∧
      p ∈ Set.range (PrimeSpectrum.comap (algebraMap A E)) ∧ Nonempty (C →ₐ[B] B ⊗[A] E) := by
  obtain ⟨S, _, _, hS, hp⟩ := exists_isStrictLocalization p.asIdeal
  have := hS.isLocalRing
  have := hS.hasEtaleSections
  have hCS : Nonempty (C →ₐ[B] B ⊗[A] S) := by
    let _ : Algebra S (B ⊗[A] S) := Algebra.TensorProduct.rightAlgebra
    have : Algebra.IsIntegral S (B ⊗[A] S) :=
      .of_surjective (Algebra.TensorProduct.commRight A S B).toAlgHom
        (Algebra.TensorProduct.commRight A S B).surjective
    have := HasEtaleSections.of_isIntegral S (B ⊗[A] S)
    obtain ⟨s⟩ := HasEtaleSections.nonempty_algHom (C := B ⊗[A] S) ((B ⊗[A] S) ⊗[B] C)
    exact ⟨(s.restrictScalars B).comp Algebra.TensorProduct.includeRight⟩
  obtain ⟨E, hE, hE', hpE⟩ := hS.exists_etale (p := p) hp
    (P := fun E ↦ Nonempty (C →ₐ[B] B ⊗[A] E)) (fun {J _ _ F c} hc ⟨g⟩ ↦ by
      obtain ⟨j, f, -⟩ := exists_comp_eq_of_isColimit
        (isColimitOfPreserves (baseChange B A B) hc) g
      exact ⟨j, ⟨f⟩⟩) hCS
  exact ⟨E, inferInstance, inferInstance, hE, hpE, hE'⟩

end ComplementaryLemmas
