/-
The Hochschild homology of an extended Calabi–Yau A∞ category is that of a differential graded
category.
-/
import Canon.ChainFactorization.CalabiYau.AssociatedCategory
import Canon.Lemmas.ChainFactorization.Rectification.QuasiIso

/-!
# Hochschild homology through differential graded categories

The morphisms of an extended Calabi–Yau A∞ category form an A∞ category, which is quasi-isomorphic
to a differential graded category. The Hochschild complex of the extended category has the homology
of the Hochschild complex of every such differential graded category.

* `ChainFactorization.UnitalExtendedCalabiYau.homology_hochschildComplex`
-/

universe w u

open CategoryTheory GradedLinearQuiver

namespace ChainFactorization

/-- `ChainFactorization.UnitalExtendedCalabiYau.hochschildComplex` gives the Hochschild homology of
the differential graded category that belongs to `Φ`: the A∞ category of `Φ` is joined to some
differential graded category by A∞ functors that are bijective on objects and isomorphisms on the
cohomology of the morphism complexes, and the homology is that of every category so joined to it. -/
theorem UnitalExtendedCalabiYau.homology_hochschildComplex {K : Type w} [Field K] {Λ : Type u}
    {dim : ℤ} (Φ : UnitalExtendedCalabiYau.{w, u} K Λ dim) :
    let r : (Σ Q : GradedLinearQuiver.{w, u} K, AInfinityCategory Q) →
        (Σ Q : GradedLinearQuiver.{w, u} K, AInfinityCategory Q) → Prop := fun C D =>
      ∃ F : AInfinityFunctor C.2 D.2, Function.Bijective F.obj ∧ F.IsCohomologicallyFullyFaithful
    (∃ (R : GradedLinearQuiver.{w, u} K) (B : AInfinityCategory R), B.IsDG ∧
        Relation.EqvGen r ⟨_, Φ.toAInfinityCategory⟩ ⟨R, B⟩) ∧
      ∀ (R : GradedLinearQuiver.{w, u} K) (B : AInfinityCategory R),
        Relation.EqvGen r ⟨_, Φ.toAInfinityCategory⟩ ⟨R, B⟩ → ∀ n : ℤ,
          Nonempty (Φ.hochschildComplex.homology n ≅ (hochschildChainComplex B).homology n) := by
  refine ⟨?_, fun _ _ => nonempty_iso_hochschildHomology⟩
  obtain ⟨R, B, F, hB, hF, hF'⟩ := exists_isDG_isCohomologicallyFullyFaithful Φ.toAInfinityCategory
  exact ⟨R, B, hB, .rel _ _ ⟨F, hF, hF'⟩⟩

end ChainFactorization
