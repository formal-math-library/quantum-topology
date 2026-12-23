/-
The algebra over AssocRL that a collar-gluing determines.
-/
import Canon.Lemmas.Checks.CollarAlgebra.Proofs.CollarGluing
import Canon.Lemmas.FactorizationHomology.AssocRL.Models.ModulePair

/-!
# The algebra over `AssocRL` of a collar-gluing

A collar-gluing of a `B`-manifold determines an algebra over `AssocRL` in the `B`-manifolds under
disjoint union: the collar, with the two pieces as its modules.

## Main results

* `Checks.CollarAlgebra.isAlgebra_of_isCollarAlgebra`: the algebra of a collar-gluing on the
  intervals is locally constant.
* `Checks.CollarAlgebra.exists_isAlgebraOf_of_isCollarGluing`: it comes from one over `AssocRL`.
-/

open CategoryTheory SSet Simplicial Opposite InfinityCat Set BManifold ComparisonTheorems.IntervalAlgebra

noncomputable section

namespace Checks.CollarAlgebra

attribute [local instance] isSymmetricMonoidal_mfldTensor

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop}
  [IsManifoldProperty P] {M : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌}
  {f : C(Points M, ℝ)}

/-- **The algebra of a collar-gluing on the intervals is locally constant**: the inclusion of a
disc-like open subset in an isotopic one goes to an equivalence. -/
theorem isAlgebra_of_isCollarAlgebra {T d} (hd : IsCollarAlgebra M f T d) :
    FactorizationHomology.IntervalOp.IsAlgebra (Icc (-1) 1) (mfldTensor.proj B P) T := by
  have hid : IsSymMonFunctor (mfldTensor.proj B P) (mfldTensor.proj B P) (𝟙 _) :=
    ⟨Category.id_comp _, fun e he => he⟩
  have h := isAlgebra_collarAlgebra_comp hid hd (isInvertibleEdge_map_inclEdge hd.1 hd)
  rwa [Category.comp_id] at h

/-- **A collar-gluing determines an algebra over `AssocRL` in the `B`-manifolds**, unique up to
equivalence: the one that gives, on `[-1, 1]`, each algebra of the collar-gluing. -/
theorem exists_isAlgebraOf_of_isCollarGluing (hf : IsCollarGluing M f) :
    ∃ S, (∀ T d, IsCollarAlgebra M f T d →
        IsAlgebraOf (Icc (-1) 1) (mfldTensor.proj B P) S T) ∧
      ∀ S' T d, IsCollarAlgebra M f T d →
        IsAlgebraOf (Icc (-1) 1) (mfldTensor.proj B P) S' T →
          AreNaturallyEquivalentOver (mfldTensor.proj B P) S S' := by
  have hq : IsSymmetricMonoidal (mfldTensor.proj B P) := inferInstance
  obtain ⟨T₀, d₀, h₀⟩ := exists_isCollarAlgebra M f hf
  obtain ⟨S, hS⟩ := exists_isAlgebraOf (isAlgebra_of_isCollarAlgebra h₀).2.1
    (isAlgebra_of_isCollarAlgebra h₀).2.2
  have h : ∀ T d, IsCollarAlgebra M f T d →
      IsAlgebraOf (Icc (-1) 1) (mfldTensor.proj B P) S T := fun T d hd =>
    hS.of_equivalent (isAlgebra_of_isCollarAlgebra hd).2.1 (isAlgebra_of_isCollarAlgebra hd).2.2
      (areNaturallyEquivalentOver_of_isCollarAlgebra h₀ hd)
  exact ⟨S, h, fun S' T d hd hS' => (h T d hd).equivalent_of_equivalent hS'
    (areNaturallyEquivalentOver_refl hq.isCoCartesianFibration T)⟩

end Checks.CollarAlgebra

end
