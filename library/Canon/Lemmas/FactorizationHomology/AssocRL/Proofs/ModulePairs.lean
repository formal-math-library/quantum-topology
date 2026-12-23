import Canon.Lemmas.FactorizationHomology.AssocRL.Models.ModulePair

/-!
# Pairs of modules are algebras over `AssocRL`

Ayala and Francis describe the locally constant algebras on `[-1, 1]` by the operad `AssocRL` of an
associative algebra with a unital left module and a unital right module.

## Main results

* `FactorizationHomology.isModulePair_iff_exists_assocRL`: the pairs of modules over an `E₁`-algebra
  are what the algebras over `AssocRL` give on `[-1, 1]` and on the line.
-/

universe u

open ComparisonTheorems.IntervalAlgebra InfinityCat

namespace FactorizationHomology

/-- **A pair of modules is an algebra over `AssocRL`**: `T` is a pair of a left and a right module
over the `E₁`-algebra `B` exactly when one algebra `S` over `AssocRL`, that is an associative algebra
with a unital module at each side, gives `B` on the line and `T` on `[-1, 1]`. -/
theorem isModulePair_iff_exists_assocRL {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}
    [IsSymmetricMonoidal q] {B : (IntervalOp.{u} Set.univ).1 ⟶ V}
    {T : (IntervalOp.{u} (Set.Icc (-1 : ℝ) 1)).1 ⟶ V} :
    IsModulePair q B T ↔ ∃ S, IsAlgebraOf .univ q S B ∧ IsAlgebraOf (.Icc (-1) 1) q S T := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hB, hT⟩ ↦ hT.isModulePair_iff.2 hB⟩
  obtain ⟨S, hS⟩ := exists_isAlgebraOf h.2.1.2.1 h.2.1.2.2
  exact ⟨S, hS.isModulePair_iff.1 h, hS⟩

end FactorizationHomology
