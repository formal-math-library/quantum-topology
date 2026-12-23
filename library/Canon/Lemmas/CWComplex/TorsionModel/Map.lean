/-
Lemmas only: the cellular chains as a model of a maximal abelian covering.
-/
import Canon.Lemmas.CWComplex.TorsionModel
import Canon.Lemmas.Torsion.BasisMatrix
import Canon.Lemmas.Torsion.FieldMap

/-!
# The torsion of a maximal abelian covering

Every maximal abelian covering of a finite CW complex has, by its cellular chains, a torsion
along `milnorHom`, and this torsion is a Milnor torsion.

## Main results

* `Topology.CWComplex.IsMilnorTorsion.exists_isModelTorsion`.
-/

open CategoryTheory AlgebraicTopology

universe u

namespace Topology.CWComplex.IsMilnorTorsion

open Topology.RelCWComplex

variable {X : Type u} [TopologicalSpace X] [ConnectedSpace X] [T2Space X]
  [CWComplex (Set.univ : Set X)] [Finite (Set.univ : Set X)]

/-- A maximal abelian covering has a torsion along `milnorHom` which is a Milnor torsion. -/
theorem exists_isModelTorsion
    {E : Type u} [TopologicalSpace E] [AddAction (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)) E] [ContinuousConstSMul (Multiplicative
      (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))) E]
    {p : C(E, X)} (hp : IsMaximalAbelianCovering p) :
    ∃ τ, IsMilnorTorsion (X := X) τ ∧ IsModelTorsion E (milnorHom X) τ := by
  obtain ⟨g, N, m, b, hi, hs, hm, hT⟩ := exists_comparison hp
  exact ⟨_, hT, _, N, b, g, 1, hi, hs, ⟨m, hm⟩, by simp⟩

end Topology.CWComplex.IsMilnorTorsion
