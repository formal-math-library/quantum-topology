import Canon.Algebra.Homology.MappingCylinder
import Canon.Algebra.Module.GradedModule.FiniteType
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.QuasiIso

universe v u

open CategoryTheory

namespace ChainComplex

variable {R : Type u} [Ring R]

/-- The chain complex `K` of `R`-modules is **perfect**: it is quasi-isomorphic to a bounded
complex `P` of finitely generated projective modules. The quasi-isomorphism is asked for as a chain
map from `P` to `K`. As `P` is a bounded complex of projective modules, every isomorphism from `P`
to `K` in the derived category comes from such a map. -/
def IsPerfect (K : ChainComplex (ModuleCat.{v} R) ℤ) : Prop :=
  ∃ P : ChainComplex (ModuleCat.{v} R) ℤ,
    GradedModule.IsBounded (fun n : ℤ => P.X n) ∧
      GradedModule.FiniteType R (fun n : ℤ => P.X n) ∧
      GradedModule.Projective R (fun n : ℤ => P.X n) ∧
      ∃ f : P ⟶ K, QuasiIso f

end ChainComplex
