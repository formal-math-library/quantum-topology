/-
Consistent state sums that every dual graph computes.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.StateSum

/-!
# State sums over dual graphs

A consistent state sum over the ribbonisations of dual foams which the dual graphs of triangulations
compute as well.  Its orbifold theory is that of `FieldTheoryResults.Orbifold.IsFoamSum.theory`.

## Main definitions

* `FieldTheoryResults.Orbifold.IsStateSum`: consistent values of the state sum.
-/

open BordismB CategoryTheory MonoidalCategory DGGPR DefectTQFT

universe v u

namespace FieldTheoryResults.Orbifold

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k} (D : SpecialOrbifoldDatum k θ)
  (Z : RTTheory k θ r)

/-- The values `V` are those of a consistent state sum which the dual graphs of triangulations
compute, too. -/
structure IsStateSum (V : StateValues D Z) : Prop extends IsFoamSum D Z V where
  /-- Every bordism has a triangulation with a dual graph extending those of its ends. -/
  exists_dualGraph : ∀ {S S' : ExtendedSurface} (W : BordismB S.surface S'.surface)
    (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface),
    ∃ (t : BordismTriangulation W τ τ')
      (G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W),
      D.IsDualGraph t G
  /-- Every dual graph computes the value. -/
  eq_value : ∀ {S S' : ExtendedSurface} (W : ExtendedBordismB S S')
    (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface)
    (t : BordismTriangulation W.toBordismB τ τ')
    (G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W.toBordismB),
    D.IsDualGraph t G → D.volumeFactor t • Z.map (graphCobordism W G) = V W τ τ'

end FieldTheoryResults.Orbifold
