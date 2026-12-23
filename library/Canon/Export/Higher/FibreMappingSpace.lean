import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks

/-!
# Mapping spaces of a simplicial space as strict fibres
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace Export

/-- The mapping space `map_X(x, y)` of a simplicial space `X` at two points of `X₀`: the fibre
over `(x, y)` of `X₁ ⟶ X₀ × X₀`, the source and target map.

See more: rezk-model-homotopy-theory p.11 -/
noncomputable def fibreMappingSpace (X : SimplicialObject SSet.{u})
    (x y : (X _⦋0⦌) _⦋0⦌) : SSet.{u} :=
  pullback (lift (X.δ (1 : Fin 2)) (X.δ 0))
    (lift (const x) (const y) : Δ[0] ⟶ X _⦋0⦌ ⊗ X _⦋0⦌)

/-- The map `map_X(x, y) ⟶ map_Y(F x, F y)` induced by a map `F : X ⟶ Y` of simplicial spaces.

See more: rezk-model-homotopy-theory p.11 -/
noncomputable def fibreMappingSpace.map {X Y : SimplicialObject SSet.{u}} (F : X ⟶ Y)
    (x y : (X _⦋0⦌) _⦋0⦌) :
    fibreMappingSpace X x y ⟶
      fibreMappingSpace Y ((F.app _).app _ x) ((F.app _).app _ y) :=
  pullback.map _ _ _ _ (F.app _) (𝟙 _) (F.app _ ⊗ₘ F.app _)
    (by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [SimplicialObject.δ_def, F.naturality])
    (by apply CartesianMonoidalCategory.hom_ext <;> simp [const_comp])

end Export
