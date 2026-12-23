/-
Disjoint unions of morphisms of extended surfaces with parametrised boundary.
-/
import Canon.Bordism.ParametrizedGluing
import Canon.FurtherNotions.SurfaceUnion

/-!
# Disjoint unions of morphisms of extended surfaces

Two morphisms `(f, n)` and `(g, m)` of extended surfaces with parametrised boundary are put side by
side: the homeomorphisms act on their own parts, and the integers are added.

## Main definitions

* `FurtherNotions.surfaceSumUnion S T`: the data which exhibit `surfaceSum S T` as a disjoint union.
* `FurtherNotions.morphismSum f g`: the disjoint union of two morphisms.
-/

open AlgebraicTopology BordismB ParametrizedSurface

noncomputable section

namespace FurtherNotions

/-- The data which exhibit `surfaceSum S T` as a disjoint union of `S` and `T`: the identity. -/
def surfaceSumUnion (S T : ParametrizedSurface) : Union S T (surfaceSum S T) where
  homeo := Homeomorph.refl _
  preserves := Manifold.Orientation.homeomorphPreserves_id _
  indexEquiv := _root_.Equiv.refl _
  disc_inl _ _ _ := rfl
  disc_inr _ _ _ := rfl
  lagrangian_eq := by
    change sumLagrangian S.lagrangian T.lagrangian = _
    refine ((congrArg (fun f => Submodule.map f _) ?_).trans (Submodule.map_id _)).symm
    exact singularCohomologyB.map_id ..

/-- The **disjoint union of two morphisms** `(f, n)` and `(g, m)` of extended surfaces with
parametrised boundary is `(f ⊔ g, n + m)`: the homeomorphisms side by side, with the sum of the two
integers.

See more: andersen-ueno-rt-from-cft p.5
Convention: parametrised circles stand for marked points with directions, and isotopy classes of homeomorphisms for those of diffeomorphisms. -/
def morphismSum {S S' T T' : ParametrizedSurface} (f : Morphism S S') (g : Morphism T T') :
    Morphism (surfaceSum S T) (surfaceSum S' T') :=
  (surfaceSumUnion S T).morphism (surfaceSumUnion S' T') f g

end FurtherNotions
