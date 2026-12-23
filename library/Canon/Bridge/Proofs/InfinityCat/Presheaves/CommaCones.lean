import Canon.Bridge.Proofs.InfinityCat.IndCompletion.DenseTransport

/-!
# The diagram of the cone of a slice

## Main results

* `InfinityCat.KanExtensions.ι₀_commaCone`: the diagram of the cone of a slice.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

namespace InfinityCat

/-- The cone of a slice starts at the projection followed by the map. -/
theorem KanExtensions.ι₀_commaCone {C D : SSet.{u}} (f : C ⟶ D) (d : D _⦋0⦌) :
    ι₀ ≫ KanExtensions.commaCone f d = KanExtensions.commaProj f d ≫ f := by
  rw [← KanExtensions.collageCone_proj, ← Category.assoc, KanExtensions.ι₀_collageCone,
    Category.assoc, SSet.mapCollage.inclSource_proj]

end InfinityCat
