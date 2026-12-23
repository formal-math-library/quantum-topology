/-
Maps between the simplicial subsets of single maps out of opens and out of little cubes.
-/
import Canon.FactorizationHomology.OpenFamilies
import Canon.InfinityCat.LittleCubesAlgebras

/-!
# Point maps

The simplicial subset of one vertex includes as a constant map; between two of them there is
the constant map.

## Main definitions

* `FactorizationHomology.pointMap F G`: the map from the subset of the vertex of `F` to that of
  `G`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat

namespace FactorizationHomology

variable {n : ℕ} {V : SSet.{u}}

/-- The inclusion of the simplicial subset of one vertex is constant at it. -/
theorem range_const_ι {A : SSet.{u}} (a : A _⦋0⦌) :
    (Subcomplex.range (SSet.const (X := Δ[0]) a)).ι =
      SSet.const (X := (Subcomplex.range (SSet.const (X := Δ[0]) a) : SSet.{u})) a := by
  ext d ⟨x, y, rfl⟩
  rfl

/-- The constant map between the subsets of the vertices of two maps. -/
noncomputable def pointMap (F : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ V)
    (G : LittleCubesOperad.lift.{u} n ⟶ V) :
    (Subcomplex.range (SSet.const (X := Δ[0]) (homVertexEquiv _ V F)) : SSet.{u}) ⟶
      (Subcomplex.range (SSet.const (X := Δ[0]) (homVertexEquiv _ V G)) : SSet.{u}) :=
  SSet.const ⟨homVertexEquiv _ V G, ⟨stdSimplex.obj₀Equiv.symm 0, rfl⟩⟩

end FactorizationHomology
