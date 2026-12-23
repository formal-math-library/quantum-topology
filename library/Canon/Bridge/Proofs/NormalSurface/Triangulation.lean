/-
Triangulations in the two parts of the library.
-/
import Canon.Triangulation.Basic
import Canon.Other.Proofs.Manifold.Triangulation
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Triangulations in the two parts of the library

`TriangulationB X` and `Canon.Triangulation X` hold the same data: a finite simplicial complex on
numbered vertices and a homeomorphism from its standard realisation, which is the same subset of
`Fin n → ℝ` in both parts of the library.  The translations below change neither the complex nor the map and
may compose the map with a homeomorphism of the triangulated space.

## Main definitions

* `TriangulationB.toOther`, `Canon.Triangulation.toTriangulationB`: the two translations.

## Main results

* `TriangulationB.numTetrahedra_toOther`, `Canon.Triangulation.card_tetrahedra_toTriangulationB`:
  both keep the number of tetrahedra.
-/

open Set

namespace TriangulationB

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A triangulation of `X` in this library as one of the other part of the library of a space `Y` homeomorphic
to `X`: the same complex, and the map followed by the homeomorphism. -/
abbrev toOther (T : TriangulationB X) (e : X ≃ₜ Y) : Canon.Triangulation Y where
  numVertices := T.numVertices
  complex := T.complex
  homeo := T.toHomeomorph.trans e

/-- The simplices of dimension `k` are the faces with `k + 1` vertices. -/
theorem mem_simplicesOfDim_toOther (T : TriangulationB X) (e : X ≃ₜ Y) {k : ℕ}
    {s : Finset (Fin T.numVertices)} :
    s ∈ (T.toOther e).simplicesOfDim k ↔ s ∈ T.complex ∧ s.card = k + 1 := by
  simp only [Canon.Triangulation.simplicesOfDim, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

/-- The translation keeps the number of tetrahedra. -/
theorem numTetrahedra_toOther (T : TriangulationB X) (e : X ≃ₜ Y) :
    (T.toOther e).numTetrahedra =
      Nat.card {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine congrArg Finset.card (Finset.ext fun s => ?_)
  exact (mem_simplicesOfDim_toOther T e).trans (by simp)

end TriangulationB

namespace Canon.Triangulation

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A triangulation of `X` in the other part of the library as one of this library of a space `Y` homeomorphic
to `X`: the same complex, and the map followed by the homeomorphism. -/
abbrev toTriangulationB (T : Canon.Triangulation X) (e : X ≃ₜ Y) : TriangulationB Y :=
  TriangulationB.ofHomeomorph T.complex (T.homeo.trans e)

/-- The translation keeps the number of tetrahedra. -/
theorem card_tetrahedra_toTriangulationB (T : Canon.Triangulation X) (e : X ≃ₜ Y) :
    Nat.card {s : Finset (Fin (T.toTriangulationB e).numVertices) //
      s ∈ (T.toTriangulationB e).complex ∧ s.card = 4} = T.numTetrahedra :=
  (TriangulationB.numTetrahedra_toOther (T.toTriangulationB e) e.symm).symm.trans rfl

end Canon.Triangulation
