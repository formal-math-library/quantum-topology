/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Theory.Union
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.TuraevViro.StateSum

/-!
# Triangulations of a disjoint union

Over a trivial group a mark of a disjoint union in whose triangulation those of both pieces are
subcomplexes is isomorphic to the union of their marks, whatever the paths.

## Main statements

* `HQFT.StateSum.Mark.exists_unionIso`
-/

open PreAbstractSimplicialComplex
open scoped Manifold

universe u w' v'

noncomputable section

namespace HQFT.StateSum

open DefectTQFT

variable {G : Type w'} [Group G] [Subsingleton G] {X : Type v'} [TopologicalSpace X] {x : X}

/-- A mark of a disjoint union in whose triangulation those of two marks of the pieces are
subcomplexes is isomorphic to their union, by the two maps of vertices. -/
theorem Mark.exists_unionIso (φ : FundamentalGroup.Concat X x ≃* G) {M N L : XManifold.{u} X x 2}
    (D : M.DisjointUnion N L) (a : Mark x M) (b : Mark x N) (m : Mark x L)
    {i : Fin a.T.numVertices → Fin m.T.numVertices}
    {j : Fin b.T.numVertices → Fin m.T.numVertices} (hi : IsSubtriangulation D.i a.T m.T i)
    (hj : IsSubtriangulation D.j b.T m.T j) :
    ∃ iso : Mark.Iso (XManifold.XHomeomorph.refl L) (a.union D b) m,
      (∀ v, iso.e (a.unionInl D b v) = i v) ∧ ∀ v, iso.e (a.unionInr D b v) = j v := by
  refine Mark.exists_unionIso_of_path D a b m hi hj (fun v => ?_) fun v => ?_
  · exact ⟨((congrArg L.charMap (vertex_eq_apply
      (f := ⟨D.i, D.isLocalDiffeomorph_i.isLocalHomeomorph.continuous⟩) hi.apply hi.injective
        v)).trans (D.charMap_i _)).symm, homotopic_of_subsingleton φ _ _⟩
  · exact ⟨((congrArg L.charMap (vertex_eq_apply
      (f := ⟨D.j, D.isLocalDiffeomorph_j.isLocalHomeomorph.continuous⟩) hj.apply hj.injective
        v)).trans (D.charMap_j _)).symm, homotopic_of_subsingleton φ _ _⟩

end HQFT.StateSum

end
