/-
Surfaces in a piecewise linear 3-manifold.
-/
import Canon.AlgebraicTopology.TQFT.ModularFunctor.Slicing

/-!
# Surfaces in a piecewise linear 3-manifold

## Main results

* `ComplementaryLemmas.isPLSurface_image`: a combinatorial surface in the polyhedron of a piecewise linear
  3-manifold is a surface in the manifold.
* `ComplementaryLemmas.isPLSurface_of_exists`: so is one in a subdivision of the boundary complex.
* `ComplementaryLemmas.isPLSurface_empty`: the empty set is a surface in every piecewise linear
  3-manifold.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex

namespace ComplementaryLemmas

variable {M : Type} [TopologicalSpace M]

open scoped Classical in
/-- A combinatorial surface in the polyhedron by which a piecewise linear 3-manifold is given is a
surface in the manifold. -/
theorem isPLSurface_image (P : PLManifold 3 M)
    {L : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin P.N))}
    (hL : L.IsCombinatorialManifoldWithBoundary 2) (hLP : L.space ⊆ P.complex.space) {S : Set M}
    (hS : P.homeo '' {x | (x : EuclideanSpace ℝ (Fin P.N)) ∈ L.space} = S) : IsPLSurface P S := by
  subst hS
  let i : L.space ≃ₜ {x : P.complex.space | (x : EuclideanSpace ℝ (Fin P.N)) ∈ L.space} :=
    { toFun := fun x => ⟨⟨x, hLP x.2⟩, x.2⟩
      invFun := fun y => ⟨y.1, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨⟨P.N, L, hL, i.trans (P.homeo.image _)⟩, hL.1, L, hL.1, rfl, fun s _ =>
    ⟨AffineMap.id ℝ _, fun x _ => ?_⟩⟩
  exact congrArg Subtype.val (P.homeo.symm_apply_apply ⟨x, hLP x.2⟩)

open scoped Classical in
/-- A combinatorial surface in a subdivision of the boundary complex is a surface in the
manifold. -/
theorem isPLSurface_of_exists (P : PLManifold 3 M) {S : Set M}
    (h : ∃ T L : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin P.N)),
      T.space = (P.complex.boundary 3).space ∧ (∀ t ∈ T.faces, ∃ s ∈ (P.complex.boundary 3).faces,
        convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin P.N))) ⊆ convexHull ℝ ↑s) ∧
      L ≤ T ∧ L.IsCombinatorialManifoldWithBoundary 2 ∧
      S = P.homeo '' {x | (x : EuclideanSpace ℝ (Fin P.N)) ∈ L.space}) : IsPLSurface P S := by
  obtain ⟨T, L, -, hsub, hLT, hL, hS⟩ := h
  refine isPLSurface_image P hL (fun x hx => ?_) hS.symm
  obtain ⟨t, ht, hxt⟩ := mem_space_iff.1 hx
  obtain ⟨s, hs, hts⟩ := hsub t (hLT ht)
  exact mem_space_iff.2 ⟨s, hs.1, hts hxt⟩

/-- The empty set is a surface in every piecewise linear 3-manifold. -/
theorem isPLSurface_empty (P : PLManifold 3 M) : IsPLSurface P ∅ := by
  classical
  refine isPLSurface_image P (L := ⊥) ⟨Set.finite_empty, fun _ hv => (Set.notMem_empty _ hv).elim⟩
    (space_bot.trans_subset (empty_subset _)) ?_
  simp [space_bot]

end ComplementaryLemmas
