/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.FusionStateSum.Bordism
import Canon.Lemmas.HQFT.DualSkeleton.Bases
import Canon.Lemmas.HQFT.DualSkeleton.Sum
import Canon.Lemmas.Triangulation.PositiveOrderings

/-!
# The Turaev–Viro state sum of a bordism is the state sum on the dual skeleton

Turaev and Virelizier build the state sum of a bordism from the graphs on the spheres round the
vertices of a skeleton, contracted along the edges of the skeleton.  On the skeleton dual to a
triangulation this is the matrix `DefectTQFT.BordismTriangulation.stateSum`.

## Main results

* `DefectTQFT.BordismTriangulation.stateSum_eq_skeletonSum`: the two sums agree.
-/

open CategoryTheory MonoidalCategory TensorCat PivotalCategoryB HQFT HQFT.DualSkeleton
open PreAbstractSimplicialComplex ColouredRegions.ContractionVectors

universe u v₁ u₁

noncomputable section

namespace DefectTQFT.BordismTriangulation

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
  {N : ℕ} {S : Fin N → {Y : C // IsSimpleObject k Y}} {X Y : BordismB.ClosedOrientedManifold 2}
  {W : BordismB X Y} {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}

/-- **The state sum of a triangulated bordism is the state sum on its dual skeleton.**

The skeleton has a ball round every vertex of the triangulation, a region for every edge, an edge
for every triangle and a vertex in every tetrahedron, and meets the ends in their dual graphs.  A
colouring `c` gives every region a simple object and selects a vector at every edge of the skeleton.
The graph on the sphere round a vertex has a number at these vectors, and the two ends of an edge
have dual bases, so the sum over `c` contracts the graphs along the edges.  The spheres are oriented
inwards, as for `HQFT.isGradedStateSum_iff_skeletonSum`. -/
theorem stateSum_eq_skeletonSum (hC : IsFiniteSemisimpleSpherical k C)
    (hS : ∀ Y : C, IsSimpleObject k Y → ∃! i, Nonempty (Y ≅ (S i : C)))
    (t : BordismTriangulation W τ₁ τ₂)
    {π : t.toTriangulation.complex.OrdTetrahedron → Equiv.Perm (Fin 4)}
    (hπ : ∀ σ, σ.toFun ∘ π σ ∈ t.toTriangulation.signedOrderings t.sign)
    {B : ∀ ℓ : t.toTriangulation.complex.OrdEdge → Fin N, ColouredRegions.ContractionVectors
      t.toTriangulation.complex.1 k (colouredRegions (fun e => (S (ℓ e) : C)) fun _ => false)}
    (hB : ∀ ℓ, B ℓ = standard _ _ hC.1.2.1) (c₂ : τ₂.Colouring k S) (c₁ : τ₁.Colouring k S) :
    t.stateSum S c₂ c₁ =
      IsAdditiveSpherical.categoryDim k C ^ τ₂.toTriangulation.numVertices /
          (∏ᶠ e, scalarDim k (S (c₂.1 e).1 : C)) *
        ((IsAdditiveSpherical.categoryDim k C)⁻¹ ^ t.toTriangulation.numVertices *
          ∑ᶠ (c : t.Colouring k S) (_ : Restricts t.inVertex c c₁ ∧ Restricts t.outVertex c c₂)
            (m : t.toTriangulation.complex.OrdTriangle → Fin (B fun e => c.1 e).card)
            (_ : ∀ s, (m s : ℕ) = c.2 s),
            (∏ᶠ e, scalarDim k (S (c.1 e) : C)) *
              ∏ᶠ σ, (B fun e => c.1 e).linkGraphValue m σ (π σ)) := by
  classical
  obtain rfl : B = fun ℓ => standard _ _ hC.1.2.1 := funext hB
  have hZ : ∀ (ℓ : t.toTriangulation.complex.OrdEdge → Fin N) e, (S (ℓ e) : C) = edgeObj
      (colouredRegions (fun e => (S (ℓ e) : C)) fun _ => false) e := fun ℓ e => by
    rw [edgeObj, ColouredRegions.obj, cross_colouredRegions]
    rfl
  have hsign : ∀ σ : t.toTriangulation.complex.OrdTetrahedron,
      σ.toFun ∈ (t.toTriangulation.signedOrderings fun s => -t.sign s) ↔
        Equiv.Perm.sign (π σ) = -1 := by
    intro σ
    obtain ⟨s, π', h, hs⟩ := hπ σ
    have hσ : σ.toFun = s.vertex ∘ ⇑(π' * (π σ)⁻¹) := funext fun i => by
      simpa using congrFun h ((π σ)⁻¹ i)
    rw [hσ, TriangulationB.vertex_comp_mem_signedOrderings_iff, map_mul, hs, map_inv,
      Int.units_inv_eq_self, ← neg_one_mul, mul_comm, mul_left_inj]
  rw [stateSum, if_pos ⟨hC, hS⟩, finsum_eq_sum_of_fintype]
  simp only [StateSum.sphericalTrace_id]
  refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun c _ => ?_))
  rw [finsum_eq_if]
  refine if_congr Iff.rfl ?_ rfl
  obtain ⟨m, hm⟩ := exists_index_standard hC.1.2.1 (hZ fun e => (c.1 e).1) c.2
  rw [finsum_eq_single _ m fun m' hm' => ?_, finsum_eq_if, if_pos hm]
  · exact congrArg _ (finprod_congr fun σ =>
      tetrahedronWeight_eq_linkGraphValue hC.1.2.1 (hZ fun e => (c.1 e).1) c.2 hm (hsign σ))
  · rw [finsum_eq_if, if_neg fun h => hm' (funext fun s => Fin.ext ((h s).trans (hm s).symm))]

end DefectTQFT.BordismTriangulation

end
