/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.ClosedRim
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.ClosedSystem
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.Union
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Exterior.RimSegment

/-!
# The free faces of the book with collars on the exterior

When a homeomorphism to the exterior takes the outer ends of the collars to the triangles of the
rim, the outer ends are the boundary, and a free face of the book with collars is a triangle of the
rim and conversely.

## Main results

* `FieldTheoryResults.CutExterior.image_outerEnds`: the outer ends are the boundary.
* `FieldTheoryResults.CutExterior.mem_outerFaces_iff`: the outer triangles are those of the rim.
-/

open Set Function CategoryTheory TensorCat DefectTQFT HQFT
open FieldTheoryResults.SurgeryHQFT HQFTExterior FurtherProofs.HQFTComparison
open DefectTQFT.SurgeryHQFT.OpenBook (CutBook page)
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.CutExterior

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}
  (Q : SurgeryPresentation P) (D : ExteriorData P)
  (e : CutBook Q.word Q.layout.rects ≃ₜ D.cob.W)
  (he : ∀ (i : RimIndex P.graph) q,
    D.place (e (couponCollar Q i.1 (outerTriangle Q i q))) = rimFace P.graph i q)

include he in
/-- **The outer ends go onto the boundary.** -/
theorem image_outerEnds (hM : IsEmpty P.surface.M) :
    e '' Q.layout.outerEnds = (𝓡∂ (2 + 1)).boundary D.cob.W := by
  ext p
  rw [D.mem_boundary_iff hM]
  constructor
  · rintro ⟨_, hy, rfl⟩
    obtain ⟨c, z, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨t, q, rfl⟩ := ((Q.layout.segment c).doublePattern Q.word).surjective z
    obtain ⟨d, rfl⟩ := (Q.layout.segment c).doubleIndex.surjective t
    rw [(Q.layout.segment c).doublePattern_tri]
    obtain ⟨i, -, hi⟩ := exists_outerTriangle_eq Q c d
    show D.place (e (couponCollar Q c _)) ∈ _
    rw [← hi q, he]
    exact rimFace_mem_frontier P.graph i q
  · intro hp
    obtain ⟨c, b, z, hz, hq⟩ := exists_rimPoint_eq P.graph hp
    obtain ⟨t, q, ht⟩ := exists_stdFace_eq (P.graph.size_pos c) hz
    obtain ⟨j, m, rfl⟩ := exists_cellTriangle_eq t
    refine ⟨couponCollar Q c (outerTriangle Q ⟨c, b, j, m⟩ q),
      mem_iUnion.2 ⟨c, (Q.layout.segment c).doubleTri Q.word _ q, rfl⟩,
      D.isClosedEmbedding.injective ?_⟩
    refine (he ⟨c, b, j, m⟩ q).trans (Eq.trans ?_ hq)
    show rimPoint P.graph c b _ = _
    rw [ht]

include he in
/-- **The triangles at the outer ends are the triangles of the rim.** -/
theorem mem_outerFaces_iff (g : stdSimplex ℝ (Fin 3) → CutBook Q.word Q.layout.rects) :
    (∃ c d, g = fun q => Q.layout.collar c (((Q.layout.segment c).doublePattern Q.word).outer
        ((Q.layout.segment c).doubleTri Q.word d q))) ↔
      ∃ i : RimIndex P.graph, ∀ q, D.place (e (g q)) = rimFace P.graph i q := by
  constructor
  · rintro ⟨c, d, rfl⟩
    obtain ⟨i, -, hi⟩ := exists_outerTriangle_eq Q c d
    refine ⟨i, fun q => ?_⟩
    show D.place (e (couponCollar Q c _)) = _
    rw [← hi q, he]
  · rintro ⟨i, hi⟩
    refine ⟨i.1, rimCell Q i, funext fun q =>
      e.injective (D.isClosedEmbedding.injective ((hi q).trans (he i q).symm))⟩

end FieldTheoryResults.CutExterior

end
