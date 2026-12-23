/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Uniqueness.Compatible
import Canon.Lemmas.HQFT.StateSum.Relative.Collar
import Canon.Lemmas.Triangulation.CommonPieces

/-!
# Two fillings agree between squares of the collars

Two fillings of one X-cobordism between the same marks acquire a common collar at both ends, so
that they agree near the boundary.  Their complexes are then piecewise-linearly homeomorphic
relative to the boundary, and the values agree between two more collars.

## Main results

* `HQFT.StateSum.Filling.exists_agree_of_common_pieces`: fillings with common pieces around both
  bases agree linearly near the boundary.
* `HQFT.StateSum.Filling.collared_eq_of_agree`: the values agree between squares of collars.
-/

open CategoryTheory MonoidalCategory TensorCat
open scoped Manifold Topology

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT.StateSum.Filling

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {X : Type v'} [TopologicalSpace X] {x : X}
  {φ : FundamentalGroup.Concat X x ≃* G} {R : Reps k γ}
  {W : XCobordism.{u} X x 2} {a : Mark x W.xBase₀} {b : Mark x W.xBase₁}

/-- **Fillings with common pieces around both bases agree linearly near the boundary.** -/
theorem exists_agree_of_common_pieces {m₀ : Mark x W.xBase₀} {m₁ : Mark x W.xBase₁}
    (H H' : Filling W m₀ m₁) {Y₀ Y₁ : Type u} [TopologicalSpace Y₀] [TopologicalSpace Y₁]
    {S₀ : TriangulationB Y₀} {S₁ : TriangulationB Y₁} {j₀ : Y₀ → W.W} {j₁ : Y₁ → W.W}
    {g₀ : Fin S₀.numVertices → Fin H.T.numVertices} {g₁ : Fin S₁.numVertices → Fin H.T.numVertices}
    {g₀' : Fin S₀.numVertices → Fin H'.T.numVertices}
    {g₁' : Fin S₁.numVertices → Fin H'.T.numVertices}
    (hj₀ : ∀ m, Set.range j₀ ∈ 𝓝 (W.incl₀ m)) (hj₁ : ∀ m, Set.range j₁ ∈ 𝓝 (W.incl₁ m))
    (hg₀ : H.T.IsPiece S₀ j₀ g₀) (hg₀' : H'.T.IsPiece S₀ j₀ g₀')
    (hg₁ : H.T.IsPiece S₁ j₁ g₁) (hg₁' : H'.T.IsPiece S₁ j₁ g₁') :
    ∃ (U : Set W.W) (L : (Fin H.T.numVertices → ℝ) →ₗ[ℝ] Fin H'.T.numVertices → ℝ),
      IsOpen U ∧ (𝓡∂ 3).boundary W.W ⊆ U ∧
      ∀ y, H.T.toHomeomorph y ∈ U → L y = H'.T.toHomeomorph.symm (H.T.toHomeomorph y) := by
  refine ⟨interior (Set.range j₀ ∪ Set.range j₁), TriangulationB.commonVertexMap H.T H'.T,
    isOpen_interior, ?_, fun y hy => ?_⟩
  · rw [← W.range_union]
    rintro _ (⟨m, rfl⟩ | ⟨m, rfl⟩)
    exacts [mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset (hj₀ m) Set.subset_union_left),
      mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset (hj₁ m) Set.subset_union_right)]
  · rcases interior_subset hy with hy | hy
    exacts [hg₀.commonVertexMap_apply hg₀' y hy, hg₁.commonVertexMap_apply hg₁' y hy]

open Classical in
/-- **Two fillings agree between squares of the collars**, if they can be collared so as to
agree linearly near the boundary and if fillings with a piecewise-linear homeomorphism relative
to the boundary agree between collars. -/
theorem collared_eq_of_agree
    (hagree : ∀ F F' : Filling W a b, ∃ (H H' : Filling W a b) (U : Set W.W)
      (L : (Fin H.T.numVertices → ℝ) →ₗ[ℝ] Fin H'.T.numVertices → ℝ),
      IsOpen U ∧ (𝓡∂ 3).boundary W.W ⊆ U ∧
      (∀ y, H.T.toHomeomorph y ∈ U → L y = H'.T.toHomeomorph.symm (H.T.toHomeomorph y)) ∧
      H.value φ R = b.collarValue φ R * F.value φ R * a.collarValue φ R ∧
      H'.value φ R = b.collarValue φ R * F'.value φ R * a.collarValue φ R)
    (hrel : ∀ (F F' : Filling W a b) (h : Canon.PLHomeomorph F.T.complex F'.T.complex)
      (c : C(F.T.complex.stdRealization, F'.T.complex.stdRealization)),
      (∀ y, (c y : Fin F'.T.numVertices → ℝ) = h.toFun y) →
      ContinuousMap.HomotopicRel (F.T.toHomeomorph : C(F.T.complex.stdRealization, W.W))
        ((F'.T.toHomeomorph : C(F'.T.complex.stdRealization, W.W)).comp c)
        (F.T.toHomeomorph ⁻¹' (𝓡∂ 3).boundary W.W) →
      b.collarValue φ R * F.value φ R * a.collarValue φ R =
        b.collarValue φ R * F'.value φ R * a.collarValue φ R)
    (F F' : Filling W a b) :
    b.collarValue φ R ^ 2 * F.value φ R * a.collarValue φ R ^ 2 =
      b.collarValue φ R ^ 2 * F'.value φ R * a.collarValue φ R ^ 2 := by
  obtain ⟨H, H', U, L, hU, hbd, hL, hH, hH'⟩ := hagree F F'
  obtain ⟨h, c, hc, hrelH⟩ := exists_plHomeomorph_rel H H' hU hbd L hL
  have key := hrel H H' h c hc hrelH
  rw [hH, hH'] at key
  simpa only [sq, Matrix.mul_assoc] using key

end HQFT.StateSum.Filling

end
