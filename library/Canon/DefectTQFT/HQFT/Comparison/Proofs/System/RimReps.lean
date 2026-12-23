/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.RimSubdivision
import Canon.Lemmas.HQFT.StateSum.PatternIdentities

/-!
# Rim sums of the representatives of a graded category

The representatives of a spherical fusion graded category have the identities of all patterns, so
a glued oriented system with a simplicial rim has the rim sums of a triangulation for their
weights.

## Main results

* `FieldTheoryResults.RimSystem.exists_triangulation_rimSum`: the triangulation.
-/

open CategoryTheory MonoidalCategory TensorCat Function Set
open scoped Manifold ContDiff

universe w w' v₁ u₁

noncomputable section

namespace FieldTheoryResults.RimSystem

open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT HQFT.StateSum

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (R : Reps k γ)

/-- The representatives have a label of every degree. -/
theorem labelsOfDegree_nonempty (g : G) : (R.labelsOfDegree g).Nonempty :=
  ⟨⟨g, ⟨0, (R.isRepresentative g).nonempty⟩⟩, R.mem_labelsOfDegree.2 rfl⟩

variable {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (EuclideanHalfSpace 3) W] [IsManifold (𝓡∂ 3) ∞ W] {B : Set W}
  (o : Manifold.Orientation (𝓡∂ 3) W) (ρ : PathDegree W G) (hB : B = (𝓡∂ 3).boundary W)
  (hγ : γ.IsGFusion k) (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) [Nonempty R.Label]
  {T : TetraSystem W B} {r : W → ℕ}

include hB hγ hc in
/-- **A system with a simplicial rim has the rim sums of a triangulation** for the weights of the
representatives. -/
theorem exists_triangulation_rimSum
    (hrim : Orbifold.IsSimplicialRim (Orbifold.freeFaces T) r) (hT : T.IsGlued)
    (hor : T.IsOriented o) :
    ∃ (T' : TetraSystem W B) (S : TriangulationB W) (σ : Fin T'.card ≃ S.Simplex 3),
      T'.IsGlued ∧ T'.IsOriented o ∧ Orbifold.freeFaces T' = Orbifold.freeFaces T ∧
      (∀ Φ, IsRimFunctional B Φ →
        systemSumWith ρ T' R.gp R.gn R.labelsOfDegree (fun a b e => Finset.range (R.rank a b e))
            R.weight (PivotalCategoryB.categoryDim k (R.S 1)) Φ =
          systemSumWith ρ T R.gp R.gn R.labelsOfDegree (fun a b e => Finset.range (R.rank a b e))
            R.weight (PivotalCategoryB.categoryDim k (R.S 1)) Φ) ∧
      (∀ t, (σ t).toSingular = T'.cell t) ∧ (∀ s ∈ S.faces, ∃ t, s ⊆ (σ t).1) ∧
      (∀ t (P : Finset (Fin 4)), P.Nonempty →
        (∀ p ∈ P, ∃ a, T'.mate a = none ∧
          ∃ l, (σ t).vertex p = (σ a.1).vertex (a.2.succAbove l)) →
        ∃ a, T'.mate a = none ∧
          ∀ p ∈ P, ∃ l, (σ t).vertex p = (σ a.1).vertex (a.2.succAbove l)) ∧
      ∀ a b, T'.mate a = none → T'.mate b = none → ∀ i j,
        r (Orbifold.faceMapping T' a (stdSimplex.vertex i)) <
            r (Orbifold.faceMapping T' b (stdSimplex.vertex j)) →
          (σ a.1).vertex (a.2.succAbove i) < (σ b.1).vertex (b.2.succAbove j) :=
  exists_triangulation_systemSumWith o ρ hB (labelsOfDegree_nonempty R) hrim
    (fun _ h4 hsub => R.isPatternIdentity hγ hc ⟨_, h4⟩
      ⟨0, Finset.mem_compl.2 fun h0 => absurd (hsub h0) (by decide)⟩) hT hor

end FieldTheoryResults.RimSystem

end
