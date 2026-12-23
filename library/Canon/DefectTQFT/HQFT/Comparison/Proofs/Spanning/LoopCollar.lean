/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Exterior.Data
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.LoopExterior
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Spanning.LoopFilling

/-!
# Every exterior of the loops is a product

An exterior of the graph of the filling by coloured loops is homeomorphic to the surface times a
closed interval, the outgoing end at `0` and the incoming end at `1`.

## Main results

* `FurtherProofs.HQFTComparison.exists_loopsExterior_homeomorph`: the product structure.
-/

open Set TensorCat CategoryTheory DefectTQFT FieldTheoryResults.SurgeryHQFT HQFTExterior
  SkeinStructure.GraphBasis
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherProofs.HQFTComparison

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {g : ℕ} (hg : 0 < g) (p₀ : (Model.surface g).carrier) (f : C((Model.surface g).carrier, X))
  (hf : f p₀ = x) (u : Colouring S φ (modelLoops hg p₀) (loopsMap hg p₀ f))

/-- **An exterior of the loops is the surface times a closed interval.** -/
theorem exists_loopsExterior_homeomorph (D : ExteriorData (loopsFilling hg p₀ f hf u)) :
    ∃ h : (Model.surface g).carrier × I ≃ₜ D.cob.W,
      (∀ m, h (D.toSurface.toDiffeomorph m, 0) = D.cob.incl₁ m) ∧
        ∀ m (s : I), h (m, s) ∈ range D.cob.incl₀ ↔ (s : ℝ) = 1 := by
  obtain ⟨e, he₀, he₁⟩ := exists_modelLoops_exterior hg p₀
  let ρ := D.isClosedEmbedding.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr D.range_eq)
  refine ⟨e.trans ρ.symm, fun m => ?_, fun m s => ?_⟩
  · show ρ.symm (e (D.toSurface.toDiffeomorph m, 0)) = _
    apply D.isClosedEmbedding.injective
    exact (congrArg Subtype.val
      (ρ.apply_symm_apply (e (D.toSurface.toDiffeomorph m, 0)))).trans
        ((he₀ _).trans (D.apply_incl₁ m).symm)
  · refine Iff.trans ?_ (he₁ m s)
    have hw : D.place (ρ.symm (e (m, s))) = (e (m, s)).1 :=
      congrArg Subtype.val (ρ.apply_symm_apply (e (m, s)))
    show ρ.symm (e (m, s)) ∈ range D.cob.incl₀ ↔
      (e (m, s)).1 ∈ frontier (graphBody (loopsFilling hg p₀ f hf u).graph)
    rw [← hw, ← D.image_incl₀]
    exact D.isClosedEmbedding.injective.mem_set_image.symm

end FurtherProofs.HQFTComparison

end
