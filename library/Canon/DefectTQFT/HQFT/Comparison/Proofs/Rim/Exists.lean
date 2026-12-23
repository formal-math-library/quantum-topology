/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.Existence
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Exterior.RimPattern
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.Natural

/-!
# Exteriors of graphs with the rim of their coupons

The triangles on the sheets of the coupons are a closed pattern on the frontier of the thickened
graph, so the exterior of every graph has a system that ends on them.

## Main results

* `FurtherProofs.HQFTComparison.nonempty_exteriorSystem_graphRim`: the systems exist.
-/

open CategoryTheory CategoryTheory.Limits TensorCat HQFT HQFT.StateSum
open FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CutExterior

universe w w' v' v u

noncomputable section

namespace FurtherProofs.HQFTComparison

open TensorCat.Grading TensorCat.Grading.GCentre CenterInduction

variable {X : Type v'} [TopologicalSpace X] [PathConnectedSpace X] {x : X} {k : Type w} [Field k]
  {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] [IsIdempotentComplete C] {γ : Grading G C}
  (hγ : γ.IsGFusion k) (R : Reps k γ)
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A} {φ : FundamentalGroup.Concat X x ≃* G}
  (dec : ∀ (a : G) (A : γ.GCentre),
    (Crossing.structure' hγ.anchor cr).grading.component a A → ColourSplit R a A)

/-- **Every graph has an exterior system at the rim of its coupons.** -/
theorem nonempty_exteriorSystem_graphRim (P : Filling (Crossing.structure' hγ.anchor cr) φ) :
    Nonempty (ExteriorSystem (graphRim hγ R dec P)) :=
  nonempty_exteriorSystem _ (exists_isClosedPattern_rim P.graph
    (Fintype.equivFin (RimIndex P.graph)).symm _ fun _ _ => rfl)

end FurtherProofs.HQFTComparison

end
