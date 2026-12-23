/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Exterior.Union

/-!
# The arcs of an image of graphs

## Main results

* `ShortProofs.SurgeryHQFT.arcImage_injective`: different arcs have different images.
-/

open CategoryTheory TensorCat DefectTQFT HQFT FieldTheoryResults.SurgeryHQFT
open FurtherProofs.HQFTComparison (arcImage)

universe w w' v' v u

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P Q : Filling S φ}
  {j : P.bare.W → Q.bare.W}

/-- Different arcs have different images. -/
theorem arcImage_injective (F : P.GraphImage Q j) : Function.Injective (arcImage F) := by
  rintro ⟨c, i⟩ ⟨c', i'⟩ h
  obtain rfl := F.index_injective (congrArg Sigma.fst h)
  simpa [arcImage] using h

end ShortProofs.SurgeryHQFT
