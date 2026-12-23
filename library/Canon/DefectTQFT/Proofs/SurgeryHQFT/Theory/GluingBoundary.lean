/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.CobordismEnds

/-!
# The boundaries of the halves of a glued X-cobordism

The two halves of a gluing meet in their boundaries, off the boundary of the whole, and only
their boundary points lie on that.

## Main results

* `DefectTQFT.SurgeryHQFT.gluing_meet`: the two halves of a gluing meet off the boundary.
-/

open HQFT Set Function
open scoped Manifold ContDiff

universe v'

noncomputable section

namespace DefectTQFT.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {W₀ W₁ W : XCobordism.{0} X x 2}
  {f : W₀.xBase₁.XHomeomorph W₁.xBase₀} (D : XCobordism.Gluing W₀ W₁ W f)

include D

/-- The halves of a gluing meet in their boundaries, off the boundary of the whole. -/
theorem gluing_meet {p : W₀.W} {q : W₁.W} (e : D.j₀ p = D.j₁ q) :
    p ∈ (𝓡∂ 3).boundary W₀.W ∧ q ∈ (𝓡∂ 3).boundary W₁.W ∧
      D.j₀ p ∉ (𝓡∂ 3).boundary W.W := by
  obtain ⟨m, hm⟩ := D.range_inter.subset ⟨⟨p, rfl⟩, ⟨q, e.symm⟩⟩
  obtain rfl : W₀.incl₁ m = p := D.isClosedEmbedding₀.injective hm
  obtain rfl : W₁.incl₀ (f.toDiffeomorph m) = q :=
    D.isClosedEmbedding₁.injective ((D.glue m).symm.trans e)
  refine ⟨W₀.range_union.subset (Or.inr ⟨m, rfl⟩),
    W₁.range_union.subset (Or.inl ⟨_, rfl⟩), fun hb => ?_⟩
  rcases W.range_union.symm.subset hb with ⟨a, ha⟩ | ⟨a, ha⟩
  · obtain ⟨a, rfl⟩ := D.base₀.toDiffeomorph.surjective a
    replace ha := (D.incl₀_comp a).trans ha
    exact Sum.inl_ne_inr (W₀.isClosedEmbedding_sumElim_incl.injective
      (a₁ := Sum.inl a) (a₂ := Sum.inr m) (D.isClosedEmbedding₀.injective ha))
  · obtain ⟨a, rfl⟩ := D.base₁.toDiffeomorph.surjective a
    replace ha := (D.incl₁_comp a).trans (ha.trans (D.glue m))
    exact Sum.inr_ne_inl (W₁.isClosedEmbedding_sumElim_incl.injective
      (a₁ := Sum.inr a) (a₂ := Sum.inl (f.toDiffeomorph m)) (D.isClosedEmbedding₁.injective ha))

/-- The first half of a gluing has only boundary points on the boundary. -/
theorem gluing_mem₀ {p : W₀.W} (hb : D.j₀ p ∈ (𝓡∂ 3).boundary W.W) :
    p ∈ (𝓡∂ 3).boundary W₀.W := by
  rcases W.range_union.symm.subset hb with ⟨a, ha⟩ | ⟨a, ha⟩
  · obtain ⟨a, rfl⟩ := D.base₀.toDiffeomorph.surjective a
    replace ha := (D.incl₀_comp a).trans ha
    exact D.isClosedEmbedding₀.injective ha ▸ W₀.range_union.subset (Or.inl ⟨a, rfl⟩)
  · obtain ⟨a, rfl⟩ := D.base₁.toDiffeomorph.surjective a
    replace ha := (D.incl₁_comp a).trans ha
    exact (gluing_meet D ha.symm).1

/-- The second half of a gluing has only boundary points on the boundary. -/
theorem gluing_mem₁ {q : W₁.W} (hb : D.j₁ q ∈ (𝓡∂ 3).boundary W.W) :
    q ∈ (𝓡∂ 3).boundary W₁.W := by
  rcases W.range_union.symm.subset hb with ⟨a, ha⟩ | ⟨a, ha⟩
  · obtain ⟨a, rfl⟩ := D.base₀.toDiffeomorph.surjective a
    replace ha := (D.incl₀_comp a).trans ha
    exact (gluing_meet D ha).2.1
  · obtain ⟨a, rfl⟩ := D.base₁.toDiffeomorph.surjective a
    replace ha := (D.incl₁_comp a).trans ha
    exact D.isClosedEmbedding₁.injective ha ▸ W₁.range_union.subset (Or.inr ⟨a, rfl⟩)

end DefectTQFT.SurgeryHQFT

end
