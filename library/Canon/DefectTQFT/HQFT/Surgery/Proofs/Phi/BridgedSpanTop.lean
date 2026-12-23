/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.BridgedTop
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Spanning.Loops.Stage

/-!
# The bridged vectors span

In every theory of a modular category the coloured loops of the standard handlebodies span, so
the carried vectors of fillings over the point span the space of every extended X-surface.

## Main results

* `ShortProofs.SurgeryHQFT.bridgedSpan_eq_top`: the spans are the whole spaces.
-/

open CategoryTheory DGGPR DefectTQFT

noncomputable section

universe v' v

namespace ShortProofs.SurgeryHQFT

variable {k : Type v} [Field k] [IsAlgClosed k] {A : Type (v + 1)} [Category.{v} A]
  [Preadditive A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
  [BraidedCategory A] [RigidCategory A] {θ : 𝟭 A ≅ 𝟭 A} {D : k}

/-- **The bridged vectors span every space.** -/
theorem bridgedSpan_eq_top (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D)
    (hfin : ∀ T : DecoratedSurface A, T.marks = ∅ → Module.Finite k (Z.obj T))
    {X : Type v'} [TopologicalSpace X] {x : X} (M : ExtendedXSurface X x) :
    bridgedSpan Z.isGraphTQFT.1 hfin M = ⊤ :=
  bridgedSpan_eq_top_of_loops hθ hD Z hfin
    (fun _ hg p₀ => span_loopVectors_eq_top hθ hD Z hg p₀) M

end ShortProofs.SurgeryHQFT

end
