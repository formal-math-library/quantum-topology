/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Related.ExtendedFillings
import Canon.Lemmas.DefectTQFT.HQFT.Extended.Surfaces

/-!
# Weighted cobordisms compose

Two weighted X-cobordisms whose middle extended surfaces correspond have a composite, with the
weight corrected by the Maslov index.

## Main results

* `ShortProofs.SurgeryHQFT.exists_weightedGluing`: the composite.
-/

open Set Topology AlgebraicTopology HQFT DefectTQFT FieldTheoryResults.HQFTUnique
open scoped Manifold ContDiff

universe v

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v} [TopologicalSpace X] {x : X}

/-- **Weighted X-cobordisms compose.** -/
theorem exists_weightedGluing (W₀ W₁ : WeightedXCobordism X x) (f : W₀.base₁.Iso W₁.base₀) :
    ∃ (W : WeightedXCobordism X x)
      (g : XCobordism.Gluing W₀.toXCobordism W₁.toXCobordism W.toXCobordism f.toXHomeomorph)
      (e₀ : W₀.base₀.Iso W.base₀) (e₁ : W₁.base₁.Iso W.base₁),
      e₀.toXHomeomorph = g.base₀ ∧ e₁.toXHomeomorph = g.base₁ ∧
        WeightedXCobordism.IsGluing W₀ W₁ W f g := by
  obtain ⟨U, ⟨g⟩⟩ := exists_gluing W₀.toXCobordism W₁.toXCobordism f.toXHomeomorph
  obtain ⟨β, hβ, -⟩ := W₀.isLagrangian₁
  let W : WeightedXCobordism X x :=
    { toXCobordism := U
      lagrangian₀ := W₀.lagrangian₀.comap (singularCohomologyB.map ℝ ℝ 1
        ⟨g.base₀.toDiffeomorph, g.base₀.toDiffeomorph.continuous⟩)
      isLagrangian₀ := isLagrangianB_comap_xHomeomorph g.base₀ W₀.isLagrangian₀
      lagrangian₁ := W₁.lagrangian₁.comap (singularCohomologyB.map ℝ ℝ 1
        ⟨g.base₁.toDiffeomorph, g.base₁.toDiffeomorph.continuous⟩)
      isLagrangian₁ := isLagrangianB_comap_xHomeomorph g.base₁ W₁.isLagrangian₁
      weight := W₀.weight + W₁.weight -
        β.maslovIndexB W₀.pushLagrangian W₀.lagrangian₁
          (W₁.pullLagrangian.map (singularCohomologyB.map ℝ ℝ 1
            ⟨f.toXHomeomorph.toDiffeomorph, f.toXHomeomorph.toDiffeomorph.continuous⟩)) }
  have h₀ := Submodule.map_comap_eq_of_surjective
    (surjective_map_diffeomorph g.base₀.toDiffeomorph) W₀.lagrangian₀
  have h₁ := Submodule.map_comap_eq_of_surjective
    (surjective_map_diffeomorph g.base₁.toDiffeomorph) W₁.lagrangian₁
  exact ⟨W, g, ⟨g.base₀, h₀⟩, ⟨g.base₁, h₁⟩, rfl, rfl, h₀, h₁, β, hβ, rfl⟩

end ShortProofs.SurgeryHQFT

end
