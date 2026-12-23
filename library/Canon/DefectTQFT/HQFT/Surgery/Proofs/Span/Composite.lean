/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Related.Regroup.Assoc
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.Space

/-!
# Gluing twice and gluing the composite

If intertwiners do not see homotopies of the map, gluing twice gives the intertwiner of gluing
the composite.

## Main results

* `ShortProofs.SurgeryHQFT.exists_glued_composite`: gluing the composite.
-/

open CategoryTheory TensorCat HQFT DefectTQFT FieldTheoryResults.SurgeryHQFT
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- Isomorphisms of extended surfaces with the same values are equal. -/
theorem iso_ext {M N : ExtendedXSurface X x} {f g : M.Iso N}
    (h : ∀ m, f.toXHomeomorph.toDiffeomorph m = g.toXHomeomorph.toDiffeomorph m) : f = g := by
  obtain ⟨⟨d, _, _, _⟩, _⟩ := f
  obtain ⟨⟨d', _, _, _⟩, _⟩ := g
  obtain rfl : d = d' := Diffeomorph.ext h
  rfl

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {V H : ExtendedHQFT X x k}
  {Φ : ∀ P : ExtendedFilling S φ, V.space P.surface →ₗ[k] H.space P.surface}

/-- **Gluing twice is gluing the composite**, if intertwiners do not see homotopies of the
map. -/
theorem exists_glued_composite
    (hwith : ∀ (P : ExtendedFilling S φ) (g : C(↥P.toFilling.graph.supportᶜ, X))
      (h : ∀ z, z.1 ∈ boxSet P.toFilling.graph ∪
        (𝓡∂ (2 + 1)).boundary P.toFilling.bare.W → g z = P.toFilling.map z),
      P.toFilling.map.HomotopicRel g
        {z | z.1 ∈ boxSet P.toFilling.graph ∪ (𝓡∂ (2 + 1)).boundary P.toFilling.bare.W} →
      conjIso V H (withMapIso P g h) (Φ P) = Φ (withMap P g h))
    (W₀ W₁ W : WeightedXCobordism X x) (f : W₀.base₁.Iso W₁.base₀)
    (g : XCobordism.Gluing W₀.toXCobordism W₁.toXCobordism W.toXCobordism f.toXHomeomorph)
    (e₀ : W₀.base₀.Iso W.base₀) (e₁ : W₁.base₁.Iso W.base₁)
    (he₀ : e₀.toXHomeomorph = g.base₀) (he₁ : e₁.toXHomeomorph = g.base₁)
    (hg : WeightedXCobordism.IsGluing W₀ W₁ W f g) (P : ExtendedFilling S φ)
    (h : P.surface.Iso W₀.base₀) (Q₀ : ExtendedFilling S φ) (a₀ : W₀.base₁.Iso Q₀.surface)
    (b₁ : Q₀.surface.Iso W₁.base₀) (Q₁ : ExtendedFilling S φ) (a₁ : W₁.base₁.Iso Q₁.surface)
    (b : P.surface.Iso W.base₀)
    (hb₁ : ∀ m, b₁.toXHomeomorph.toDiffeomorph m = f.toXHomeomorph.toDiffeomorph
      (a₀.toXHomeomorph.toDiffeomorph.symm m))
    (hb : ∀ m, b.toXHomeomorph.toDiffeomorph m = e₀.toXHomeomorph.toDiffeomorph
      (h.toXHomeomorph.toDiffeomorph m))
    (h₀ : IsGlued P W₀ h Q₀ a₀) (h₁ : IsGlued Q₀ W₁ b₁ Q₁ a₁) :
    ∃ (Q : ExtendedFilling S φ) (a : W.base₁.Iso Q.surface), IsGlued P W b Q a ∧
      conjIso V H (isoSymm a) (Φ Q) = conjIso V H e₁ (conjIso V H (isoSymm a₁) (Φ Q₁)) := by
  obtain ⟨g', hg', b', a, hH, hb', ha, hglued⟩ :=
    exists_regroup h₀ h₁ hb₁ g hg e₀ e₁ he₀ he₁
  obtain rfl : b' = b := iso_ext fun m => (hb' m).trans (hb m).symm
  refine ⟨_, a, hglued, ?_⟩
  rw [← hwith Q₁ g' hg' hH, ← conjIso_isoTrans, ← conjIso_isoTrans]
  refine congrArg (fun t : _ ≃ₗ[k] _ => t (Φ Q₁)) (conjIso_congr fun m => ?_)
  obtain ⟨p, rfl⟩ := a₁.toXHomeomorph.toDiffeomorph.surjective m
  show a.toXHomeomorph.toDiffeomorph.symm (a₁.toXHomeomorph.toDiffeomorph p) =
    e₁.toXHomeomorph.toDiffeomorph
      (a₁.toXHomeomorph.toDiffeomorph.symm (a₁.toXHomeomorph.toDiffeomorph p))
  rw [Diffeomorph.symm_apply_apply, ← ha p]
  exact a.toXHomeomorph.toDiffeomorph.symm_apply_apply _

end ShortProofs.SurgeryHQFT

end
