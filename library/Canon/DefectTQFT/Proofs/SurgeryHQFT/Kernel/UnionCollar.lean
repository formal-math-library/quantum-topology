/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Cylinder.Union
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Kernel.FillingSystem

/-!
# Collared maps of disjoint unions and composites

The collared map of a disjoint union is the tensor product of those of the pieces, in particular
for cylinders, and the collared map of a composite factors through those of its factors.
-/

open scoped Manifold ContDiff TensorProduct
open AlgebraicTopology HQFT HQFT.StateSum

universe v w

noncomputable section

namespace DefectTQFT.SurgeryHQFT

/-- In degree one an empty surface has no real cohomology, so every map respects Lagrangians. -/
theorem respectsLagrangian_of_isEmpty {X : Type v} [TopologicalSpace X] {x : X}
    {M N : ExtendedXSurface X x} (hM : IsEmpty M.toXManifold.M)
    (f : M.toXManifold.XHomeomorph N.toXManifold) : RespectsLagrangian M N f := by
  have h : Subsingleton (singularCohomologyB ℝ M.toXManifold.M ℝ 1) := by
    have := AlgebraicTopology.isEmpty_singularSimplex (X := M.toXManifold.M) 1
    unfold singularCohomologyB
    infer_instance
  exact Subsingleton.elim _ _

namespace FillingSystem

variable {X : Type v} [TopologicalSpace X] {x : X} {K : Type w} [Field K]
  (Z : FillingSystem.{v, w} X x K) {M N L : ExtendedXSurface X x}

/-- The collared map of a disjoint union is the tensor product. -/
theorem collared_union {W₁ W₂ W : WeightedXCobordism X x}
    (D : W₁.toXCobordism.DisjointUnion W₂.toXCobordism W.toXCobordism)
    (h₀ : Z.free ∨ IsDirectSum W₁.base₀ W₂.base₀ W.base₀ D.base₀)
    (h₁ : Z.free ∨ IsDirectSum W₁.base₁ W₂.base₁ W.base₁ D.base₁)
    (hw : Z.free ∨ W.weight = W₁.weight + W₂.weight)
    (a₁ : Mark x W₁.base₀.toXManifold) (b₁ : Mark x W₁.base₁.toXManifold)
    (a₂ : Mark x W₂.base₀.toXManifold) (b₂ : Mark x W₂.base₁.toXManifold) :
    (Z.unionEquiv (M := W₁.base₁) (N := W₂.base₁) (L := W.base₁) D.base₁ h₁ b₁ b₂).toLinearMap ∘ₗ
        Z.collared W (Mark.union (L := W.base₀.toXManifold) D.base₀ a₁ a₂)
          (Mark.union (L := W.base₁.toXManifold) D.base₁ b₁ b₂) =
      TensorProduct.map (Z.collared W₁ a₁ b₁) (Z.collared W₂ a₂ b₂) ∘ₗ
        (Z.unionEquiv (M := W₁.base₀) (N := W₂.base₀) (L := W.base₀) D.base₀ h₀ a₁
          a₂).toLinearMap := by
  obtain ⟨F₁⟩ := Z.nonempty_filling W₁ a₁ b₁
  obtain ⟨F₂⟩ := Z.nonempty_filling W₂ a₂ b₂
  obtain ⟨F, hF⟩ := Z.value_union D h₀ h₁ hw F₁ F₂
  rw [Z.collared_eq F, Z.collared_eq F₁, Z.collared_eq F₂]
  exact hF

/-- The collared map of the cylinder over a disjoint union is the tensor product. -/
theorem collar_union (D : M.toXManifold.DisjointUnion N.toXManifold L.toXManifold)
    (hD : Z.free ∨ IsDirectSum M N L D) (a a' : Mark x M.toXManifold)
    (b b' : Mark x N.toXManifold) :
    (Z.unionEquiv D hD a' b').toLinearMap ∘ₗ Z.collar L (a.union D b) (a'.union D b') =
      TensorProduct.map (Z.collar M a a') (Z.collar N b b') ∘ₗ
        (Z.unionEquiv D hD a b).toLinearMap :=
  Z.collared_union (W₁ := weightedCylinder M) (W₂ := weightedCylinder N)
    (W := weightedCylinder L) D.cylinder hD hD (Or.inr (zero_add 0).symm) a a' b b'

/-- The collared map of a composite factors through the collared maps of the factors. -/
theorem collared_glue {W₀ W₁ W : WeightedXCobordism X x}
    {f : W₀.base₁.toXManifold.XHomeomorph W₁.base₀.toXManifold}
    (G : HQFT.XCobordism.Gluing W₀.toXCobordism W₁.toXCobordism W.toXCobordism f)
    (h₀ : Z.free ∨ RespectsLagrangian W₀.base₀ W.base₀ G.base₀)
    (h₁ : Z.free ∨ RespectsLagrangian W₁.base₁ W.base₁ G.base₁)
    (hf : Z.free ∨ RespectsLagrangian W₀.base₁ W₁.base₀ f)
    (hg : Z.free ∨ ∃ hf : RespectsLagrangian W₀.base₁ W₁.base₀ f,
      WeightedXCobordism.IsGluing W₀ W₁ W ⟨f, hf⟩ G)
    {a : Mark x W₀.base₀.toXManifold} {b : Mark x W₀.base₁.toXManifold}
    {c : Mark x W₁.base₀.toXManifold} {d : Mark x W₁.base₁.toXManifold}
    {a' : Mark x W.base₀.toXManifold} {d' : Mark x W.base₁.toXManifold}
    (i : Mark.Iso G.base₀ a a') (k : Mark.Iso f b c) (j : Mark.Iso G.base₁ d d') :
    Z.collared W a' d' ∘ₗ (Z.transport (M := W₀.base₀) (N := W.base₀) i h₀).toLinearMap =
      (Z.transport (M := W₁.base₁) (N := W.base₁) j h₁).toLinearMap ∘ₗ (Z.collared W₁ c d ∘ₗ
        ((Z.transport k hf).toLinearMap ∘ₗ Z.collared W₀ a b)) := by
  obtain ⟨F₀⟩ := Z.nonempty_filling W₀ a b
  obtain ⟨F₁⟩ := Z.nonempty_filling W₁ c d
  obtain ⟨F, hF⟩ := Z.value_glue (W₀ := W₀) (W₁ := W₁) (W := W) G h₀ h₁ hf hg i k j F₀ F₁
  rw [Z.collared_eq F, Z.collared_eq F₀, Z.collared_eq F₁]
  exact hF

end FillingSystem

end DefectTQFT.SurgeryHQFT

end
