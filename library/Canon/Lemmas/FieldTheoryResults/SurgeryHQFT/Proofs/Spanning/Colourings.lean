/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.FillingTheory
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Spanning from the colourings of one triangulation

In a state sum theory the space of a surface is, for every triangulation, the image of a projector
on the colourings, so it is spanned by the images of the single colourings.  So vectors related to
fillings span the space as soon as the image of every colouring of one triangulation is a
combination of them.

## Main results

* `FieldTheoryResults.SurgeryHQFT.span_related_eq_top_of_columns`: the criterion.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {H : HQFT.{0} X x 2 k}

/-- **Related vectors span as soon as they give every column of a projector onto the space.**
The space of `M` is carried by the injective `emb` onto the range of `p`, and the image of every
unit vector under `p` is that of a combination of related vectors. -/
theorem span_related_eq_top_of_columns (R : ∀ P : Filling S φ, H.space P.surface → Prop)
    {M : XManifold.{0} X x 2} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (emb : H.space M →ₗ[k] (ι → k)) (p : Matrix ι ι k) (hinj : Function.Injective emb)
    (hrange : LinearMap.range emb = LinearMap.range p.mulVecLin)
    (hcol : ∀ c : ι, p.col c ∈ (Submodule.span k
      {y | ∃ (P : Filling S φ) (z : H.space P.surface) (e : P.surface.XHomeomorph M),
        R P z ∧ y = H.act e z}).map emb) :
    Submodule.span k {y | ∃ (P : Filling S φ) (z : H.space P.surface)
      (e : P.surface.XHomeomorph M), R P z ∧ y = H.act e z} = ⊤ := by
  refine Submodule.map_injective_of_injective hinj (le_antisymm (Submodule.map_mono le_top) ?_)
  rw [Submodule.map_top, hrange, Matrix.range_mulVecLin, Submodule.span_le]
  rintro _ ⟨c, rfl⟩
  exact hcol c

end FieldTheoryResults.SurgeryHQFT

end
