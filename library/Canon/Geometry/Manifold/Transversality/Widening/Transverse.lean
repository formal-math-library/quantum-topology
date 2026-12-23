import Canon.Geometry.Manifold.Transversality
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.SmoothEmbedding

open Set
open scoped Manifold ContDiff

namespace Manifold.TransversalityWidening

/-- The folding map `ℝ × ℝ → ℝ × ℝ`, `(a, b) ↦ (0, a + b)`: linear, onto the `y`-axis, and not
injective.
Original citation: Milnor, Stasheff, Characteristic Classes, §18.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Definition 8.1.
Catalogue: ht-def-transversality-2. -/
noncomputable def foldY : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.inr ℝ ℝ ℝ).comp
    (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The `x`-axis `t ↦ (t, 0)` is transverse, in the sense of `Manifold.IsTransverse`, to the
folding map `foldY`: at every meeting point the image of its differential and the image of the
differential of `foldY` together span `ℝ × ℝ`.
Original citation: Milnor, Stasheff, Characteristic Classes, §18.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Definition 8.1.
Catalogue: ht-def-transversality-2. -/
theorem isTransverse_inl_foldY :
    IsTransverse 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ContinuousLinearMap.inl ℝ ℝ ℝ) foldY := by
  intro x _ p _
  refine ⟨mdifferentiableAt_iff_differentiableAt.2 (ContinuousLinearMap.differentiableAt _),
    mdifferentiableAt_iff_differentiableAt.2 (ContinuousLinearMap.differentiableAt _), ?_⟩
  simp only [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  rw [eq_top_iff]
  rintro ⟨a, b⟩ -
  have hab : ((a, b) : ℝ × ℝ) = ContinuousLinearMap.inl ℝ ℝ ℝ a + foldY (b, 0) := by
    simp [foldY]
  rw [hab]
  exact Submodule.add_mem_sup ⟨a, rfl⟩ ⟨(b, 0), rfl⟩

/-- Not degenerate: the `x`-axis meets the image of `foldY`, at the origin, which is the image of
the two distinct points `(1, -1)` and `(0, 0)`.
Original citation: Milnor, Stasheff, Characteristic Classes, §18.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Definition 8.1.
Catalogue: ht-def-transversality-2. -/
theorem inl_zero_eq_foldY :
    ContinuousLinearMap.inl ℝ ℝ ℝ 0 = foldY (1, -1) ∧ foldY (1, -1) = foldY (0, 0) := by
  simp [foldY]

/-- The usual assumption that `Y` is a smooth submanifold (`ι` a smooth embedding) fails of
`foldY`: it is not injective, so it is not a smooth
embedding, and its source is no submanifold of `ℝ × ℝ` through it.
Original citation: Milnor, Stasheff, Characteristic Classes, §18.
See more: Druţu–Kapovich, Geometric Group Theory; Freed, Differential geometry, Definition 5.2.
Catalogue: ht-def-transversality-2. -/
theorem not_isSmoothEmbedding_foldY :
    ¬ Function.Injective foldY ∧
      ¬ IsSmoothEmbedding 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ foldY := by
  have hni : ¬ Function.Injective foldY := by
    intro h
    have h1 : ((1 : ℝ), (-1 : ℝ)) = (0, 0) := h inl_zero_eq_foldY.2
    have h2 : (1 : ℝ) = 0 := congrArg Prod.fst h1
    exact one_ne_zero h2
  exact ⟨hni, fun h => hni h.isEmbedding.injective⟩

/-- The printed case: `id : ℝ × ℝ → ℝ × ℝ` is a smooth embedding (its image, all of `ℝ × ℝ`, is a
submanifold), and the `x`-axis is transverse to it.
See more: Schommer-Pries, *The classification of two-dimensional extended topological field
theories* (thesis), Definition 1.1.
Catalogue: ht-def-transversality-2. -/
theorem isSmoothEmbedding_id_and_isTransverse_inl_id :
    IsSmoothEmbedding 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (id : ℝ × ℝ → ℝ × ℝ) ∧
      IsTransverse 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ContinuousLinearMap.inl ℝ ℝ ℝ)
        (id : ℝ × ℝ → ℝ × ℝ) := by
  refine ⟨IsSmoothEmbedding.id, ?_⟩
  intro x _ p _
  refine ⟨mdifferentiableAt_iff_differentiableAt.2 (ContinuousLinearMap.differentiableAt _),
    mdifferentiableAt_id, ?_⟩
  rw [mfderiv_id, eq_top_iff]
  intro z _
  exact Submodule.mem_sup_right ⟨z, rfl⟩

end Manifold.TransversalityWidening
