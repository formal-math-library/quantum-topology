/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.StateSum.FourManifold.Uniqueness.Main
import Canon.Lemmas.HQFT.StateSum.Filling

/-!
# Fillings that agree near the boundary

If the change between the triangulations of two fillings of one cobordism is linear over an open
set containing the boundary, their complexes are piecewise-linearly homeomorphic by a map under
which the first triangulation is homotopic to the second relative to the boundary; on the bases
it carries the one copy of the mark to the other.

## Main results

* `HQFT.StateSum.Filling.exists_plHomeomorph_rel`: the homeomorphism.
* `HQFT.StateSum.Filling.apply_eq_of_homotopicRel₀`,
  `HQFT.StateSum.Filling.apply_eq_of_homotopicRel₁`: it is the renaming on the bases.
-/

open Set
open scoped Manifold ContDiff

universe u v'

noncomputable section

namespace HQFT.StateSum.Filling

variable {X : Type v'} [TopologicalSpace X] {x : X} {W : XCobordism.{u} X x 2}
  {m₀ : Mark x W.xBase₀} {m₁ : Mark x W.xBase₁}

/-- **Fillings that agree near the boundary.** If the change from the first triangulation to the
second is linear over an open set containing the boundary, there is a piecewise-linear
homeomorphism of the complexes under which the triangulations are homotopic relative to the
boundary. -/
theorem exists_plHomeomorph_rel (F F' : Filling W m₀ m₁) {U : Set W.W} (hU : IsOpen U)
    (hbd : (𝓡∂ 3).boundary W.W ⊆ U)
    (L : (Fin F.T.numVertices → ℝ) →ₗ[ℝ] Fin F'.T.numVertices → ℝ)
    (hL : ∀ y, F.T.toHomeomorph y ∈ U →
      L y = F'.T.toHomeomorph.symm (F.T.toHomeomorph y)) :
    ∃ (h : Canon.PLHomeomorph F.T.complex F'.T.complex)
      (c : C(F.T.complex.stdRealization, F'.T.complex.stdRealization)),
      (∀ y, (c y : Fin F'.T.numVertices → ℝ) = h.toFun y) ∧
        ContinuousMap.HomotopicRel (F.T.toHomeomorph : C(F.T.complex.stdRealization, W.W))
          ((F'.T.toHomeomorph : C(F'.T.complex.stdRealization, W.W)).comp c)
          (F.T.toHomeomorph ⁻¹' (𝓡∂ 3).boundary W.W) := by
  have : IsManifold (𝓡∂ 3) 1 W.W := IsManifold.of_le (n := ∞) (by simp)
  let A : (Fin F.T.numVertices → ℝ) →ᴬ[ℝ] (Fin F'.T.numVertices → ℝ) :=
    L.toContinuousLinearMap.toContinuousAffineMap
  obtain ⟨h, c, hc, V, -, hV, hH⟩ := F.isOfClass.exists_plHomeomorph_rel F'.isOfClass hU hbd
    (τ₀ := A) ⟨A.continuous.continuousOn,
      fun _ _ => ⟨_, self_mem_nhdsWithin, {A}, finite_singleton A, fun y _ => ⟨A, rfl, rfl⟩⟩⟩ hL
  obtain ⟨G⟩ := hH
  exact ⟨h, c, hc, ⟨{ toHomotopy := G.toHomotopy, prop' := fun t y hy => G.prop' t y (hV hy) }⟩⟩

/-- A map of the complexes under which the triangulations are homotopic relative to the boundary
renames the points of the incoming base. -/
theorem apply_eq_of_homotopicRel₀ (F F' : Filling W m₀ m₁)
    {c : C(F.T.complex.stdRealization, F'.T.complex.stdRealization)}
    (hc : ContinuousMap.HomotopicRel (F.T.toHomeomorph : C(F.T.complex.stdRealization, W.W))
      ((F'.T.toHomeomorph : C(F'.T.complex.stdRealization, W.W)).comp c)
      (F.T.toHomeomorph ⁻¹' (𝓡∂ 3).boundary W.W))
    (y : m₀.T.complex.stdRealization) (z : F.T.complex.stdRealization)
    (z' : F'.T.complex.stdRealization)
    (hz : ∀ v, (z : Fin F.T.numVertices → ℝ) (F.ι₀ v) = (y : Fin m₀.T.numVertices → ℝ) v)
    (hz' : ∀ v, (z' : Fin F'.T.numVertices → ℝ) (F'.ι₀ v) = (y : Fin m₀.T.numVertices → ℝ) v) :
    c z = z' := by
  obtain ⟨G⟩ := hc
  have hmem : z ∈ F.T.toHomeomorph ⁻¹' (𝓡∂ 3).boundary W.W := by
    rw [mem_preimage, F.apply₀ y z hz, ← W.range_union]
    exact Or.inl (mem_range_self _)
  refine F'.T.toHomeomorph.injective (Eq.trans ?_ (F'.apply₀ y z' hz').symm)
  exact ((G.apply_one z).symm.trans (G.eq_fst 1 hmem)).trans (F.apply₀ y z hz)

/-- A map of the complexes under which the triangulations are homotopic relative to the boundary
renames the points of the outgoing base. -/
theorem apply_eq_of_homotopicRel₁ (F F' : Filling W m₀ m₁)
    {c : C(F.T.complex.stdRealization, F'.T.complex.stdRealization)}
    (hc : ContinuousMap.HomotopicRel (F.T.toHomeomorph : C(F.T.complex.stdRealization, W.W))
      ((F'.T.toHomeomorph : C(F'.T.complex.stdRealization, W.W)).comp c)
      (F.T.toHomeomorph ⁻¹' (𝓡∂ 3).boundary W.W))
    (y : m₁.T.complex.stdRealization) (z : F.T.complex.stdRealization)
    (z' : F'.T.complex.stdRealization)
    (hz : ∀ v, (z : Fin F.T.numVertices → ℝ) (F.ι₁ v) = (y : Fin m₁.T.numVertices → ℝ) v)
    (hz' : ∀ v, (z' : Fin F'.T.numVertices → ℝ) (F'.ι₁ v) = (y : Fin m₁.T.numVertices → ℝ) v) :
    c z = z' := by
  obtain ⟨G⟩ := hc
  have hmem : z ∈ F.T.toHomeomorph ⁻¹' (𝓡∂ 3).boundary W.W := by
    rw [mem_preimage, F.apply₁ y z hz, ← W.range_union]
    exact Or.inr (mem_range_self _)
  refine F'.T.toHomeomorph.injective (Eq.trans ?_ (F'.apply₁ y z' hz').symm)
  exact ((G.apply_one z).symm.trans (G.eq_fst 1 hmem)).trans (F.apply₁ y z hz)

end HQFT.StateSum.Filling

end
