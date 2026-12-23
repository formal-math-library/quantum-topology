/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.FillingMarks
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.TriangulationValue

/-!
# The system of a filling before it is made regular

The tetrahedra of a filling form a fundamental cycle with their signs, and its free faces are
once differentiable parametrisations of the triangles of the two marks.

## Main results

* `DefectTQFT.SurgeryHQFT.isOriented_filling`: it is oriented.
* `DefectTQFT.SurgeryHQFT.exists_germ_filling`: the free faces near the barycentres.
-/

open CategoryTheory AlgebraicTopology HQFT HQFT.StateSum DGGPR
open Filter Function
open scoped Manifold ContDiff Topology

universe v'

noncomputable section

namespace DefectTQFT.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {W : XCobordism.{0} X x 2}
  {a : Mark x W.xBase₀} {b : Mark x W.xBase₁} (F : Filling W a b)

/-- The system of a filling is oriented. -/
theorem isOriented_filling :
    (fillingSystem F).IsOriented (cobordismBordism W).orientation :=
  isOriented_ofTriangulation F.isFundamentalCycle

/-- A free face of a filling is, near its barycentre, a once differentiable parametrisation of an
end. -/
theorem exists_germ_filling {e : Fin (fillingSystem F).card × Fin 4}
    (he : (fillingSystem F).mate e = none) :
    (∃ g : ℝ × ℝ → W.xBase₀.M, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) 1 g 0 ∧
      Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g 0) ∧ ∀ᶠ z : ℝ × ℝ in 𝓝 0,
        (fillingSystem F).chart e.1 (TetraSystem.inward e.2 z.1 z.2 0) =
          (cobordismBordism W).inEnd (g z)) ∨
    ∃ g : ℝ × ℝ → W.xBase₁.M, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) 1 g 0 ∧
      Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g 0) ∧ ∀ᶠ z : ℝ × ℝ in 𝓝 0,
        (fillingSystem F).chart e.1 (TetraSystem.inward e.2 z.1 z.2 0) =
          (cobordismBordism W).outEnd (g z) := by
  rcases exists_base_triangle F he with ⟨t, hv⟩ | ⟨t, hv⟩
  · obtain ⟨σ, hσ, hb, hev, -⟩ := exists_faceGerm F F.injective₀ F.apply₀ hv
    exact Or.inl ⟨σ, hσ, hb, hev.mono fun z hz =>
      hz.trans (cobordismBordism_inCollar W (σ z)).symm⟩
  · obtain ⟨σ, hσ, hb, hev, -⟩ := exists_faceGerm F F.injective₁ F.apply₁ hv
    exact Or.inr ⟨σ, hσ, hb, hev.mono fun z hz =>
      hz.trans (cobordismBordism_outCollar W (σ z)).symm⟩

end DefectTQFT.SurgeryHQFT

end
