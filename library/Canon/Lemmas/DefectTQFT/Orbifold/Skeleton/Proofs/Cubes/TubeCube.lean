/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.Chart
import Canon.Lemmas.DGGPR.Operations.Basic
import Canon.Lemmas.LatticeConjectures.Skein.Realisation.CubeSquash
import Canon.Lemmas.Skein.RibbonSkein.Local

/-!
# Tubes in a bordism as maps of all of space

## Main results

* `DefectTQFT.exists_isOrientedCube`: a chart near the cube, read in a bordism, continues from the
  cube to a map of all of space.
-/

open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set SkeinStructure.GraphBasis
open scoped ContDiff Manifold Topology

noncomputable section

universe v u

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DGGPR.DecoratedSurface C} {W : BordismB S.surface S'.surface}
  (G : DGGPR.CobordismGraph (S := S) (S' := S') W) (h : G.nhd.Nonempty)

/-- **A chart near the cube, read in a bordism,** continues from the cube to a map of all of
space. -/
theorem exists_isOrientedCube {T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {U : Set (ℝ × ℝ × ℝ)}
    (hT : IsChartInto (G.nhd ∩ openCube) (Icc 0 1) U T) :
    ∃ β : ℝ × ℝ × ℝ → W.carrier, IsOrientedCube W.orientation β ∧
      ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, β =ᶠ[𝓝 p] G.chart h ∘ T := by
  obtain ⟨s, hs, hsdet, hsid, hsU⟩ := LatticeConjectures.Skein.exists_cubeSquash hT.1 hT.2.1
  have hTs : ContDiff ℝ ∞ (T ∘ s) := hT.2.2.1.comp_contDiff hs hsU
  have hN (p : ℝ × ℝ × ℝ) : T (s p) ∈ G.nhd := (hT.2.2.2.2.1 (hsU p)).1
  refine ⟨G.chart h ∘ T ∘ s, ⟨(G.contMDiffOn_chart h).comp_contMDiff hTs.contMDiff hN, fun p =>
    Manifold.Orientation.PreservesAt.comp (f := T ∘ s) (G.preservesAt_chart h _ (hN _))
      ((preservesAt_space_of_det3_pos (hT.2.2.2.2.2 _ (hsU p))).comp
        (preservesAt_space_of_det3_pos (hsdet p))
        ((hT.2.2.1.contDiffAt (hT.1.mem_nhds (hsU p))).differentiableAt (by simp)).mdifferentiableAt
        (hs.differentiable (by simp) p).mdifferentiableAt)
      (G.mdifferentiableAt_chart h (hN _))
      (hTs.differentiable (by simp) p).mdifferentiableAt, fun p hp q hq e => ?_⟩, fun p hp => ?_⟩
  · have e' := hT.2.2.2.1 (hsU p) (hsU q) (G.injOn_chart h (hN _) (hN _) e)
    rwa [(hsid p hp).self_of_nhds, (hsid q hq).self_of_nhds] at e'
  · filter_upwards [hsid p hp] with q hq
    simp only [Function.comp_apply, hq, id]

end DefectTQFT

end
