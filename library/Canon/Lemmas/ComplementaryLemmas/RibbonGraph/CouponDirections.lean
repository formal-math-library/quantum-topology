/-
Isotopic ribbon graphs over a surface have the same directions of ribbons at their coupons.
-/
import Canon.Lemmas.RibbonGraph.Surface.LegDirection
import Canon.Published5.RibbonIsotopy

/-!
# The directions of the ribbons at the coupons of isotopic ribbon graphs

An isotopy of ribbon graphs over a surface keeps the coloured graph, and ribbon graphs with the same
ribbons and coupons have the same ribbons attached to their coupons, in the same order and with the
same directions.

## Main result

* `ComplementaryLemmas.couponDirections_eq_of_ribbonIsotopic`
-/

open CategoryTheory Set RibbonGraphB Published5 FurtherNotions.SurfaceDeformation TopologicalSpace
open scoped ContDiff Manifold

universe v u

namespace ComplementaryLemmas

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- Isotopic ribbon graphs over a surface have the same directions of ribbons at their coupons: for
every coupon of the one the other has a coupon with the same number of ribbons attached along each
base, directed into the coupon or out of it in the same order. -/
theorem couponDirections_eq_of_ribbonIsotopic {S S' : SurfaceDiagram U A B}
    (h : RibbonIsotopic S S') : S.graph.couponDirections = S'.graph.couponDirections := by
  induction h with
  | rel S S' h =>
    rcases h with h | ⟨D, ⟨Γ, x, γ, ν, κ, -, -, hD⟩, rfl, rfl⟩
    · obtain ⟨ρ, T, hT⟩ := exists_turn h
      exact SurfaceDiagram.couponDirections_eq_of_figure_eq_mapSpace (D := turn S T)
        (G := fun q => q) (fun _ => mdifferentiableAt_fst) (fun _ => mdifferentiableAt_snd)
        (injOn_id _) (hT.symm.trans (SurfaceFigure.mapSpace_id _).symm)
    · exact congrArg couponDirections
        ((congrArg Sigma.fst (hD 0)).trans (congrArg Sigma.fst (hD 1)).symm)
  | refl _ => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h h' => exact h.trans h'

end ComplementaryLemmas
