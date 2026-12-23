/-
Fillings carried along homeomorphisms.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.GluingUnique.EndProduct

/-!
# A filling carried along a homeomorphism

A homeomorphism from a filling of a decorated surface to a bordism over the same surface which
respects the end, is the product with the collars near the marked points and is a local
diffeomorphism near the graph inside puts a graph on that bordism: the image of the figure.  The
two fillings are diffeomorphic.

## Main results

* `DefectTQFT.FRS.exists_filling_of_homeomorph`: the carried filling.
-/

open Set Topology CategoryTheory
open scoped ContDiff
open DGGPR Manifold

noncomputable section

universe v u

namespace DefectTQFT.FRS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **A filling carried along a homeomorphism.** -/
theorem exists_filling_of_homeomorph {T : DecoratedSurface C}
    (M : DecoratedCobordism DecoratedSurface.empty T)
    (V : BordismB (DecoratedSurface.empty (C := C)).surface T.surface)
    (e : M.toBordismB.carrier ≃ₜ V.carrier)
    (hout : ∀ y, e (M.toBordismB.outEnd y) = V.outEnd y)
    (hreg : ∀ x ∈ M.graph.support, x ∉ (𝓡∂ (2 + 1)).boundary M.toBordismB.carrier →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ e x)
    (hpout : ∀ p ∈ T.marks, ∃ r > (0 : ℝ), ∀ᶠ y in 𝓝 p.pt, ∀ s, 0 ≤ s → s < r →
      e (M.toBordismB.outCollar (halfLineMk s, y)) = V.outCollar (halfLineMk s, y))
    (hmeet : ∀ x, ∃ y, M.toBordismB.outEnd y ∈ connectedComponent x) :
    ∃ G : CobordismGraph (S := DecoratedSurface.empty) (S' := T) V,
      M.IsDiffeomorphic ⟨V, G, M.weight⟩ ∧ G.figure = M.graph.figure.map e := by
  obtain ⟨d, hd, hfig⟩ := exists_bordismEquiv_of_product_near_marks e isEmptyElim hout hreg
    (fun p hp => absurd hp (notMem_empty p)) hpout fun x => Or.inr (hmeet x)
  exact ⟨M.graph.map d hd, ⟨d, hd, (M.graph.figure_map d hd).symm, rfl⟩,
    (M.graph.figure_map d hd).trans hfig⟩

end DefectTQFT.FRS
