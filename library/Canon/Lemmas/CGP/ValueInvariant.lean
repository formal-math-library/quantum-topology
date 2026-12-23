/-
The invariant `Z` of diffeomorphic decorated cobordisms.
-/
import Canon.Lemmas.CGP.DiffeomorphicEquivalence
import Canon.Lemmas.CGP.FigurePart
import Canon.Lemmas.CGP.ValueDisjointUnion

/-!
# `Z` depends on the diffeomorphism class only

A diffeomorphism of decorated cobordisms carries the components of the one manifold to those of
the other, with their graphs and classes, and keeps the first Betti number and the weight.

## Main results

* `CGP.DecoratedCobordism.IsValue.of_diffeomorph`: `Z` only sees the manifold, its orientation,
  the graph, the class and the weight, and not the parametrisations of the ends.
* `CGP.DecoratedCobordism.IsValue.of_isDiffeomorphic`: diffeomorphic decorated cobordisms have
  the same values of `Z`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB Set TopologicalSpace

noncomputable section

namespace CGP.DecoratedCobordism

variable {r : ℕ} [NeZero r] {E E' F F' : DecoratedSurface r}

/-- A value of `Z` on `X` is a value on every decorated cobordism `X'`, between any surfaces,
which an orientation-preserving diffeomorphism identifies with `X` together with the graph, the
class and the weight. -/
theorem IsValue.of_diffeomorph {X : DecoratedCobordism E E'} {X' : DecoratedCobordism F F'}
    (ψ : X.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ X'.toBordismB.carrier)
    (hψo : X.toBordismB.orientation.Preserves X'.toBordismB.orientation ψ)
    (hfig : (X.graph.figure.map ψ).IsSame X'.graph.figure)
    (hp : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ψ
      X.cohomologyClass X'.cohomologyClass) (hw : X.weight = X'.weight)
    {z : ℂ} (hv : X.IsValue z) : X'.IsValue z := by
  obtain ⟨hr, h4, n, U, v, hc, hd, hu, hN, rfl⟩ := hv
  let V : Fin n → Opens X'.toBordismB.carrier := fun i =>
    ⟨ψ '' U i, ψ.toHomeomorph.isOpenMap _ (U i).isOpen⟩
  refine ⟨hr, h4, n, V, v, fun i => (hc i).image ψ ψ.continuous.continuousOn,
    fun i k hik => ?_, ?_, fun i => ?_, ?_⟩
  · rw [← Opens.coe_disjoint]
    exact (disjoint_image_iff ψ.injective).2 (Opens.coe_disjoint.2 (hd i k hik))
  · show (⋃ i, ψ '' (U i : Set X.toBordismB.carrier)) = univ
    rw [← image_iUnion, hu, image_univ]
    exact ψ.surjective.range_eq
  · refine exists_component_image X X' ψ ψ.injective (fun x => ψ.isLocalDiffeomorph x) hψo hp
      (U i) (V i) rfl ?_ (hN i)
    have h' := hfig.part (ψ '' (U i : Set X.toBordismB.carrier))
    have e : (ManifoldFigure.map ψ X.graph.figure).part (ψ '' (U i : Set X.toBordismB.carrier)) =
        (X.graph.figure.part (U i : Set X.toBordismB.carrier)).map ψ :=
      RibbonGraphB.ManifoldFigure.part_map (I' := 𝓡∂ (2 + 1)) ψ.injective X.graph.figure _
    rwa [e] at h'
  · rw [hw, bettiNumber_eq_of_homotopyEquiv 1 ψ.toHomeomorph.toHomotopyEquiv]

/-- **`Z` is invariant.**  A value of `Z` on a decorated cobordism is a value on every
diffeomorphic one. -/
theorem IsValue.of_isDiffeomorphic {X X' : DecoratedCobordism E E'} (h : X.IsDiffeomorphic X')
    {z : ℂ} (hv : X.IsValue z) : X'.IsValue z :=
  let ⟨ψ, hψ, hfig, hp, hw⟩ := h
  hv.of_diffeomorph ψ hψ.1 hfig hp hw

end CGP.DecoratedCobordism
