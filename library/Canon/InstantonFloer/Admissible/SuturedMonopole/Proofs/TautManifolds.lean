/-
Taut sutured manifolds have non-trivial instanton and monopole homology: proof.
-/
import Canon.InstantonFloer.Admissible.SuturedMonopole.Statements
import Canon.Lemmas.FurtherProofs.InstantonKnot.Proofs.AllLaws
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Proofs.AllLaws
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Proofs.TautClosures

/-!
# Taut sutured manifolds have non-trivial homology

## Main result

* `InstantonFloer.Admissible.nontrivial_of_isTaut_proved`
-/

open scoped Manifold ContDiff

noncomputable section

namespace InstantonFloer.Admissible

open FurtherProofs

/-- **Non-vanishing for taut sutured manifolds.**

Route: Kronheimer and Mrowka show that a sutured decomposition gives a direct summand, by the
eigenspaces of surfaces in the instanton case and by spin^c structures in the monopole case, and
follow a hierarchy from the taut manifold to a product, due to Gabai and, in this form, to Juhász.
Departures: the hierarchy is one of a closure
(`FurtherProofs.PropertyP.IsVisibility.apply_of_isTaut`). In place of direct summands the largest
possible eigenvalue or Chern number passes from the double of the complement of a surface to the
manifold; this law, the bound by the genus and the case of surface bundles are
`FurtherProofs.InstantonKnot.Laws.isSurfaceTheory` and
`FurtherProofs.MonopoleKnot.Laws.isSurfaceTheory`, and they give closures with non-zero groups
(`FurtherProofs.MonopoleKnot.Sides.hasVisibleClosures`). By excision other closures have non-zero
groups (`FurtherProofs.InstantonKnot.suturedHomology_ne_bot`,
`FurtherProofs.InstantonKnot.nontrivial_monopoleHomology`). Those with a planar auxiliary surface
are treated in `FurtherProofs.MonopoleKnot.Sides.isVisible_closure`. -/
theorem nontrivial_of_isTaut_proved
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
    (γ : Sutured.SuturedManifold o) (hγ : γ.IsBalanced) (hT : γ.IsTaut) :
    (∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y)
      (_ : IsManifold (𝓡 3) ∞ Y) (_ : T2Space Y) (_ : CompactSpace Y)
      (oY : Manifold.Orientation (𝓡 3) Y) (C : γ.Closure oY) (w : Set Y),
        2 ≤ C.genus ∧ C.HasNonseparatingCurve ∧ IsStandardCurve C w) ∧
      ∀ (Y : Type) [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
        [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
        (oY : Manifold.Orientation (𝓡 3) Y) (C : γ.Closure oY),
        2 ≤ C.genus →
          (¬ ∃ D : Set Y, Nonempty (D ≃ₜ Metric.closedBall (0 : ℂ) 1) ∧ (∀ y ∈ D, C.dual y = 1) ∧
            C.inclT '' {p | (p.1 : ℝ) = 1} ⊆ D) →
          (∀ w, IsOddCurve C w →
            (∃ a : FloerData oY w,
                (∀ i, Convex (E := EuclideanSpace ℝ (Fin 3)) ℝ (a.atlas.domain i)) ∧
              Nonempty (OrientationData a)) ∧
              ∀ (a : FloerData oY w) (d : OrientationData a),
                (∀ i, Convex (E := EuclideanSpace ℝ (Fin 3)) ℝ (a.atlas.domain i)) →
                d.suturedHomology C ≠ ⊥) ∧
          ((∃ V : ModuleCat.{0} ℤ, C.IsMonopoleHomology V) ∧
            ∀ V : ModuleCat.{0} ℤ, C.IsMonopoleHomology V → Nontrivial V) := by
  have h := MonopoleKnot.Sides.nontrivial_of_isTaut_of_laws InstantonKnot.allLaws
    MonopoleKnot.allLaws γ hγ hT
  refine ⟨h.1, fun Y _ _ _ _ _ oY C hg hD => ⟨fun w hw => ?_, (h.2 Y oY C hg hD).2⟩⟩
  have hw' := (h.2 Y oY C hg hD).1 w hw
  exact ⟨hw'.1.imp fun a ha => ⟨fun i => (a.isPositive i).1, ha⟩, fun a d _ => hw'.2 a d⟩

end InstantonFloer.Admissible
