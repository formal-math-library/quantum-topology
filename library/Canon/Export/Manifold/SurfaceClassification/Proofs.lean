import Canon.Bridge.Proofs.Export.Manifold.SurfaceClassification
import Canon.Export.Manifold.SurfaceClassification.Statements
import Canon.Lemmas.Topology.TorusChain.Genus
import Canon.Lemmas.Surface.TypeCompact
import Canon.Models.ChainSurface.SphereZero

/-!
# Classification of closed oriented surfaces up to diffeomorphism: proof

The chain of tori has genus `g`, so the classification of surfaces by genus applies to it with
either orientation.
-/

open scoped Manifold ContDiff

universe u

namespace Export

/-- A closed connected oriented smooth surface of genus `g` has an orientation-preserving
diffeomorphism onto the standard closed surface of genus `g`, whichever orientation the latter
carries.

Route: both surfaces are carried to the rounded handlebody boundary of genus `g` by
`Canon.exists_bijective_standardSurface`, in `Export.exists_diffeomorph_preserves_of_isOfType`;
the chain of tori has genus `g` by `StandardSurface.TorusChain.Genus.isOfType_succ`. -/
theorem exists_diffeomorph_standard_of_closedOriented_proved {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {g : ℕ}
    (Sg : Surface.ClosedOriented S g)
    (o : Manifold.Orientation (𝓡 2) (StandardSurface g).carrier) :
    ∃ e : S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (StandardSurface g).carrier, Sg.orientation.Preserves o e := by
  have hg : Surface.IsOfType (StandardSurface g).carrier g 0 0 :=
    match g with
    | 0 => StandardSurface.TorusChain.Zero.isOfType_zero
    | g + 1 => StandardSurface.TorusChain.Genus.isOfType_succ g
  have := Sg.isOfType.compactSpace
  have := Sg.isOfType.t2Space
  exact exists_diffeomorph_preserves_of_isOfType Sg.orientation o Sg.isOfType hg

end Export
