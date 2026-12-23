/-
Independence of the path of the signed sutured Floer homology of a sutured manifold.
-/
import Canon.Lemmas.FloerApplications.Sutured.SignedSummands
import Canon.Lemmas.Sutured.GenericPaths

/-!
# Independence of the path

The property of a sutured manifold that each coherent system on an admissible diagram has one
group at generic paths.  It is stated here apart from the detection theorems, so that the proofs
that establish it do not depend on the existence of admissible diagrams.

## Main definitions

* `FarFloer.Sutured.HasPathIndependence`: the property.
-/

open scoped Manifold ContDiff
open Set Sutured HeegaardFloer

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

variable (γ) in
/-- Every system on an admissible diagram has one group for generic paths. -/
abbrev HasPathIndependence : Prop :=
  ∀ (D : BalancedDiagram γ) [Nonempty D.Surface], D.IsAdmissible →
    ∀ (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) (or : T.Orientations),
      ∃ (A : Type) (_ : AddCommGroup A),
        T.HoldsForGenericPath fun J => Nonempty (T.homology J or univ ≃+ A)

end FarFloer.Sutured

end
