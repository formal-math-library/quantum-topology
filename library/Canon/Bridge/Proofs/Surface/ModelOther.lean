/-
A closed oriented surface and its model of the other part of the library.
-/
import Canon.Bridge.Proofs.Surface.Genus
import Canon.Bridge.Proofs.Surface.MappingClass
import Canon.Surface.ClosedOriented

/-!
# Model surfaces of the other part of the library

A closed oriented surface is diffeomorphic, preserving orientation, to one of the other part of the library,
and this carries its mapping class group to that of the model.

## Main results

* `Surface.modEquivOtherOfDiffeomorph`: the isomorphism of mapping class groups.
* `Surface.ClosedOriented.exists_model_other`: the model.
-/

open Module
open scoped Manifold ContDiff

noncomputable section

namespace Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {g : ℕ}

/-- The mapping class group of a closed oriented surface is that of a diffeomorphic closed
oriented surface of the other part of the library. -/
def modEquivOtherOfDiffeomorph {o : Manifold.Orientation (𝓡 2) S}
    {T : Canon.ClosedOrientedManifold 2} (Φ : S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.carrier)
    (hΦ : o.Preserves (Manifold.Orientation.ofOther T.orientation) Φ) :
    Mod o (∅ : Set S) ≃* Canon.MappingClassGroup T.orientation (∅ : Set T.carrier) :=
  (modCongr Φ hΦ).trans (modEquivOther (Manifold.Orientation.ofOther T.orientation))

/-- A closed oriented surface is diffeomorphic, preserving orientation, to one of the other
part of the library, of the same genus. -/
theorem ClosedOriented.exists_model_other [T2Space S] (Sg : ClosedOriented S g) :
    ∃ (T : Canon.ClosedOrientedManifold 2) (Φ : S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.carrier),
      Sg.orientation.Preserves (Manifold.Orientation.ofOther T.orientation) Φ ∧
        Canon.IsSurfaceOfType g 0 T.carrier := by
  have : CompactSpace S := Sg.isOfType.compactSpace
  obtain ⟨T, Φ, hΦ⟩ := Sg.orientation.exists_closedOrientedManifold_other
    finrank_euclideanSpace_fin
  exact ⟨T, Φ, hΦ, (Sg.isOfType.of_homeomorph Φ.toHomeomorph).isSurfaceOfType_other⟩

end Surface
