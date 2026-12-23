import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Smoothable
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability
import Canon.TopManifold.Closed
import Canon.TopManifold.Orientation

/-!
# Closed orientable surfaces in the two parts of the library

A closed surface with an orientation in local homology has a smooth structure with a smooth
orientation, and hence an oriented atlas in the sense of the other part of the library.

## Main results

* `Export.exists_smooth_isOrientableB_of_surface`: the smooth structure and its orientability.
* `Export.isOrientableManifold_two_of_orientation`: the oriented atlas.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Export

/-- A closed surface with a homological orientation has a smooth atlas for which it is orientable
through its tangent planes. -/
theorem exists_smooth_isOrientableB_of_surface {F : Type} [TopologicalSpace F]
    (hF : TopManifold.IsClosedManifold 2 F) (ho : Nonempty (TopManifold.Orientation 2 F)) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) F) (_ : IsManifold (𝓡 2) ∞ F)
      (_ : IsManifold (𝓡 2) 1 F), Manifold.IsOrientableB (𝓡 2) F := by
  have hF' := hF.toOther
  have := hF'.t2Space
  have := hF'.compactSpace
  obtain ⟨cs, hcs⟩ := Canon.exists_chartedSpace_isManifold_of_surface hF'.interior_eq_univ
  let := cs
  have := hcs
  have hcs₁ : IsManifold (𝓡 2) 1 F := IsManifold.of_le (n := ∞) (by simp)
  refine ⟨cs, hcs, hcs₁, ?_⟩
  rw [Manifold.isOrientableB_iff_nonempty_orientation, finrank_euclideanSpace_fin]
  exact ho

/-- A closed surface with a homological orientation has an atlas with changes of charts of local
degree one. -/
theorem isOrientableManifold_two_of_orientation {F : Type} [TopologicalSpace F]
    (hF : TopManifold.IsClosedManifold 2 F) (ho : Nonempty (TopManifold.Orientation 2 F)) :
    Canon.IsOrientableManifold 2 F := by
  obtain ⟨cs, hcs, hcs₁, ⟨o⟩⟩ := exists_smooth_isOrientableB_of_surface hF ho
  have := hF.toOther.t2Space
  have := hF.toOther.secondCountable
  exact Canon.isOrientableManifold_of_manifoldOrientation o.toOther

end Export
