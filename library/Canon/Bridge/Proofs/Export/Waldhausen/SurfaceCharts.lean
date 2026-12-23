import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.PushRegion

/-!
# Charts to the plane and to space

A manifold without boundary has charts to Euclidean space at every point; for surfaces and
3-manifolds these are the plane charts and space charts of the other part of the library.

## Main results

* `Export.hasPlaneCharts_of_boundary_eq_empty`
* `Export.hasSpaceChartsOn_of_boundary_eq_empty`
-/

open Set

namespace Export

/-- A manifold without boundary is all interior in the sense of the other part of the library. -/
theorem manifoldInterior_eq_univ_of_boundary_eq_empty {n : ℕ} [NeZero n] {X : Type*}
    [TopologicalSpace X] (hX : TopManifold.IsTopologicalManifold n X)
    (hb : TopManifold.boundary n X = ∅) :
    Canon.manifoldInterior n X = univ := by
  rw [← hX.compl_boundary_eq_other, hb, compl_empty]

/-- A surface without boundary has plane charts. -/
theorem hasPlaneCharts_of_boundary_eq_empty {Y : Type*} [TopologicalSpace Y]
    (hY : TopManifold.IsTopologicalManifold 2 Y) (hb : TopManifold.boundary 2 Y = ∅) :
    Canon.HasPlaneCharts Y :=
  Canon.hasPlaneCharts_of_manifoldInterior_eq_univ
    (manifoldInterior_eq_univ_of_boundary_eq_empty hY hb)

/-- A space with plane charts is all interior. -/
theorem manifoldInterior_eq_univ_of_hasPlaneCharts {Y : Type*} [TopologicalSpace Y]
    (hY : Canon.HasPlaneCharts Y) : Canon.manifoldInterior 2 Y = univ :=
  eq_univ_of_forall fun x ↦ by
    obtain ⟨e, he⟩ := hY x
    exact ⟨e.trans Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph,
      he, mem_univ _⟩

/-- An open set that is a 3-manifold without boundary has charts to space. -/
theorem hasSpaceChartsOn_of_boundary_eq_empty {X : Type*} [TopologicalSpace X] {O : Set X}
    (hO : IsOpen O) (hM : TopManifold.IsTopologicalManifold 3 O)
    (hb : TopManifold.boundary 3 O = ∅) : Canon.HasSpaceChartsOn O := fun x hx ↦ by
  have h : (⟨x, hx⟩ : O) ∈ Canon.manifoldInterior 3 O :=
    (manifoldInterior_eq_univ_of_boundary_eq_empty hM hb).symm ▸ mem_univ _
  obtain ⟨e, he⟩ := h
  have : Nonempty O := ⟨⟨x, hx⟩⟩
  set i := hO.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _
  have hi : i.symm x = ⟨x, hx⟩ := i.left_inv (x := (⟨x, hx⟩ : O)) (mem_univ _)
  exact ⟨i.symm.trans e, ⟨⟨⟨x, hx⟩, mem_univ _, rfl⟩, by simpa [hi] using he⟩⟩

end Export
