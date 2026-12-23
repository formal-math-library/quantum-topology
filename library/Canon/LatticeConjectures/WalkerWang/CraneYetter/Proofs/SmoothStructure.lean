/-
A smooth model of an oriented three-manifold of class `C¹`.
-/
import Canon.Bridge.Proofs.Heegaard.Existence
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Triangulation.Basic

/-!
# A smooth model of an oriented three-manifold of class `C¹`

The skein theorem is stated for smooth manifolds. A compact oriented three-manifold of class `C¹`
is homeomorphic to a smooth oriented one: the space has a smooth structure by the straightening of
handles, and orientability does not depend on the structure, being that of local homology. The
model lives on the realisation of a triangulation, so that it is a type of the lowest universe.

## Main results

* `LatticeConjectures.exists_oriented_smooth_homeomorph`: the smooth model.
-/

open Module
open scoped Manifold ContDiff

noncomputable section

namespace LatticeConjectures

/-- A compact triangulated oriented three-manifold of class `C¹` is homeomorphic to a smooth
oriented three-manifold. -/
theorem exists_oriented_smooth_homeomorph {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) 1 Y]
    (τ : TriangulationB Y) (o : Manifold.Orientation (𝓡 3) Y) :
    ∃ (Y₀ : Type) (_ : TopologicalSpace Y₀) (_ : T2Space Y₀) (_ : CompactSpace Y₀)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₀) (_ : IsManifold (𝓡 3) ∞ Y₀)
      (_ : Manifold.Orientation (𝓡 3) Y₀), Nonempty (Y₀ ≃ₜ Y) := by
  let e := τ.toHomeomorph.symm
  let Y₀ : Type := ↥(⋃ s ∈ τ.faces, AbstractSimplicialComplex.closedFace s)
  have : CompactSpace Y₀ := e.compactSpace
  -- the `C¹` structure along the homeomorphism
  let cs₁ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₀ :=
    e.isLocalHomeomorph.chartedSpace e.surjective
  have htr : Manifold.HasContMDiffTransitions (𝓡 3) 1 e :=
    Manifold.hasContMDiffTransitions_of_injective e.injective
  have htop : Nonempty (TopManifold.Orientation (finrank ℝ (EuclideanSpace ℝ (Fin 3))) Y₀) := by
    have hman := Manifold.isManifold_chartedSpace e.isLocalHomeomorph e.surjective htr
    have hld := Manifold.isLocalDiffeomorph_chartedSpace e.isLocalHomeomorph e.surjective htr
    exact Manifold.isOrientableB_iff_nonempty_orientation.1
      (Manifold.IsOrientableB.of_diffeomorph le_rfl
        (hld.diffeomorphOfBijective e.bijective) ⟨o⟩)
  obtain ⟨cs, hsm⟩ := Bridge.exists_smoothStructure
    fun y : Y₀ => ⟨chartAt (EuclideanSpace ℝ (Fin 3)) y, mem_chart_source _ y⟩
  let := cs
  have : IsManifold (𝓡 3) 1 Y₀ := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨o₀⟩ := (Manifold.isOrientableB_iff_nonempty_orientation (I := 𝓡 3) (M := Y₀)).2 htop
  exact ⟨Y₀, inferInstance, inferInstance, inferInstance, cs, hsm, o₀, ⟨e.symm⟩⟩

end LatticeConjectures
