/-
A normal spanning disc with small coordinates in a triangulated exterior of the unknot.
-/
import Canon.Bridge.Proofs.NormalSurface.Coordinates
import Canon.Bridge.Proofs.NormalSurface.VertexSolution
import Canon.Bridge.Proofs.Knot.EssentialTorus
import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Lemmas.Knot.AmbientIsotopic
import Canon.Lemmas.NormalSurface.VertexBound
import Canon.Other.Proofs.Manifold.NormalSurface.Proofs

/-!
# The normal spanning disc of the unknot

The first half of the theorem of Hass, Lagarias and Pippenger: every triangulation with `t`
tetrahedra of an exterior of the unknot has an essential disc that is a normal surface with a
minimal vertex solution as coordinates, each at most `2 ^ (7 * t - 1)`.  The disc is that of the
other part of the library, the bound the determinant bound on minimal vertex solutions.

## Main results

* `NormalSurface.exists_vertex_spanning_disc`
-/

open Set Metric

namespace NormalSurface

/-- Every triangulation of an exterior of the unknot has an essential normal disc whose coordinates
form a minimal vertex solution and are at most `2 ^ (7 * t - 1)`. -/
theorem exists_vertex_spanning_disc {K E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hE : Knot.IsExterior K E) (hK : Knot.AmbientIsotopic K Knot.sphereUnknot)
    (T : TriangulationB ↥E) :
    ∃ D : Set ↥E,
      Manifold3.IsEssentialDisc D ∧
      T.IsNormalSurface D ∧
      IsMinimalVertexSolution (hakenCone T.complex) (fun i => (T.normalCoord D i : ℤ)) ∧
      ∀ i, T.normalCoord D i ≤ 2 ^ (7 * Nat.card
          {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4} - 1) ∧
        Nat.size (T.normalCoord D i) ≤ 7 * Nat.card
          {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4} := by
  obtain ⟨τ, hτ, hcore, rfl⟩ := hE.exists_isTube
  have hu : Canon.IsUnknotInSphere (Canon.tubeCore τ) := by
    rw [hcore]
    exact Knot.isUnknotInSphere_iff.mpr hK.symm
  obtain ⟨D, v, hD, hN, hmin, -⟩ :=
    Canon.exists_vertex_normal_spanning_disc_proved.1 τ hτ hu
      (T.toOther (Homeomorph.refl _))
  have hc : IsCompact D := by
    have := hD.1.2
    exact hD.2.1.isClosed.isCompact
  have hcoord : ∀ i, T.normalCoord D i = v (T.discTypeEquiv (Homeomorph.refl _) i) := fun i =>
    (TriangulationB.pieces_of_toOther hN i.1).2.2 i.2
  have hvert : IsMinimalVertexSolution (hakenCone T.complex)
      (fun i => (T.normalCoord D i : ℤ)) := by
    simp only [hcoord]
    exact TriangulationB.isMinimalVertexSolution_of_toOther hmin
  refine ⟨D, hD.isEssentialDisc, TriangulationB.isNormalSurface_of_toOther hN hc, hvert,
    fun i => ?_⟩
  have hle : T.normalCoord D i ≤ 2 ^ (7 * Nat.card
      {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4} - 1) := by
    exact_mod_cast hvert.le_two_pow T.complex i
  refine ⟨hle, Nat.size_le.mpr (lt_of_le_of_lt hle (Nat.pow_lt_pow_right one_lt_two ?_))⟩
  have : 0 < Nat.card {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4} := by
    have : Nonempty {s : Finset (Fin T.numVertices) // s ∈ T.complex ∧ s.card = 4} := ⟨i.1⟩
    exact Nat.card_pos
  omega

end NormalSurface
