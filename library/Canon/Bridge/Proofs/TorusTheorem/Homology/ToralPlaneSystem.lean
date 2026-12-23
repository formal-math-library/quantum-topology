/-
The planes over the boundary of a toral piece form a plane system.
-/
import Canon.Bridge.Proofs.TorusTheorem.Homology.Good
import Canon.Bridge.Proofs.TorusTheorem.Homology.Groups
import Canon.Bridge.Proofs.TorusTheorem.Homology.Polyhedron
import Canon.Lemmas.TorusTheorem.Homology.PlaneSystem

/-!
# The plane system of a toral piece

A toral piece has a triangulation, whose universal covering gives a lifted
complex; the homology of that complex yields the plane system.

## Main results

* `TorusTheorem.isPlaneSystem`: the plane system of a toral piece.
-/

open Canon
open scoped Manifold
open NormalSurfaces.TorusUniqueness (IsToralPiece)

namespace TorusTheorem

/-- **The homology of the torus theorem**: the fundamental group of a toral piece acting on the
planes over its boundary is a plane system. -/
theorem isPlaneSystem {X : Type} [TopologicalSpace X] (hX : IsToralPiece X) (x₀ : X) :
    IsPlaneSystem (FundamentalGroup X x₀) (Piece x₀ (manifoldBoundary 3 X)) := by
  obtain ⟨_, _, T, _, p, κ, _, K, ρ, coord, hP, -⟩ :=
    exists_isLiftedPiece (isBoundedPiece_of_isToralPiece hX) (fun _ : Unit => Set.univ)
      (fun _ => isOpen_univ) (Set.iUnion_const _)
  have := hP.universal.simplyConnectedSpace
  have := hX.connectedSpace
  have := hX.isOrientableManifold.1.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨w₀⟩ := (inferInstance : Nonempty T)
  obtain ⟨C, hC⟩ := hP.exists_isGood w₀
  exact isPlaneSystem_of_homeomorph (Homeomorph.refl X) x₀ (p w₀) (Incidence.isPlaneSystem hC
    (fun _ => not_isOfFinOrder hX) (nonempty_stabilizer_equiv hX))

end TorusTheorem
