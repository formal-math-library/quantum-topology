/-
Residual finiteness of knot groups from hyperbolisation.
-/
import Canon.Bridge.Proofs.Manifold3.ResiduallyFinite.AtoroidalPiece
import Canon.Bridge.Proofs.Manifold3.ResiduallyFinite.CutPieces
import Canon.Bridge.Proofs.TorusTheorem.Assembly
import Canon.Manifold3.GromovNorm.Proofs.KnotFormula.Families
import Canon.Manifold3.GromovNorm.Proofs.KnotFormula.KnotPieces

/-!
# Knot groups are residually finite

Cut the exterior of a knot along a torus decomposition.  Given hyperbolisation with torus
boundary the pieces have boundary quotients, so the group of the knot is residually finite.  The
group of the unknot is infinite cyclic.

## Main results

* `Manifold3.residuallyFinite_knotExterior`: knot groups.
-/

noncomputable section

open Set Topology Metric TopManifold
open scoped Manifold ContDiff
open NormalSurfaces.TorusUniqueness (IsToralPiece)

namespace Manifold3

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The group of the unknot is residually finite. -/
theorem residuallyFinite_knotExterior_of_isUnknot (T : Knot.Tube K)
    (hU : Canon.IsUnknotInSphere K.carrier) (x₀ : T.exterior) :
    Group.ResiduallyFinite (FundamentalGroup T.exterior x₀) := by
  obtain ⟨f⟩ := GromovThurston.nonempty_homeomorph_solidTorus_exterior_of_isUnknot T hU
  exact residuallyFinite_of_homeomorph_solidTorus (f.trans (Homeomorph.prodComm _ _)) x₀

/-- **Knot groups are residually finite**, given hyperbolisation with torus
boundary. -/
theorem residuallyFinite_knotExterior
    (hhyp : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
      [ConnectedSpace M], Manifold.IsOrientableB (𝓡∂ 3) M → IsIrreducible M →
      HasToroidalBoundary M → (TopManifold.boundary 3 M).Nonempty →
      IsPi1Injective (TopManifold.boundary 3 M) → ∀ y : M,
      (∀ H : Subgroup (FundamentalGroup M y), Nonempty (H ≃* Multiplicative (ℤ × ℤ)) →
        ∃ C ∈ FundamentalGroup.peripheralStructureB 3 M y, ∃ L ∈ C, H ≤ L) →
      Nonempty (M ≃ₜ (Circle × Circle) × unitInterval) ∨
        (∃ (F : Type) (_ : TopologicalSpace F) (p : M → F),
          Surface.IsNonorientableOfGenus F 2 ∧ IsIBundle p) ∨
        Hyperbolic.CarriesFiniteVolumeStructure ↥(TopManifold.boundary 3 M)ᶜ)
    (T : Knot.Tube K) (x₀ : T.exterior) :
    Group.ResiduallyFinite (FundamentalGroup T.exterior x₀) := by
  by_cases hU : Canon.IsUnknotInSphere K.carrier
  · exact residuallyFinite_knotExterior_of_isUnknot T hU x₀
  obtain ⟨cs, hsm, -⟩ := GromovThurston.exists_orientable_smoothStructure_exterior T
  let := cs
  have : IsManifold (𝓡∂ 3) ∞ ↥T.exterior := hsm
  have : CompactSpace ↥T.exterior := isCompact_iff_compactSpace.1 T.isCompact_exterior
  have := T.connectedSpace_exterior_link
  have hor := GromovThurston.isOrientableB_exterior T
  have hirr : IsIrreducible ↥T.exterior := T.isIrreducible_exterior_other.toManifold3
  obtain ⟨𝒯, h⟩ := GromovThurston.exists_isTorusDecomposition_of_boundary_nonempty hor hirr
    (GromovThurston.hasToroidalBoundary_exterior T) (GromovThurston.boundary_exterior_nonempty T)
  rcases 𝒯.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨-, -, -, N, hN, hNk⟩ := h
    have hall : N = univ := by
      obtain ⟨c, -, -, -, rfl⟩ := id hN
      rw [compl_univ_iff, image_eq_empty, eq_empty_iff_forall_notMem]
      rintro ⟨⟨z, hz⟩, t⟩
      simp at hz
    subst hall
    have hcomp : connectedComponentIn (univ : Set ↥T.exterior) x₀ = univ := by
      rw [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
    have hX : IsToralPiece ↥T.exterior :=
      NormalSurfaces.TorusUniqueness.isToralPiece_of_torus_boundary hor hirr
        T.nonempty_homeomorph_boundary_exterior
        (T.isPi1Injective_boundary_exterior_of_not_isUnknot hU)
    let e : ↥(connectedComponentIn (univ : Set ↥T.exterior) x₀) ≃ₜ ↥T.exterior :=
      (Homeomorph.setCongr hcomp).trans (Homeomorph.Set.univ _)
    obtain ⟨x, hx⟩ := exists_hasBoundaryQuotients_of_seifert_or_isAtoroidal hhyp
      (TorusTheorem.isToralPiece_of_homeomorph hX e.symm) (hNk x₀ trivial)
    have := hx.residuallyFinite
    have : PathConnectedSpace ↥T.exterior :=
      (TopManifold.IsTopologicalManifold.ofOther hX.isOrientableManifold.1).pathConnectedSpace
    exact Group.residuallyFinite_of_mulEquiv
      ((FundamentalGroup.mulEquivOfHomotopyEquiv e.toHomotopyEquiv x).trans
        (FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath (e x) x₀)))
  · exact residuallyFinite_of_isTorusDecomposition hor hirr
      (GromovThurston.exterior_boundary_component T) h hne
      (fun X _ _ _ hX hk => exists_hasBoundaryQuotients_of_seifert_or_isAtoroidal hhyp hX hk) x₀

end Manifold3

end
