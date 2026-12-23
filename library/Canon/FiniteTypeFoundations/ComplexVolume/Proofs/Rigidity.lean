/-
Two positive structures on an oriented manifold have conjugate groups.
-/
import Canon.Hyperbolic.BlochInvariant.Proofs.Orientation
import Canon.Hyperbolic.BlochInvariant.Proofs.Rigidity
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.Existence
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.PositiveLift

/-!
# Positive structures on one oriented manifold

The lift of the identity between two positive structures preserves orientation, so by
Mostow–Prasad rigidity their groups are conjugate by a Möbius transformation.

## Main results

* `Hyperbolic.CompleteStructure.IsPositive.isConjugate`
-/

noncomputable section

open Set Topology
open scoped Manifold MatrixGroups

namespace Hyperbolic.CompleteStructure

universe u

/-- **Two positive structures of finite volume on one oriented manifold are conjugate.** -/
theorem IsPositive.isConjugate {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    {o : Manifold.Orientation (𝓡 3) M} {S S' : CompleteStructure M} (hS : S.IsPositive o)
    (hS' : S'.IsPositive o) (hvol : S.volume < ⊤) (hvol' : S'.volume < ⊤) :
    S.IsConjugate S' := by
  have : LocallyPathConnectedSpace UpperHalfSpace :=
    isOpenEmbedding_coordinates.locallyPathConnectedSpace
  have : SimplyConnectedSpace UpperHalfSpace := inferInstance
  set p₀ : UpperHalfSpace := UpperHalfSpace.mk 0 1 one_pos
  obtain ⟨q₀, hq₀⟩ := S'.proj_surj (S.proj p₀)
  obtain ⟨f, ⟨-, hf⟩, -⟩ := S'.proj_isCoveringMap.existsUnique_continuousMap_lifts
    ⟨S.proj, S.proj_continuous⟩ p₀ q₀ hq₀
  obtain ⟨-, F, hFf, -⟩ := exists_mulEquiv_lift (Homeomorph.refl M) f (congrFun hf)
  have hpres := preservesStandardOrientation_of_isPositive hS hS' F fun p =>
    (congrArg S'.proj (hFf p)).trans (congrFun hf p)
  have hΓ := hS.isOriented
  have hp : S.PreservesOrientation S' (Homeomorph.refl M) := by
    refine ⟨f, congrFun hf, locally_preservesStandardOrientation ?_, hΓ, hS'.isOriented⟩
    rwa [coordMap, show (fun p => (F p).coordinates) = fun p => (f p).coordinates from
      funext fun p => by rw [hFf]] at hpres
  obtain ⟨G, φ, hmap, hG, hGp⟩ :=
    exists_isometry_of_preservesOrientation hΓ hS'.isOriented hvol hvol' _ hp
  obtain ⟨k, m, l, g, a, b, hc⟩ := exists_isCuspCoordinates hΓ hvol
  obtain ⟨D⟩ := exists_admissibleData hΓ hc
  obtain ⟨A, rfl⟩ := hc.exists_moebius_eq hΓ D G φ hG hGp
  exact ⟨A, hmap⟩

end Hyperbolic.CompleteStructure

end
