/-
Infinite groups of irreducible 3-manifolds have no torsion.
-/
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Bridge.Proofs.Manifold3.BoundaryPush
import Canon.Bridge.Proofs.Manifold3.PiTwo
import Canon.Lemmas.Riemannian.Geometrisation.Proofs.TorsionFree
import Canon.Manifold3.TorusDecomposition.Proofs.InteriorEnds
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ProductPiece
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Connected

/-!
# Infinite groups of irreducible 3-manifolds have no torsion

An orientable irreducible 3-manifold has no second homotopy, and neither has its interior, which is
then aspherical when the group is infinite; so the group has no torsion.

## Main results

* `Manifold3.eq_one_of_isOfFinOrder_of_irreducible`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff Topology.Homotopy

namespace Manifold3

/-- The group of a compact connected orientable irreducible 3-manifold has no torsion if it is
infinite. -/
theorem eq_one_of_isOfFinOrder_of_irreducible {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ConnectedSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
    [IsManifold (𝓡∂ 3) ∞ X] (hor : Manifold.IsOrientableB (𝓡∂ 3) X) (hirr : IsIrreducible X)
    {x₀ : X} [Infinite (FundamentalGroup X x₀)] {g : FundamentalGroup X x₀}
    (hg : IsOfFinOrder g) : g = 1 := by
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) X
  have : IsManifold (𝓡∂ 3) 1 X := IsManifold.of_le (n := ∞) (by simp)
  have hO := Bridge.isOrientableManifold_of_isOrientableB_halfSpace (n := 3) (M := X) hor
  have := hO.1.1
  obtain ⟨C⟩ := hO.1.nonempty_collarPush
  obtain ⟨ψ, -, -, hψ⟩ := NormalSurfaces.TorusFamily.exists_pushIn C
    (show (0 : ℝ) < 1 / 2 by norm_num) le_rfl
  have hinj : Injective (FundamentalGroup.map ψ x₀) :=
    (injective_iff_map_eq_one _).2 fun a ha => by
      have h := Canon.fundamentalGroup_map_eq_one_of_homotopic hψ (a := a) (by
        induction a using Path.Homotopic.Quotient.ind with | mk γ =>
        have h' := congrArg (FundamentalGroup.map
          (⟨Subtype.val, continuous_subtype_val⟩ : C(Canon.manifoldInterior 3 X, X)) (ψ x₀)) ha
        rw [map_one] at h'
        exact h')
      induction a using Path.Homotopic.Quotient.ind with | mk γ =>
      exact h
  obtain ⟨cs⟩ := NormalSurfaces.TorusFamily.nonempty_chartedSpace_manifoldInterior (P := X)
  let _ := cs
  have : ConnectedSpace (Canon.manifoldInterior 3 X) :=
    isConnected_iff_connectedSpace.1 ⟨⟨_, (ψ x₀).2⟩, hO.1.isPreconnected_manifoldInterior⟩
  have : Infinite (FundamentalGroup (Canon.manifoldInterior 3 X) (ψ x₀)) :=
    Infinite.of_injective _ hinj
  exact hinj ((Geometrisation.eq_one_of_isOfFinOrder_of_piTwo
    (fun y => NormalSurfaces.TorusFamily.subsingleton_piTwo_manifoldInterior
      (fun y => hirr.subsingleton_piTwo hor y) C y)
    ((FundamentalGroup.map ψ x₀).isOfFinOrder hg)).trans (map_one _).symm)

end Manifold3

end
