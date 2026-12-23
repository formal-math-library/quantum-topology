import Canon.Bridge.Proofs.Export.Skein.HyperellipticAction
import Canon.Export.Skein.HyperellipticHomologyNegation.Statements
import Canon.Lemmas.Export.Skein.HomologyNegation

/-!
# The hyperelliptic involution on first homology: proof

The proof of `Export.hyperelliptic_abelianization_eq_inv`.
-/

open scoped Manifold ContDiff

universe u

namespace Export

/-- A hyperelliptic involution inverts the abelianised fundamental group and negates first
homology.

Route: the branched double covers of the sphere give a homeomorphism that intertwines the
involution with a smooth one of a surface of the other part of the library
(`Export.exists_intertwining_other`); there
`Canon.QuantumRep.abelianization_of_apply_eq_inv` applies and is carried back along it.  The
Hurewicz homomorphism turns this into the action on singular homology
(`Export.homologyMap_eq_neg_of_abelianization_eq_inv`). -/
theorem hyperelliptic_abelianization_eq_inv_proved {S : Type u} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {g : ℕ}
    (Sg : Surface.ClosedOriented S g) (τ : Surface.homeoGroup Sg.orientation (∅ : Set S))
    (hτ : Surface.IsHyperellipticHomeomorph Sg.orientation g τ) :
    (∀ (x : S) (p : Path ((τ : S ≃ₜ S) x) x) (a : FundamentalGroup S x),
      Abelianization.of (FundamentalGroup.fundamentalGroupMulEquivOfPath p
          (FundamentalGroup.map ((τ : S ≃ₜ S) : C(S, S)) x a)) = (Abelianization.of a)⁻¹) ∧
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).map
        (TopCat.ofHom ((τ : S ≃ₜ S) : C(S, S)))).hom = -LinearMap.id := by
  have h : ∀ (x : S) (p : Path ((τ : S ≃ₜ S) x) x) (a : FundamentalGroup S x),
      Abelianization.of (FundamentalGroup.fundamentalGroupMulEquivOfPath p
          (FundamentalGroup.map ((τ : S ≃ₜ S) : C(S, S)) x a)) = (Abelianization.of a)⁻¹ :=
    fun x p a => abelianization_eq_inv_of_isHyperellipticHomeomorph Sg hτ
      (θ := (FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom.comp
        (FundamentalGroup.map ((τ : S ≃ₜ S) : C(S, S)) x))
      (Canon.isLoopInducedBy_of_path ((τ : S ≃ₜ S) : C(S, S)) p) a
  refine ⟨h, ?_⟩
  have := Sg.isOfType.connectedSpace
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨x⟩ : Nonempty S := ConnectedSpace.toNonempty
  exact homologyMap_eq_neg_of_abelianization_eq_inv ULift.moduleEquiv _
    (PathConnectedSpace.somePath ((τ : S ≃ₜ S) x) x) (h x _)

end Export
