/-
One normalised number for all surgery links of a manifold.
-/
import Canon.Bridge.Proofs.Hopf.Ribbon
import Canon.Bridge.Proofs.Surgery.Converse
import Canon.Bridge.Proofs.Surgery.Framing
import Canon.Bridge.Proofs.Surgery.Presentation
import Canon.Hopf.Integral
import Canon.Lemmas.Knot.LinkingInertia
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorphTrans
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Hennings.ManifoldInvariance

/-!
# The normalised values of the surgery links of a manifold

Values of the algorithm on surgery links of orientation-preservingly homeomorphic manifolds are
values on two presentations of one bundled manifold, so their normalisations agree.

## Main results

* `Hennings.normalised_eq_of_isHenningsAlgorithmValue`: the equality.
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct
open Metric

namespace Hennings

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  {R : A ⊗[k] A} {v : A} {lam : A →ₗ[k] k} {n n' : ℕ}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [BoundarylessManifold (𝓡∂ 3) M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
  [IsManifold (𝓡∂ 3) ∞ M'] [BoundarylessManifold (𝓡∂ 3) M']
  {o : Manifold.Orientation (𝓡∂ 3) M} {o' : Manifold.Orientation (𝓡∂ 3) M'}

/-- Values of the algorithm on surgery links of two manifolds related by an orientation-preserving
homeomorphism have equal normalisations. -/
theorem normalised_eq_of_isHenningsAlgorithmValue (hv : Hopf.IsRibbonElement k R v)
    (hlam : Hopf.IsRightIntegralOn k lam) (hne : lam v * lam (Ring.inverse v) ≠ 0)
    (hL : Kirby.IsSurgery L M o) (hL' : Kirby.IsSurgery L' M' o')
    (hh : Canon.AreOrientedHomeomorphic (Manifold.OverEuclidean.orientation 3 o).toOther
      (Manifold.OverEuclidean.orientation 3 o').toOther) {T T' : k}
    (hT : ∃ (F : Canon.SpatialFramedLink) (e : Fin n ≃ Fin F.numComponents),
      L.IsotopicB (Knot.IntFramedLink.ofPeriodOne F e).toSphere ∧
        Canon.IsHenningsAlgorithmValue hv.toOther lam F T)
    (hT' : ∃ (F : Canon.SpatialFramedLink) (e : Fin n' ≃ Fin F.numComponents),
      L'.IsotopicB (Knot.IntFramedLink.ofPeriodOne F e).toSphere ∧
        Canon.IsHenningsAlgorithmValue hv.toOther lam F T') :
    (lam v ^ ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia)⁻¹ *
        (lam (Ring.inverse v) ^
          ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia)⁻¹ * T =
      (lam v ^ ((L'.toLink.linkingMatrix L'.framing).map (Int.cast : ℤ → ℝ)).posInertia)⁻¹ *
        (lam (Ring.inverse v) ^
          ((L'.toLink.linkingMatrix L'.framing).map (Int.cast : ℤ → ℝ)).negInertia)⁻¹ * T' := by
  obtain ⟨F, e, hF, hFT⟩ := hT
  obtain ⟨F', e', hF', hFT'⟩ := hT'
  obtain ⟨N, hN⟩ := F.exists_isSurgeryPresentation
  obtain ⟨N', hN'⟩ := F'.exists_isSurgeryPresentation
  have hNN' : Canon.AreOrientedHomeomorphic N.orientation N'.orientation :=
    (hL.overEuclidean.areOrientedHomeomorphic_of_isSurgeryPresentation hN hF).symm.trans
      (hh.trans (hL'.overEuclidean.areOrientedHomeomorphic_of_isSurgeryPresentation hN' hF'))
  rw [hv.ringInverse_eq] at hne ⊢
  have key := Canon.ClosedOrientedManifold.henningsAlgorithm_eq (M := N') hv.toOther hlam hne
    ⟨N, hN, hNN'⟩ ⟨N', hN', Canon.AreOrientedHomeomorphic.refl _⟩ hFT hFT'
  simp only [zpow_neg, zpow_natCast] at key
  rw [← hF.posInertia_linkingMatrix_eq, ← hF.negInertia_linkingMatrix_eq,
    ← hF'.posInertia_linkingMatrix_eq, ← hF'.negInertia_linkingMatrix_eq,
    Knot.IntFramedLink.posInertia_linkingMatrix_ofPeriodOne,
    Knot.IntFramedLink.negInertia_linkingMatrix_ofPeriodOne,
    Knot.IntFramedLink.posInertia_linkingMatrix_ofPeriodOne,
    Knot.IntFramedLink.negInertia_linkingMatrix_ofPeriodOne]
  exact key

end Hennings

end
