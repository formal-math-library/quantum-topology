import Canon.Bridge.Proofs.Hennings.KerlerManifold
import Canon.Bridge.Proofs.Hennings.KerlerValue
import Canon.Hopf.FDRep.RibbonCategory
import Canon.Other.Proofs.QuantumInvariant.Hennings.Semisimple.Proofs
import Canon.TensorCat.Modular

/-!
# The comparison theorem, given the link invariant of the two parts of the library

Kerler's theorem for `Hennings.IsValue` follows from that of the other part of the library once the link
values of `Hennings.IsLinkValue` are values of its algorithm and every framed link has one.

## Main results

* `Hennings.exists_eq_mul_pow_mul_of_linkValues`.
-/

noncomputable section

open CategoryTheory
open scoped Manifold ContDiff TensorProduct
open Metric

universe u v

namespace Hennings

/-- The Hennings invariant in the reversed convention is `a b ^ β₁` times the Reshetikhin–Turaev
invariant of the representations, given that the link values are values of the algorithm of the
other part of the library and that every framed link has a link value. -/
theorem exists_eq_mul_pow_mul_of_linkValues {k : Type u} [Field k] [IsAlgClosed k] {H : Type v}
    [Ring H] [HopfAlgebra k H] [FiniteDimensional k H] [IsSemisimpleRing H] {R : H ⊗[k] H} {v : H}
    (hv : Hopf.IsRibbonElement k R v) (hR : Canon.IsFactorizable R) {ι : Type*} [Fintype ι]
    {s t : ι → H} {lam : H →ₗ[k] k} (hlam : Hopf.IsRightIntegralOn k lam) (hlam0 : lam ≠ 0)
    {G : Hˣ}
    (hfwd : ∀ (n : ℕ) (K : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (z : k), IsLinkValue lam G t s (Ring.inverse v) K z →
        ∃ (F : Canon.SpatialFramedLink) (e : Fin n ≃ Fin F.numComponents),
          K.IsotopicB (Knot.IntFramedLink.ofPeriodOne F e).toSphere ∧
            Canon.IsHenningsAlgorithmValue hv.mirror.toOther lam F
              (lam (Ring.inverse v) ^ F.sigmaPos * lam v ^ F.sigmaNeg * z))
    (hexi : ∀ (n : ℕ) (K : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      ∃ z, IsLinkValue lam G t s (Ring.inverse v) K z) :
    letI : BraidedCategory (Hopf.FDRep k H) := (Hopf.FDRep.ribbonCategory hv).1.1
    ∀ D : k, D ^ 2 = TensorCat.premodularDim k (Hopf.FDRep.ribbonCategory hv).1.2 →
      ∃ a b : k, a ≠ 0 ∧ b ≠ 0 ∧
        ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
          [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M]
          [ConnectedSpace M] (o : Manifold.Orientation (𝓡∂ 3) M),
          ∃ h r : k,
            (∀ z : k, IsValue lam G t s (Ring.inverse v) M o z ↔ z = h) ∧
            (∀ z : k, ReshetikhinTuraev.IsInvariant k (Hopf.FDRep.ribbonCategory hv).1.2 D M o z ↔
              z = r) ∧
            h = a * b ^ (AlgebraicTopology.bettiNumber 1 M).toNat * r := by
  let _ := Canon.FinDimModule.braidedCategory hv.toOther.isUniversalRMatrix
  let _ := Canon.FinDimModule.rigidCategory hv.toOther.isUniversalRMatrix.antipode_bijective
  let _ := Canon.FinDimModule.ribbonCategory hv.toOther
  have := Canon.FinDimModule.isFusionCategory (k := k) (H := H)
  have : Finite (Canon.SimpleClass (Canon.FinDimModule k H)) :=
    Canon.FinDimModule.finite_simpleClass
  let _ : BraidedCategory (Hopf.FDRep k H) := (Hopf.FDRep.ribbonCategory hv).1.1
  have hmain := Canon.hennings_eq_reshetikhinTuraev_proved hv.toOther hR lam hlam.toOther hlam0
  obtain ⟨hmod, hmain⟩ := hmain
  have hS : Function.Bijective (HopfAlgebra.antipode k (A := H)) :=
    hv.toOther.isUniversalRMatrix.antipode_bijective
  have hne : lam ∘ₗ HopfAlgebra.antipode k ≠ 0 := fun h => hlam0 (LinearMap.ext fun x => by
    obtain ⟨y, rfl⟩ := hS.2 x
    exact LinearMap.congr_fun h y)
  have hχ : Canon.IsHenningsIntegral hv.toOther (lam ∘ₗ HopfAlgebra.antipode k) :=
    hR.isHenningsIntegral hv.toOther hlam.toOther.comp_antipode hne
  intro D hD
  have hD' : D ^ 2 = Canon.sphericalDim k (Canon.FinDimModule k H) := by
    rw [hD, Hopf.FDRep.premodularDim_ribbonCategory hv hR]
  obtain ⟨a, b, ha, hb, hab⟩ := hmain D hD'
  refine ⟨a, b, ha, hb, fun M _ _ _ _ _ _ _ o => ?_⟩
  obtain ⟨T, hT⟩ := o.exists_otherCopy finrank_euclideanSpace_fin
  obtain ⟨Φ, -⟩ := id hT
  have : ConnectedSpace T.carrier := Φ.toHomeomorph.surjective.connectedSpace Φ.continuous
  obtain ⟨x, hx⟩ := Canon.Modular.exists_isReshetikhinTuraevValue T.carrier T.orientation hD'
  refine ⟨a * b ^ (AlgebraicTopology.bettiNumber 1 M).toNat * x, x,
    isValue_mirror_iff_eq hv hχ hfwd hexi hT fun N y hNT hy => ?_,
    Hopf.FDRep.isInvariant_iff_eq hv hR hT hD hx, rfl⟩
  obtain ⟨g, hg⟩ := id hNT
  have : ConnectedSpace N.carrier := g.symm.surjective.connectedSpace g.symm.continuous
  obtain ⟨x', hx'⟩ := Canon.Modular.exists_isReshetikhinTuraevValue N.carrier N.orientation hD'
  rw [(hab N ‹_›).2 y x' hy hx',
    Canon.Modular.isReshetikhinTuraevValue_eq_of_areOrientedHomeomorphic hNT hx' hx,
    ← AlgebraicTopology.toNat_bettiNumber_eq_other (Φ.toHomeomorph.trans g.symm) 1]

end Hennings

end
