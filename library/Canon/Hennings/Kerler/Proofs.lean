/-
The Hennings invariant of a factorizable ribbon Hopf algebra and the Reshetikhin–Turaev
invariant of its category of representations: proof.
-/
import Canon.Bridge.Proofs.Hennings.KerlerTheorem
import Canon.Bridge.Proofs.Hennings.LinkValueExists
import Canon.Hennings.Kerler.Proofs.Converse
import Canon.Hennings.Kerler.Statements

/-!
# The Hennings invariant and the Reshetikhin–Turaev invariant: proof

## Main results

* `Hennings.exists_isValue_eq_mul_pow_bettiNumber_mul_isInvariant_proved`: Kerler's theorem and
  its converse.
-/

open CategoryTheory
open scoped Manifold ContDiff TensorProduct

universe u v w₁ w₂

namespace Hennings

/-- Kerler's theorem: for a semisimple factorizable ribbon Hopf algebra the Hennings invariant is
`a · b ^ β₁` times the Reshetikhin–Turaev invariant of its category of representations.
Conversely, a factorizable ribbon Hopf algebra is semisimple if its Hennings invariant agrees in
this way with the invariant of a modular category.

Route: the category is that of finite-dimensional modules. It is modular
(`Hopf.FDRep.isModular_ribbonCategory`), and the integral is a multiple of its Kirby colour
(`Canon.IsFactorizable.leftIntegral_eq_smul_sum_balancedCharacter`). So the statement is a
comparison of two evaluations of one diagram of a surgery link
(`Canon.hennings_eq_reshetikhinTuraev_proved`), in which the first Betti number is the nullity of
the linking matrix (`Canon.SpatialFramedLink.IsSurgeryPresentation.toNat_bettiNumber_add_sigma`).
Surgery links exist by the theorem of Lickorish and Wallace
(`Canon.ClosedOrientedManifold.exists_isPresentedBy`), and two links of one manifold are joined by
Kirby's theorem (`Canon.ClosedOrientedManifold.IsPresentedBy.isKirbyEquivalent`), whose slides keep
the evaluation (`Canon.SpatialFramedLink.IsBandSlide.adInvariantEvaluation_eq`). The bead calculus
of `(R₂₁⁻¹, v⁻¹)` with `λ` is that of `(R, v)` with `λ ∘ S` on the diagram turned over
(`Hennings.IsLinkValue.exists_isHenningsAlgorithmValue`). For the converse, the product of the
circle and the 2-sphere has the Hennings invariant `λ(1)` and the Reshetikhin–Turaev invariant `1`
(`Hennings.apply_one_ne_zero_of_forall_isValue`), and the Drinfeld map takes `λ` to an integral with
counit `λ(1)` (`Hennings.isSemisimpleRing_of_apply_one_ne_zero`).
Departure: both invariants are compared on surgery links, without Kerler's functors on
cobordisms. -/
theorem exists_isValue_eq_mul_pow_bettiNumber_mul_isInvariant_proved
    (k : Type u) [Field k] [IsAlgClosed k] (H : Type v) [Ring H] [HopfAlgebra k H]
    [Module.Finite k H] (R : H ⊗[k] H) (v : H) (hv : Hopf.IsRibbonElement k R v)
    (hfac : Hopf.IsFactorizable k R)
    {ι : Type*} [Fintype ι] (s t : ι → H) (hR : Ring.inverse R = ∑ j, s j ⊗ₜ[k] t j)
    (lam : H →ₗ[k] k) (hlam : Hopf.IsRightIntegralOn k lam) (hlam0 : lam ≠ 0) :
    ∃ G : Hˣ, (G : H) = Hopf.balancingElement k R v ∧
      (IsSemisimpleRing H →
        letI : BraidedCategory (Hopf.FDRep k H) := (Hopf.FDRep.ribbonCategory hv).1.1
        TensorCat.IsModular k (Hopf.FDRep.ribbonCategory hv).1.2 ∧
          ∀ D : k, D ^ 2 = TensorCat.premodularDim k (Hopf.FDRep.ribbonCategory hv).1.2 →
            ∃ a b : k, a ≠ 0 ∧ b ≠ 0 ∧
              ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
                [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
                [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
                (o : Manifold.Orientation (𝓡∂ 3) M),
                ∃ h r : k,
                  (∀ z : k, IsValue lam G t s (Ring.inverse v) M o z ↔ z = h) ∧
                  (∀ z : k,
                    ReshetikhinTuraev.IsInvariant k (Hopf.FDRep.ribbonCategory hv).1.2 D M o z ↔
                      z = r) ∧
                  h = a * b ^ (AlgebraicTopology.bettiNumber 1 M).toNat * r) ∧
      ∀ (C : Type w₁) [Category.{w₂} C] [MonoidalCategory C] [BraidedCategory C]
        [RightRigidCategory C] [Preadditive C] [Linear k C] (θ : 𝟭 C ≅ 𝟭 C) (D a b : k),
        TensorCat.IsModular k θ → D ^ 2 = TensorCat.premodularDim k θ → a ≠ 0 → b ≠ 0 →
        (∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
          [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
          [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
          (o : Manifold.Orientation (𝓡∂ 3) M),
          ∃ h r : k, IsValue lam G t s (Ring.inverse v) M o h ∧
            ReshetikhinTuraev.IsInvariant k θ D M o r ∧
            h = a * b ^ (AlgebraicTopology.bettiNumber 1 M).toNat * r) →
        IsSemisimpleRing H := by
  have hR' : Canon.IsFactorizable R := hfac.toOther
  have hflip : TensorProduct.comm k H H (Ring.inverse R) = ∑ j, t j ⊗ₜ[k] s j := by
    rw [hR, map_sum]
    simp only [TensorProduct.comm_tmul]
  have hv' : Hopf.IsRibbonElement k (∑ j, t j ⊗ₜ[k] s j) (Ring.inverse v) := hflip ▸ hv.mirror
  have hG : (hv.isUnit_balancingElement.unit : H) =
      Hopf.balancingElement k (∑ j, t j ⊗ₜ[k] s j) (Ring.inverse v) := by
    rw [← hflip, Hopf.balancingElement_mirror hv]
    exact hv.isUnit_balancingElement.unit_spec
  have hS : Function.Bijective (HopfAlgebra.antipode k (A := H)) :=
    hv.toOther.isUniversalRMatrix.antipode_bijective
  have hne : lam ∘ₗ HopfAlgebra.antipode k ≠ 0 := fun h => hlam0 (LinearMap.ext fun x => by
    obtain ⟨y, rfl⟩ := hS.2 x
    exact LinearMap.congr_fun h y)
  have hχ : Canon.IsHenningsIntegral hv.toOther (lam ∘ₗ HopfAlgebra.antipode k) :=
    hR'.isHenningsIntegral hv.toOther hlam.toOther.comp_antipode hne
  refine ⟨hv.isUnit_balancingElement.unit, hv.isUnit_balancingElement.unit_spec,
    fun hss => ⟨Hopf.FDRep.isModular_ribbonCategory hv hR', fun D hD => ?_⟩,
    fun C _ _ _ _ _ _ θ D a b _ _ ha hb h =>
      isSemisimpleRing_of_apply_one_ne_zero hv hfac hχ ?_⟩
  · have hval : lam (Ring.inverse v) * lam (Ring.inverse (Ring.inverse v)) ≠ 0 := by
      obtain ⟨-, -, hp, hn⟩ := hχ
      rw [LinearMap.comp_apply, hv.antipode_eq] at hp
      rw [← hv.ringInverse_eq, LinearMap.comp_apply, hv.mirror.antipode_eq] at hn
      rw [hv.ringInverse_ringInverse]
      exact mul_ne_zero hn.ne_zero hp.ne_zero
    obtain ⟨a, b, ha, hb, h⟩ := exists_eq_mul_pow_mul_of_linkValues hv hR' hlam hlam0
      (s := s) (t := t) (G := hv.isUnit_balancingElement.unit)
      (fun n K z hz => by
        simpa only [hv.ringInverse_ringInverse] using
          hz.exists_isHenningsAlgorithmValue hv.mirror hflip hχ.1)
      (fun n K => exists_isLinkValue hv' hG hlam hval) D hD
    exact ⟨a, b, ha, hb, fun M _ _ _ _ _ _ _ _ o => h M o⟩
  · rw [LinearMap.comp_apply, HopfAlgebra.antipode_one]
    exact apply_one_ne_zero_of_forall_isValue ha hb h

end Hennings
