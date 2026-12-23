import Canon.Bridge.Proofs.Hopf.Ribbon
import Canon.Hopf.Integral
import Canon.Other.Proofs.HopfAlgebra.Factorizable
import Canon.Other.Proofs.Lemmas.HopfAlgebra.RMatrixSlide
import Canon.Other.Proofs.Lemmas.QuantumInvariant.HenningsAlgorithm

/-!
# The reversed crossing convention of the Hennings invariant

For a ribbon Hopf algebra `(H, R, v)` the pair `(R₂₁⁻¹, v⁻¹)` is again a ribbon structure with the
same balancing element, and the Hennings algorithm of the other part of the library for it is the evaluation
by `λ ∘ S` in the structure `(R, v)`.

## Main results

* `Hopf.IsRibbonElement.mirror`: the structure `(R₂₁⁻¹, v⁻¹)`.
* `Hopf.balancingElement_mirror`: it has the same balancing element.
* `Hopf.IsRibbonElement.isHenningsAlgorithmValue_mirror_iff`: its algorithm is the evaluation by
  `λ ∘ S` in `(R, v)`.
* `Hopf.IsFactorizable.toOther`: a factorisable R-matrix is one in the other part of the library.
-/

noncomputable section

open scoped TensorProduct
open Coalgebra

namespace Hopf

variable {k A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A} {v : A}

/-- A universal R-matrix of the other part of the library is a universal R-matrix. -/
theorem IsUniversalRMatrix.ofOther (h : Canon.IsUniversalRMatrix R) : IsUniversalRMatrix k R where
  isUnit := h.isUnit
  mul_comul x := (h.flip_comul_mul x).symm
  comul_fst := by
    refine (Algebra.TensorProduct.assoc k k k A A A).injective ?_
    rw [map_mul, assoc_leg13_eq_tensorLeg13, assoc_leg23_eq_tensorLeg23]
    exact h.comul_rTensor
  comul_snd := by
    refine (Algebra.TensorProduct.assoc k k k A A A).injective ?_
    rw [map_mul, assoc_leg13_eq_tensorLeg13, assoc_leg12_eq_tensorLeg12]
    exact ((TensorProduct.assoc k A A A).apply_symm_apply _).trans h.comul_lTensor

/-- A ribbon element of the other part of the library is a ribbon element. -/
theorem IsRibbonElement.ofOther (hv : Canon.IsRibbonElement R v) : IsRibbonElement k R v where
  toIsUniversalRMatrix := IsUniversalRMatrix.ofOther hv.isUniversalRMatrix
  isUnit_ribbon := hv.isUnit
  central := hv.mem_center
  sq := by rw [drinfeldElement_eq_other]; exact hv.mul_self
  antipode_eq := hv.antipode_eq
  counit_eq := hv.counit_eq
  comul_mul :=
    ((IsUniversalRMatrix.ofOther hv.isUniversalRMatrix).commute_monodromy_comul v).eq.symm.trans
      hv.monodromy_mul_comul

/-- The reverse R-matrix is the flip of the inverse. -/
theorem IsUniversalRMatrix.reverseElement_toOther (h : IsUniversalRMatrix k R) :
    h.toOther.reverseElement = TensorProduct.comm k A A (Ring.inverse R) := by
  rw [Canon.IsUniversalRMatrix.reverseElement, Ring.inverse_of_isUnit h.toOther.isUnit]
  rfl

/-- `(R₂₁⁻¹, v⁻¹)` is a ribbon structure. -/
theorem IsRibbonElement.mirror (hv : IsRibbonElement k R v) :
    IsRibbonElement k (TensorProduct.comm k A A (Ring.inverse R)) (Ring.inverse v) := by
  have h := IsRibbonElement.ofOther hv.toOther.reverse
  rwa [hv.toIsUniversalRMatrix.reverseElement_toOther, ← hv.ringInverse_eq] at h

/-- The inverse of the inverse of a ribbon element. -/
theorem IsRibbonElement.ringInverse_ringInverse (hv : IsRibbonElement k R v) :
    Ring.inverse (Ring.inverse v) = v := by
  obtain ⟨w, rfl⟩ := hv.isUnit_ribbon
  rw [Ring.inverse_unit, Ring.inverse_unit, inv_inv]

/-- The balancing element of `(R₂₁⁻¹, v⁻¹)` is that of `(R, v)`. -/
theorem balancingElement_mirror (hv : IsRibbonElement k R v) :
    balancingElement k (TensorProduct.comm k A A (Ring.inverse R)) (Ring.inverse v) =
      balancingElement k R v := by
  have h := Canon.IsRibbonElement.balancedElement_reverse hv.toOther
  rw [← balancingElement_eq_balancedElement (IsRibbonElement.ofOther hv.toOther.reverse),
    ← balancingElement_eq_balancedElement hv, hv.toIsUniversalRMatrix.reverseElement_toOther,
    ← hv.ringInverse_eq] at h
  exact h

/-- The balancing element of a ribbon structure is invertible. -/
theorem IsRibbonElement.isUnit_balancingElement (hv : IsRibbonElement k R v) :
    IsUnit (balancingElement k R v) := by
  rw [balancingElement, drinfeldElement_eq_other, hv.ringInverse_eq]
  exact hv.toOther.isUniversalRMatrix.isUnit_drinfeldElement.mul (Units.isUnit _)

/-- The two applications of the reverse give back the R-matrix. -/
theorem IsRibbonElement.reverseElement_mirror (hv : IsRibbonElement k R v) :
    hv.mirror.toOther.isUniversalRMatrix.reverseElement = R := by
  rw [hv.mirror.toIsUniversalRMatrix.reverseElement_toOther]
  obtain ⟨w, hw⟩ := hv.toIsUniversalRMatrix.isUnit
  subst hw
  let c := (Algebra.TensorProduct.comm k A A).toAlgHom.toMonoidHom
  rw [Ring.inverse_unit, show TensorProduct.comm k A A ((w⁻¹ : (A ⊗[k] A)ˣ) : A ⊗[k] A) =
    ((Units.map c w⁻¹ : (A ⊗[k] A)ˣ) : A ⊗[k] A) from rfl, Ring.inverse_unit, ← map_inv, inv_inv]
  exact TensorProduct.comm_comm k A A _

end Hopf

namespace Canon

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- The evaluation depends on the ribbon structure only through `R` and `v`. -/
theorem adInvariantEvaluation_congr {R₁ R₂ : H ⊗[k] H} {v₁ v₂ : H} (h₁ : IsRibbonElement R₁ v₁)
    (h₂ : IsRibbonElement R₂ v₂) (eR : R₁ = R₂) (ev : v₁ = v₂) {χ : H →ₗ[k] k}
    (hχ : IsAdInvariant χ) {κ : Type*} (d : SlicedTangle κ (SlicedTangle.NoCoupon κ) [] []) :
    adInvariantEvaluation h₁ χ hχ d = adInvariantEvaluation h₂ χ hχ d := by
  subst eR ev
  rfl

end Canon

namespace Hopf

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A} {v : A}

/-- A right integral is one of the other part of the library. -/
theorem IsRightIntegralOn.toOther {lam : A →ₗ[k] k} (h : IsRightIntegralOn k lam) :
    Canon.IsRightIntegral lam :=
  h

/-- The Hennings algorithm for `(R₂₁⁻¹, v⁻¹)` is the evaluation by `λ ∘ S` in `(R, v)`. -/
theorem IsRibbonElement.isHenningsAlgorithmValue_mirror_iff (hv : IsRibbonElement k R v)
    {lam : A →ₗ[k] k} (hχ : Canon.IsAdInvariant (lam ∘ₗ HopfAlgebra.antipode k))
    (L : Canon.SpatialFramedLink) (t : k) :
    Canon.IsHenningsAlgorithmValue hv.mirror.toOther lam L t ↔ Canon.IsRightIntegral lam ∧
      ∃ d : Canon.SlicedTangle Unit (Canon.SlicedTangle.NoCoupon Unit) [] [],
        d.linkDiagram.toUnorientedDiagram.RepresentsFramed L ∧
          Canon.adInvariantEvaluation hv.toOther (lam ∘ₗ HopfAlgebra.antipode k) hχ d = t := by
  have e : ((hv.mirror.toOther.isUnit.unit⁻¹ : Aˣ) : A) = v := by
    rw [← hv.mirror.ringInverse_eq, hv.ringInverse_ringInverse]
  rw [Canon.isHenningsAlgorithmValue_iff _ hχ]
  simp only [Canon.adInvariantEvaluation_congr hv.mirror.toOther.reverse hv.toOther
    hv.reverseElement_mirror e]

/-- The normalising factor of `λ ∘ S` in `(R, v)` is `λ(v⁻¹) ^ σ₊ · λ(v) ^ σ₋`. -/
theorem IsRibbonElement.henningsNormalisation_comp_antipode (hv : IsRibbonElement k R v)
    (lam : A →ₗ[k] k) (L : Canon.SpatialFramedLink) :
    Canon.henningsNormalisation hv.toOther (lam ∘ₗ HopfAlgebra.antipode k) L =
      lam (Ring.inverse v) ^ L.sigmaPos * lam v ^ L.sigmaNeg := by
  rw [Canon.henningsNormalisation, ← hv.ringInverse_eq, LinearMap.comp_apply,
    LinearMap.comp_apply, hv.antipode_eq, hv.mirror.antipode_eq]

/-- A factorisable R-matrix of a finite-dimensional Hopf algebra is one of the other part of the library,
where the form is applied to the other leg. -/
theorem IsFactorizable.toOther [FiniteDimensional k A] (h : IsFactorizable k R) :
    Canon.IsFactorizable R where
  isUniversalRMatrix := h.toIsUniversalRMatrix.toOther
  bijective := by
    have key : ∀ (Q : A ⊗[k] A) (f g : Module.Dual k A),
        f (TensorProduct.lid k A (g.rTensor A Q)) = g (TensorProduct.rid k A (f.lTensor A Q)) := by
      intro Q f g
      induction Q using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp [mul_comm]
      | add x y hx hy => simp [hx, hy]
    have hinj : Function.Injective (Canon.drinfeldMap R) := by
      rw [injective_iff_map_eq_zero]
      intro g hg
      refine LinearMap.ext fun x => ?_
      obtain ⟨f, rfl⟩ := h.bijective.2 x
      rw [← key, LinearMap.zero_apply]
      exact (congrArg f hg).trans (map_zero f)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq).1 hinj⟩

end Hopf

end
