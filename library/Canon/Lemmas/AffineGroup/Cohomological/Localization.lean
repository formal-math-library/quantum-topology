/-
Localisation of a comodule algebra at a semi-invariant, and total integrals.
-/
import Canon.Lemmas.InvariantTheory.Comodule.Algebra
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Semi-invariants and total integrals

An element of a comodule algebra is semi-invariant when its coaction is itself tensor a unit.
The coaction then extends to the localisation.  A total integral is an equivariant linear map
from the Hopf algebra to the comodule algebra with value one at one.

## Main results

* `RightComodule.IsAlgebraCoaction.away`: the localised comodule algebra.
* `RightComodule.IsTotalIntegral.map`: total integrals push forward.
* `RightComodule.IsStable.inf`: the intersection of stable submodules is stable.
-/

noncomputable section

open Coalgebra TensorProduct

namespace RightComodule

section Stable

variable {k C M : Type*} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]
  [AddCommGroup M] [Module k M]

omit [Coalgebra k C] in
/-- Membership in the image of `W ⊗ C` is read off by contractions. -/
theorem mem_range_rTensor_iff_contract (W : Submodule k M) (z : M ⊗[k] C) :
    z ∈ LinearMap.range (W.subtype.rTensor C) ↔
      ∀ φ : C →ₗ[k] k, TensorProduct.rid k M (φ.lTensor M z) ∈ W := by
  constructor
  · rintro ⟨y, rfl⟩ φ
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul w c => simpa using W.smul_mem _ w.2
    | add x y hx hy => simpa only [map_add] using W.add_mem hx hy
  · classical
    intro h
    have hex := rTensor_exact C (LinearMap.exact_subtype_mkQ W) W.mkQ_surjective
    rw [← hex.linearMap_ker_eq, LinearMap.mem_ker]
    let b := Module.Basis.ofVectorSpace k C
    refine (TensorProduct.equivFinsuppOfBasisRight (M := M ⧸ W) b).injective ?_
    ext i
    have h0 : W.mkQ (TensorProduct.rid k M ((b.coord i).lTensor M z)) = 0 :=
      (Submodule.Quotient.mk_eq_zero W).mpr (h (b.coord i))
    have hco : ∀ z : M ⊗[k] C,
        TensorProduct.equivFinsuppOfBasisRight b (W.mkQ.rTensor C z) i =
          W.mkQ (TensorProduct.rid k M ((b.coord i).lTensor M z)) := fun z ↦ by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul m c => simp
      | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
    rw [hco, h0]
    rfl

/-- The intersection of stable submodules is stable. -/
theorem IsStable.inf {P : RightComodule k C M} {V W : Submodule k M}
    (hV : P.IsStable V) (hW : P.IsStable W) : P.IsStable (V ⊓ W) := fun m hm ↦
  (mem_range_rTensor_iff_contract _ _).mpr fun φ ↦
    ⟨(mem_range_rTensor_iff_contract _ _).mp (hV m hm.1) φ,
      (mem_range_rTensor_iff_contract _ _).mp (hW m hm.2) φ⟩

end Stable

variable {k H A B : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
  [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- A semi-invariant: an element whose coaction is itself tensor a unit. -/
def IsSemiInvariant (P : RightComodule k H A) (a : A) : Prop :=
  ∃ u : H, IsUnit u ∧ P.coact a = a ⊗ₜ u

/-- A total integral: an equivariant linear map from the Hopf algebra with value one at one. -/
def IsTotalIntegral (P : RightComodule k H A) (φ : H →ₗ[k] A) : Prop :=
  (RightComodule.self k H).IsEquivariant P φ ∧ φ 1 = 1

/-- Total integrals push forward along unital equivariant maps. -/
theorem IsTotalIntegral.map {P : RightComodule k H A} {Q : RightComodule k H B}
    {φ : H →ₗ[k] A} (hφ : P.IsTotalIntegral φ) {f : A →ₗ[k] B} (hf : P.IsEquivariant Q f)
    (h1 : f 1 = 1) : Q.IsTotalIntegral (f ∘ₗ φ) :=
  ⟨hf.comp hφ.1, by rw [LinearMap.comp_apply, hφ.2, h1]⟩

/-- Equivariance of an algebra map is an equality of algebra maps. -/
theorem isEquivariant_algHom_iff {P : RightComodule k H A} {Q : RightComodule k H B}
    (hP : P.IsAlgebraCoaction) (hQ : Q.IsAlgebraCoaction) (f : A →ₐ[k] B) :
    P.IsEquivariant Q f.toLinearMap ↔
      (Algebra.TensorProduct.map f (AlgHom.id k H)).comp hP.algHom = hQ.algHom.comp f := by
  constructor
  · exact fun h ↦ AlgHom.ext fun a ↦ h.apply a
  · exact fun h ↦ LinearMap.ext fun a ↦ AlgHom.congr_fun h a

namespace IsAlgebraCoaction

variable {P : RightComodule k H A} (hP : P.IsAlgebraCoaction)

include hP in
/-- A product of semi-invariants is semi-invariant. -/
theorem isSemiInvariant_mul {a b : A} (ha : P.IsSemiInvariant a) (hb : P.IsSemiInvariant b) :
    P.IsSemiInvariant (a * b) := by
  obtain ⟨u, hu, hau⟩ := ha
  obtain ⟨v, hv, hbv⟩ := hb
  exact ⟨u * v, hu.mul hv, by
    rw [hP.coact_mul, hau, hbv, Algebra.TensorProduct.tmul_mul_tmul]⟩

variable (A' : Type*) [CommRing A'] [Algebra A A'] [Algebra k A'] [IsScalarTower k A A']
  (q : A) [IsLocalization.Away q A'] (hq : P.IsSemiInvariant q)

/-- The coaction on a localisation at a semi-invariant. -/
def awayCoact : A' →ₐ[k] A' ⊗[k] H :=
  IsLocalization.Away.liftAlgHom q
    (f := (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A A') (AlgHom.id k H)).comp
      hP.algHom) <| by
    obtain ⟨u, hu, hau⟩ := hq
    rw [AlgHom.comp_apply, hP.algHom_apply, hau, Algebra.TensorProduct.map_tmul]
    simpa using ((IsLocalization.Away.algebraMap_isUnit (S := A') q).map
      (Algebra.TensorProduct.includeLeft : A' →ₐ[k] A' ⊗[k] H)).mul
      (hu.map (Algebra.TensorProduct.includeRight : H →ₐ[k] A' ⊗[k] H))

/-- The localised coaction on elements of the algebra. -/
theorem awayCoact_algebraMap (a : A) : hP.awayCoact A' q hq (algebraMap A A' a) =
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A A') (AlgHom.id k H) (P.coact a) := by
  rw [awayCoact, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  rfl

/-- The localised comodule algebra. -/
def away : RightComodule k H A' :=
  ofAlgHom (hP.awayCoact A' q hq)
    (by
      have : (Algebra.TensorProduct.assoc k k k A' H H).toAlgHom.comp
          ((Algebra.TensorProduct.map (hP.awayCoact A' q hq) (AlgHom.id k H)).comp
            (hP.awayCoact A' q hq)) =
          (Algebra.TensorProduct.map (AlgHom.id k A') (Bialgebra.comulAlgHom k H)).comp
            (hP.awayCoact A' q hq) := by
        apply IsLocalization.algHom_ext (Submonoid.powers q)
        refine AlgHom.ext fun a ↦ ?_
        simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
        rw [show (Algebra.algHom k A A') a = algebraMap A A' a from rfl, awayCoact_algebraMap]
        have h := congrArg (TensorProduct.map (IsScalarTower.toAlgHom k A A').toLinearMap
          (TensorProduct.map LinearMap.id LinearMap.id)) (P.assoc_rTensor_coact a)
        have h1 : ∀ z : A ⊗[k] H, Algebra.TensorProduct.assoc k k k A' H H
            (Algebra.TensorProduct.map (hP.awayCoact A' q hq) (AlgHom.id k H)
              (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A A') (AlgHom.id k H) z)) =
            TensorProduct.map (IsScalarTower.toAlgHom k A A').toLinearMap
              (TensorProduct.map LinearMap.id LinearMap.id)
              (TensorProduct.assoc k A H H (P.coact.rTensor H z)) := fun z ↦ by
          induction z using TensorProduct.induction_on with
          | zero => simp
          | tmul x c =>
            simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, LinearMap.rTensor_tmul]
            rw [IsScalarTower.toAlgHom_apply, awayCoact_algebraMap]
            induction P.coact x using TensorProduct.induction_on with
            | zero => simp
            | tmul y d => simp
            | add u v hu hv => simp only [map_add, add_tmul, hu, hv]
          | add u v hu hv => simp only [map_add, hu, hv]
        rw [h1, h]
        induction P.coact a using TensorProduct.induction_on with
        | zero => simp
        | tmul x c => simp
        | add u v hu hv => simp only [map_add, hu, hv]
      exact congrArg AlgHom.toLinearMap this)
    (by
      have : (Algebra.TensorProduct.rid k k A').toAlgHom.comp
          ((Algebra.TensorProduct.map (AlgHom.id k A') (Bialgebra.counitAlgHom k H)).comp
            (hP.awayCoact A' q hq)) = AlgHom.id k A' := by
        apply IsLocalization.algHom_ext (Submonoid.powers q)
        refine AlgHom.ext fun a ↦ ?_
        simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgHom.id_apply]
        rw [show (Algebra.algHom k A A') a = algebraMap A A' a from rfl, awayCoact_algebraMap]
        conv_rhs => rw [← P.rid_lTensor_counit_coact a]
        induction P.coact a using TensorProduct.induction_on with
        | zero => simp
        | tmul x c => simp [Algebra.smul_def, IsScalarTower.algebraMap_apply k A A']
        | add u v hu hv => simp only [map_add, hu, hv]
      exact congrArg AlgHom.toLinearMap this)

/-- The localised coaction is an algebra map. -/
theorem isAlgebraCoaction_away : (hP.away A' q hq).IsAlgebraCoaction :=
  isAlgebraCoaction_ofAlgHom _ _

/-- The localised coaction, on elements of the algebra. -/
theorem away_coact_algebraMap (a : A) : (hP.away A' q hq).coact (algebraMap A A' a) =
    (IsScalarTower.toAlgHom k A A').toLinearMap.rTensor H (P.coact a) :=
  hP.awayCoact_algebraMap A' q hq a

/-- The map to the localisation is equivariant. -/
theorem isEquivariant_algebraMap_away :
    P.IsEquivariant (hP.away A' q hq) (IsScalarTower.toAlgHom k A A').toLinearMap :=
  LinearMap.ext fun a ↦ (hP.away_coact_algebraMap A' q hq a).symm

/-- An algebra map out of the localisation is equivariant when it is so on the algebra. -/
theorem isEquivariant_away_of_comp {Q : RightComodule k H B} (hQ : Q.IsAlgebraCoaction)
    {f : A' →ₐ[k] B}
    (hf : P.IsEquivariant Q (f.comp (IsScalarTower.toAlgHom k A A')).toLinearMap) :
    (hP.away A' q hq).IsEquivariant Q f.toLinearMap := by
  rw [isEquivariant_algHom_iff (hP.isAlgebraCoaction_away A' q hq) hQ]
  apply IsLocalization.algHom_ext (Submonoid.powers q)
  refine AlgHom.ext fun a ↦ ?_
  simp only [AlgHom.comp_apply, algHom_apply]
  rw [show (Algebra.algHom k A A') a = algebraMap A A' a from rfl, away_coact_algebraMap]
  have h := hf.apply a
  rw [AlgHom.comp_toLinearMap, LinearMap.rTensor_comp_apply] at h
  exact h

end IsAlgebraCoaction

end RightComodule
