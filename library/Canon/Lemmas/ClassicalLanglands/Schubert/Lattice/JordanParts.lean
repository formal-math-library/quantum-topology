/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.SemisimpleConjugate
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.FieldExtension
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.TangentMatrix

/-!
# Jordan parts of tangent vectors over a large field

Every tangent vector of a connected reductive group at the unit, with values in an algebraically
closed field over the ground field, is conjugate to the sum of a vector of the torus and of a
nilpotent one that commutes with it.

## Main definitions

* `HopfAlgebra.WeightRep.extension`: a representation after an extension of the field.
* `HopfAlgebra.tangentDerivation`: tangent vectors as point derivations over the larger field.

## Main results

* `HopfAlgebra.exists_tangentAdjoint_eq_add`: the conjugation.
-/

noncomputable section

open Matrix Module TensorProduct WithConv

universe u

/-- A matrix commutes with a diagonal one if it does not join different entries. -/
theorem Matrix.commute_diagonal_iff {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    [IsDomain R] {N : Matrix m m R} {d : m → R} :
    Commute N (diagonal d) ↔ ∀ i j, d i ≠ d j → N i j = 0 := by
  refine ⟨fun h i j hij ↦ ?_, fun h ↦ Matrix.ext fun i j ↦ ?_⟩
  · have h1 := congrFun (congrFun h i) j
    rw [mul_diagonal, diagonal_mul, mul_comm, ← sub_eq_zero, ← sub_mul, mul_eq_zero] at h1
    exact h1.resolve_left fun h0 ↦ hij (sub_eq_zero.1 h0).symm
  · rw [mul_diagonal, diagonal_mul]
    by_cases hij : d i = d j
    · rw [hij, mul_comm]
    · rw [h i j hij, zero_mul, mul_zero]

namespace HopfAlgebra

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

namespace WeightRep

attribute [local instance 100] LieRing.ofAssociativeRing

variable {X : Type*} [AddCommGroup X] {T : H →ₐc[k] AddMonoidAlgebra k X} {n : ℕ}
  (V : WeightRep T n)

/-- A point derivation acts on the representation by its matrix. -/
theorem lieAction_ofMatrix (ξ : PointDerivation k H) :
    (FDComod.ofMatrix V.c V.isComatrix).toRightComodule.lieAction ξ =
      toLinAlgEquiv' (V.formMat (toConv (PointDerivation.toForm k H ξ))) := by
  refine (Pi.basisFun k (Fin n)).ext fun j ↦ ?_
  have h : (FDComod.ofMatrix V.c V.isComatrix).toRightComodule.coact (Pi.single j (1 : k)) = _ :=
    FDComod.ofMatrix_coact_single V.c V.isComatrix j
  rw [RightComodule.lieAction_apply, RightComodule.convAction_apply, Pi.basisFun_apply, h]
  ext i
  simp [Pi.single_apply, mulVec_single, formMat_apply]

/-- The matrix of a conjugate point derivation. -/
theorem formMat_adjoint (g : Points k H k) (ξ : PointDerivation k H) :
    V.formMat (toConv (PointDerivation.toForm k H (PointDerivation.adjoint g.toAlgHom ξ))) =
      V.mat g * V.formMat (toConv (PointDerivation.toForm k H ξ)) * V.mat g⁻¹ := by
  rw [PointDerivation.toConv_toForm_adjoint, formMat_mul, formMat_mul]
  exact congrArg₂ _ rfl (Matrix.ext fun i j ↦ (V.mat_inv_apply g i j).symm)

/-- **The Jordan decomposition in matrices:** the matrix of a point derivation differs from that of
its semisimple part by a nilpotent matrix that commutes with it. -/
theorem isNilpotent_formMat_sub_semisimplePart [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H]
    (ξ : PointDerivation k H) :
    IsNilpotent (V.formMat (toConv (PointDerivation.toForm k H ξ)) -
        V.formMat (toConv (PointDerivation.toForm k H ξ.semisimplePart))) ∧
      Commute (V.formMat (toConv (PointDerivation.toForm k H ξ)))
        (V.formMat (toConv (PointDerivation.toForm k H ξ.semisimplePart))) := by
  let P := (FDComod.ofMatrix V.c V.isComatrix).toRightComodule
  have hf := P.iSup_maxGenEigenspace_lieAction ξ
  have h := P.lieAction_semisimplePart ξ
  have h1 := Module.End.isNilpotent_sub_semisimplePart_of_finite _ hf
  have h2 := Module.End.semisimplePart_intertwine hf hf (P.lieAction ξ) fun _ ↦ rfl
  rw [← h, lieAction_ofMatrix, lieAction_ofMatrix, ← map_sub] at h1
  refine ⟨(IsNilpotent.map_iff (toLinAlgEquiv' (R := k)).injective).1 h1,
    (toLinAlgEquiv' (R := k)).injective (LinearMap.ext fun v ↦ ?_)⟩
  have h3 := h2 v
  rw [← h, lieAction_ofMatrix, lieAction_ofMatrix] at h3
  rw [map_mul, map_mul]
  exact h3

variable (K : Type u) [Field K] [Algebra k K]

/-- A representation with a weight basis after an extension of the field. -/
def extension : WeightRep (extensionTorus K T) n where
  c i j := 1 ⊗ₜ V.c i j
  χ := V.χ
  isComatrix := by
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · rw [TensorProduct.comul_tmul, V.isComatrix.1, CommSemiring.comul_apply, tmul_sum, map_sum]
      rfl
    · rw [TensorProduct.counit_tmul, V.isComatrix.2]
      split_ifs <;> simp
  adjoin_eq_top := by
    refine Algebra.eq_top_iff.2 fun x ↦ ?_
    induction x using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem hx hy
    | tmul a x =>
      rw [← mul_one a, ← smul_eq_mul, ← smul_tmul']
      refine Subalgebra.smul_mem _ ?_ a
      have hx : x ∈ Algebra.adjoin k _ := V.adjoin_eq_top ▸ Algebra.mem_top
      induction hx using Algebra.adjoin_induction with
      | mem x hx =>
        refine Algebra.subset_adjoin ?_
        rcases hx with ⟨p, rfl⟩ | ⟨p, rfl⟩
        · exact Or.inl ⟨p, rfl⟩
        · exact Or.inr ⟨p, by simp⟩
      | algebraMap r =>
        rw [Algebra.algebraMap_eq_smul_one, ← smul_tmul, Algebra.smul_def, mul_one]
        exact Subalgebra.algebraMap_mem _ (algebraMap k K r)
      | add x y _ _ hx hy => rw [tmul_add]; exact add_mem hx hy
      | mul x y _ _ hx hy =>
        have h : (1 : K) ⊗ₜ[k] (x * y) = (1 ⊗ₜ x) * (1 ⊗ₜ y) := by simp
        exact h ▸ mul_mem hx hy
  torus_c i j := by
    rw [extensionTorus_tmul, V.torus_c, one_smul]
    split_ifs
    · exact coefficientsHom_single K _
    · exact map_zero _

end WeightRep

variable (K : Type u) [Field K] [Algebra k K]

/-- A tangent vector over an extension of the field as a point derivation of the extended group. -/
def tangentDerivation (v : tangentSpace k H K) : PointDerivation K (K ⊗[k] H) :=
  .mk (LinearMap.liftBaseChange K (v : H →ₗ[k] K)) fun a b ↦ by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, map_add]; ring
    | tmul c x =>
      induction b using TensorProduct.induction_on with
      | zero => simp
      | add y z hy hz => rw [mul_add, map_add, hy, hz, map_add, map_add]; ring
      | tmul d y =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.liftBaseChange_tmul,
          LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul, v.2 x y]
        simp [counit_tmul, Algebra.smul_def]
        ring

/-- The matrix of a tangent vector is that of its point derivation. -/
theorem WeightRep.formMat_tangentDerivation {X : Type*} [AddCommGroup X]
    {T : H →ₐc[k] AddMonoidAlgebra k X} {n : ℕ} (V : WeightRep T n) (v : tangentSpace k H K) :
    (V.extension K).formMat (toConv (PointDerivation.toForm K _ (tangentDerivation K v))) =
      V.tangentMat v := by
  ext i j
  simp [formMat_apply, tangentDerivation, extension, tangentMat_apply]

variable {K} {ι : Type*} {X : Type u} {Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {D : CellDatum k H ι X Y} {n : ℕ} (V : WeightRep D.torus n) [CharZero k] [Finite ι]
  [Module.Finite ℤ X]

include V in
/-- The Lie algebra of the torus is its own centraliser. -/
theorem WeightRep.mem_range_torusLieHom {ξ : PointDerivation k H}
    (hξ : ∀ l : X →+ k, ⁅torusLie D.torus l, ξ⁆ = 0) :
    ξ ∈ LinearMap.range (torusLieHom D.torus) := by
  have := Fintype.ofFinite ι
  have := IsReflexive.of_isPerfPair D.P.toLinearMap
  have hfree : Module.Free ℤ X := inferInstance
  let u : tangentSpace k H k := ⟨PointDerivation.toForm k H ξ, PointDerivation.toForm_mul ξ⟩
  obtain ⟨s, a, hu⟩ := exists_eq_torusTangent_add_sum (D := D) u
  have hF : V.formMat (toConv (PointDerivation.toForm k H ξ)) = V.tangentMat u := rfl
  have h0 : V.tangentMat (∑ i, a i • (D.isRootHom i).rootTangent k) = 0 := by
    ext p q
    by_cases hpq : V.χ p = V.χ q
    · rw [map_sum, Matrix.sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_smul, Matrix.smul_apply]
      by_contra h
      refine D.P.ne_zero i ?_
      rw [← V.sub_eq_root_of_tangentMat_ne_zero fun h1 ↦ h (by rw [h1, smul_zero]), hpq, sub_self]
    · obtain ⟨l, hl⟩ := FDComod.exists_apply_ne (k := k) hpq
      have h := V.formMat_lie (torusLie D.torus l) ξ
      rw [hξ, map_zero, toConv_zero, map_zero, formMat_torusLie, hF] at h
      have h1 := commute_diagonal_iff.1 (sub_eq_zero.1 h.symm).symm p q hl
      rwa [hu, map_add, Matrix.add_apply, V.tangentMat_torusTangent,
        diagonal_apply_ne _ (fun h ↦ hpq (by rw [h])), zero_add] at h1
  refine ⟨s, V.ext_formMat ?_⟩
  rw [torusLieHom_apply, formMat_torusLie, hF, hu, map_add, h0, add_zero, tangentMat_torusTangent]

variable [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

/-- **Semisimple parts over a large field.** Every tangent vector over an algebraically closed
field `K` over `k` is conjugate to the sum of a vector `s` of the torus and a nilpotent one that
commutes with it. -/
theorem exists_tangentAdjoint_eq_add [IsAlgClosed K] (hG : IsReductive k H)
    (hD : Function.Surjective D.torus) (v : tangentSpace k H K) :
    ∃ (g : Points k H K) (s : X →+ K) (N : Matrix (Fin n) (Fin n) K),
      V.tangentMat (tangentAdjoint g v) = diagonal (fun i ↦ s (V.χ i)) + N ∧ IsNilpotent N ∧
        ∀ i j, s (V.χ i) ≠ s (V.χ j) → N i j = 0 := by
  have := charZero_of_injective_algebraMap (algebraMap k K).injective
  have := CurveTorsor.connectedSpace_tensorProduct k H K
  have := IsReflexive.of_isPerfPair D.P.toLinearMap
  have hfree : Module.Free ℤ X := inferInstance
  obtain ⟨ι', _, R, -, _, ⟨F⟩⟩ := hG.exists_rootDecomposition hD fun _ ↦ V.mem_range_torusLieHom
  obtain ⟨g, s, hs⟩ := (F.extension K).exists_adjoint_semisimplePart_mem (hG.extension K)
    (tangentDerivation K v)
  let W := V.extension K
  let p : Points K (K ⊗[k] H) K := .ofAlgHom K _ g.ofConv
  obtain ⟨hN, hc⟩ := W.isNilpotent_formMat_sub_semisimplePart (tangentDerivation K v)
  rw [V.formMat_tangentDerivation K] at hN hc
  let φ := MulSemiringAction.toRingHom (ConjAct (Matrix (Fin n) (Fin n) K)ˣ)
    (Matrix (Fin n) (Fin n) K)
    (ConjAct.toConjAct ⟨W.mat p, W.mat p⁻¹, W.mat_mul_inv p, W.mat_inv_mul p⟩)
  have h : φ (W.formMat (toConv (PointDerivation.toForm K _
      (tangentDerivation K v).semisimplePart))) = diagonal fun i ↦ s (V.χ i) :=
    (W.formMat_adjoint p _).symm.trans ((congrArg (fun ξ ↦ W.formMat (toConv
      (PointDerivation.toForm K _ ξ))) hs.symm).trans (W.formMat_torusLie s))
  refine ⟨extensionPoints H K K p, s, _, ?_, hN.map φ,
    fun i j ↦ commute_diagonal_iff.1 (h ▸ (hc.sub_left (.refl _)).map φ) i j⟩
  rw [V.tangentMat_tangentAdjoint, map_sub, h, add_sub_cancel]
  rfl

end HopfAlgebra
