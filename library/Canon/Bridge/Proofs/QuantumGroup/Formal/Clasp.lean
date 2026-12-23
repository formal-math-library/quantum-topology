/-
The clasp element of `U_√h` and its presentation by two bases of the core subalgebra.
-/
import Canon.Bridge.Proofs.QuantumGroup.Formal.Core
import Canon.Bridge.Proofs.QuantumGroup.Formal.RMatrix
import Canon.Lemmas.Hadic.TopologicalBasis
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.RootComulFirst
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.ClaspExpansion
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.ClaspForm
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RibbonExpansion

/-!
# The clasp presentation of the core subalgebra `X_h`

The clasp element of `U_√h` is the sum of the tensors of the rescaled monomials with their dual
family, and both families are topological bases of the core subalgebra which tend to zero.

## Main definitions

* `Bridge.UhFormal.claspElt`: the dual family in the core subalgebra.

## Main statements

* `Bridge.UhFormal.exists_claspForm_dual`: forms dual to the dual family, up to powers of `√h`.
* `Bridge.UhFormal.isClaspPresentation`: the presentation of the clasp element.
-/

noncomputable section

open PowerSeries Canon.FormalQuantumGroup
open scoped TensorProduct

namespace Bridge.UhFormal

open QuantumGroup (CartanDatum UhB UhSqrt)

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {C : CartanDatum I} {w : List I} (h : IsStandardData C.toOther (scaling k C) w)
include h

/-- A member of the dual family, in the core subalgebra. -/
def claspElt (J : PBWIndex w) : coreSubalgebra h :=
  ⟨(single k C).symm (claspDual C.toOther (scaling k C) w h J), by
    rw [mem_coreSubalgebra, AlgEquiv.apply_symm_apply]
    exact claspDual_mem_coreTensorPower J⟩

/-- The image of a member of the dual family in the first power. -/
theorem single_claspElt (J : PBWIndex w) :
    single k C (claspElt h J : U k C) = claspDual C.toOther (scaling k C) w h J :=
  (single k C).apply_symm_apply _

omit [DecidableEq I] h in
/-- The scalar of a member of the dual family is invertible. -/
theorem isUnit_squareParameter_claspUnit (J : PBWIndex w) :
    IsUnit (Canon.HAdic.squareParameter (k := k) (claspUnit C.toOther (scaling k C) w J)) :=
  isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 (by
    rw [← coeff_zero_eq_constantCoeff_apply, Canon.HAdic.coeff_squareParameter]
    simpa using constantCoeff_claspUnit_ne_zero (D := C.toOther) (d := scaling k C) J))

/-- Linear forms dual to the dual family, up to powers of `√h`. -/
theorem exists_claspForm_dual [DecidableEq (PBWIndex w)] :
    ∃ φ : PBWIndex w → U k C →ₗ[k⟦X⟧] k⟦X⟧,
      ∀ i j, φ i (claspElt h j : U k C) = if i = j then X ^ i.degree else 0 := by
  choose Φ hΦ using exists_claspCoordinate (h := h) (isTopologicalBasis_pbw h) h.isUnit_det
  choose u hu using fun J => (isUnit_squareParameter_claspUnit (C := C) (k := k) J).exists_left_inv
  refine ⟨fun i => u i • (Φ i ∘ₗ (single k C).toLinearMap), fun i j => ?_⟩
  rw [LinearMap.smul_apply, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, single_claspElt,
    hΦ, smul_eq_mul]
  by_cases hij : i = j
  · rw [if_pos hij, if_pos hij.symm, ← mul_assoc, hu, one_mul]
  · rw [if_neg hij, if_neg (Ne.symm hij), mul_zero]

/-- The rescaled monomials are finite combinations of the dual family. -/
theorem coreElt_mem_span (J : PBWIndex w) :
    coreElt h J ∈ Submodule.span k⟦X⟧ (Set.range (claspElt h)) := by
  have e : pbwMonomial C.toOther (scaling k C) w J.1 J.2.1 J.2.2 =
      pbwMonomial C.toOther (scaling k C) w J.1 0 0 *
        Canon.FormalQuantumGroup.cartanMonomial C.toOther.a (scaling k C) J.2.1 *
        pbwMonomial C.toOther (scaling k C) w 0 0 J.2.2 := by
    simp [pbwMonomial, mul_assoc]
  have hm : single k C (coreGen C J) ∈ Submodule.span k⟦X⟧
      (Set.range (claspDual C.toOther (scaling k C) w h)) := by
    rw [coreGen, map_smul, single_ofFormal, e]
    exact X_pow_smul_mem_span (cartanMonomial_mem_degreeSpan h.isUnit_det J.2.1)
      (show _ ≤ _ by simp only [PBWIndex.degree]; omega)
  have hrange : Set.range (claspDual C.toOther (scaling k C) w h) =
      ((single k C).toLinearMap ∘ₗ (coreSubalgebra h).val.toLinearMap) ''
        Set.range (claspElt h) := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun J => (single_claspElt h J).symm)
  rw [hrange, Submodule.span_image] at hm
  obtain ⟨z, hz, hzJ⟩ := hm
  rwa [show coreElt h J = z from Subtype.ext ((single k C).injective hzJ.symm)]

/-- The dual family is a topological basis of the core subalgebra. -/
theorem isTopologicalBasis_claspElt : Hadic.IsTopologicalBasis k (claspElt h) := by
  classical
  have hb := isTopologicalBasis_coreElt h
  refine Hadic.isTopologicalBasis_of_span_of_eq_zero _ hb.isAdicComplete (fun x => ?_)
    fun a _ ha => ?_
  · obtain ⟨F, hF⟩ := hb.hasSum_coord x 1
    obtain ⟨y, hy⟩ := hF F subset_rfl
    have hmem : ∑ J ∈ F, hb.coord x J • coreElt h J ∈
        Submodule.span k⟦X⟧ (Set.range (claspElt h)) :=
      Submodule.sum_mem _ fun J _ => Submodule.smul_mem _ _ (coreElt_mem_span h J)
    obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hmem
    refine ⟨a.mapRange (constantCoeff (R := k)) (map_zero _),
      y + ∑ J ∈ a.support, PowerSeries.mk (fun p => coeff (p + 1) (a J)) • claspElt h J, ?_⟩
    rw [Finsupp.sum_mapRange_index (fun _ => by simp), Finsupp.sum, smul_add, Finset.smul_sum,
      ← pow_one (X : k⟦X⟧), ← hy, add_comm (x - _), ← add_assoc, ← Finset.sum_add_distrib, ← ha,
      Finsupp.sum]
    simp only [pow_one, smul_smul, ← add_smul]
    rw [Finset.sum_congr rfl fun J _ => by
      rw [add_comm (PowerSeries.C _), ← PowerSeries.eq_X_mul_shift_add_const (a J)]]
    abel
  · obtain ⟨φ, hφ⟩ := exists_claspForm_dual h
    funext i
    have h1 := (ha.map k (coreSubalgebra h).val.toLinearMap).map k (φ i)
    have h2 := Hadic.hasSum_of_eq_zero k
      (x := fun j => φ i ((coreSubalgebra h).val.toLinearMap (a j • claspElt h j))) {i}
      fun j hj => by
        rw [map_smul, map_smul, AlgHom.toLinearMap_apply, Subalgebra.coe_val, hφ,
          if_neg (Ne.symm (by simpa using hj)), smul_zero]
    have h3 := h1.unique k h2
    rw [Finset.sum_singleton, map_smul, map_smul, map_zero, AlgHom.toLinearMap_apply,
      Subalgebra.coe_val, hφ, if_pos rfl, smul_eq_mul, map_zero] at h3
    exact (mul_eq_zero.1 h3.symm).resolve_right (pow_ne_zero _ X_ne_zero)

omit [DecidableEq I] [CharZero k] h in
/-- Families divisible by the powers of the degrees tend to zero. -/
theorem isZeroConvergent_of_degree {x : PBWIndex w → U k C}
    (hx : ∀ J, ∃ y, x J = (X : k⟦X⟧) ^ J.degree • y) : Hadic.IsZeroConvergent k x :=
  fun N => (finite_degree_lt_one N).subset fun J hJ => by
    by_contra hlt
    rw [Set.mem_ofPred_eq, not_lt] at hlt
    obtain ⟨y, hy⟩ := hx J
    exact hJ ⟨(X : k⟦X⟧) ^ (J.degree - N) • y, by
      rw [smul_smul, ← pow_add, Nat.add_sub_cancel' hlt, hy]⟩

omit [Fintype I] [DecidableEq I] h in
/-- The exchange of the factors of the completed square. -/
theorem square_completedTensorComm (z : Hadic.completedTensor k (U k C) (U k C)) :
    square k C (Hadic.completedTensorComm k (U k C) (U k C) z) =
      rootPlace C.toOther.a (scaling k C) (pairLeg (show (1 : Fin 2) ≠ 0 by decide))
        (square k C z) := by
  refine LinearMap.congr_fun (Hadic.completedTensor_linearMap_ext k
    (g₁ := (square k C).toLinearMap ∘ₗ
      (Hadic.completedTensorComm k (U k C) (U k C)).toLinearMap)
    (g₂ := (rootPlace C.toOther.a (scaling k C)
      (pairLeg (show (1 : Fin 2) ≠ 0 by decide))).toLinearMap ∘ₗ (square k C).toLinearMap)
    fun a b => ?_) z
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgHom.toLinearMap_apply,
    Hadic.completedTensorComm_tmul, square_tmul, map_mul, rootPlace_legHom, pairLeg_zero,
    pairLeg_one]
  exact (commute_legHom (C := C) (show (0 : Fin 2) ≠ 1 by decide) b a).eq

/-- The antipode in the first factor of the completed square. -/
theorem square_antipode_first (z : Hadic.completedTensor k (U k C) (U k C)) :
    square k C (Hadic.completionLinearMap k (TensorProduct.map
        (QuantumGroup.UhB.antipode k C (UhSqrt.parameter k)) LinearMap.id) z) =
      rootAntipodeFirst h (square k C z) := by
  refine LinearMap.congr_fun (Hadic.completedTensor_linearMap_ext k
    (g₁ := (square k C).toLinearMap ∘ₗ Hadic.completionLinearMap k (TensorProduct.map
      (QuantumGroup.UhB.antipode k C (UhSqrt.parameter k)) LinearMap.id))
    (g₂ := rootAntipodeFirst h ∘ₗ (square k C).toLinearMap) fun a b => ?_) z
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
    Hadic.completionLinearMap_map_tmul, square_tmul, LinearMap.id_apply]
  rw [← placeLeg_single, ← placeLeg_single, ← placeLeg_single (0 : Fin 2) a,
    rootAntipodeFirst_pair, single_antipode h]

/-- The clasp element. -/
theorem square_claspElement (hC : C.IsFiniteType) :
    square k C (Hadic.claspElement k (QuantumGroup.UhB.antipode k C (UhSqrt.parameter k))
        (QuantumGroup.UhB.rMatrixOp k C (UhSqrt.parameter k) hC w)) =
      tensorToRoot C.toOther.a (scaling k C) 2 h.claspElement := by
  rw [Hadic.claspElement, square_antipode_first h, map_mul, square_completedTensorComm,
    square_rMatrixOp hC h, coe_rootRMatrix, rootPlace_pairLeg_one_zero_rootMk, ← map_mul,
    ← map_mul, IsStandardData.claspElement, tensorToRoot_tensorMk, rootAntipodeFirst,
    LinearMap.flip_apply, AlgHom.toLinearMap_apply, IsStandardData.antipodeLeft_rootMk]

/-- The rescaled monomials and their dual family present the clasp element. -/
theorem isClaspPresentation (hC : C.IsFiniteType) :
    Hadic.IsClaspPresentation k (QuantumGroup.UhB.antipode k C (UhSqrt.parameter k))
      (QuantumGroup.UhB.rMatrixOp k C (UhSqrt.parameter k) hC w) (coreSubalgebra h)
      (coreElt h) (claspElt h) where
  hasSum := by
    have hterm : ∀ J : PBWIndex w,
        square k C (Hadic.tmul k (coreElt h J : U k C) (claspElt h J : U k C)) =
          tensorToRoot C.toOther.a (scaling k C) 2
            ((claspUnit C.toOther (scaling k C) w J * X ^ J.degree) •
              (tensorLeg C.toOther.a (scaling k C) 0
                  (pbwMonomial C.toOther (scaling k C) w J.1 J.2.1 J.2.2) *
                tensorLeg C.toOther.a (scaling k C) 1
                  (IsStandardData.dualMonomial C.toOther (scaling k C) w J))) := fun J => by
      rw [tensorToRoot_smul, map_mul (tensorToRoot _ _ _), tensorToRoot_tensorLeg,
        tensorToRoot_tensorLeg, map_mul, Canon.HAdic.squareParameter_X_pow, two_mul, pow_add,
        square_tmul, ← placeLeg_single (1 : Fin 2), single_claspElt, claspDual]
      simp only [coreElt, coreGen, map_smul, legHom_ofFormal, rootPlace_rootLeg,
        smul_mul_assoc, mul_smul_comm, smul_smul, IsStandardData.dualMonomial]
      congr 1
      ring
    have e : Hadic.HasSum k
        (fun J => square k C (Hadic.tmul k (coreElt h J : U k C) (claspElt h J : U k C)))
        (square k C (Hadic.claspElement k (QuantumGroup.UhB.antipode k C (UhSqrt.parameter k))
          (QuantumGroup.UhB.rMatrixOp k C (UhSqrt.parameter k) hC w))) := fun N => by
      simp only [hterm, square_claspElement h hC]
      obtain ⟨s, hs⟩ := h.hasAdicSum_claspElement N
      refine ⟨s, fun s' hs' => ?_⟩
      obtain ⟨y, hy⟩ := hs s' hs'
      refine ⟨(X : k⟦X⟧) ^ N • tensorToRoot C.toOther.a (scaling k C) 2 y, ?_⟩
      rw [← map_sum, ← map_sub, hy, tensorToRoot_smul, Canon.HAdic.squareParameter_X_pow,
        two_mul, pow_add, smul_smul]
    simpa using e.map k (square k C).symm.toLinearMap
  isTopologicalBasis_left := isTopologicalBasis_coreElt h
  isTopologicalBasis_right := isTopologicalBasis_claspElt h
  isZeroConvergent_left := isZeroConvergent_of_degree fun _ => ⟨_, rfl⟩
  isZeroConvergent_right := isZeroConvergent_of_degree fun J =>
    ⟨(single k C).symm ((Canon.HAdic.squareParameter (k := k)
        (claspUnit C.toOther (scaling k C) w J)) •
      rootLeg C.toOther.a (scaling k C) 0 (pbwMonomial C.toOther (scaling k C) w J.2.2 0 0 *
        fundamentalMonomial C.toOther (scaling k C) J.2.1 *
        pbwMonomial C.toOther (scaling k C) w 0 0 J.1)), by
      refine (single k C).injective ?_
      rw [single_claspElt, map_smul, AlgEquiv.apply_symm_apply, claspDual, smul_smul, mul_comm]⟩

end Bridge.UhFormal
