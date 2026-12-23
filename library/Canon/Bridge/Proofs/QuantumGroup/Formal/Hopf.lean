/-
The Hopf structure and the elements `K` of `U_√h` in the two parts of the library.
-/
import Canon.Bridge.Proofs.QuantumGroup.Formal.Equiv
import Canon.Lemmas.QuantumGroup.UhHopf
import Canon.QuantumGroup.UhCartan
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.AdjointLeg
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.Conjugation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.BraidedCrossing

/-!
# The Hopf structure of `U_√h` in the two parts of the library

The elements `K`, the coproduct, the antipode and the adjoint action of `U_√h` are those of the
other part of the library, read through the equivalences of completed powers.

## Main statements

* `Bridge.UhFormal.K_eq_ofFormal`, `Bridge.UhFormal.single_rootK`: the elements `K`.
* `Bridge.UhFormal.square_comul`: the coproduct.
* `Bridge.UhFormal.single_antipode`: the antipode.
* `Bridge.UhFormal.single_sandwich`, `Bridge.UhFormal.single_adjoint`: the adjoint action.
-/

noncomputable section

open PowerSeries Canon.FormalQuantumGroup
open scoped TensorProduct

namespace Bridge.UhFormal

open QuantumGroup (CartanDatum UhB UhSqrt)
open QuantumGroup.UhB (cartanArg preCartan preRootH sqrtHom)

variable {I : Type*} {k : Type*} [Field k] [CharZero k] [Algebra ℚ k] {C : CartanDatum I}

section Cartan

omit [CharZero k] in
/-- The exponential of `X ^ 2 h c` in series over an algebra. -/
theorem map_aeval_exp_subst_cartanArg {A : Type*} [Ring A] [Algebra k A] (h : A) (c : k) :
    PowerSeries.map (Polynomial.aeval h).toRingHom
        ((exp (Polynomial k)).subst
          (cartanArg k (X * sqrtHom (RingHom.id k) (PowerSeries.C c)))) =
      Canon.HAdic.squareParameter (k := k)
        (Canon.FormalQuantumGroup.expSeries (k := k) (c • h)) := by
  have e : (exp (Polynomial k)).subst
      (cartanArg k (X * sqrtHom (RingHom.id k) (PowerSeries.C c))) =
      Canon.HAdic.squareParameter (k := k)
        (Canon.FormalQuantumGroup.expSeries (k := k) (c • (Polynomial.X : Polynomial k))) := by
    rw [← exp_subst_cartanArg_C, squareParameter_eq_sqrtHom,
      ← QuantumGroup.UhB.sqrtHom_cartanArg, Polynomial.mapRingHom_id,
      QuantumGroup.UhB.sqrtHom_subst _ _ (QuantumGroup.UhB.constantCoeff_cartanArg k _)]
    simp
  rw [e]
  change PowerSeries.mapAlgHom (Polynomial.aeval h) _ = _
  rw [Canon.HAdic.mapAlgHom_squareParameter, mapAlgHom_expSeries_apply, map_smul,
    Polynomial.aeval_X]

omit [CharZero k] [Algebra ℚ k] in
/-- The reordering and the substitution `ℏ ↦ X ^ 2` commute. -/
theorem map_symbols_squareParameter (u : PowerSeries (Free I k)) :
    PowerSeries.map (symbols I k : Free I k →+* FreeAlgebra k (I ⊕ I ⊕ I))
        (Canon.HAdic.squareParameter (k := k) u) =
      Canon.HAdic.squareParameter (k := k) (PowerSeries.mapAlgHom (symbols I k) u) :=
  Canon.HAdic.mapAlgHom_squareParameter (symbols I k) u

/-- The element `K i` as an element of `U_ℏ`. -/
theorem K_eq_ofFormal (i : I) :
    ((QuantumGroup.UhB.K k C (UhSqrt.parameter k) i : (U k C)ˣ) : U k C) =
      ofFormal C (Canon.FormalQuantumGroup.mk C.toOther.a (scaling k C)
        (kSeries (scaling k C) i (freeH i))) := by
  rw [ofFormal_mk, seriesMk, RingHom.comp_apply, map_symbols_squareParameter, kSeries,
    mapAlgHom_expSeries_apply, map_smul, symbols_freeH, ← map_aeval_exp_subst_cartanArg,
    ← d_smul_parameter]
  rfl

variable [Fintype I]

omit [CharZero k] in
/-- The symbol of `H_γ` and the exponent of `K γ` of the other part of the library. -/
theorem half_smul_preRootH (γ : I →₀ ℤ) :
    algebraMap ℚ k (1 / 2) • preRootH k C γ =
      ∑ i, ((γ i : k) * (algebraMap ℚ k (1 / 2) * (C.d i : k))) •
        FreeAlgebra.ι k (Sum.inr (Sum.inr i)) := by
  rw [preRootH, Finsupp.sum_fintype _ _ (fun i => by simp), Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, eq_intCast, mul_left_comm]

/-- The element `K γ` as an element of `U_ℏ`. -/
theorem rootK_eq_ofFormal (γ : I →₀ ℤ) :
    ((QuantumGroup.UhB.rootK k C (UhSqrt.parameter k) γ : (U k C)ˣ) : U k C) =
      ofFormal C (Canon.FormalQuantumGroup.K C.toOther.a (scaling k C) γ) := by
  rw [Canon.FormalQuantumGroup.K, ofFormal_mk, seriesMk, RingHom.comp_apply,
    map_symbols_squareParameter, mapAlgHom_expSeries_apply, map_sum]
  simp only [map_smul, symbols_freeH, half, scaling_val, eq_intCast]
  rw [← half_smul_preRootH, ← map_aeval_exp_subst_cartanArg, ← parameter_eq]
  rfl

/-- The element `K γ` in the first completed power. -/
theorem single_rootK (γ : I →₀ ℤ) :
    single k C (QuantumGroup.UhB.rootK k C (UhSqrt.parameter k) γ : U k C) =
      rootLeg C.toOther.a (scaling k C) 0
        (Canon.FormalQuantumGroup.K C.toOther.a (scaling k C) γ) := by
  rw [rootK_eq_ofFormal, single_ofFormal]

end Cartan

/-- The element `K i` in a leg. -/
theorem legHom_K {n : ℕ} (l : Fin n) (i : I) :
    legHom C l (QuantumGroup.UhB.K k C (UhSqrt.parameter k) i : U k C) =
      rootLeg C.toOther.a (scaling k C) l (Canon.FormalQuantumGroup.mk C.toOther.a (scaling k C)
        (kSeries (scaling k C) i (freeH i))) := by
  rw [K_eq_ofFormal, legHom_ofFormal]

/-- The inverse of `K i` in a leg. -/
theorem legHom_K_inv {n : ℕ} (l : Fin n) (i : I) :
    legHom C l ((((QuantumGroup.UhB.K k C (UhSqrt.parameter k) i))⁻¹ : (U k C)ˣ) : U k C) =
      rootLeg C.toOther.a (scaling k C) l (Canon.FormalQuantumGroup.mk C.toOther.a (scaling k C)
        (kSeries (scaling k C) i (-freeH i))) := by
  rw [← mul_one (legHom C l _), ← map_one (rootLeg C.toOther.a (scaling k C) l),
    ← map_one (Canon.FormalQuantumGroup.mk C.toOther.a (scaling k C)),
    ← expSeries_mul_neg (k := k) (half (scaling k C) i • (freeH i : Free I k)), map_mul,
    map_mul,
    show Canon.FormalQuantumGroup.expSeries (k := k)
      (half (scaling k C) i • (freeH i : Free I k)) = kSeries (scaling k C) i (freeH i) from rfl,
    ← legHom_K, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul, kSeries, smul_neg]

section Standard

variable [Fintype I] [DecidableEq I] {w : List I}
  (h : IsStandardData C.toOther (scaling k C) w)

omit [Fintype I] [DecidableEq I] in
/-- The coproduct of `U_√h` is the one of the other part of the library. -/
theorem square_comul (x : U k C) :
    square k C (QuantumGroup.UhB.comul k C (UhSqrt.parameter k) x) =
      h.rootComul (single k C x) := by
  refine DFunLike.congr_fun (f := (square k C).toAlgHom.comp
      (QuantumGroup.UhB.comul k C (UhSqrt.parameter k)))
    (g := h.rootComul.comp (single k C).toAlgHom)
    (QuantumGroup.UhB.hom_ext (fun j => ?_) (fun j => ?_) fun j => ?_) x
  all_goals rw [AlgHom.comp_apply, AlgHom.comp_apply]
  all_goals change square k C _ = h.rootComul (single k C _)
  · rw [QuantumGroup.UhB.comul_E, map_add, square_tmul, square_tmul, map_one, mul_one,
      single_apply, legHom_E, legHom_K, legHom_E, legHom_E, E, h.rootComul_rootLeg,
      Canon.HAdic.extend_apply_C]
    simp [Canon.FormalQuantumGroup.comul, freeE, map_add, map_mul, ← rootLeg_mk]
  · rw [QuantumGroup.UhB.comul_F, map_add, square_tmul, square_tmul, map_one, one_mul,
      single_apply, legHom_F, legHom_K_inv, legHom_F, legHom_F, F, h.rootComul_rootLeg,
      Canon.HAdic.extend_apply_C]
    simp [Canon.FormalQuantumGroup.comul, freeF, map_add, map_mul, ← rootLeg_mk]
  · rw [QuantumGroup.UhB.comul_H, map_add, square_tmul, square_tmul, map_one, map_one, one_mul,
      mul_one, single_apply, legHom_H, legHom_H, legHom_H, H, h.rootComul_rootLeg,
      Canon.HAdic.extend_apply_C]
    simp [Canon.FormalQuantumGroup.comul, freeH, map_add, ← rootLeg_mk]

/-- The antipode of `U_√h` of the other part of the library, as a map to the opposite algebra. -/
def rootAntipodeOp : Power k C 1 →ₐ[k⟦X⟧] (Power k C 1)ᵐᵒᵖ :=
  AlgHom.ofLinearMap ((MulOpposite.opLinearEquiv k⟦X⟧).toLinearMap ∘ₗ rootAntipode h)
    (by simp [rootAntipode_one])
    fun x y => by simp [rootAntipode_mul]

/-- The antipode of `U_√h` is the one of the other part of the library. -/
theorem single_antipode (x : U k C) :
    single k C (QuantumGroup.UhB.antipode k C (UhSqrt.parameter k) x) =
      rootAntipode h (single k C x) := by
  refine MulOpposite.op_injective (DFunLike.congr_fun
    (f := (AlgHom.op (single k C).toAlgHom).comp
      (QuantumGroup.UhB.antipodeHom k C (UhSqrt.parameter k)))
    (g := (rootAntipodeOp h).comp (single k C).toAlgHom)
    (QuantumGroup.UhB.hom_ext (fun j => ?_) (fun j => ?_) fun j => ?_) x)
  all_goals refine MulOpposite.unop_injective ?_
  all_goals rw [AlgHom.comp_apply, AlgHom.comp_apply]
  all_goals change single k C (QuantumGroup.UhB.antipode k C (UhSqrt.parameter k) _) =
    rootAntipode h (single k C _)
  · rw [QuantumGroup.UhB.antipode_E, map_neg, map_mul, single_apply, single_apply,
      legHom_E, legHom_K_inv, rootAntipode_rootLeg, IsStandardData.antipode, antipodeHom_E,
      map_neg, map_mul]
  · rw [QuantumGroup.UhB.antipode_F, map_neg, map_mul, single_apply, single_apply,
      legHom_F, legHom_K, rootAntipode_rootLeg, IsStandardData.antipode, antipodeHom_F,
      map_neg, map_mul]
  · rw [QuantumGroup.UhB.antipode_H, map_neg, single_apply, legHom_H,
      rootAntipode_rootLeg, IsStandardData.antipode, antipodeHom_H, map_neg]

/-- The sandwich `a ⊗ b ↦ a y S(b)` of the other part of the library. -/
theorem single_sandwich (z : Hadic.completedTensor k (U k C) (U k C)) (y : U k C) :
    single k C (Hadic.completionLinearLift k
        (TensorProduct.lift ((LinearMap.mul k⟦X⟧ (U k C)).compl₁₂
          (LinearMap.mulRight k⟦X⟧ y)
          (QuantumGroup.UhB.antipode k C (UhSqrt.parameter k)))) z) =
      sandwichLeg h (0 : Fin 1) (square k C z) (single k C y) := by
  refine LinearMap.congr_fun (Hadic.completedTensor_linearMap_ext k
    (g₁ := (single k C).toLinearMap ∘ₗ Hadic.completionLinearLift k
      (TensorProduct.lift ((LinearMap.mul k⟦X⟧ (U k C)).compl₁₂
        (LinearMap.mulRight k⟦X⟧ y)
        (QuantumGroup.UhB.antipode k C (UhSqrt.parameter k)))))
    (g₂ := ((sandwichLeg h (0 : Fin 1)).toLinearMap.flip (single k C y)) ∘ₗ
      (square k C).toLinearMap) fun a b => ?_) z
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, LinearMap.flip_apply,
    AlgHom.toLinearMap_apply, square_tmul]
  rw [← placeLeg_single, ← placeLeg_single, sandwichLeg_pair, rootPlace_singleLeg_zero,
    rootPlace_singleLeg_zero, Hadic.completionLinearLift_lift_tmul, ← single_antipode,
    ← map_mul,
    ← map_mul]
  simp [mul_assoc]

/-- The adjoint action of `U_√h` is the one of the other part of the library. -/
theorem single_adjoint (x y : U k C) :
    single k C (Hadic.adjoint k (QuantumGroup.UhB.comul k C (UhSqrt.parameter k))
        (QuantumGroup.UhB.antipode k C (UhSqrt.parameter k)) x y) =
      sandwichLeg h (0 : Fin 1) (h.rootComul (single k C x)) (single k C y) := by
  rw [Hadic.adjoint, single_sandwich h, square_comul h]

end Standard

end Bridge.UhFormal
