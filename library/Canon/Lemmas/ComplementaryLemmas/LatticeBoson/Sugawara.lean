import Canon.Lemmas.ComplementaryLemmas.LatticeBoson.Currents
import Canon.Lemmas.ConformalBlock.Sugawara.DualBasis
import Canon.Lemmas.LieSuper.SlTrace.Simple

/-!
# The Sugawara tensor of `sl₂` at level one

The conformal vector of the lattice `√2 ℤ` is the normally ordered Casimir element of the currents
of `sl₂`, divided by twice the sum of the level and the dual Coxeter number.
-/

open MvPolynomial VertexOperator VertexOperator.Local BosonFock
open LieAlgebra LieAlgebra.SpecialLinear LieAlgebra.Sl2Chevalley

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ComplementaryLemmas.LatticeBoson

section Sum

variable {V : Type*} [AddCommGroup V]

/-- A finite sum over the integers is the sum of its negative and its nonnegative part. -/
theorem finsum_int_eq {F G : ℤ → V} {K : ℤ} (hF : ∀ m < -K, F m = 0) (hG : ∀ m > K, G m = 0) :
    ∑ᶠ m : ℤ, (if m < 0 then F m else G m) = ∑ᶠ j : ℕ, F (-1 - j) + ∑ᶠ j : ℕ, G j := by
  have hfin : (Function.support fun m : ℤ => if m < 0 then F m else G m).Finite :=
    (Set.finite_Icc (-K) K).subset fun m hm => by
      by_contra h
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
      refine hm ?_
      dsimp only
      split_ifs
      · exact hF m (by omega)
      · exact hG m (by omega)
  have h1 : Set.range (fun j : ℕ => -1 - (j : ℤ)) = Set.Iio 0 := by
    ext m
    exact ⟨by rintro ⟨j, rfl⟩; simp; omega, fun h => ⟨(-1 - m).toNat, by simp at h ⊢; omega⟩⟩
  have h2 : Set.range (fun j : ℕ => (j : ℤ)) = Set.Ici 0 := by
    ext m
    exact ⟨by rintro ⟨j, rfl⟩; simp, fun h => ⟨m.toNat, by simp at h ⊢; omega⟩⟩
  rw [← finsum_mem_univ, ← Set.Iio_union_Ici (a := (0 : ℤ)), finsum_mem_union'
    (Set.Iio_disjoint_Ici le_rfl) (hfin.inter_of_right _) (hfin.inter_of_right _), ← h1, ← h2,
    finsum_mem_range (fun i j h => by simpa using h), finsum_mem_range Nat.cast_injective]
  exact congrArg₂ _ (finsum_congr fun j => if_pos (by omega))
    (finsum_congr fun j => if_neg (by omega))

variable {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]

/-- The normally ordered product as a sum over the integers. -/
theorem ncoeff_product_eq_finsum (A B : VertexOperator R W) (n : ℤ) (v : W) :
    ncoeff (product A B (-1)) (n + 1) v = ∑ᶠ m : ℤ,
      if m < 0 then ncoeff A m (ncoeff B (n - m) v) else ncoeff B (n - m) (ncoeff A m v) := by
  obtain ⟨K, hK⟩ := exists_ncoeff_eq_zero B v
  obtain ⟨L, hL⟩ := exists_ncoeff_eq_zero A v
  rw [finsum_int_eq (K := max (K - n) L) (fun m hm => by rw [hK _ (by omega), map_zero])
    fun m hm => by rw [hL _ (by omega), map_zero], ncoeff_product_neg_one]
  congr 1
  · exact finsum_congr fun j => by rw [show n - (-1 - j) = n + 1 + j by ring]
  · exact finsum_congr fun j => by rw [add_sub_cancel_right]

end Sum

/-- The form of the Sugawara tensor of `sl₂` at level one. -/
theorem traceForm_add_killingForm :
    traceForm ℂ + (2 : ℂ)⁻¹ • killingForm ℂ (sl (Fin 2) ℂ) = (3 : ℂ) • traceForm ℂ := by
  refine LinearMap.ext₂ fun x y => ?_
  rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    SlTrace.killingForm_sl, LinearMap.smul_apply, LinearMap.smul_apply]
  change traceForm ℂ x y + (2 : ℂ)⁻¹ • (2 * ((2 : ℕ) : ℂ) * traceForm ℂ x y) = _
  rw [smul_eq_mul, smul_eq_mul]
  push_cast
  ring

theorem creation_two (q : ℂ) :
    creation q 2 = (2⁻¹ * q ^ 2 : ℂ) • (X 0 * X 0) + (2⁻¹ * q) • X 1 := by
  have h := creation_succ q 1
  rw [Nat.cast_one, one_add_one_eq_two, Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_self,
    Nat.sub_zero, creation_zero, creation_one] at h
  rw [← inv_smul_smul₀ (two_ne_zero' ℂ) (creation q 2), h, mul_one, mul_smul_comm]
  module

/-- The normally ordered Casimir element of the currents. -/
theorem casimir_current : (2 : ℂ)⁻¹ • ncoeff (action 1 0 (current (h ℂ))) (-1) (current (h ℂ)) +
    ncoeff (action 1 0 (current (e ℂ))) (-1) (current (f ℂ)) +
    ncoeff (action 1 0 (current (f ℂ))) (-1) (current (e ℂ)) =
      (6 : ℂ) • (latticeAlgebra 1).conformalVector := by
  have h1 : (ncoeff (action 1 0 (currentState 1)) (-1) (currentState 1) : FockSum) =
      Finsupp.single 0 (X 0 * X 0) := by
    have h := mode_neg ((0 : ℤ) / root 1) 0 (X 0)
    rw [Nat.cast_zero, neg_zero, zero_sub] at h
    rw [coe_ncoeff_action_currentState, currentState, currentMode_single, h]
  have h2 := coe_ncoeff_vertexState_vertexState 1 (-1) 1 2
  have h3 := coe_ncoeff_vertexState_vertexState 1 1 (-1) 2
  rw [creation_two, show -1 - 2 * (1 : ℕ) * (1 : ℤ) * -1 - (2 : ℕ) = -1 by norm_num] at h2
  rw [creation_two, show -1 - 2 * (1 : ℕ) * (-1 : ℤ) * 1 - (2 : ℕ) = -1 by norm_num] at h3
  refine Subtype.ext ?_
  rw [current_h, current_e, current_f, Submodule.coe_add, Submodule.coe_add]
  simp only [map_smul, Pi.smul_apply, LinearMap.smul_apply, Submodule.coe_smul, h1, h2, h3]
  change _ = (6 : ℂ) • Finsupp.single 0 ((2⁻¹ : ℂ) • (X 0 * X 0))
  have hr := root_one_sq
  rw [neg_add_cancel, add_neg_cancel, mul_zero]
  simp only [Finsupp.smul_single, ← Finsupp.single_add]
  congr 1
  push_cast
  match_scalars
  · linear_combination (3 / 2 : ℂ) * hr
  · ring

/-- **The Sugawara construction** gives the conformal vector. -/
theorem sugawara {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ (sl (Fin 2) ℂ))
    {β : LinearMap.BilinForm ℂ (sl (Fin 2) ℂ)} (hβ : β.Nondegenerate)
    (h : β = (3 : ℂ) • traceForm ℂ) (n : ℤ) (v : sector 1 0) :
    ncoeff (action 1 0 (latticeAlgebra 1).conformalVector) (n + 1) v = (2 : ℂ)⁻¹ •
      ∑ i, ∑ᶠ m : ℤ, if m < 0 then ncoeff (action 1 0 (current (b i))) m
          (ncoeff (action 1 0 (current (β.dualBasis hβ b i))) (n - m) v)
        else ncoeff (action 1 0 (current (β.dualBasis hβ b i))) (n - m)
          (ncoeff (action 1 0 (current (b i))) m v) := by
  simp only [← ncoeff_product_eq_finsum, ← field_ncoeff (isRepresentation_action 1 0).2]
  let B : sl (Fin 2) ℂ →ₗ[ℂ] sl (Fin 2) ℂ →ₗ[ℂ] sector 1 0 := LinearMap.mk₂ ℂ
    (fun x y => ncoeff (action 1 0 (current x)) (-1) (current y)) (fun x y z => by
      rw [map_add, map_add, map_add, Pi.add_apply, LinearMap.add_apply]) (fun c x y => by
      rw [map_smul, map_smul, map_smul, Pi.smul_apply, LinearMap.smul_apply]) (fun x y z => by
      rw [map_add, map_add]) (fun c x y => by rw [map_smul, map_smul])
  have hB := LinearMap.BilinForm.sum_apply_dualBasis_eq hβ b hefBasis B
  have hd : β.dualBasis hβ hefBasis = ![(6 : ℂ)⁻¹ • Sl2Chevalley.h ℂ, (3 : ℂ)⁻¹ • f ℂ,
      (3 : ℂ)⁻¹ • e ℂ] :=
    (LinearMap.BilinForm.dualBasis_eq_iff hβ hefBasis _).2 (by
      intro i j
      rw [coe_hefBasis, h]
      fin_cases i <;> fin_cases j <;>
        simp [traceForm_apply, Sl2Chevalley.h, e, f, val_singleSubSingle, val_single]
      norm_num)
  rw [hd, Fin.sum_univ_three, coe_hefBasis] at hB
  have hB' : ∑ i, B (b i) (β.dualBasis hβ b i) = (2 : ℂ) • (latticeAlgebra 1).conformalVector := by
    have h6 : (2 : ℂ) = 3⁻¹ * 6 := by norm_num
    rw [hB, h6, mul_smul, ← casimir_current]
    change ncoeff (action 1 0 (current (Sl2Chevalley.h ℂ))) (-1)
      (current ((6 : ℂ)⁻¹ • Sl2Chevalley.h ℂ)) + ncoeff (action 1 0 (current (e ℂ))) (-1)
      (current ((3 : ℂ)⁻¹ • f ℂ)) + ncoeff (action 1 0 (current (f ℂ))) (-1)
      (current ((3 : ℂ)⁻¹ • e ℂ)) = _
    simp only [map_smul]
    module
  rw [← LinearMap.sum_apply, ← Finset.sum_apply, ← map_sum, ← map_sum]
  change _ = (2 : ℂ)⁻¹ • ncoeff (action 1 0 (∑ i, B (b i) (β.dualBasis hβ b i))) (n + 1) v
  rw [hB', map_smul, map_smul, Pi.smul_apply, LinearMap.smul_apply, inv_smul_smul₀ two_ne_zero]

end ComplementaryLemmas.LatticeBoson
