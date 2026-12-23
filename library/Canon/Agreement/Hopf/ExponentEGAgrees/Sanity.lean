import Canon.Agreement.Hopf.ExponentEGAgrees
import Canon.Lemmas.Agreement.Hopf.IterComulProd
import Canon.Lemmas.Hopf.CopFree
import Canon.Lemmas.Hopf.Taft
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for the exponent of Etingof and Gelaki

* On group elements the twisted power is the ordinary power, so the exponent of the group algebra of
  the cyclic group of order four is `4`.
* In the Taft algebra of dimension nine the square of the antipode is not the identity, and the
  twisted power sees its inverse.
-/

namespace RefAgreement.Hopf

open Coalgebra WithConv _root_.Hopf
open scoped TensorProduct

/-- An ordered convolution product of `n` maps that fix the group element `g` sends it to
`g ^ n`. -/
theorem prod_ofFn_single {G : Type*} [Group G] (g : G) :
    ∀ {n : ℕ} (f : Fin n → MonoidAlgebra ℚ G →ₗ[ℚ] MonoidAlgebra ℚ G),
      (∀ i, f i (.single g 1) = .single g 1) →
        (List.ofFn fun i => toConv (f i)).prod.ofConv (.single g 1) = .single (g ^ n) 1
  | 0, f, _ => by
    simp [LinearMap.convOne_apply]
  | n + 1, f, hf => by
    have h := prod_ofFn_single g (fun i => f i.succ) fun i => hf i.succ
    rw [List.ofFn_succ, List.prod_cons, LinearMap.convMul_apply, MonoidAlgebra.comul_single]
    simp [hf, h, MonoidAlgebra.single_mul_single, pow_succ']

/-- The twisted powers of a group element are its ordinary powers. -/
theorem twistedSweedlerPower_single {G : Type*} [CommGroup G]
    (hS : Function.Bijective (HopfAlgebra.antipode ℚ (A := MonoidAlgebra ℚ G))) (n : ℕ) (g : G) :
    twistedSweedlerPower ℚ (MonoidAlgebra ℚ G) hS n (.single g 1) = .single (g ^ n) 1 := by
  refine (lift_mkPiAlgebraFin_map_iterComul n _ _).trans (prod_ofFn_single g _ fun i => ?_)
  have h₂ : ((LinearEquiv.ofBijective (HopfAlgebra.antipode ℚ) hS).symm.toLinearMap ^ 2 :
      MonoidAlgebra ℚ G →ₗ[ℚ] _) (.single g 1) = .single g 1 := by
    rw [pow_two, Module.End.mul_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_eq,
      LinearEquiv.symm_apply_eq]
    simp [LinearEquiv.ofBijective_apply]
  rw [pow_mul]
  induction (i : ℕ) with
  | zero => rfl
  | succ m ih => rw [pow_succ, Module.End.mul_apply, h₂, ih]

/-- The exponent of the group algebra of the cyclic group of order four is `4`. -/
theorem exponentEG_cyclic_four
    (hS : Function.Bijective
      (HopfAlgebra.antipode ℚ (A := MonoidAlgebra ℚ (Multiplicative (ZMod 4))))) :
    exponentEG ℚ (MonoidAlgebra ℚ (Multiplicative (ZMod 4))) hS = 4 := by
  refine le_antisymm (Nat.sInf_le ⟨by norm_num, fun h => ?_⟩)
    (le_csInf ⟨4, by norm_num, fun h => ?_⟩ fun n hn => ?_)
  iterate 2
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb, add_smul]
    | single g c =>
      rw [← mul_one c, ← smul_eq_mul, ← MonoidAlgebra.smul_single, map_smul,
        twistedSweedlerPower_single, show g ^ 4 = 1 by revert g; decide]
      simp [MonoidAlgebra.one_def]
  · have h := hn.2 (.single (Multiplicative.ofAdd 1) 1)
    rw [twistedSweedlerPower_single, MonoidAlgebra.counit_single] at h
    have h' : (MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod 4) ^ n) (1 : ℚ)) =
        MonoidAlgebra.single 1 1 := h.trans (one_smul ℚ _)
    have h₁ := (MonoidAlgebra.single_left_inj one_ne_zero).1 h'
    rw [← ofAdd_nsmul, nsmul_one, ofAdd_eq_one, ZMod.natCast_eq_zero_iff] at h₁
    exact Nat.le_of_dvd hn.1 h₁

/-- In the Taft algebra at the root `2` of `ZMod 7` the inverse square of the antipode multiplies
`x` by `4`, so the second twisted power of `x` is `x + 4 g x`, and the exponent is not `2`. -/
theorem exponentEG_taft_seven (ζ : {ζ : ZMod 7 // ζ ^ 2 + ζ + 1 = 0}) (hζ : (ζ : ZMod 7) = 2)
    (hS : Function.Bijective (HopfAlgebra.antipode (ZMod 7) (A := Taft ζ))) :
    twistedSweedlerPower (ZMod 7) (Taft ζ) hS 2 (Taft.x ζ) =
        Taft.x ζ + (4 : ZMod 7) • (Taft.g ζ * Taft.x ζ) ∧
      exponentEG (ZMod 7) (Taft ζ) hS ≠ 2 := by
  have hx : (LinearEquiv.ofBijective (HopfAlgebra.antipode (ZMod 7)) hS).symm
      ((LinearEquiv.ofBijective (HopfAlgebra.antipode (ZMod 7)) hS).symm (Taft.x ζ)) =
        (4 : ZMod 7) • Taft.x ζ := by
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.symm_apply_eq]
    simp only [LinearEquiv.ofBijective_apply, map_smul, Taft.antipode_antipode_eq,
      Taft.scaleHom_x, smul_smul]
    rw [show (4 : ZMod 7) * (ζ : ZMod 7) = 1 by rw [hζ]; rfl, one_smul]
  have hone : (LinearEquiv.ofBijective (HopfAlgebra.antipode (ZMod 7)) hS).symm
      ((LinearEquiv.ofBijective (HopfAlgebra.antipode (ZMod 7)) hS).symm (1 : Taft ζ)) = 1 := by
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.symm_apply_eq]
    simp [LinearEquiv.ofBijective_apply]
  have h : twistedSweedlerPower (ZMod 7) (Taft ζ) hS 2 (Taft.x ζ) =
      Taft.x ζ + (4 : ZMod 7) • (Taft.g ζ * Taft.x ζ) := by
    refine (lift_mkPiAlgebraFin_map_iterComul 2 _ _).trans ?_
    simp [-Taft.antipode_x, -Taft.antipode_g, List.ofFn_succ, pow_succ, LinearMap.convMul_apply,
      hx, hone]
  refine ⟨h, fun h₂ => ?_⟩
  have h₀ := (Nat.sInf_mem (Nat.nonempty_of_sInf_eq_succ h₂)).2 (Taft.x ζ)
  rw [show sInf _ = 2 from h₂, h] at h₀
  have h₁ := congrArg (fun p : Taft ζ => (p.c1).c1) h₀
  simp [Taft.g, Taft.x] at h₁
  revert h₁
  decide

end RefAgreement.Hopf
