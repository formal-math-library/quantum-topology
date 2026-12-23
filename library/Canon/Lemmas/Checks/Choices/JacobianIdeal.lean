/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.PlaneCurve.TangentDirections
import Mathlib.RingTheory.Derivation.Basic

/-!
# The Milnor number under changes of coordinates

A derivation of `ℂ{x, y}` is determined by its values at `x` and `y`: it is the combination of the
two partial derivatives with these coefficients.  So an automorphism of `ℂ{x, y}`, a change of
the coordinates of the plane, carries the ideal of the partial derivatives of a germ to that of its
image, and the Milnor number does not depend on the coordinates.

## Main definitions

* `Checks.JacobianIdeal.partialDerivation i`: the partial derivative as a derivation.

## Main results

* `Checks.JacobianIdeal.derivation_apply`: the derivations of `ℂ{x, y}`.
* `Checks.JacobianIdeal.map_span_partialDeriv`: the ideals of the partial derivatives.
* `Checks.JacobianIdeal.milnorNumber_algEquiv`: the Milnor number.
-/

namespace Checks.JacobianIdeal

open PlaneCurve

/-- The partial derivative with respect to the `i`-th variable, as a derivation of `ℂ{x, y}`. -/
noncomputable def partialDerivation (i : Fin 2) :
    Derivation ℂ convergentSeries convergentSeries :=
  Derivation.mk'
    { toFun := partialDeriv i
      map_add' := fun a b => Subtype.ext (map_add (MvPowerSeries.pderiv ℂ i) a.1 b.1)
      map_smul' := fun c a => Subtype.ext ((MvPowerSeries.pderiv ℂ i).map_smul c a.1) }
    fun a b => Subtype.ext ((MvPowerSeries.pderiv ℂ i).leibniz a.1 b.1)

/-- The partial derivatives of the variables. -/
theorem partialDerivation_X (i j : Fin 2) :
    partialDerivation i (X j) = if i = j then 1 else 0 := by
  refine Subtype.ext ((MvPowerSeries.pderiv_X i j).trans ?_)
  rcases eq_or_ne i j with rfl | h
  · simp
  · simp [h]

/-- A derivation lowers the order at the origin by at most one. -/
theorem derivation_mem_origin_pow (D : Derivation ℂ convergentSeries convergentSeries) (N : ℕ) :
    ∀ g ∈ origin ^ (N + 1), D g ∈ origin ^ N := by
  induction N with
  | zero => simp [Ideal.one_eq_top]
  | succ N ih =>
    intro g hg
    rw [pow_succ] at hg
    refine Submodule.mul_induction_on hg (fun a ha b hb => ?_) fun a b ha hb => ?_
    · rw [D.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (Ideal.mul_mem_right _ _ ha) (mul_comm (D a) b ▸ Ideal.mul_mem_mul (ih a ha) hb)
    · rw [map_add]
      exact add_mem ha hb

/-- **The derivations of `ℂ{x, y}`** are the combinations of the two partial derivatives. -/
theorem derivation_apply (D : Derivation ℂ convergentSeries convergentSeries)
    (g : convergentSeries) :
    D g = D (X 0) * partialDeriv 0 g + D (X 1) * partialDeriv 1 g := by
  set E : Derivation ℂ convergentSeries convergentSeries :=
    D - (D (X 0) • partialDerivation 0 + D (X 1) • partialDerivation 1) with hE
  have hX : Set.EqOn E 0 (Algebra.adjoin ℂ {X 0, X 1}) := by
    refine Derivation.eqOn_adjoin (D2 := 0) ?_
    rintro _ (rfl | rfl) <;> simp [hE, partialDerivation_X]
  have h0 : E g = 0 := by
    refine Subtype.ext (MvPowerSeries.order_eq_top_iff.1 (ENat.eq_top_iff_forall_ge.2 fun N => ?_))
    obtain ⟨V, -, hV, htop⟩ := exists_fg_le_adjoin_sup_pow (N + 1)
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 (htop (Submodule.mem_top (x := g)))
    rw [map_add, hX (hV hp), Pi.zero_apply, zero_add]
    exact le_order_of_mem_origin_pow (derivation_mem_origin_pow E N q hq)
  rwa [hE, Derivation.sub_apply, sub_eq_zero] at h0

variable (ρ : convergentSeries ≃ₐ[ℂ] convergentSeries) (f : convergentSeries)

/-- The partial derivatives of the image of a germ are combinations of the images of those of the
germ. -/
theorem span_partialDeriv_le :
    Ideal.span {partialDeriv 0 (ρ f), partialDeriv 1 (ρ f)} ≤
      (Ideal.span {partialDeriv 0 f, partialDeriv 1 f}).map ρ := by
  have key : ∀ i, partialDeriv i (ρ f) ∈
      (Ideal.span {partialDeriv 0 f, partialDeriv 1 f}).map ρ := fun i => by
    let D : Derivation ℂ convergentSeries convergentSeries :=
      Derivation.mk' (ρ.symm.toLinearMap ∘ₗ (partialDerivation i).toLinearMap ∘ₗ ρ.toLinearMap)
        fun a b => by simp
    have h : partialDeriv i (ρ f) = ρ (D f) := (ρ.apply_symm_apply _).symm
    rw [h, derivation_apply D f]
    exact Ideal.mem_map_of_mem ρ (Ideal.mem_span_pair.2 ⟨_, _, rfl⟩)
  rw [Ideal.span_le]
  rintro _ (rfl | rfl)
  exacts [key 0, key 1]

/-- **A change of coordinates carries the ideal of the partial derivatives** of a germ to that of
its image. -/
theorem map_span_partialDeriv :
    (Ideal.span {partialDeriv 0 f, partialDeriv 1 f}).map ρ =
      Ideal.span {partialDeriv 0 (ρ f), partialDeriv 1 (ρ f)} := by
  refine le_antisymm ?_ (span_partialDeriv_le ρ f)
  have h := Ideal.map_mono (f := ρ) (span_partialDeriv_le ρ.symm (ρ f))
  rw [ρ.symm_apply_apply] at h
  exact h.trans_eq (Ideal.map_of_equiv (ρ.symm : convergentSeries ≃+* convergentSeries))

/-- **The Milnor number does not depend on the coordinates.** -/
theorem milnorNumber_algEquiv : milnorNumber (ρ f) = milnorNumber f :=
  (Ideal.quotientEquivAlg _ _ ρ (map_span_partialDeriv ρ f).symm).toLinearEquiv.finrank_eq.symm

end Checks.JacobianIdeal
