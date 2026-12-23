/-
Algebraic representations of a connected group with derivative zero are trivial.
-/
import Canon.Lemmas.ComplementaryLemmas.GroupSchemeAction
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Adjoint
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Characters
import Canon.Lemmas.Hopf.CartierReduced

/-!
# Representations of connected groups with derivative zero

Let `K` be an affine algebraic group over a field of characteristic zero whose regular functions
form a domain, so that `K` is connected.  A regular function that all invariant vector fields kill
is constant.  So an algebraic representation of `K` whose derivative is zero is trivial.  This is
the case for the additive and the multiplicative group.

The absolute value on the multiplicative group of the rational numbers is no regular function.

## Main results

All names are in `ComplementaryLemmas.RegularFunctions`.

* `IsAlgebraic.apply_of_derivative_eq_zero`: the triviality.
* `abs_notMem_units`: the absolute value is not regular.
-/

noncomputable section

open Coalgebra HopfAlgebra WithConv

namespace ComplementaryLemmas

/-- Over a field of characteristic zero a function on a connected affine algebraic group that all
invariant vector fields kill is constant. -/
theorem eq_algebraMap_of_invariantDerivation_eq_zero {k : Type*} [Field k] [CharZero k]
    {H : Type*} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [IsDomain H] {f : H}
    (h : ∀ ξ, Published3.invariantDerivation k H ξ f = 0) : f = algebraMap k H (counit f) := by
  have : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  have hf (n : ℕ) := mem_pow_ker_counit_of_forall_derivation_mem
    {g : H | counit (R := k) g = 0 ∧ ∀ ξ, Published3.invariantDerivation k H ξ g = 0}
    (fun g hg ↦ hg.1) (Published3.invariantDerivation k H)
    (fun ξ g ↦ counit_formTranslate (toConv (PointDerivation.toForm k H ξ)) g)
    (fun ξ g hg ↦ by simp [hg.2 ξ]) (f := f - algebraMap k H (counit f)) (by simp [h]) n
  have h₀ := Ideal.iInf_pow_eq_bot_of_isDomain (RingHom.ker (Bialgebra.counitAlgHom k H))
    (RingHom.ker_ne_top _)
  exact sub_eq_zero.1 ((Submodule.mem_bot H).1 (h₀ ▸ (Submodule.mem_iInf _).2 hf))

namespace RegularFunctions

attribute [local instance 100] LieRing.ofAssociativeRing

section Connected

variable {k K V : Type*} [Field k] [Group K] [AddCommGroup V] [Module k V]
  {S : RegularFunctions k K}

/-- The derivative of a regular function at a point along an invariant vector field. -/
theorem eval_invariantDerivation (ξ : PointDerivation k S.Ring) (x : K) (f : S.Ring) :
    S.eval x (Published3.invariantDerivation k S.Ring ξ f) =
      PointDerivation.toForm k S.Ring ξ (leftShift (S.eval x) f) :=
  (apply_formTranslateLinear (toConv (S.eval x).toLinearMap)
    (toConv (PointDerivation.toForm k S.Ring ξ)) f).trans
    (apply_leftShift_linear (S.eval x) (toConv (PointDerivation.toForm k S.Ring ξ)) f).symm

/-- The values of a left translate of a regular function. -/
theorem eval_leftShift (x y : K) (f : S.Ring) :
    S.eval y (leftShift (S.eval x) f) = S.eval (x * y) f :=
  (apply_leftShift (S.eval x) (S.eval y) f).trans
    (AlgHom.congr_fun (congrArg ofConv (S.points.map_mul x y)) f).symm

/-- **An algebraic representation of a connected group with derivative zero is trivial**, over a
field of characteristic zero. -/
theorem IsAlgebraic.apply_of_derivative_eq_zero [CharZero k] [Algebra.FiniteType k S.Ring]
    [IsDomain S.Ring] {ρ : Representation k K V} (h : S.IsAlgebraic ρ fun _ ↦ 0) (x : K) (v : V) :
    ρ x v = v := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  intro ℓ
  obtain ⟨f, hf, -⟩ := h.hasDerivative ℓ v
  have hf₀ : f = algebraMap k S.Ring (counit f) :=
    eq_algebraMap_of_invariantDerivation_eq_zero fun ξ ↦ Ring.ext fun y ↦ by
      obtain ⟨g, hg, hg'⟩ := h.hasDerivative (ℓ ∘ₗ ρ y) v
      have e : leftShift (S.eval y) f = g := Ring.ext fun z ↦ by
        rw [eval_leftShift, hf, hg, map_mul]
        rfl
      rw [eval_invariantDerivation, e, hg']
      simp
  have e (y : K) : ℓ (ρ y v) = counit (R := k) f := by
    rw [← hf, hf₀]
    simp
  rw [map_sub, e, ← e 1, map_one, Module.End.one_apply, sub_self]

end Connected

section Examples

variable {k : Type*} [Field k]

/-- The additive group is connected. -/
instance isDomain_additive [Infinite k] : IsDomain (additive k).Ring :=
  (AlgEquiv.ofBijective _ (aeval_additiveCoordinate_bijective k)).symm.toMulEquiv.isDomain

/-- The multiplicative group is connected. -/
instance isDomain_units [Infinite k] : IsDomain (units k).Ring :=
  (AlgEquiv.ofBijective _ (laurentToUnits_bijective k)).symm.toMulEquiv.isDomain

/-- The additive group is of finite type. -/
instance finiteType_additive [Infinite k] : Algebra.FiniteType k (additive k).Ring :=
  .of_surjective _ (aeval_additiveCoordinate_bijective k).2

/-- The multiplicative group is of finite type. -/
instance finiteType_units [Infinite k] : Algebra.FiniteType k (units k).Ring :=
  .of_surjective _ (laurentToUnits_bijective k).2

/-- The absolute value is no regular function on the multiplicative group of the rationals. -/
theorem abs_notMem_units : (fun z : ℚˣ ↦ |(z : ℚ)|) ∉ (units ℚ).toSubalgebra := fun h ↦ by
  obtain ⟨n, hn⟩ := exists_eq_zpow ((absHom : ℚ →*₀ ℚ).toMonoidHom.comp (Units.coeHom ℚ)) h
  have hn' (z : ℚˣ) : |(z : ℚ)| = (z : ℚ) ^ n := (hn z).trans (Units.val_zpow_eq_zpow_val z n)
  have h₂ : (2 : ℚ) ^ (1 : ℤ) = 2 ^ n := by simpa using hn' (Units.mk0 2 two_ne_zero)
  obtain rfl : 1 = n := zpow_right_injective₀ two_pos (by norm_num) h₂
  have h₁ : (1 : ℚ) = -1 := by simpa using hn' (-1)
  norm_num at h₁

/-- A representation of the multiplicative group of the rationals in which some vector is multiplied
by the absolute value is not algebraic. -/
theorem not_isAlgebraic_of_apply_eq_abs {V : Type*} [AddCommGroup V] [Module ℚ V]
    {ρ : Representation ℚ ℚˣ V} {v : V} (hv : v ≠ 0) (hρ : ∀ z, ρ z v = |(z : ℚ)| • v)
    (a : PointDerivation ℚ (units ℚ).Ring → Module.End ℚ V) : ¬ (units ℚ).IsAlgebraic ρ a :=
  fun h ↦ by
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual ℚ V, ℓ v ≠ 0 := by
      by_contra! h₀
      exact hv ((Module.forall_dual_apply_eq_zero_iff ℚ v).1 h₀)
    obtain ⟨f, hf, -⟩ := h.hasDerivative ℓ v
    refine abs_notMem_units ?_
    have e : (fun z : ℚˣ ↦ |(z : ℚ)|) = (ℓ v)⁻¹ • f.1 := funext fun z ↦ by
      have := hf z
      rw [hρ, map_smul, smul_eq_mul] at this
      rw [Pi.smul_apply, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hℓ, mul_comm]
      exact this.symm
    rw [e]
    exact Subalgebra.smul_mem _ f.2 _

end Examples

end RegularFunctions

end ComplementaryLemmas
