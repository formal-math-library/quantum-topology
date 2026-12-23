/-
Every character of a space with free abelianised fundamental group of full rank is a winding.
-/
import Canon.Lemmas.Topology.BruschlinskyPairing
import Canon.Lemmas.Topology.CirclePower
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite

/-!
# Characters as winding numbers

A map to the circle whose windings along all loops are multiples of `n` has an `n`-th root.  So
the windings of maps to the circle form a saturated group of characters, and if the classes of
these maps have the rank of the free abelianised fundamental group, every character is a winding.
This is the case for closed surfaces.

## Main results

* `Bruschlinsky.exists_zsmul_eq_of_forall_dvd`: roots.
* `Bruschlinsky.exists_loopPairing_eq_of_rank`: every character is a winding.
-/

open Module

noncomputable section

namespace Bruschlinsky

variable {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]

/-- **Roots**: a class whose windings along all loops are multiples of `n` is `n` times a
class. -/
theorem exists_zsmul_eq_of_forall_dvd (x : X) {n : ℕ} (hn : n ≠ 0) {a : H1 X}
    (h : ∀ z, (n : ℤ) ∣ loopPairing x a z) : ∃ b : H1 X, (n : ℤ) • b = a := by
  obtain ⟨u, rfl⟩ := cls_surjective a
  obtain ⟨t, ht⟩ := Circle.exp_surjective (u x)
  have he : Circle.zpowMap n (Circle.exp (t / n)) = u x := by
    show Circle.exp (t / n) ^ (n : ℤ) = u x
    rw [← Circle.exp_zsmul, zsmul_eq_mul, ← ht]
    congr 1
    push_cast
    field_simp
  have cov : IsCoveringMap (Circle.zpowMap n) :=
    Circle.isCoveringMap_zpow_natCast (Nat.pos_of_ne_zero hn)
  obtain ⟨v, ⟨-, hv⟩, -⟩ := cov.existsUnique_continuousMap_lifts_of_range_le (f := u) (a₀ := x)
    (e₀ := Circle.exp (t / n)) he (by
      rintro _ ⟨γ, rfl⟩
      obtain ⟨m, hm⟩ := h (Additive.ofMul (Abelianization.of γ))
      refine ⟨(Circle.fundamentalGroupEquiv _).symm (Multiplicative.ofAdd m),
        (Circle.fundamentalGroupEquiv (u x)).injective ?_⟩
      refine (Circle.fundamentalGroupEquiv_mapOfEq_zpow (n : ℤ) he _).trans ?_
      rw [MulEquiv.apply_symm_apply, ← ofAdd_zsmul, smul_eq_mul, ← hm, loopPairing_cls,
        ofAdd_toAdd])
  refine ⟨cls v, ?_⟩
  rw [← cls_zsmul]
  exact congrArg cls (ContinuousMap.ext fun y => congrFun hv y)

/-- **Every character is a winding** if the abelianised fundamental group is free of a rank at
most that of the classes of maps to the circle. -/
theorem exists_loopPairing_eq_of_rank (x : X) [Module.Finite ℤ (H1 X)] {r : ℕ}
    (e : Additive (Abelianization (FundamentalGroup X x)) ≃+ (Fin r → ℤ))
    (hr : r ≤ finrank ℤ (H1 X))
    (θ : Additive (Abelianization (FundamentalGroup X x)) →+ ℤ) :
    ∃ b : H1 X, loopPairing x b = θ := by
  classical
  let Ψ : H1 X →ₗ[ℤ] (Fin r → ℤ) := LinearMap.pi fun j =>
    ((AddMonoidHom.eval (e.symm (Pi.single j 1))).comp (loopPairing x)).toIntLinearMap
  have hΨ : ∀ {b : H1 X} {φ : Additive (Abelianization (FundamentalGroup X x)) →+ ℤ},
      (∀ j, Ψ b j = φ (e.symm (Pi.single j 1))) → loopPairing x b = φ := fun {b φ} h => by
    refine AddMonoidHom.ext fun z => ?_
    obtain ⟨c, rfl⟩ := e.symm.surjective z
    rw [pi_eq_sum_univ' c]
    simp only [map_sum, map_zsmul]
    exact Finset.sum_congr rfl fun j _ => congrArg _ (h j)
  have hinj : Function.Injective Ψ := LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun b hb =>
    eq_zero_of_loopPairing_eq_zero x b fun z => by
      rw [hΨ (φ := 0) fun j => by rw [hb]; rfl]
      rfl)
  have htor : Module.IsTorsion ℤ ((Fin r → ℤ) ⧸ LinearMap.range Ψ) :=
    Module.finrank_eq_zero_iff_isTorsion.1 <| by
      have h := Submodule.finrank_quotient_add_finrank (LinearMap.range Ψ)
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun] at h
      omega
  obtain ⟨⟨m, hm⟩, hmθ⟩ := @htor (Submodule.Quotient.mk fun j => θ (e.symm (Pi.single j 1)))
  have hm0 : m ≠ 0 := nonZeroDivisors.ne_zero hm
  rw [Submonoid.smul_def, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hmθ
  obtain ⟨c, hc⟩ := hmθ
  have hcθ : loopPairing x c = m • θ := hΨ fun j => congrFun hc j
  obtain ⟨b, hb⟩ := exists_zsmul_eq_of_forall_dvd x (n := m.natAbs) (Int.natAbs_ne_zero.2 hm0)
    (a := c) fun z => Int.natAbs_dvd.2 ⟨θ z, by rw [hcθ]; rfl⟩
  refine ⟨m.sign • b, AddMonoidHom.ext fun z => mul_left_cancel₀ hm0 ?_⟩
  have e' := DFunLike.congr_fun hcθ z
  rw [← hb, map_zsmul] at e'
  simp only [AddMonoidHom.smul_apply, smul_eq_mul, map_zsmul] at e' ⊢
  rw [← e', ← mul_assoc, Int.mul_sign_self]

end Bruschlinsky
