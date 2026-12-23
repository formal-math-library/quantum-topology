import Canon.Lemmas.ClassicalLanglands.DetCohomology.Duality.Trace.ChartForms
import Canon.Lemmas.RingTheory.Derivation.Trace

/-!
# Exact forms have no residue

On a chart with coordinate the form of `da` against `1` is the derivative of the trace of `a`, so
its coefficient of `T⁻¹` vanishes.

## Main statements

* `ClassicalLanglands.DetCohomology.Trace.IsCoordinateChart.forms_D`.
* `ClassicalLanglands.DetCohomology.Trace.IsCoordinateChart.coeff_forms_D`.
-/

open Polynomial KaehlerDifferential
open scoped LaurentPolynomial

universe u

namespace ClassicalLanglands.DetCohomology.Trace

open ClassicalLanglands.DetCohomology.Lattice

variable {k A₀ A : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing A₀] [Algebra k A₀]
  [IsDedekindDomain A₀] [CommRing A] [Algebra k A] {i : A₀ →ₐ[k] A} {t : A₀} {u : Aˣ}

namespace IsCoordinateChart

variable (h : IsCoordinateChart i t u)
include h

/-- A multiple of `dt` on the chart vanishes only if its coefficient does. -/
theorem eq_zero_of_smul_D_eq_zero :
    let := (aeval t : k[X] →ₐ[k] A₀).toRingHom.toAlgebra
    ∀ e : A₀, e • D k A₀ t = 0 → e = 0 := by
  intro alg e he
  obtain ⟨_, _, _, _⟩ := h.finite_free
  obtain ⟨Φ, hb, hs, hd⟩ := exists_traceForm (k := k) (A := A₀)
  have hX : algebraMap k[X] A₀ X = t := by simp [RingHom.algebraMap_toAlgebra]
  refine (Module.forall_dual_apply_eq_zero_iff k[X] e).1 fun φ => ?_
  obtain ⟨η, rfl⟩ := hb.2 φ
  obtain ⟨p, hp, c, hc⟩ := exists_smul_eq_smul_dt (k := k) η
  refine (mul_eq_zero.1 (?_ : p * Φ η e = 0)).resolve_left hp
  rw [← smul_eq_mul, ← map_smul, Algebra.smul_def, ← hs, algebraMap_smul A₀ p η, hc, hs, mul_comm,
    ← hs, hX, he, map_zero, LinearMap.zero_apply]

/-- The form of an exact differential of the chart against `1` is the derivative of the trace. -/
theorem forms_D {Ψ : Ω[A⁄k] →ₗ[k] laurentDual (mulUnit k u)}
    (hs : ∀ (a : A) w b, (Ψ (a • w)).1 b = (Ψ w).1 (a * b))
    (hd : Ψ (D k A u) = laurentTrace u) :
    let := (aeval t : k[X] →ₐ[k] A₀).toRingHom.toAlgebra
    ∀ a : A₀, (Ψ (D k A (i a))).1 1 = (derivative (Algebra.trace k[X] A₀ a)).toLaurent := by
  classical
  intro alg a
  obtain ⟨_, _, _, _⟩ := h.finite_free
  have hmap : ∀ r : k[X], algebraMap k[X] A₀ r = aeval t r := fun r => rfl
  let b := Module.Free.chooseBasis k[X] A₀
  have hX : algebraMap k[X] A₀ X = t := by simp [hmap]
  have hex : ∀ η : Ω[A₀⁄k], ∃ p : k[X], p ≠ 0 ∧
      ∃ c : A₀, algebraMap k[X] A₀ p • η = c • D k A₀ t := fun η => by
    obtain ⟨p, hp, c, hc⟩ := exists_smul_eq_smul_dt (k := k) η
    exact ⟨p, hp, c, by rw [← hX, ← hc, algebraMap_smul A₀ p η]⟩
  choose p hp c hc using hex
  set q := fun j => p (D k A₀ (b j)) with hq
  set P := p (D k A₀ a) * ∏ j, q j with hPdef
  have hP : P ≠ 0 := mul_ne_zero (hp _) (Finset.prod_ne_zero_iff.2 fun j _ => hp _)
  have hmul : ∀ η (r : k[X]), algebraMap k[X] A₀ (p η * r) • η =
      (algebraMap k[X] A₀ r * c η) • D k A₀ t := fun η r => by
    rw [map_mul, mul_comm, mul_smul, hc, smul_smul]
  have hdiv : ∀ j, ∃ r, P = q j * r := fun j => by
    refine ⟨p (D k A₀ a) * ∏ l ∈ Finset.univ.erase j, q l, ?_⟩
    rw [hPdef, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    ring
  choose r hr using hdiv
  have htr := Algebra.trace_derivation b (δ := Polynomial.derivative') (d := D k A₀)
    (τ := D k A₀ t) (p := P) (a := a)
    (c := algebraMap k[X] A₀ (∏ j, q j) * c (D k A₀ a))
    (cb := fun j => algebraMap k[X] A₀ (r j) * c (D k A₀ (b j)))
    (fun s => by rw [hmap, hmap, Derivation.map_aeval]; rfl)
    (h.eq_zero_of_smul_D_eq_zero) (hmul _ _) fun j => by rw [hr j]; exact hmul _ _
  refine mul_left_cancel₀ ((map_ne_zero_iff _ Polynomial.toLaurent_injective).2 hP) ?_
  have e := hmul (D k A₀ a) (∏ j, q j)
  rw [← hPdef] at e
  replace e := congrArg (kaehlerMap i) e
  rw [kaehlerMap_smul, kaehlerMap_smul, kaehlerMap_D, kaehlerMap_D, h.map_eq] at e
  rw [← map_mul, ← laurentDual_eval₂_mul, ← h.map_aeval, ← hmap, ← hs, e, hs, mul_one, hd,
    h.laurentTrace_map, htr]
  rfl

/-- **Exact forms have no residue.** -/
theorem coeff_forms_D {Ψ : Ω[A⁄k] →ₗ[k] laurentDual (mulUnit k u)}
    (hs : ∀ (a : A) w b, (Ψ (a • w)).1 b = (Ψ w).1 (a * b))
    (hd : Ψ (D k A u) = laurentTrace u) (a : A) : ((Ψ (D k A a)).1 1).coeff (-1) = 0 := by
  let := (aeval t : k[X] →ₐ[k] A₀).toRingHom.toAlgebra
  obtain ⟨n, b, hb⟩ := h.exists_pow a
  change i b = _ at hb
  have hz : ∀ (w : Ω[A⁄k]) (m : ℤ),
      (Ψ ((↑(u ^ m) : A) • w)).1 1 = LaurentPolynomial.T m * (Ψ w).1 1 := fun w m => by
    rw [hs, ← mulUnit_zpow (k := k), laurentDual_zpow]
  -- `uⁿ da = d (i b) - n uⁿ⁻¹ a du`
  have e : (Ψ (D k A a)).1 1 = LaurentPolynomial.T (-(n : ℤ)) *
      (derivative (Algebra.trace k[X] A₀ b)).toLaurent -
        n • (LaurentPolynomial.T (-(n : ℤ) - 1) * (Algebra.trace k[X] A₀ b).toLaurent) := by
    have hD : D k A a = (↑(u ^ (-(n : ℤ))) : A) • D k A (i b) -
        n • ((↑(u ^ (-(n : ℤ) - 1)) : A) * i b) • D k A (u : A) := by
      rw [hb, Derivation.leibniz, Derivation.leibniz_pow, smul_add, smul_smul,
        ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← Units.val_mul, ← zpow_add, neg_add_cancel,
        zpow_zero, Units.val_one, one_smul, smul_comm a n, smul_comm _ n, smul_smul, smul_smul,
        add_sub_assoc, ← smul_sub, ← sub_smul, left_eq_add]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [zero_smul]
      · rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, mul_right_comm, ← Units.val_mul,
          ← mul_assoc, ← Units.val_mul, ← zpow_add, ← zpow_add,
          show -(n : ℤ) + ((n - 1 : ℕ) : ℤ) = -1 by omega,
          show -(n : ℤ) - 1 + (n : ℤ) = -1 by omega, sub_self, zero_smul, smul_zero]
    rw [hD, map_sub, Submodule.coe_sub, LinearMap.sub_apply, hz, h.forms_D hs hd, map_nsmul,
      Submodule.coe_smul_of_tower, LinearMap.smul_apply, hs, mul_one, hd, ← mulUnit_zpow (k := k),
      laurentDual_zpow, h.laurentTrace_map]
  rw [e, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_smul,
    Finsupp.smul_apply, LaurentPolynomial.T, LaurentPolynomial.T,
    AddMonoidAlgebra.coeff_single_mul_apply, AddMonoidAlgebra.coeff_single_mul_apply, one_mul,
    one_mul, neg_neg]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [zero_smul, sub_zero, LaurentPolynomial.coeff_toLaurent, Finsupp.mapDomain_of_notMem_range]
    simp
  · obtain ⟨l, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by omega⟩
    have hc : ∀ (f : k[X]) (j : ℕ), f.toLaurent.coeff (j : ℤ) = f.coeff j := fun f j => by
      rw [LaurentPolynomial.coeff_toLaurent]
      exact Finsupp.mapDomain_apply Nat.castEmbedding.injective _ _
    rw [show ((l + 1 : ℕ) : ℤ) + -1 = (l : ℕ) by push_cast; ring,
      show -(-((l + 1 : ℕ) : ℤ) - 1) + -1 = ((l + 1 : ℕ) : ℤ) by ring, hc, hc, coeff_derivative,
      nsmul_eq_mul]
    push_cast
    ring

end IsCoordinateChart

end ClassicalLanglands.DetCohomology.Trace
