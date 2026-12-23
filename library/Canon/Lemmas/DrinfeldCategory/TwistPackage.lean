import Canon.Lemmas.DrinfeldCategory.AssociatorTwistBetween
import Canon.Lemmas.DrinfeldCategory.BaseChange
import Canon.Lemmas.DrinfeldCategory.QuasitriangularTwist
import Canon.Lemmas.Lie.Casimir
import Canon.Lemmas.Lie.TensorCoboundary
import Canon.Lemmas.QuantumGroup.UhHopf

/-!
# Twist packages and invariant twists

A twist package of `U_h(𝔤)` (`QuantumGroup.UhB.IsTwistPackage`) consists of an isomorphism `ψ` of
`U_h(𝔤)` onto `U(g)[[ℏ]]` and a series `F` that twists the cocommutative coproduct and
`exp(ℏ τ / 2)` into the images of the coproduct and of the universal R-matrix of `U_h(𝔤)`, such
that the twist of the trivial associator back along `F` is an associator of `(g, τ)`.

## Main results

* `UniversalEnvelopingAlgebra.twistedAssociator_inv_twistedAssociator_of_invariant`: the twist by
  an invariant series is undone by the twist by its inverse.
* `QuantumGroup.UhB.IsTwistPackage.of_twistAssociator_mul`: a twist `F₁` of the coproduct and an
  invariant series `J` for which `F₁ J` normalises the associator and the R-matrix give the twist
  package `F₁ J`.
-/

open scoped TensorProduct

namespace UniversalEnvelopingAlgebra

universe u v

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]

/-- Exchanging the two factors of the tensor square, in leg notation, is a cabling map. -/
theorem legs_swap_two :
    legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding =
      tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2)) :=
  legs_eq_pull k g _ _ (by decide)

/-- An invariant of the tensor square of `U(g)` commutes with the coproduct of every element. -/
theorem commute_comul_of_mem_invariants {x : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g}
    (hx : x ∈ invariants k g 2) (a : UniversalEnvelopingAlgebra k g) :
    Commute x (comul k g a) := by
  rw [invariants, Subalgebra.mem_centralizer_iff] at hx
  have h := lift_mem_of_forall_mem (diag k g 2) (Subalgebra.centralizer k {x}) (fun y => by
    rw [Subalgebra.mem_centralizer_iff]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    rw [hz]
    exact (hx _ ⟨y, rfl⟩).symm) a
  rw [Subalgebra.mem_centralizer_iff] at h
  exact h x rfl

/-- A series with invariant coefficients commutes with the coproduct, applied to the
coefficients, of every series. -/
theorem commute_map_comul_of_mem_invariants
    {J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)}
    (hJ : ∀ n, PowerSeries.coeff n J ∈ invariants k g 2)
    (y : PowerSeries (UniversalEnvelopingAlgebra k g)) :
    Commute J (PowerSeries.map (comul k g).toRingHom y) := by
  refine PowerSeries.commute_of_forall_commute_coeff fun i j => ?_
  rw [PowerSeries.coeff_map]
  exact commute_comul_of_mem_invariants k g (hJ i) _

/-- Twisting by the inverse of an invertible series with invariant coefficients undoes twisting
by the series. -/
theorem twistedAssociator_inv_twistedAssociator_of_invariant
    (J : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (hJ : ∀ n, PowerSeries.coeff n
      (J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) ∈ invariants k g 2)
    (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) :
    twistedAssociator k g J⁻¹ (twistedAssociator k g J Φ) = Φ := by
  have h := twistedAssociator_mul k g J J⁻¹ (coeff_inv_mem_invariantsOn k g hJ) Φ
  rw [inv_inv, mul_inv_cancel, inv_one, twistedAssociator_one] at h
  exact h.symm

end UniversalEnvelopingAlgebra

namespace QuantumGroup

namespace UhB

open UniversalEnvelopingAlgebra PowerSeries

universe u v

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type u} [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧) {g : Type v} [LieRing g] [LieAlgebra k g]

/-- **The twist package of a quasitriangular twist.**  Let `ψ` be an isomorphism of `U_h(𝔤)`
onto `U(g)[[ℏ]]` that carries the coproduct to `x ↦ F₁ Δ₀(x) F₁⁻¹`, for an invertible series
`F₁` with constant term `1` that the counits send to `1`, and let `J` be an invertible series
with invariant coefficients, constant term `1` and counits `1`.  If the series that the twist
by `(F₁ J)⁻¹` sends to `1` is an associator of `(g, τ)` and the image of the R-matrix of
`U_h(𝔤)` is `(F₁ J)₂₁ · exp(ℏ τ / 2) · (F₁ J)⁻¹`, then `(F₁ J, ψ)` is a twist package. -/
theorem IsTwistPackage.of_twistAssociator_mul {τ : g ⊗[k] g} (w : List I)
    (ψ : UhB k C t ≃ₐ[k⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
    {F₁ J : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ}
    (hF0 : PowerSeries.coeff 0
      (F₁ : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1)
    (hFε : ∀ i : Fin 2, PowerSeries.map (counitAt k g i).toRingHom
      (F₁ : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1)
    (hΔ : ∀ x : UhB k C t,
      Hadic.FormalSeries.toPowerSeries
          (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
            (Hadic.completedTensorMap k ψ.toAlgHom ψ.toAlgHom (UhB.comul k C t x))) =
        (F₁ : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
          PowerSeries.map (UniversalEnvelopingAlgebra.comul k g).toRingHom
            (Hadic.FormalSeries.toPowerSeries (ψ x)) *
          ((F₁⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))
    (hJ : ∀ n, PowerSeries.coeff n
      (J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) ∈ invariants k g 2)
    (hJ0 : PowerSeries.coeff 0
      (J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1)
    (hJε : ∀ i : Fin 2, PowerSeries.map (counitAt k g i).toRingHom
      (J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1)
    (hassoc : LieAlgebra.IsAlgAssociator k g τ (twistAssociator k g (F₁ * J)))
    (hR : PowerSeries.map
          (tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))).toRingHom
          ((F₁ * J : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        expHalf k g τ *
        (((F₁ * J)⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) =
      Hadic.FormalSeries.toPowerSeries
        (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
          (Hadic.completedTensorMap k ψ.toAlgHom ψ.toAlgHom
            (UhB.rMatrix.quasi k C t w * UhB.rMatrix.cartan k C t (-t))))) :
    IsTwistPackage k C t g τ w (F₁ * J) ψ := by
  refine ⟨?_, ?_, ?_, hassoc, fun x => ?_, ?_, fun x => ?_⟩
  · rw [Units.val_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hF0, hJ0, one_mul]
  · rw [Units.val_mul, map_mul, hFε 0, hJε 0, one_mul]
  · rw [Units.val_mul, map_mul, hFε 1, hJε 1, one_mul]
  · have hc := commute_map_comul_of_mem_invariants k g hJ
      (Hadic.FormalSeries.toPowerSeries (ψ x))
    rw [hΔ x, mul_inv_rev, Units.val_mul, Units.val_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (J : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)),
      hc.eq, mul_assoc, Units.mul_inv_cancel_left]
  · rw [legs_swap_two]
    exact hR.symm
  · let εU : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g) →ₐ[k⟦X⟧] k⟦X⟧ :=
      { toRingHom := (PowerSeries.map (UniversalEnvelopingAlgebra.counit k g).toRingHom).comp
          (Hadic.FormalSeries.toPowerSeries (S := UniversalEnvelopingAlgebra k g)).toRingHom
        commutes' := fun r => by
          change PowerSeries.map (UniversalEnvelopingAlgebra.counit k g).toRingHom
            (PowerSeries.map (algebraMap k (UniversalEnvelopingAlgebra k g)) r) = r
          ext n
          simp [PowerSeries.coeff_map] }
    exact DFunLike.congr_fun (eq_counit k C t (εU.comp ψ.toAlgHom)) x

end UhB

end QuantumGroup
