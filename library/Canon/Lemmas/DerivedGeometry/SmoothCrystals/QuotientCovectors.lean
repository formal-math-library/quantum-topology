/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.AlongCoordinates
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.CharacteristicActions

/-!
# Covectors of the restriction of a module to the zeros of a coordinate

Let the covectors of a module over the differential operators vanish on the last coordinate field.
Then the covectors of its restriction to the zeros of the last coordinate, and of any quotient that
respects the functions and the other coordinate fields, are covectors of the module.

## Main result

* `DerivedGeometry.CoordinateSystem.IsCharacteristic.of_restriction`
-/

noncomputable section

universe u

open CategoryTheory MvPolynomial TensorProduct
open scoped ModuleCat

namespace DerivedGeometry.CoordinateSystem

attribute [local instance] TensorProduct.Algebra.module

variable {k R A K : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R] [Algebra.Smooth k R]
  [CommRing A] [Algebra k A] [Algebra.Smooth k A] [CommRing K] [Algebra k K] [IsNoetherianRing K]
  {n : ℕ} {c : CoordinateSystem k R (Fin (n + 1))} {c' : CoordinateSystem k A (Fin n)}
  {f : R →ₐ[k] A} {M : ModuleCat.{u} (differentialOperators k R)}
  {M' : ModuleCat.{u} (differentialOperators k A)} {α : K →ₐ[k] End M} {α' : K →ₐ[k] End M'}
  {π : M →+ M'}

/-- **Covectors of a restriction to the zeros of the last coordinate.** -/
theorem IsCharacteristic.of_restriction (hπ : Function.Surjective π)
    (hf : ∀ r x, π (mulOperator (k := k) r • x) = mulOperator (k := k) (f r) • π x)
    (hc : ∀ (i : Fin n) x, π (c.derivOperator i.castSucc • x) = c'.derivOperator i • π x)
    (hα' : ∀ a x, π ((α a).hom x) = (α' a).hom (π x))
    (hα : ∀ (L : Type u) [Field L] (q : K ⊗[k] R →+* L) (η : Fin (n + 1) → L),
      c.IsCharacteristic α q η → η (Fin.last n) = 0)
    {L : Type*} [CommRing L] [IsDomain L] {q : K ⊗[k] A →+* L} {η : Fin n → L}
    (h : c'.IsCharacteristic α' q η) :
    c.IsCharacteristic α (q.comp (Algebra.TensorProduct.map (AlgHom.id k K) f).toRingHom)
      (Fin.snoc η 0) := by
  let _ := ModuleCat.actionModule α
  have := ModuleCat.isScalarTower_actionModule α
  have := ModuleCat.smulCommClass_actionModule α
  let _ := ModuleCat.actionModule α'
  have := ModuleCat.isScalarTower_actionModule α'
  have := ModuleCat.smulCommClass_actionModule α'
  have : IsNoetherianRing (K ⊗[k] R) := Algebra.FiniteType.isNoetherianRing K _
  have : IsNoetherianRing (K ⊗[k] A) := Algebra.FiniteType.isNoetherianRing K _
  let Φ := c.differentialFrame.withCoefficients c.differentialFrame_coeff_algebraMap K
  let Ψ := c'.differentialFrame.withCoefficients c'.differentialFrame_coeff_algebraMap K
  have hlast {j : Fin (n + 1)} (hj : j ∉ Set.range (Fin.castSucc (n := n))) : j = Fin.last n :=
    by_contra fun h' => hj (Fin.exists_castSucc_eq.2 h')
  have hM (a : K) (P : differentialOperators k R) (x : M) : (a ⊗ₜ[k] P) • x = a • P • x :=
    TensorProduct.Algebra.smul_def a P x
  have hM' (a : K) (P : differentialOperators k A) (x : M') : (a ⊗ₜ[k] P) • x = a • P • x :=
    TensorProduct.Algebra.smul_def a P x
  refine DifferentialFrame.IsCharacteristic.of_surjective (Φ := Φ) (Ψ := Ψ)
    (Fin.castSucc_injective n) (fun P hP j hj => ?_) (fun i => Fin.snoc_castSucc _ _ i)
    (fun j hj => by rw [hlast hj, Fin.snoc_last]) hπ (fun r x => ?_) (fun i x => ?_) h
  · let g := algebraMap (MvPolynomial (Fin (n + 1)) (K ⊗[k] R)) P.asIdeal.ResidueField
    have hg : eval₂Hom (g.comp C) (fun i => g (X i)) = g := by
      ext <;> simp
    have h₁ : PrimeSpectrum.comap (eval₂Hom (g.comp C) fun i => g (X i)) ⊥ = P := by
      rw [hg]
      exact PrimeSpectrum.ext (Ideal.ker_algebraMap_residueField P.asIdeal)
    rw [hlast hj]
    exact Ideal.algebraMap_residueField_eq_zero.1 (hα _ (g.comp C) (fun i => g (X i))
      ((congrArg (· ∈ Φ.characteristicPrimes M) h₁).mpr hP))
  · induction r with
    | zero => simp only [map_zero, zero_smul]
    | add r s hr hs => simp only [map_add, add_smul, hr, hs]
    | tmul a r =>
      exact (congrArg π (hM a (mulOperator r) x)).trans (((hα' a _).trans (congrArg (α' a).hom
        (hf r x))).trans (hM' a (mulOperator (f r)) (π x)).symm)
  · refine (congrArg π (hM 1 (c.derivOperator i.castSucc) x)).trans
      (Eq.trans ?_ (hM' 1 (c'.derivOperator i) (π x)).symm)
    rw [one_smul, one_smul, hc]

end DerivedGeometry.CoordinateSystem

end
