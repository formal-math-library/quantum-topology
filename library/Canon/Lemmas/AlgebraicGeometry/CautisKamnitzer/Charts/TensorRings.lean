/-
The rings of intersections of products of charts.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.Regular
import Canon.Lemmas.RingTheory.TensorLocalizationAway
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Intersections of charts in a product

The ring of a product of intersections of charts is the tensor product over `ℂ`: it is Noetherian,
and enlarging the sets of charts localises it at one element, so it is flat.

## Main results

* `CautisKamnitzer.isNoetherianRing_tensor`
* `CautisKamnitzer.exists_isLocalizationAway_tensor`
-/

noncomputable section

open TensorProduct

namespace CautisKamnitzer

open Chain

variable {N n N' n' : ℕ} {R R' P P' : Type} [CommRing R] [Algebra ℂ R] [CommRing R'] [Algebra ℂ R']
  [CommRing P] [Algebra ℂ P] [CommRing P'] [Algebra ℂ P'] {S S' : Finset (Frame N n)}
  {T T' : Finset (Frame N' n')}

/-- The ring of a product of intersections of charts is Noetherian. -/
theorem isNoetherianRing_tensor {U : Chain R N n} {V : Chain P N' n'} (hS : S.Nonempty)
    (hU : U.IsUniversalFor S) (hT : T.Nonempty) (hV : V.IsUniversalFor T) :
    IsNoetherianRing (R ⊗[ℂ] P) := by
  have := finiteType_of_isUniversalFor hS hU
  have := finiteType_of_isUniversalFor hT hV
  have : Algebra.FiniteType R (R ⊗[ℂ] P) := Algebra.FiniteType.baseChange (B := R)
  exact Algebra.FiniteType.isNoetherianRing ℂ _
    (h := Algebra.FiniteType.trans (S := R) ‹_› this)

/-- Enlarging both sets of charts localises the ring of the product at one element. -/
theorem exists_isLocalizationAway_tensor {U : Chain R N n} {U' : Chain R' N n}
    {V : Chain P N' n'} {V' : Chain P' N' n'} (hU : U.IsUniversalFor S)
    (hU' : U'.IsUniversalFor S') (hV : V.IsUniversalFor T) (hV' : V'.IsUniversalFor T')
    (hS : S.Nonempty) (hSS' : S ⊆ S') (hT : T.Nonempty) (hTT' : T ⊆ T') :
    ∃ (φ : R →ₐ[ℂ] R') (ψ : P →ₐ[ℂ] P') (g : R ⊗[ℂ] P),
      U.map φ.toRingHom = U' ∧ V.map ψ.toRingHom = V' ∧
        letI := (Algebra.TensorProduct.map φ ψ).toRingHom.toAlgebra
        IsLocalization.Away g (R' ⊗[ℂ] P') := by
  obtain ⟨φ, g, hφ, hg⟩ := hU.exists_isLocalizationAway hU' hS hSS'
  obtain ⟨ψ, h, hψ, hh⟩ := hV.exists_isLocalizationAway hV' hT hTT'
  exact ⟨φ, ψ, _, hφ, hψ, Algebra.TensorProduct.isLocalizationAway_map φ ψ g h hg hh⟩

end CautisKamnitzer
