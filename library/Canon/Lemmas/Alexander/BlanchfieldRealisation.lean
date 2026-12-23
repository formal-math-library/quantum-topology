/-
Modules with a Blanchfield pairing are Alexander modules of knots.
-/
import Canon.Lemmas.Alexander.Blanchfield.AdmissibleSeifertMatrix
import Canon.Lemmas.Alexander.SeifertRealisation

/-!
# Realisation of modules with a Blanchfield pairing

A finite module over the Laurent polynomials on which `1 - T` is bijective and which carries a
nonsingular Hermitian pairing has an admissible Seifert matrix `V`, and `T V - Vᵀ` presents the
Alexander module of some knot.  So the module is the Alexander module of that knot.

## Main results

* `Module.IsPresentationMatrix.nonempty_linearEquiv`: two modules with the same presentation.
* `Alexander.exists_knot_linearEquiv_of_pairing`: the realisation.
-/

open scoped Manifold
open LaurentPolynomial Metric

/-- Two modules presented by the same matrix are isomorphic. -/
theorem Module.IsPresentationMatrix.nonempty_linearEquiv {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {s r : ℕ}
    {P : Matrix (Fin s) (Fin r) R} (hM : Module.IsPresentationMatrix R M P)
    (hN : Module.IsPresentationMatrix R N P) : Nonempty (M ≃ₗ[R] N) := by
  obtain ⟨p, hp, hpker⟩ := hM
  obtain ⟨q, hq, hqker⟩ := hN
  exact ⟨((p.quotKerEquivOfSurjective hp).symm.trans
    (Submodule.quotEquivOfEq _ _ (hpker.trans hqker.symm))).trans (q.quotKerEquivOfSurjective hq)⟩

namespace Alexander

/-- **A module with a nonsingular Blanchfield pairing is the Alexander module of a knot.** -/
theorem exists_knot_linearEquiv_of_pairing {A : Type} [AddCommGroup A]
    [_root_.Module ℤ[T;T⁻¹] A] [_root_.Module.Finite ℤ[T;T⁻¹] A]
    (h1T : Function.Bijective fun x : A => (1 - T 1 : ℤ[T;T⁻¹]) • x)
    (bar : FractionRing ℤ[T;T⁻¹] →+* FractionRing ℤ[T;T⁻¹])
    (hbar : ∀ g, bar (algebraMap ℤ[T;T⁻¹] _ g) = algebraMap ℤ[T;T⁻¹] _ (invert g))
    (β : A → A →
      FractionRing ℤ[T;T⁻¹] ⧸ (1 : Submodule ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])))
    (hadd : ∀ x x' y, β (x + x') y = β x y + β x' y)
    (hsmul : ∀ (r : ℤ[T;T⁻¹]) (x y : A), β (r • x) y = r • β x y)
    (hherm : ∀ x y q, β x y = Submodule.Quotient.mk q → β y x = Submodule.Quotient.mk (bar q))
    (hns : ∀ φ : A →ₗ[ℤ[T;T⁻¹]]
        FractionRing ℤ[T;T⁻¹] ⧸ (1 : Submodule ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])),
      ∃! y, ∀ x, β x y = φ x) :
    ∃ k : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      Knot.IsTameKnot k.toSphere.carrier ∧ ∀ x : ↥k.toSphere.complement,
        ∃ (φ : FundamentalGroup ↥k.toSphere.complement x →* Multiplicative ℤ)
          (hφ : Function.Surjective φ),
          Nonempty (A ≃ₗ[ℤ[T;T⁻¹]] Alexander.Module φ hφ) := by
  obtain ⟨n, V, hV, hA⟩ :=
    Blanchfield.exists_seifertMatrix_of_pairing h1T bar hbar β hadd hsmul hherm hns
  obtain ⟨k, hk, hmod⟩ := exists_knot_presentation_of_seifertMatrix V hV
  refine ⟨k, hk, fun x => ?_⟩
  obtain ⟨φ, hφ, hpres⟩ := hmod x
  exact ⟨φ, hφ, hA.nonempty_linearEquiv hpres⟩

end Alexander
