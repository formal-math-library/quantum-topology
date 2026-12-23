/-
The localised K-theory of the Hilbert schemes of points as the ring of symmetric functions.
-/
import Canon.Lemmas.FurtherTheory.EllipticHall.FixedPointBasis
import Canon.Lemmas.FurtherTheory.SymmetricFunctionRing.Fundamental

/-!
# Localised K-theory and the ring of symmetric functions

For algebraically independent `q`, `t` the localised K-theory of the Hilbert schemes of points of
the plane is the ring of symmetric functions, and there is only one isomorphism that is compatible
with the elliptic Hall algebra.

## Main results

* `EllipticHall.FixedPoint.existsUnique_linearEquiv_symmetricFunctionRing`: the isomorphism.
-/

noncomputable section

namespace EllipticHall.FixedPoint

open FurtherTheory.SymmetricLimit MvPolynomial SymmetricFunctionRing

/-- **Localised K-theory is the ring of symmetric functions**: the class that corresponds to a
symmetric function is its preimage under exactly one isomorphism. -/
theorem existsUnique_linearEquiv_symmetricFunctionRing {K : Type*} [Field K] [CharZero K] {q t : K}
    (hqt : AlgebraicIndependent ℚ ![q, t]) :
    ∃! Φ : (YoungDiagram →₀ K) ≃ₗ[K] SymmetricFunctionRing K,
      ∀ f c, HallAlgebra.IsFixedPointExpansion q t f c ↔ Φ c = ofComplete K f := by
  obtain ⟨_, ⟨A, ρ, Φ, hA, hρ, hΦ, h1, -⟩, -⟩ :=
    FurtherTheory.existsUnique_isFixedPointExpansion hqt 0
  have h : ∀ f c, HallAlgebra.IsFixedPointExpansion q t f c ↔ Φ c = f := fun f c =>
    ⟨fun hc => by
      rw [(FurtherTheory.existsUnique_isFixedPointExpansion hqt f).unique hc
        ⟨A, ρ, Φ, hA, hρ, hΦ, h1, Φ.apply_symm_apply f⟩, Φ.apply_symm_apply],
      fun e => ⟨A, ρ, Φ, hA, hρ, hΦ, h1, e⟩⟩
  let σ := AlgEquiv.ofBijective (ofComplete K) (bijective_ofComplete K)
  exact ⟨Φ.trans σ.toLinearEquiv, fun f c => (h f c).trans σ.injective.eq_iff.symm,
    fun Ψ hΨ => LinearEquiv.ext fun c => (hΨ (Φ c) c).1 ((h _ _).2 rfl)⟩

end EllipticHall.FixedPoint

end
