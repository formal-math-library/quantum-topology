import Canon.Lemmas.GroupScheme.MultiplicativeGroupField
import Canon.Lemmas.StatementNotions.EtaleCohomology.Purity.CoordinateLift
import Mathlib.Dynamics.Newton
import Mathlib.RingTheory.RingHom.Etale

/-!
# Power maps of the multiplicative group

The homomorphism `T ↦ T ^ N` of the Laurent polynomials over a field is étale if `N` is invertible.

## Main results

* `ComplementaryLemmas.GroupDevissage.powBialgHom_etale`.
-/

universe u

open AlgebraicGeometry.GroupScheme LaurentPolynomial
open StatementNotions.EtaleCohomology (laurentPolynomial_ringHom_ext)

namespace ComplementaryLemmas.GroupDevissage

/-- If `N` is invertible, a unit is determined by its `N`-th power up to nilpotent elements. -/
theorem eq_of_pow_eq {B : Type*} [CommRing B] {N : ℕ} (hN : IsUnit (N : B)) {x y : B}
    (hx : IsUnit x) (h : x ^ N = y ^ N) (hxy : IsNilpotent (x - y)) : x = y := by
  let P : Polynomial B := .X ^ N - .C (x ^ N)
  have hP (z : B) : P.aeval z = z ^ N - x ^ N := by simp [P]
  have hx' : P.aeval x = 0 := (hP x).trans (sub_self _)
  refine (Polynomial.existsUnique_nilpotent_sub_and_aeval_eq_zero (P := P) (x := x)
    (hx' ▸ .zero) ?_).unique ⟨by rw [sub_self]; exact .zero, hx'⟩ ⟨hxy, by rw [hP, h, sub_self]⟩
  rw [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero, Polynomial.derivative_X_pow,
    map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
  exact hN.mul (hx.pow _)

variable {K : Type u} [Field K] {N : ℕ}

/-- The homomorphism `T ↦ T ^ N` of Laurent polynomials is étale if `N` is invertible. -/
theorem powBialgHom_etale (hN : (N : K) ≠ 0) :
    (powBialgHom K N : K[T;T⁻¹] →+* K[T;T⁻¹]).Etale := by
  have hN0 : (N : ℤ) ≠ 0 := fun h => hN (by rw [Nat.cast_eq_zero.1 h, Nat.cast_zero])
  refine RingHom.Etale.iff_flat_and_formallyUnramified.2
    ⟨powBialgHom_flat K hN0, ?_, powBialgHom_finitePresentation K hN0⟩
  let := (powBialgHom K N : K[T;T⁻¹] →+* K[T;T⁻¹]).toAlgebra
  refine Algebra.FormallyUnramified.iff_comp_injective.2 fun B _ _ I hI f g hfg => ?_
  have hc (a : K[T;T⁻¹]) : f (powBialgHom K N a) = g (powBialgHom K N a) :=
    (f.commutes a).trans (g.commutes a).symm
  refine AlgHom.coe_ringHom_injective (laurentPolynomial_ringHom_ext (fun r => ?_) ?_)
  · rw [← powBialgHom_C K N r]
    exact hc _
  · have hT := hc (T 1)
    rw [powBialgHom_T, ← T_pow, map_pow, map_pow] at hT
    have hN' : IsUnit (N : B) := by
      have h := (IsUnit.mk0 (N : K) hN).map ((f : K[T;T⁻¹] →+* B).comp (algebraMap K _))
      rwa [map_natCast] at h
    refine eq_of_pow_eq hN' ((isUnit_T 1).map f) hT ⟨2, ?_⟩
    have hm : f (T 1) - g (T 1) ∈ I := Ideal.Quotient.eq.1 (AlgHom.congr_fun hfg (T 1))
    exact (Submodule.mem_bot B).1 (hI ▸ Ideal.pow_mem_pow hm 2)

end ComplementaryLemmas.GroupDevissage
