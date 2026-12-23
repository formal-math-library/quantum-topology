import Canon.QuantumGroup.OqSL2
import Canon.QuantumGroup.OqSL2.KashiwaraGlobal
import Mathlib.Algebra.DirectSum.Module
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Kashiwara's upper global basis of `A_v(sl₂)` consists of monomials
-/

open QuantumGroup TensorProduct

universe u

namespace ComparisonTheorems.KashiwaraBasis

/-- **The upper global basis of Kashiwara's quantized coordinate ring of `SL₂`.** Let `K = ℚ(v)`
and `A = ℤ[v, v⁻¹]`, and let `a`, `b`, `c`, `d` be the matrix coefficients of the two-dimensional
module `V(1)` in its basis `u`, `f u`: the entries `(0, 0)`, `(0, 1)`, `(1, 0)` and `(1, 1)` of the
matrix by which an element of the quantum group acts. They lie in the `A`-form of the quantized
coordinate ring `A_v(sl₂)`, and the following holds.

* The Hopf algebra `A_v(sl₂)` is generated, as an algebra over `K`, by `a`, `b`, `c`, `d`.
* The Peter–Weyl theorem: the maps `Φ_n` are an isomorphism from the direct sum over `n` of the
  spaces `V(n)* ⊗ V(n)` onto `A_v(sl₂)`.
* For every element `b' ⊗ b` of the crystal there is exactly one element `G^up(b' ⊗ b)`.
* For `q = v ^ e` with `e = -1` there is an isomorphism of algebras from `O_q(SL(2))` over `K` onto
  `A_v(sl₂)` that sends the four generators to the elements `a`, `b`, `c`, `d` above. It carries the
  set of the monomials `c ^ l a ^ m b ^ n`, and `c ^ l d ^ m b ^ n` with `m ≥ 1`, bijectively onto
  the upper global basis, the set of the `G^up(b' ⊗ b)`.
* For every commutative ring `R` and every unit `q` of `R`, the base change of the `A`-form along
  the ring homomorphism `A → R` with `v⁻¹ ↦ q` is `O_q(SL(2))` over `R`: `a`, `b`, `c`, `d`
  correspond to its generators, and the base change of the upper global basis is the set of the
  same monomials in `O_q(SL(2))` over `R`.

Catalogue: qt-thm-w-std-bridge-2-44-kashiwara-basis
Convention: with the coproduct of `kashiwaraRing`, `Δ e = e ⊗ t⁻¹ + 1 ⊗ e`, `Δ f = f ⊗ 1 + t ⊗ f`, the exponent is `e = -1`.
First proved or stated (we believe): Kashiwara (1993), Global crystal bases of quantum groups. -/
theorem bijOn_kashiwaraBasis_upperGlobal :
    ∃ a b c d : kashiwaraForm,
      (a : kashiwaraRing) = matrixCoefficient 1 (LinearMap.proj 0 ⊗ₜ Pi.single 0 1) ∧
      (b : kashiwaraRing) = matrixCoefficient 1 (LinearMap.proj 0 ⊗ₜ Pi.single 1 1) ∧
      (c : kashiwaraRing) = matrixCoefficient 1 (LinearMap.proj 1 ⊗ₜ Pi.single 0 1) ∧
      (d : kashiwaraRing) = matrixCoefficient 1 (LinearMap.proj 1 ⊗ₜ Pi.single 1 1) ∧
      Algebra.adjoin (RatFunc ℚ) {(a : kashiwaraRing), ↑b, ↑c, ↑d} = ⊤ ∧
      Function.Bijective (DirectSum.toModule (RatFunc ℚ) ℕ kashiwaraRing matrixCoefficient) ∧
      (∀ (n : ℕ) (k l : Fin n.succ), ∃! φ, IsUpperGlobal n k l φ) ∧
      (∃ Φ : OqSL2 (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹ ≃ₐ[RatFunc ℚ]
          kashiwaraRing,
        Φ OqSL2.a = a ∧ Φ OqSL2.b = b ∧ Φ OqSL2.c = c ∧ Φ OqSL2.d = d ∧
          Set.BijOn Φ (OqSL2.kashiwaraBasis _ _) {φ | ∃ n k l, IsUpperGlobal n k l φ}) ∧
      ∀ (R : Type u) [CommRing R] (q : Rˣ), ∃ f : laurentSubalgebra ℤ ℚ →+* R,
        (∃ x : laurentSubalgebra ℤ ℚ, (x : RatFunc ℚ) = RatFunc.X⁻¹ ∧ f x = q) ∧
          letI := f.toAlgebra
          ∃ Ψ : R ⊗[laurentSubalgebra ℤ ℚ] kashiwaraForm ≃ₐ[R] OqSL2 R q,
            Ψ (1 ⊗ₜ a) = OqSL2.a ∧ Ψ (1 ⊗ₜ b) = OqSL2.b ∧ Ψ (1 ⊗ₜ c) = OqSL2.c ∧
              Ψ (1 ⊗ₜ d) = OqSL2.d ∧
              (fun φ : kashiwaraForm => Ψ (1 ⊗ₜ φ)) '' {φ | ∃ n k l, IsUpperGlobal n k l φ} =
                OqSL2.kashiwaraBasis R q :=
  sorry

end ComparisonTheorems.KashiwaraBasis
