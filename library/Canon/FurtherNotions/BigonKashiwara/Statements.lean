/-
Kashiwara's upper global basis of the quantized coordinate ring of `SL₂` over every ring.
-/
import Canon.QuantumGroup.OqSL2
import Canon.QuantumGroup.OqSL2.KashiwaraGlobal
import Mathlib.Algebra.DirectSum.Module
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Kashiwara's upper global basis of `A_v(sl₂)` and its base changes
-/

open QuantumGroup TensorProduct

universe u

namespace ComparisonTheorems.KashiwaraBasis

/-- **Kashiwara's upper global basis of the quantized coordinate ring of `SL₂`, over `ℤ[v, v⁻¹]` and
over every commutative ring.** Let `K = ℚ(v)` and `A = ℤ[v, v⁻¹]`, let `U` be the quantum group of
`sl₂` over `K` with Kashiwara's coproduct, and let `Φ_n : V(n)* ⊗ V(n) → A_v(sl₂)`,
`ξ ⊗ w ↦ (x ↦ ξ (x w))`, be the matrix coefficients of the simple module `V(n)` of `U`.

* The Peter–Weyl theorem: the modules `V(n)` are integrable, the `Φ_n` are maps of bimodules over
  `U`, and together they are an isomorphism from the direct sum of the `V(n)* ⊗ V(n)`, `n ≥ 0`, onto
  `A_v(sl₂)`.
* For every element `β = b' ⊗ b` of the crystal there is exactly one element `G^up(β)` of the upper
  global basis. The `G^up(β)` form a basis over `A` of the `A`-form of `A_v(sl₂)`, and a basis over
  `K` of `A_v(sl₂)`.
* Let `a`, `b`, `c`, `d` be the matrix coefficients of `V(1)` in its basis `u`, `f u`: the entries
  `(0, 0)`, `(0, 1)`, `(1, 0)`, `(1, 1)` of the matrix by which an element of `U` acts. The `A`-form
  is the `A`-algebra with the generators `a`, `b`, `c`, `d` and the relations of `O_p(SL(2))`, among
  them `b a = p a b`, for `p = v⁻¹`.
* The set of the `G^up(β)` is the set of the monomials `c ^ l a ^ m b ^ n`, and `c ^ l d ^ m b ^ n`
  with `m ≥ 1`, in the `A`-form.
* For every commutative ring `R` and every unit `r` of `R` there is exactly one ring homomorphism
  `A → R` with `p ↦ r`. The base change of the `A`-form along it is `O_r(SL(2))` over `R`: `a`, `b`,
  `c`, `d` correspond to its generators, and the images of the `G^up(β)` are the same monomials in
  `O_r(SL(2))` over `R`.

Catalogue: qt-thm-w-std-bridge-2-46-image-basis-eq-kashiwara-basis-and-positivity
Convention: the coproduct is the one of `kashiwaraRing`, `Δ e = e ⊗ t⁻¹ + 1 ⊗ e`, `Δ f = f ⊗ 1 + t ⊗ f`, so that `p = v⁻¹`; the upper crystal lattice of `V(n)` is spanned by the `v ^ (k (n - k)) f^(k) u`, and that of `V(n)*` is dual to the span of the `f^(k) u`.
First proved or stated (we believe): Kashiwara (1993), Global crystal bases of quantum groups. -/
theorem range_upperGlobal_eq_kashiwaraBasis :
    (∀ n : ℕ, ∃ ρ : kashiwaraSlTwo →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) (Fin n.succ → RatFunc ℚ),
      IsIntegrable ρ ∧ ∀ ξ w (x : kashiwaraSlTwo), matrixCoefficient n (ξ ⊗ₜ w) x = ξ (ρ x w) ∧
        ∀ y z, matrixCoefficient n ((ξ ∘ₗ ρ y) ⊗ₜ ρ z w) x =
          matrixCoefficient n (ξ ⊗ₜ w) (y * x * z)) ∧
    Function.Bijective (DirectSum.toModule (RatFunc ℚ) ℕ kashiwaraRing matrixCoefficient) ∧
    ∃ (G : Module.Basis (Σ n : ℕ, Fin n.succ × Fin n.succ) (laurentSubalgebra ℤ ℚ) kashiwaraForm)
      (p : (laurentSubalgebra ℤ ℚ)ˣ)
      (Ψ : OqSL2 (laurentSubalgebra ℤ ℚ) p ≃ₐ[laurentSubalgebra ℤ ℚ] kashiwaraForm),
      (∀ n k l φ, IsUpperGlobal n k l φ ↔ φ = G ⟨n, k, l⟩) ∧
      (∃ H : Module.Basis (Σ n : ℕ, Fin n.succ × Fin n.succ) (RatFunc ℚ) kashiwaraRing,
        ∀ β, H β = G β) ∧
      ((p : laurentSubalgebra ℤ ℚ) : RatFunc ℚ) = RatFunc.X⁻¹ ∧
      Ψ OqSL2.a = matrixCoefficient 1 (LinearMap.proj 0 ⊗ₜ Pi.single 0 1) ∧
      Ψ OqSL2.b = matrixCoefficient 1 (LinearMap.proj 0 ⊗ₜ Pi.single 1 1) ∧
      Ψ OqSL2.c = matrixCoefficient 1 (LinearMap.proj 1 ⊗ₜ Pi.single 0 1) ∧
      Ψ OqSL2.d = matrixCoefficient 1 (LinearMap.proj 1 ⊗ₜ Pi.single 1 1) ∧
      Set.range G = Ψ '' OqSL2.kashiwaraBasis (laurentSubalgebra ℤ ℚ) p ∧
      ∀ (R : Type u) [CommRing R] (r : Rˣ),
        (∃! f : laurentSubalgebra ℤ ℚ →+* R, f p = r) ∧
        ∀ [Algebra (laurentSubalgebra ℤ ℚ) R], algebraMap (laurentSubalgebra ℤ ℚ) R p = r →
          ∃ Θ : R ⊗[laurentSubalgebra ℤ ℚ] kashiwaraForm ≃ₐ[R] OqSL2 R r,
            Θ (1 ⊗ₜ Ψ OqSL2.a) = OqSL2.a ∧ Θ (1 ⊗ₜ Ψ OqSL2.b) = OqSL2.b ∧
            Θ (1 ⊗ₜ Ψ OqSL2.c) = OqSL2.c ∧ Θ (1 ⊗ₜ Ψ OqSL2.d) = OqSL2.d ∧
            Set.range (fun β => Θ (1 ⊗ₜ G β)) = OqSL2.kashiwaraBasis R r :=
  sorry

end ComparisonTheorems.KashiwaraBasis
