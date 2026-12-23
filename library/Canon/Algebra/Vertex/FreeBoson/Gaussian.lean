import Canon.Algebra.Vertex.FreeBoson.Basic

open Complex MvPolynomial

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FreeBoson

structure ChiralBoson (V : Type*) [AddCommGroup V] [Module ℂ V] where
  q : Module.End ℂ V
  a : ℤ → Module.End ℂ V
  lie_a_zero_q : ⁅a 0, q⁆ = 1
  lie_a_q : ∀ n : ℤ, n ≠ 0 → ⁅a n, q⁆ = 0
  lie_a_a : ∀ m n : ℤ, ⁅a m, a n⁆ = if m + n = 0 then (m : ℂ) • 1 else 0
  eventually_a_eq_zero : ∀ v : V, ∃ N : ℤ, ∀ n : ℤ, N ≤ n → a n v = 0

namespace ChiralBoson

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The Laurent part `q + ∑_{k ≠ 0} k⁻¹ a_{-k} z^k` of the chiral boson
`ϕ(z) = q + a₀ log z + ∑_{k ≠ 0} k⁻¹ a_{-k} z^k`, the field with `∂ϕ(z) = ∑_n a_n z^{-n-1}`: all
of it but the term with the logarithm. Its constant term is the whole zero mode `q`, which has
bracket `1` with the charge `a₀`. (When a boson of both chiralities is split in two, each half gets
one half of the common zero mode; here `q` belongs to the one chirality alone.) -/
noncomputable def laurentPart (φ : ChiralBoson V) : VertexOperator ℂ V :=
  VertexOperator.of_coeff (fun k => if k = 0 then φ.q else (k : ℂ)⁻¹ • φ.a (-k))
    fun v => by
    obtain ⟨N, hN⟩ := φ.eventually_a_eq_zero v
    refine ⟨-|N| - 1, fun k hk => ?_⟩
    by_contra hlt
    have h1 := le_abs_self N
    have h2 := abs_nonneg N
    have hk0 : k ≠ 0 := by omega
    apply Function.mem_support.mp hk
    simp only [hk0, ↓reduceIte, LinearMap.smul_apply, hN (-k) (by omega), smul_zero]

end ChiralBoson

noncomputable def creationPart {V : Type*} [AddCommGroup V] [Module ℂ V]
    (a : ℤ → Module.End ℂ V) : VertexOperator ℂ V :=
  VertexOperator.of_coeff (fun k => if 0 < k then (k : ℂ)⁻¹ • a (-k) else 0) fun v =>
    ⟨1, fun k hk => by
      by_contra hlt
      apply Function.mem_support.mp hk
      simp only [show ¬ 0 < k by omega, ↓reduceIte, LinearMap.zero_apply]⟩

noncomputable def coherentWavefunctional (Φ : StateSpace) (nm : ℤ × ℤ) (lam lamBar : ℕ → ℂ) : ℂ :=
  aeval (Sum.elim (fun k : ℕ => I * ((k : ℂ) + 1) * lam k)
    fun k : ℕ => I * ((k : ℂ) + 1) * lamBar k) (Φ nm)

end FreeBoson
