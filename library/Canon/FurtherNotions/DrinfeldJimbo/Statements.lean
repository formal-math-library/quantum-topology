/-
Drinfeld's new realisation of the quantum affine algebras.
-/
import Canon.QuantumGroup.QuantumAffine.DrinfeldJimbo
import Mathlib.GroupTheory.OrderOfElement

/-!
# Beck's theorem

The algebra of Drinfeld's new realisation is the quantum affine algebra of Drinfeld and Jimbo, with
a square root of its central element.
-/

namespace ComparisonTheorems.DrinfeldJimbo

open QuantumGroup

/-- **Beck's theorem.** Let `C` be the Cartan datum of a simple Lie algebra `𝔤` and `q` a nonzero
complex number that is not a root of unity.  The algebra of Drinfeld's new realisation is isomorphic
to the quantum affine algebra `U_q(ĝ)'` with a central square root `t` of `k_δ` adjoined, by an
isomorphism that sends `k_i^{±1}` to `k_i^{±1}` and `x^±_{i,0}` to `x_i^±`, for `i ∈ I`, and
`c^{±1/2}` to `t^{±1}`.  Two such isomorphisms with the same preimages of `x_0^+` and `x_0^-` are
equal.

Catalogue: qt-thm-w-std-bridge-1-3-quantum-affine
Convention: uniqueness holds once the preimages of x_0^± are fixed; without this it is false: for z ≠ 0 the map x^±_{i,r} ↦ z^r x^±_{i,r}, h_{i,r} ↦ z^r h_{i,r} (τ_z of Frenkel–Mukhin, p.6) is an automorphism of A_q that fixes k_i, x^±_{i,0} and c^{1/2}.
First proved or stated (we believe): Beck (1994), Braid group action and quantum affine algebras; Damiani (2015), From the Drinfeld realization to the Drinfeld-Jimbo presentation of affine quantum algebras: injectivity. -/
theorem exists_algEquiv_affineSqrt {I : Type} [Fintype I] {C : CartanDatum I} (hC : C.IsSimple)
    {q : ℂˣ} (hq : ¬ IsOfFinOrder q) :
    (∃ Φ : QuantumAffine C q ≃ₐ[ℂ] AffineSqrt hC q,
        AgreeOnCommonGenerators Φ.toAlgHom (AlgHom.id ℂ _)) ∧
      ∀ Φ Ψ : QuantumAffine C q ≃ₐ[ℂ] AffineSqrt hC q,
        AgreeOnCommonGenerators Φ.toAlgHom (AlgHom.id ℂ _) →
        AgreeOnCommonGenerators Ψ.toAlgHom (AlgHom.id ℂ _) →
        (∀ s, Φ.symm (AffineSqrt.x hC q s none) = Ψ.symm (AffineSqrt.x hC q s none)) → Φ = Ψ :=
  sorry

end ComparisonTheorems.DrinfeldJimbo
