/-
Torres's formula for links in integral homology 3-spheres.
-/
import Canon.FurtherTheorems.TorresFormula

/-!
# The Torres formula

The Alexander polynomial of a link in an oriented integral homology 3-sphere, with the last variable
set equal to `1`.
-/

open scoped Manifold ContDiff
open AddMonoidAlgebra

namespace FurtherTheorems.TorresFormula

/-- The Torres formula.  Let `L` be a link with `μ = m + 1 ≥ 2` numbered, directed components in an
oriented integral homology 3-sphere, and let `L'` consist of its first `m` components.  The linking
numbers `lᵢ` of the first `m` components with the last one exist and are unique, and `L` and `L'`
have Alexander polynomials `Δ` and `Δ'`, unique up to units.  Up to units, `Δ(t₁, …, t_m, 1)` is
`((t₁^{l₁} - 1) / (t₁ - 1)) Δ'(t₁)` when `μ = 2`, and `(t₁^{l₁} ⋯ t_m^{l_m} - 1) Δ'(t₁, …, t_m)`
when `μ > 2`.

Catalogue: qt-thm-w-part-torres-conditions-1

See more: cimasoni-studying-multivariable-alexander p.7

Convention: equality up to `± t₁^{a₁} ⋯ t_m^{a_m}` is association in the Laurent polynomial ring, whose units are exactly these elements; `single l 1` is the monomial `t₁^{l₁} ⋯ t_m^{l_m}`, and for `m = 1` the variable `t₁` is `single 1 1`, the exponent being the constant function `1`. -/
theorem torres_formula {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (o : Manifold.Orientation (𝓡 3) M)
    {m : ℕ} (hm : 1 ≤ m) (L : Knot.Link (𝓡 3) M (m + 1)) :
    (∀ i : Fin m, ∃! l : ℤ, IsLinkingNumber o L i.castSucc (Fin.last m) l) ∧
      (∃ Δ, IsAlexanderPolynomial o L Δ) ∧
      (∀ Δ₁ Δ₂, IsAlexanderPolynomial o L Δ₁ → IsAlexanderPolynomial o L Δ₂ → Associated Δ₁ Δ₂) ∧
      (∃ Δ', IsAlexanderPolynomial o (L.sublink Fin.castSuccEmb) Δ') ∧
      (∀ Δ₁ Δ₂, IsAlexanderPolynomial o (L.sublink Fin.castSuccEmb) Δ₁ →
        IsAlexanderPolynomial o (L.sublink Fin.castSuccEmb) Δ₂ → Associated Δ₁ Δ₂) ∧
      ∀ (l : Fin m → ℤ) (Δ : AddMonoidAlgebra ℤ (Fin (m + 1) → ℤ))
        (Δ' : AddMonoidAlgebra ℤ (Fin m → ℤ)),
        (∀ i, IsLinkingNumber o L i.castSucc (Fin.last m) (l i)) → IsAlexanderPolynomial o L Δ →
          IsAlexanderPolynomial o (L.sublink Fin.castSuccEmb) Δ' →
            (m = 1 → ∃ P : AddMonoidAlgebra ℤ (Fin m → ℤ),
              P * (single 1 1 - 1) = single l 1 - 1 ∧
                Associated (mapDomain (fun s i => s i.castSucc) Δ) (P * Δ')) ∧
            (2 ≤ m → Associated (mapDomain (fun s i => s i.castSucc) Δ)
              ((single l 1 - 1) * Δ')) :=
  sorry

end FurtherTheorems.TorresFormula
