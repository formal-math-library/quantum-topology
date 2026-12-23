/-
Torres's conditions on the multivariable Alexander polynomial of a link.
-/
import Canon.Alexander.FoxPolynomial
import Canon.Knot.LinkingNumber
import Canon.FurtherTheorems.TorresFormula

/-!
# The Torres conditions

The symmetry of the Alexander polynomial of a link in several variables, and its value when the
last variable is set equal to `1`.

Each theorem has two parts.  The first is about links in the 3-sphere, with the polynomials of Fox
calculus and the linking numbers of Gauss.  The second is about links in any oriented integral
homology 3-sphere, with the polynomials of the universal abelian covering and the linking numbers
read in the first homology.
-/

open scoped Manifold ContDiff
open Metric AddMonoidAlgebra FurtherTheorems.TorresFormula

namespace Knot.Link

/-- Torres symmetry.  Let `L` be a link with at least two numbered, directed components in the
3-sphere.  It has an Alexander polynomial, defined by Fox calculus from any finite presentation
of its group, unique up to the units `± t₁^{a₁} ⋯ t_μ^{a_μ}`, and the polynomial with every
variable replaced by its inverse differs from it by such a unit only.  The same is true of a link
in any oriented integral homology 3-sphere, with the Alexander polynomial of the universal abelian
covering of its complement.

Catalogue: qt-thm-w-torres-symmetry-of-the-multivariable-alexander-p

Convention: equality up to `± t₁^{a₁} ⋯ t_μ^{a_μ}` is association in the Laurent polynomial ring, whose units are exactly these elements.
First proved or stated (we believe): Torres (1953), On the Alexander polynomial; Blanchfield (1957), Intersection theory of manifolds with operators with applications to knot theory. -/
theorem torres_symmetry {μ : ℕ} (hμ : 2 ≤ μ) :
    (∀ L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) μ,
      (∃ Δ, L.IsFoxAlexanderPolynomial Δ) ∧
        (∀ Δ Δ', L.IsFoxAlexanderPolynomial Δ → L.IsFoxAlexanderPolynomial Δ' →
          Associated Δ Δ') ∧
        ∀ Δ, L.IsFoxAlexanderPolynomial Δ →
          Associated (mapDomain (fun s : Fin μ → ℤ => -s) Δ) Δ) ∧
      ∀ {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (L : Link (𝓡 3) M μ),
        Manifold3.IsIntegralHomologySphere (𝓡 3) M →
          (∃ Δ, IsAlexanderPolynomial o L Δ) ∧
            (∀ Δ Δ', IsAlexanderPolynomial o L Δ → IsAlexanderPolynomial o L Δ' →
              Associated Δ Δ') ∧
            ∀ Δ, IsAlexanderPolynomial o L Δ →
              Associated (mapDomain (fun s : Fin μ → ℤ => -s) Δ) Δ :=
  sorry

/-- Torres reduction formula for at least three components.  Let `L` have `m + 1` components,
`m ≥ 2`, and let `L'` consist of the first `m` of them.  Both have Alexander polynomials, unique
up to units, and setting the last variable of that of `L` equal to `1` gives
`(t₁^{l₁} ⋯ t_m^{l_m} - 1) Δ_{L'}` up to a unit, `lᵢ` the linking number of the `i`-th component
with the last.  This holds for links in the 3-sphere, and for links in any oriented integral
homology 3-sphere, where the linking numbers are read in homology and exist and are unique.

Catalogue: qt-thm-w-torres-reduction-formula-for-the-multivariable-a

Convention: equality up to `± t₁^{a₁} ⋯ t_m^{a_m}` is association in the Laurent polynomial ring, whose units are exactly these elements; `μ = m + 1`.
First proved or stated (we believe): Torres (1953), On the Alexander polynomial. -/
theorem torres_reduction {m : ℕ} (hm : 2 ≤ m) :
    (∀ L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1),
      (∃ Δ, L.IsFoxAlexanderPolynomial Δ) ∧
        (∀ Δ₁ Δ₂, L.IsFoxAlexanderPolynomial Δ₁ → L.IsFoxAlexanderPolynomial Δ₂ →
          Associated Δ₁ Δ₂) ∧
        (∃ Δ', (L.sublink Fin.castSuccEmb).IsFoxAlexanderPolynomial Δ') ∧
        (∀ Δ₁ Δ₂, (L.sublink Fin.castSuccEmb).IsFoxAlexanderPolynomial Δ₁ →
          (L.sublink Fin.castSuccEmb).IsFoxAlexanderPolynomial Δ₂ → Associated Δ₁ Δ₂) ∧
        ∀ Δ Δ', L.IsFoxAlexanderPolynomial Δ →
          (L.sublink Fin.castSuccEmb).IsFoxAlexanderPolynomial Δ' →
            Associated (mapDomain (fun (s : Fin (m + 1) → ℤ) (i : Fin m) => s i.castSucc) Δ)
              ((single (fun i : Fin m => L.sphereLinkingNumber i.castSucc (Fin.last m)) 1 - 1) *
                Δ')) ∧
      ∀ {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (L : Link (𝓡 3) M (m + 1)),
        Manifold3.IsIntegralHomologySphere (𝓡 3) M →
          (∀ i : Fin m, ∃! l : ℤ, IsLinkingNumber o L i.castSucc (Fin.last m) l) ∧
            (∃ Δ, IsAlexanderPolynomial o L Δ) ∧
            (∀ Δ₁ Δ₂, IsAlexanderPolynomial o L Δ₁ → IsAlexanderPolynomial o L Δ₂ →
              Associated Δ₁ Δ₂) ∧
            (∃ Δ', IsAlexanderPolynomial o (L.sublink Fin.castSuccEmb) Δ') ∧
            (∀ Δ₁ Δ₂, IsAlexanderPolynomial o (L.sublink Fin.castSuccEmb) Δ₁ →
              IsAlexanderPolynomial o (L.sublink Fin.castSuccEmb) Δ₂ → Associated Δ₁ Δ₂) ∧
            ∀ (l : Fin m → ℤ) (Δ : AddMonoidAlgebra ℤ (Fin (m + 1) → ℤ))
              (Δ' : AddMonoidAlgebra ℤ (Fin m → ℤ)),
              (∀ i, IsLinkingNumber o L i.castSucc (Fin.last m) (l i)) →
                IsAlexanderPolynomial o L Δ →
                  IsAlexanderPolynomial o (L.sublink Fin.castSuccEmb) Δ' →
                    Associated (mapDomain (fun s i => s i.castSucc) Δ) ((single l 1 - 1) * Δ') :=
  sorry

/-- Torres reduction formula for two components.  Let `L` have two components with linking
number `l`, and let `[l]` be the Laurent polynomial with `[l] (t - 1) = t^l - 1`; it is
`1 + t + ⋯ + t^{l-1}` for `l ≥ 0` and `-(t^l + ⋯ + t^{-1})` for `l ≤ 0`.  Then
`Δ_L(t, 1) = ± t^k [l] Δ_{L₁}(t)`; in particular `Δ_L(t, 1) = 0` for `l = 0`.  The polynomials of
`L` and of its first component exist and are unique up to units.  This holds for links in the
3-sphere, and for links in any oriented integral homology 3-sphere, where the linking number is
read in homology and exists and is unique.

Catalogue: qt-thm-w-torres-reduction-formula-for-two-component-links

Convention: one-variable polynomials are written in `ℤ[t^{±1}] = AddMonoidAlgebra ℤ (Fin 1 → ℤ)`, `t^k` being the basis element with value `k`; equality up to `± t^k` is association there.
First proved or stated (we believe): Torres (1953), On the Alexander polynomial. -/
theorem torres_reduction_two :
    (∀ L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
      (∃ Δ, L.IsFoxAlexanderPolynomial Δ) ∧
        (∀ Δ₁ Δ₂, L.IsFoxAlexanderPolynomial Δ₁ → L.IsFoxAlexanderPolynomial Δ₂ →
          Associated Δ₁ Δ₂) ∧
        (∃ Δ', (L.component 0).IsFoxAlexanderPolynomial Δ') ∧
        (∀ Δ₁ Δ₂, (L.component 0).IsFoxAlexanderPolynomial Δ₁ →
          (L.component 0).IsFoxAlexanderPolynomial Δ₂ → Associated Δ₁ Δ₂) ∧
        ∃ P : AddMonoidAlgebra ℤ (Fin 1 → ℤ),
          P * (single (fun _ => 1) 1 - 1) = single (fun _ => L.sphereLinkingNumber 0 1) 1 - 1 ∧
          (0 ≤ L.sphereLinkingNumber 0 1 →
            P = ∑ j ∈ Finset.range (L.sphereLinkingNumber 0 1).toNat,
              single (fun _ => (j : ℤ)) 1) ∧
          (L.sphereLinkingNumber 0 1 ≤ 0 →
            P = -∑ j ∈ Finset.range (-L.sphereLinkingNumber 0 1).toNat,
              single (fun _ => L.sphereLinkingNumber 0 1 + j) 1) ∧
          ∀ Δ Δ', L.IsFoxAlexanderPolynomial Δ → (L.component 0).IsFoxAlexanderPolynomial Δ' →
            Associated (mapDomain (fun (s : Fin 2 → ℤ) (_ : Fin 1) => s 0) Δ) (P * Δ') ∧
              (L.sphereLinkingNumber 0 1 = 0 →
                mapDomain (fun (s : Fin 2 → ℤ) (_ : Fin 1) => s 0) Δ = 0)) ∧
      ∀ {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
        [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (L : Link (𝓡 3) M 2),
        Manifold3.IsIntegralHomologySphere (𝓡 3) M →
          (∃! l : ℤ, IsLinkingNumber o L 0 1 l) ∧
            (∃ Δ, IsAlexanderPolynomial o L Δ) ∧
            (∀ Δ₁ Δ₂, IsAlexanderPolynomial o L Δ₁ → IsAlexanderPolynomial o L Δ₂ →
              Associated Δ₁ Δ₂) ∧
            (∃ Δ', IsAlexanderPolynomial o (L.component 0) Δ') ∧
            (∀ Δ₁ Δ₂, IsAlexanderPolynomial o (L.component 0) Δ₁ →
              IsAlexanderPolynomial o (L.component 0) Δ₂ → Associated Δ₁ Δ₂) ∧
            ∀ l : ℤ, IsLinkingNumber o L 0 1 l → ∃ P : AddMonoidAlgebra ℤ (Fin 1 → ℤ),
              P * (single (fun _ => 1) 1 - 1) = single (fun _ => l) 1 - 1 ∧
                ∀ Δ Δ', IsAlexanderPolynomial o L Δ → IsAlexanderPolynomial o (L.component 0) Δ' →
                  Associated (mapDomain (fun (s : Fin 2 → ℤ) (_ : Fin 1) => s 0) Δ) (P * Δ') :=
  sorry

end Knot.Link
