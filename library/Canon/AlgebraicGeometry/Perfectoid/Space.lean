import Canon.AlgebraicGeometry.Adic.PreAdicSpace
import Mathlib.Geometry.RingedSpace.OpenImmersion
import Mathlib.RingTheory.RingHom.Etale

noncomputable section
open CategoryTheory TopologicalSpace Opposite Topology
universe u v

variable (A : Type u) [CommRing A] [TopologicalSpace A] (p : ℕ) in
/-- A perfectoid Tate ring (Definition 6.1.1): a Tate ring `R`, uniform, Hausdorff and complete
(Cauchy filters converge), with a pseudo-uniformizer `ϖ` such that `ϖᵖ ∣ p` in `R°` and
Frobenius `Φ : R°/ϖ → R°/ϖᵖ, x ↦ xᵖ` is bijective (onto: every `x ∈ R°` is `yᵖ + ϖᵖc`; into:
`yᵖ ∈ ϖᵖR°` forces `y ∈ ϖR°`). The zero ring is perfectoid (`ϖ = 0`); `Spa` of it is empty.
The last conjunct (injectivity of `Φ`) is redundant for `1 ≤ p`: for `ϖ` a unit, `p ≥ 1` and
`y, c ∈ R°` with `yᵖ = ϖᵖc`, some `d ∈ R°` has `y = ϖd`. That lemma, for `R` a
topological ring, is `IsPerfectoidTateRing.exists_powerBounded_eq_mul_of_pow_eq`; for `1 ≤ p`,
`IsPerfectoidTateRing.iff_frobenius_surjective` is the equivalence of this predicate with the
same body without the last conjunct.
For `1 ≤ p` this is Fontaine's form as printed in BMS §3.2, p. 26 (Frobenius surjective on
R°/ϖᵖR°), by `iff_frobenius_surjective`. `p` is any natural number here; both sources fix `p`
prime. Uniformity is in the sense of Scholze–Weinstein, pdf p. 46 (`IsUniformHuberRing`).
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, Definition 6.1.1.
Catalogue: nt-def-perfectoid-ring. -/
def IsPerfectoidTateRing : Prop :=
  IsTateRing A ∧ IsUniformHuberRing A ∧ T2Space A ∧
    (∀ F : Filter A, F.NeBot →
      (∀ V ∈ 𝓝 (0 : A), ∃ S ∈ F, ∀ x ∈ S, ∀ y ∈ S, x - y ∈ V) → ∃ a, F ≤ 𝓝 a) ∧
    ∃ ϖ : A, IsPseudoUniformizer ϖ ∧ (∃ c ∈ powerBounded A, (p : A) = ϖ ^ p * c) ∧
      (∀ x ∈ powerBounded A, ∃ y ∈ powerBounded A, ∃ c ∈ powerBounded A, x = y ^ p + ϖ ^ p * c) ∧
      (∀ y ∈ powerBounded A, (∃ c ∈ powerBounded A, y ^ p = ϖ ^ p * c) →
        ∃ d ∈ powerBounded A, y = ϖ * d)
