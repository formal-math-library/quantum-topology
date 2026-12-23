import Canon.AlgebraicGeometry.Perverse.IntersectionComplex.Basic
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.RootSystem.Reduced
import Mathlib.RingTheory.Ideal.Colon

universe u₁ u₂

open CategoryTheory

namespace RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- A Bala–Carter datum `(L, λ)` for the split reductive group `G_ℤ ⊇ T_ℤ` with root datum `P`:
a Levi factor `L ⊇ T_ℤ`, given by its roots `Φ_L = {α : ⟨α, μ⟩ = 0}` for a cocharacter `μ`, and a
cocharacter `λ` of `T_ℤ ∩ L'` (a multiple lies in the span of the coroots of `L`), such that two
sums of root spaces `𝔤_α` of `𝔩' = Lie L'`, selected by the pairing of `α` with `λ`, have the
same rank. `(T, 0)` is a datum (the zero orbit). The root datum is that of a split reductive
group: finitely many roots, reduced, finitely generated lattices.
See more: Bezrukavnikov–Mirković–Rumynin, *Localization of modules for a semisimple Lie algebra in
prime characteristic*, §7.1, unnumbered, p. 33.
Catalogue: rt-def-bala-carter-datum. -/
structure BalaCarterDatum (P : RootDatum ι M N) [Finite ι] [Module.Finite ℤ M]
    [Module.Finite ℤ N] [P.IsReduced] where
  /-- The roots `Φ_L` of the Levi factor `L`. -/
  levi : Set ι
  /-- `L` is the centraliser of a cocharacter `μ`: `Φ_L = {α ∈ Φ : ⟨α, μ⟩ = 0}`. -/
  isLevi : ∃ μ : N, ∀ i, i ∈ levi ↔ P.toLinearMap (P.root i) μ = 0
  /-- The cocharacter `λ`. -/
  cochar : N
  /-- `λ` is a cocharacter of `T ∩ L'`: a nonzero multiple lies in the span of the coroots of
  `L`. -/
  cochar_mem : ∃ m : ℤ, m ≠ 0 ∧ m • cochar ∈ Submodule.span ℤ (P.coroot '' levi)
  /-- `rank (𝔩')_0 = rank (𝔩')_2`. -/
  rank_eq : Module.finrank ℤ (Submodule.span ℤ (P.coroot '' levi)) +
      {i | i ∈ levi ∧ P.toLinearMap (P.root i) cochar = 0}.ncard =
    {i | i ∈ levi ∧ P.toLinearMap (P.root i) cochar = 2}.ncard

end RootPairing

namespace Submodule

/-- A point of `Mod~^{-i}_n` over the bundle `M`: a complete flag of modifications
`M' = M_0 ⊂ M_1 ⊂ ⋯ ⊂ M_i = M` of subsheaves with each `M_j / M_{j-1}` simple (a skyscraper
`k_x`), i.e. `M_{j-1} ⋖ M_j`: a `CompositionSeries (Submodule R M)` of length `i` ending at `⊤`.
For `i = 0` it is the trivial flag `M' = M`.
See more: Frenkel–Gaitsgory–Vilonen, *Whittaker patterns in the geometry of moduli spaces of
bundles on curves*, proof of Proposition 1.5, p. 5.
Catalogue: rt-con-perverse-sheaf-spr-via-small-resolution-filtered-modificatio. -/
structure FilteredModification (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    (i : ℕ) where
  /-- The flag `j ↦ M_j`. -/
  step : Fin (i + 1) → Submodule R M
  /-- The flag ends at `M_i = M`. -/
  step_last : step (Fin.last i) = ⊤
  /-- Each `M_j / M_{j-1}` is simple. -/
  covBy : ∀ j : Fin i, step j.castSucc ⋖ step j.succ

namespace FilteredModification

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {i : ℕ}

/-- The map `p : Mod~^{-i}_n → Mod^{-i}_n` forgetting the middle terms: the modification
`M' = M_0 ⊂ M` (with `M / M'` of length `i`).
See more: Frenkel–Gaitsgory–Vilonen, *Whittaker patterns in the geometry of moduli spaces of
bundles on curves*, proof of Proposition 1.5, p. 5.
Catalogue: rt-con-perverse-sheaf-spr-via-small-resolution-filtered-modificatio. -/
def toModification (c : FilteredModification R M i) : Submodule R M :=
  c.step 0

/-- The map `s̃upp : Mod~^{-i}_n → X^i`: the `j`-th point is the support of the skyscraper
`M_j / M_{j-1}`, the maximal ideal annihilating it, `{r | r • M_j ⊆ M_{j-1}}`.
See more: Frenkel–Gaitsgory–Vilonen, *Whittaker patterns in the geometry of moduli spaces of
bundles on curves*, proof of Proposition 1.5, p. 5.
Catalogue: rt-con-perverse-sheaf-spr-via-small-resolution-filtered-modificatio. -/
def support (c : FilteredModification R M i) (j : Fin i) : Ideal R :=
  (c.step j.castSucc).colon (c.step j.succ : Set M)

end FilteredModification

end Submodule

namespace CategoryTheory.Triangulated.PerverseFourFunctorFormalism

open Limits

variable {C : Type u₁} [Category C] [HasTerminal C] {D : C → Type u₂} [∀ X, Category (D X)]
  [∀ X, Preadditive (D X)] [∀ X, Limits.HasZeroObject (D X)] [∀ X, HasShift (D X) ℤ]
  [∀ X (n : ℤ), (shiftFunctor (D X) n).Additive] [∀ X, Pretriangulated (D X)]

/-- The Springer sheaf `Spr = p_!(ℚ_ℓ(i(n−1)/2))[i(n−1)]` on `Mod^{-i}_n`: `p_!` of the constant
sheaf `a^*Λpt` on `Mod~^{-i}_n` (`a : Mod~^{-i}_n ⟶ pt`, `Λpt = ℚ_ℓ(i(n−1)/2)` on the point),
shifted by `i(n−1) = dim Mod~^{-i}_n − dim Bun_n` after the pushforward; perverse after the
shift `n²(g−1)`. `p` is meant to be the small proper map `p : Mod~^{-i}_n → Mod^{-i}_n`; that
requirement is not carried: `p` is any morphism.
See more: Frenkel–Gaitsgory–Vilonen, *Whittaker patterns in the geometry of moduli spaces of
bundles on curves*, proof of Proposition 1.5, p. 5.
Catalogue: rt-con-perverse-sheaf-spr-via-small-resolution-filtered-modificatio. -/
noncomputable def springerSheaf (P : PerverseFourFunctorFormalism C D) {Y X : C} (p : Y ⟶ X)
    (Λpt : D (⊤_ C)) (i n : ℕ) : D X :=
  ((P.pushforwardProper p).obj ((P.pullback (terminal.from Y)).obj Λpt))⟦(i : ℤ) * ((n : ℤ) - 1)⟧

end CategoryTheory.Triangulated.PerverseFourFunctorFormalism
