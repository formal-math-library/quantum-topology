import Canon.NumberTheory.LocalField.LubinTate
import Canon.NumberTheory.LocalField.LubinTate.Perfectoid
import Mathlib.LinearAlgebra.Basis.Defs

noncomputable section

namespace LubinTateModule

universe u

variable {A : Type*} [CommRing A] {ϖ : A} (M : LubinTateModule A ϖ) (R : Type u) [CommRing R]
  [UniformSpace R] [Algebra A R]

/-- The action `a · x = [a]_F(x)` of `A = O_F` on `LT_C(R, R⁺) = R°°`: the series `[a]_F` with
coefficients mapped to `R`, evaluated at `x` (Mathlib's `PowerSeries.eval₂`). `R` is the ring
`R⁺` of integral elements (`𝒪_C` for `C`), complete, Hausdorff and linearly topologised, so for
`x` topologically nilpotent this is the sum `∑ c_k x^k` of the series (`PowerSeries.hasSum_eval₂`).
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, §15.1, unnumbered (prose after
the definition of LT).
Catalogue: nt-con-lubin-tate-tower. -/
def smulEval [IsUniformAddGroup R] [IsTopologicalRing R] [IsLinearTopology R R]
    [CompleteSpace R] [T2Space R] (a : A) (x : R) :
    R :=
  PowerSeries.eval₂ (RingHom.id R) x (PowerSeries.map (algebraMap A R) (M.smul a))

/-- The Lubin–Tate tower `LT̃_C = lim_{[ϖ]} LT_C`, by its `(R, R⁺)`-points: the sequences
`(x_n)_{n ≥ 0}` of topologically nilpotent elements of `R = R⁺` (points of `LT_C`, i.e. of the
open unit disc `D_C`) with `[ϖ]_F(x_{n+1}) = x_n`. This is the universal cover, not the Tate module:
`x_0` is arbitrary (`T(LT)` is the part with `x_0 = 0`). For `F = ℚ_p`, `LT = 𝔾̂_m`, it is the
perfectoid disc `D̃_C = lim_{x ↦ (1 + x)^p - 1} D_C`. Over a ring without nonzero topologically
nilpotent elements (discrete `ℤ`) it is the single point `0`. It is the universal cover
`G̃(R) = lim_{×ϖ} G(R)` of the underlying formal `A`-module (`FormalAModule.universalCover`, notion
nt-con-universal-cover-of-a-lubin-tate-formal-group), read at the test rings `R = R⁺` above, where
`[ϖ]_F(x_{n+1})` is `M.smulEval R ϖ (x (n + 1))`.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, §15.1, unnumbered (prose after
the definition of LT).
Catalogue: nt-con-lubin-tate-tower. -/
def perfectoidTower [IsUniformAddGroup R] [IsTopologicalRing R] [IsLinearTopology R R]
    [CompleteSpace R] [T2Space R] :
    Set (ℕ → R) :=
  M.toFormalAModule.universalCover R ϖ

/-- The alternating map `λ : LT̃ⁿ → 𝔾̂̃_m` underlying the norm map `N_{F/ℚ_p}`, as a morphism over
the base: `λ` is the universal alternating map of [Hed14], `LT̃ⁿ → ∧ⁿ LT̃ ≅ 𝔾̂̃_m`, `n` the
`ℤ_p`-rank `d = [F : ℚ_p]` of `O_F`, tied to `A` by `|A / p| = p ^ d` (`|O_F / p| = p^{[F : ℚ_p]}`),
`p` the residue characteristic (`ϖ ∣ p` in `A`). It is carried by its
points: a component `λ_S : LT̃(S)ᵈ → 𝔾̂̃_m(S)` for every test ring `S` over the base `R` (`𝒪_C`),
i.e. every complete Hausdorff linearly topologised `R`-algebra `S` with continuous structure map
(`S = R⁺` of a test object over `(C, 𝒪_C)`, where `+_F` and `[a]_F` are sums of series), natural
for continuous `R`-algebra maps `S → S'` (hence `A`-algebra maps). Each `λ_S` lands in
`𝔾̂̃_m(S) = lim_{[p]} S°°` (`[p]_{𝔾̂_m}(y) = (1 + y)^p - 1`, computed as
`FormalGroup.nsmulEval`), is continuous on `LT̃(S)ᵈ` for the product topologies (with additivity
this gives `ℤ_p`-multilinearity when `A = O_F`), is additive in each variable (`+_F` to
`+_{𝔾̂_m}`, coordinatewise), vanishes when two arguments agree, and maps `T(LT)(S)ᵈ` into
`T(𝔾̂_m)(S)` (`λ(x)_0 = 0` when every `x_i 0 = 0`). At the base it is non-degenerate on Tate
modules: when `R ≠ 0` some `x ∈ T(LT)ᵈ` has `λ(x)_1 ≠ 0`, i.e. `λ(x) ∉ p·T(𝔾̂_m)`; with the
Tate-module law, continuity and alternation this makes `λ_R` on `T(LT)ᵈ` equal to `c·det` with
`c ∈ ℤ_p^×`, which for `R = 𝒪_C` says `∧ⁿ T(LT) ≅ T(𝔾̂_m)` (the universality of [Hed14] on Tate
modules); `p·λ` and `p⁻¹·λ` are excluded. Non-degeneracy is asked at the base only: over a test
ring without Tate points (discrete `ℤ`) it would fail. The family lives one universe up (`S`
ranges over `Type u`, the universe of `R`).
Mathlib has neither exterior powers of `p`-divisible groups nor adic spaces.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, §15.1, unnumbered (prose,
pp. 132-133).
Catalogue: nt-con-norm-map-from-a-lubin-tate-group-to-the-formal-multiplicativ. -/
structure NormMap [IsUniformAddGroup R] [IsTopologicalRing R] [IsLinearTopology R R]
    [CompleteSpace R] [T2Space R]
    (p : ℕ) [Fact p.Prime] (d : ℕ) where
  /-- The component `λ_S : LT̃(S)ᵈ → 𝔾̂̃_m(S)` on sequences, at a test ring `S` over `R`. -/
  toFun (S : Type u) [CommRing S] [UniformSpace S] [IsUniformAddGroup S]
    [IsTopologicalRing S] [IsLinearTopology S S] [CompleteSpace S] [T2Space S] [Algebra R S]
    [ContinuousSMul R S] [Algebra A S] [IsScalarTower A R S] :
    (Fin d → ℕ → S) → ℕ → S
  /-- `p` is the residue characteristic of `A = O_F`: `ϖ ∣ p`. -/
  natCast_mem_span : (p : A) ∈ Ideal.span {ϖ}
  /-- `d = [F : ℚ_p]`: `|A / p| = p ^ d`, as `|O_F / p| = p^{[F : ℚ_p]}`. -/
  card_quotient_natCast : Nat.card (A ⧸ Ideal.span {(p : A)}) = p ^ d
  /-- `λ_S` is continuous on `LT̃(S)ᵈ` for the product topologies. -/
  continuousOn (S : Type u) [CommRing S] [UniformSpace S] [IsUniformAddGroup S]
    [IsTopologicalRing S] [IsLinearTopology S S] [CompleteSpace S] [T2Space S] [Algebra R S]
    [ContinuousSMul R S] [Algebra A S] [IsScalarTower A R S] :
    ContinuousOn (toFun S) (Set.univ.pi fun _ ↦ M.perfectoidTower S)
  /-- `λ_S(x) ∈ 𝔾̂̃_m(S)`: topologically nilpotent terms with `[p]_{𝔾̂_m}(y_{n+1}) = y_n`. -/
  mapsTo (S : Type u) [CommRing S] [UniformSpace S] [IsUniformAddGroup S]
    [IsTopologicalRing S] [IsLinearTopology S S] [CompleteSpace S] [T2Space S] [Algebra R S]
    [ContinuousSMul R S] [Algebra A S] [IsScalarTower A R S]
    (x : Fin d → ℕ → S) (hx : ∀ i, x i ∈ M.perfectoidTower S) :
    (∀ n, IsTopologicallyNilpotent (toFun S x n)) ∧
      ∀ n, (FormalGroup.𝔾ₘ (R := ℤ)).nsmulEval (toFun S x (n + 1)) p = toFun S x n
  /-- Additivity in the `i`-th variable: `λ(…, x_i +_F y, …) = λ(…, x_i, …) +_{𝔾̂_m} λ(…, y, …)`. -/
  map_add (S : Type u) [CommRing S] [UniformSpace S] [IsUniformAddGroup S]
    [IsTopologicalRing S] [IsLinearTopology S S] [CompleteSpace S] [T2Space S] [Algebra R S]
    [ContinuousSMul R S] [Algebra A S] [IsScalarTower A R S]
    (x : Fin d → ℕ → S) (i : Fin d) (y : ℕ → S) (hx : ∀ j, x j ∈ M.perfectoidTower S)
    (hy : y ∈ M.perfectoidTower S) :
    toFun S (Function.update x i fun n ↦ M.law.toFormalGroup.evalAdd (x i n) (y n)) =
      fun n ↦
        (FormalGroup.𝔾ₘ (R := ℤ)).evalAdd (toFun S x n) (toFun S (Function.update x i y) n)
  /-- `λ_S` is alternating: `λ(x) = 0` when `x_i = x_j` for some `i ≠ j`. -/
  map_eq_zero_of_eq (S : Type u) [CommRing S] [UniformSpace S] [IsUniformAddGroup S]
    [IsTopologicalRing S] [IsLinearTopology S S] [CompleteSpace S] [T2Space S] [Algebra R S]
    [ContinuousSMul R S] [Algebra A S] [IsScalarTower A R S]
    (x : Fin d → ℕ → S) (hx : ∀ j, x j ∈ M.perfectoidTower S) (i j : Fin d) (hij : i ≠ j)
    (h : x i = x j) : toFun S x = 0
  /-- `λ_S` maps `T(LT)(S)ᵈ` into `T(𝔾̂_m)(S)`: `λ(x)_0 = 0` when `x_i 0 = 0` for every `i`. -/
  map_tateModule (S : Type u) [CommRing S] [UniformSpace S] [IsUniformAddGroup S]
    [IsTopologicalRing S] [IsLinearTopology S S] [CompleteSpace S] [T2Space S] [Algebra R S]
    [ContinuousSMul R S] [Algebra A S] [IsScalarTower A R S]
    (x : Fin d → ℕ → S) (hx : ∀ i, x i ∈ M.perfectoidTower S ∧ x i 0 = 0) : toFun S x 0 = 0
  /-- Naturality: for a continuous `R`-algebra map `f : S → S'`, `λ_{S'}(f ∘ x) = f ∘ λ_S(x)`. -/
  toFun_comp (S : Type u) [CommRing S] [UniformSpace S] [IsUniformAddGroup S]
    [IsTopologicalRing S] [IsLinearTopology S S] [CompleteSpace S] [T2Space S] [Algebra R S]
    [ContinuousSMul R S] [Algebra A S] [IsScalarTower A R S]
    (S' : Type u) [CommRing S'] [UniformSpace S'] [IsUniformAddGroup S'] [IsTopologicalRing S']
    [IsLinearTopology S' S'] [CompleteSpace S'] [T2Space S'] [Algebra R S'] [ContinuousSMul R S']
    [Algebra A S'] [IsScalarTower A R S'] (f : S →ₐ[R] S') (hf : Continuous f)
    (x : Fin d → ℕ → S) (hx : ∀ i, x i ∈ M.perfectoidTower S) :
    toFun S' (fun i n ↦ f (x i n)) = fun n ↦ f (toFun S x n)
  /-- Non-degeneracy on Tate modules, at the base `R`: for `R ≠ 0`, some `x ∈ T(LT)(R)ᵈ` has
  `λ_R(x) ∈ T(𝔾̂_m)` and `λ_R(x)_1 ≠ 0`. -/
  exists_tateModule_ne_zero (h : Nontrivial R) : ∃ x : Fin d → ℕ → R,
    (∀ i, x i ∈ M.perfectoidTower R ∧ x i 0 = 0) ∧ toFun R x 0 = 0 ∧ toFun R x 1 ≠ 0

variable {M R} {p d : ℕ} [Fact p.Prime] {Z : Type*} [CommRing Z] [Algebra Z A]

/-- The norm map `N_{F/ℚ_p} : LT̃_C → D̃_C = 𝔾̂̃_{m,C}`, `N(x) = λ(α₁x, …, α_d x)` for a basis
`α₁, …, α_d` of `O_F` over `ℤ_p` (here of `A` over `Z`), `α_i x = [α_i]_F(x)` coordinatewise,
on points with values in `R = R⁺` (`𝒪_C`), where `[α_i]_F(x)` is the sum of the series. It
is equivariant for the field norm, `N(a x) = Nm_{F/ℚ_p}(a) N(x)`, changes by `det` of the base
change under another basis, and induces the map `LT̃*_C/F^× → D̃*_C/ℚ_p^×` (statements). For
`F = ℚ_p` (`d = 1`, `α₁ = 1`, `LT = 𝔾̂_m`, `λ = id`) it is the identity. It is read on the base
component `λ_R` of `Λ`; on another test ring `S` it is the same formula with `λ_S`.
See more: Scholze–Weinstein, Berkeley lectures on p-adic geometry, §15.1, unnumbered (prose,
pp. 132-133).
Catalogue: nt-con-norm-map-from-a-lubin-tate-group-to-the-formal-multiplicativ. -/
def NormMap.norm [IsUniformAddGroup R] [IsTopologicalRing R] [IsLinearTopology R R]
    [CompleteSpace R] [T2Space R]
    (Λ : M.NormMap R p d) (α : Module.Basis (Fin d) Z A) (x : ℕ → R) : ℕ → R :=
  Λ.toFun R fun i n ↦ M.smulEval R (α i) (x n)

end LubinTateModule
