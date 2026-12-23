/-
Special expansions of a planar surface, and the operations on loops that they transfer.
-/
import Canon.GoldmanTuraev.AlgebraicOperations
import Canon.GoldmanTuraev.Completion
import Canon.GoldmanTuraev.SurfaceOperations
import Canon.KashiwaraVergne.Associator
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Expansions

An expansion turns loops into series in `x₁, …, xₙ` and free loops into series of cyclic words.
It transfers the completed operations of the surface to operations of degree `-1` on cyclic words.

## Main definitions

* `GoldmanTuraev.IsSpecialExpansion γ θ`, `GoldmanTuraev.IsGroupLikeExpansion γ θ`,
  `GoldmanTuraev.IsInducedMap θ f`.
* `GoldmanTuraev.loopFiltration`, `GoldmanTuraev.pairFiltration`: the filtrations.
* `GoldmanTuraev.completedLoops`: the map `|θ|` on the completed span of free classes.
* `GoldmanTuraev.gradedBracket`, `GoldmanTuraev.gradedCobracket`,
  `GoldmanTuraev.gradedFramedCobracket`: the lowest parts of the transferred operations.
* `GoldmanTuraev.CarriesBracket`, `GoldmanTuraev.CarriesTuraevCobracket`,
  `GoldmanTuraev.CarriesFramedCobracket`: the transferred operation is the given one.
-/

open scoped TensorProduct

noncomputable section

-- Quotients of tensor products of `Finsupp` modules need this depth, Mathlib's own default.
set_option maxSynthPendingDepth 3

namespace GoldmanTuraev

open KV GradedCompletion

variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {P : PlanarSurface n}

/-- The homomorphism `θ` from `π` to series is a **special expansion** for the standard system of
loops `γ`: every value is the exponential of a Lie series, each `θ(γᵢ)` is conjugate to `e^{xᵢ}`
by such an exponential, `θ(γ₁ ⋯ γₙ) = e^{x₁ + ⋯ + xₙ}`, the loops are a standard system, and the
linear term of a value is the homology class: on the loop of a word in the `γᵢ` the coefficient
of `xᵢ` is the exponent sum of the `i`-th generator in the word.

See more: akkn-goldman-turaev-lie p.27
Convention: the source's `exp(-x₀)` with `x₀ = -∑ xᵢ`; the homology class of `γᵢ` is identified with `xᵢ`, so that of the loop of a word has the exponent sums as coordinates; the `γᵢ` generate freely, so every loop is the loop of a word. -/
def IsSpecialExpansion (γ : Fin n → P.Pi) (θ : P.Pi →* Ass K (Fin n)) : Prop :=
  (∀ α, ∃ u ∈ lie K (Fin n), θ α = exp u) ∧
    (∀ i, ∃ v ∈ lie K (Fin n), θ (γ i) = exp v * exp (Ass.gen i) * exp (-v)) ∧
    θ (List.ofFn γ).prod = exp (∑ i, Ass.gen i) ∧
    P.IsStandardSystem γ ∧
    ∀ (w : FreeGroup (Fin n)) (i : Fin n), Ass.coeff [i] (θ (FreeGroup.lift γ w)) =
      Multiplicative.toAdd
        (FreeGroup.lift (fun j => Multiplicative.ofAdd (if j = i then (1 : K) else 0)) w)

/-- The homomorphism `θ` from `π` to series is a **group-like expansion**, the loops `γ` being a
standard system whose homology classes are the letters: every value is the exponential of a Lie
series and its linear term is the homology class of the loop.

See more: akkn-goldman-turaev-lie p.27
Convention: the homology class of `γᵢ` is `xᵢ`, so on the loop of a word in the `γᵢ` the coefficient of `xᵢ` is the exponent sum of the `i`-th generator; the constant term `1` follows from the exponential. -/
def IsGroupLikeExpansion (γ : Fin n → P.Pi) (θ : P.Pi →* Ass K (Fin n)) : Prop :=
  (∀ α, ∃ u ∈ lie K (Fin n), θ α = exp u) ∧
    P.IsStandardSystem γ ∧
    ∀ (w : FreeGroup (Fin n)) (i : Fin n), Ass.coeff [i] (θ (FreeGroup.lift γ w)) =
      Multiplicative.toAdd
        (FreeGroup.lift (fun j => Multiplicative.ofAdd (if j = i then (1 : K) else 0)) w)

/-- The map `f` of free loop classes to series of cyclic words is **induced** by `θ`: the class of
a based loop `α` goes to `|θ(α)|`.

See more: akkn-goldman-turaev-lie p.27
Convention: the surface is path connected, so every free class comes from a based loop and `f` is unique. -/
def IsInducedMap (θ : P.Pi →* Ass K (Fin n))
    (f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n)) : Prop :=
  ∀ α, f (P.classOf α) = Ass.cyclicClass (θ α)

variable (K P) in
/-- The filtration of `K|π|` by the images of the powers of the augmentation ideal of `Kπ`: the
span of the classes of `h (g₁ - 1) ⋯ (g_m - 1)`.

See more: akkn-goldman-turaev-lie p.26 -/
def loopFiltration (m : ℕ) : Submodule K (LoopModule K P) :=
  Submodule.span K {x | ∃ (h : P.Pi) (g : Fin m → P.Pi), x = Finsupp.mapDomain P.classOf
    (MonoidAlgebra.of K P.Pi h *
      (List.ofFn fun i => MonoidAlgebra.of K P.Pi (g i) - 1).prod).coeff}

variable (K P) in
/-- The filtration of the square of `K|π|` by the sums of `F_a ⊗ F_b` with `a + b = m`.

See more: akkn-goldman-turaev-lie p.26 -/
def pairFiltration (m : ℕ) : Submodule K (LoopModule K P ⊗[K] LoopModule K P) :=
  Submodule.span K {z | ∃ a b x y, a + b = m ∧ x ∈ loopFiltration K P a ∧
    y ∈ loopFiltration K P b ∧ z = x ⊗ₜ[K] y}

/-- The class of the product of the `γᵢ - 1` along a word in the cyclic word `u`. -/
def wordLift (γ : Fin n → P.Pi) (u : Cycle (Fin n)) : LoopModule K P :=
  Finsupp.mapDomain P.classOf
    ((cycleWord u).map fun i => MonoidAlgebra.of K P.Pi (γ i) - 1).prod.coeff

/-- The linear extension of a map of free loop classes to series of cyclic words. -/
def extendLoops (f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n)) :
    LoopModule K P →ₗ[K] CyclicSeries K (Fin n) :=
  Finsupp.linearCombination K f

/-- The map `|θ|` on the completion of `K|π|`, for the map `f` of free classes induced by an
expansion `θ`: the coefficient at a cyclic word of length `m` is read on a representative in
`K|π|/F_{m+1}`.  For a group-like expansion it is the isomorphism of filtered spaces of the
completion with `|A|` that extends `f`.

See more: akkn-goldman-turaev-lie p.27
Convention: defined for every `f`; for one induced by a group-like expansion the representative does not matter. -/
def completedLoops (f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n))
    (s : filtrationCompletion (loopFiltration K P)) : CyclicSeries K (Fin n) :=
  fun c => extendLoops f (Quotient.out (s.1 (c.length + 1))) c

/-- The coefficient of a pair of cyclic words in the image of an element of the square. -/
def pairCoeff (f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n))
    (cd : Cycle (Fin n) × Cycle (Fin n)) : LoopModule K P ⊗[K] LoopModule K P →ₗ[K] K :=
  TensorProduct.lift ((LinearMap.mul K K).compl₁₂ (LinearMap.proj cd.1 ∘ₗ extendLoops f)
    (LinearMap.proj cd.2 ∘ₗ extendLoops f))

/-- The part of length `|u| + |v| - 1` of the image of the bracket of the lifts of cyclic words `u`
and `v`, extended degreewise. -/
def leadingBracket (γ : Fin n → P.Pi)
    (f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n))
    (br : LoopModule K P →ₗ[K] LoopModule K P →ₗ[K] LoopModule K P) :
    CyclicSeries K (Fin n) → CyclicSeries K (Fin n) → CyclicSeries K (Fin n) :=
  extendBracket fun u v c => extendLoops f (br (wordLift γ u) (wordLift γ v)) c

/-- The part of total length `|u| - 1` of the image of the cobracket of the lift of a cyclic word
`u`, extended degreewise. -/
def leadingCobracket (γ : Fin n → P.Pi)
    (f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n))
    (δ : LoopModule K P → LoopModule K P ⊗[K] LoopModule K P) :
    CyclicSeries K (Fin n) → Cycle (Fin n) × Cycle (Fin n) → K :=
  extendCobracket fun u cd => pairCoeff f cd (δ (wordLift γ u))

/-- The **associated graded bracket** of degree `-1`, the bracket of Kirillov, Kostant and
Souriau: the lowest part of the bracket `{ , }` of loops, minus Goldman's, transferred by the
special expansion `θ`, whose map of free classes is `f`.  The lift of a cyclic word `u`, a product
of the `γᵢ - 1`, goes to `u` up to longer words; so on `u`, `v` it is the part of length
`|u| + |v| - 1` of the image of the bracket of the lifts.

See more: akkn-goldman-turaev-lie p.3
Convention: it is the same for all special expansions, which is not part of the definition. The cyclic words are a basis and the operation is extended degreewise. -/
def gradedBracket {γ : Fin n → P.Pi} {θ : P.Pi →* Ass K (Fin n)}
    {f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n)}
    (_hθ : IsSpecialExpansion γ θ) (_hf : IsInducedMap θ f) :
    CyclicSeries K (Fin n) → CyclicSeries K (Fin n) → CyclicSeries K (Fin n) :=
  leadingBracket γ f (curveBracket K P)

/-- The **associated graded cobracket** of degree `-1` on `|A|/K1`: the lowest part of Turaev's
cobracket transferred by the special expansion `θ`.  On a cyclic word `u` it is the part of
total length `|u| - 1` of the image of the cobracket of its lift; it has no coefficient at a pair
with an empty word.

See more: akkn-goldman-turaev-lie p.3
Convention: as for the bracket. The square of `|A|/K1` is the space of coefficients at pairs of nonempty words; on these the representative taken for a value of the cobracket does not matter, as `f` sends `1` to the empty word. -/
def gradedCobracket {γ : Fin n → P.Pi} {θ : P.Pi →* Ass K (Fin n)}
    {f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n)}
    (_hθ : IsSpecialExpansion γ θ) (_hf : IsInducedMap θ f) :
    CyclicSeries K (Fin n) → Cycle (Fin n) × Cycle (Fin n) → K :=
  fun a cd => if cd.1.length = 0 ∨ cd.2.length = 0 then 0
    else leadingCobracket γ f (fun x => Quotient.out (turaevCobracket K P x)) a cd

/-- The **associated graded framed cobracket** of degree `-1` on `|A|`: the lowest part of the
framed cobracket `δ⁺` transferred by the special expansion `θ`, read at all pairs of cyclic words.

See more: akkn-goldman-turaev-lie p.3
Convention: as for the bracket, for the blackboard framing. -/
def gradedFramedCobracket {γ : Fin n → P.Pi} {θ : P.Pi →* Ass K (Fin n)}
    {f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n)}
    (_hθ : IsSpecialExpansion γ θ) (_hf : IsInducedMap θ f) :
    CyclicSeries K (Fin n) → Cycle (Fin n) × Cycle (Fin n) → K :=
  leadingCobracket γ f (framedTuraevCobracket K P)

/-- The group-like expansion `θ`, whose map of free classes is `f`, **carries the bracket** `{ , }`
of loops to `B`: the continuous extension of the bracket to the completion, of filtration degree
`-1`, corresponds to `B` under `|θ|`.  So `B` is the transferred bracket `{ , }_θ`.

See more: akkn-goldman-turaev-lie p.27
See more: akkn-goldman-turaev-lie p.26
Convention: `{ , }_θ = B` as a predicate; as `|θ|` is bijective it fixes `B`. Goldman's bracket, minus this one, is then carried to `-B`. -/
def CarriesBracket (γ : Fin n → P.Pi) (θ : P.Pi →* Ass K (Fin n))
    (f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n))
    (B : CyclicSeries K (Fin n) → CyclicSeries K (Fin n) → CyclicSeries K (Fin n)) : Prop :=
  let F := loopFiltration K P
  let L := filtrationCompletion.filtration F
  IsGroupLikeExpansion γ θ ∧ IsInducedMap θ f ∧
    ∃ br' : filtrationCompletion F →ₗ[K] filtrationCompletion F →ₗ[K] filtrationCompletion F,
      (∀ x y, br' (filtrationCompletion.of F x) (filtrationCompletion.of F y) =
        filtrationCompletion.of F (curveBracket K P x y)) ∧
      (∀ s t p q, s ∈ L p → t ∈ L q → br' s t ∈ L (p + q - 1)) ∧
      ∀ s t, completedLoops f (br' s t) = B (completedLoops f s) (completedLoops f t)

/-- The continuous extension of the map `δ` to the completions, with values in the square modulo
`N`, of filtration degree `-1`, corresponds to `D` under `|θ|` on the pairs of cyclic words in
`S`. -/
def CarriesModulo (f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n))
    (N : Submodule K (LoopModule K P ⊗[K] LoopModule K P))
    (δ : LoopModule K P →ₗ[K] (LoopModule K P ⊗[K] LoopModule K P) ⧸ N)
    (D : CyclicSeries K (Fin n) → Cycle (Fin n) × Cycle (Fin n) → K)
    (S : Set (Cycle (Fin n) × Cycle (Fin n))) : Prop :=
  let F := loopFiltration K P
  let G := fun m => (pairFiltration K P m).map N.mkQ
  ∃ δ' : filtrationCompletion F →ₗ[K] filtrationCompletion G,
    (∀ x, δ' (filtrationCompletion.of F x) = filtrationCompletion.of G (δ x)) ∧
    (∀ s m, s ∈ filtrationCompletion.filtration F m →
      δ' s ∈ filtrationCompletion.filtration G (m - 1)) ∧
    ∀ s m cd, cd ∈ S → cd.1.length + cd.2.length < m →
      ∀ a, (G m).mkQ (N.mkQ a) = (δ' s).1 m → pairCoeff f cd a = D (completedLoops f s) cd

/-- The group-like expansion `θ`, whose map of free classes is `f`, **carries Turaev's cobracket**
to `D`: the continuous extension of the cobracket to the completions, of filtration degree `-1`,
corresponds to `D` under `|θ| ⊗ |θ|`.

See more: akkn-goldman-turaev-lie p.27
See more: akkn-goldman-turaev-lie p.26
Convention: `δ_θ = D` as a predicate; the square of `|A|/K1` is the space of coefficients at pairs of nonempty words, so `D` is compared on these. -/
def CarriesTuraevCobracket (γ : Fin n → P.Pi) (θ : P.Pi →* Ass K (Fin n))
    (f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n))
    (D : CyclicSeries K (Fin n) → Cycle (Fin n) × Cycle (Fin n) → K) : Prop :=
  IsGroupLikeExpansion γ θ ∧ IsInducedMap θ f ∧
    CarriesModulo f (trivialPairs K P) (turaevCobracket K P) D
      {cd | cd.1.length ≠ 0 ∧ cd.2.length ≠ 0}

/-- The group-like expansion `θ`, whose map of free classes is `f`, **carries the framed
cobracket** `δ⁺` to `D`: the continuous extension of `δ⁺` to the completions, of filtration degree
`-1`, corresponds to `D` under `|θ| ⊗ |θ|` at all pairs of cyclic words.  So `D` is `δ⁺_θ`.

See more: akkn-goldman-turaev-lie p.27
See more: akkn-goldman-turaev-lie p.26
Convention: `δ⁺_θ = D` as a predicate; as `|θ|` is bijective it fixes `D`. -/
def CarriesFramedCobracket (γ : Fin n → P.Pi) (θ : P.Pi →* Ass K (Fin n))
    (f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n))
    (D : CyclicSeries K (Fin n) → Cycle (Fin n) × Cycle (Fin n) → K) : Prop :=
  IsGroupLikeExpansion γ θ ∧ IsInducedMap θ f ∧
    CarriesModulo f ⊥ ((⊥ : Submodule K _).mkQ ∘ₗ framedTuraevCobracket K P) D Set.univ

end GoldmanTuraev

end
