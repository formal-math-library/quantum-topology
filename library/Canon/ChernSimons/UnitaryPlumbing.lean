/-
The surgery formula for the U(N) Witten–Reshetikhin–Turaev invariant of a plumbed 3-manifold.
-/
import Canon.GPPV.SurgerySum
import Canon.GukovManolescu.Plumbing
import Canon.LinearAlgebra.Matrix.Inertia
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The U(N) invariant of plumbed 3-manifolds

The Witten–Reshetikhin–Turaev invariant of a plumbed 3-manifold is the value of the plumbing link
with the Kirby colour on each component, over the values of the unknots of framing `±1` that
normalise it.  The colours of `U(N)` at level `k` are strictly increasing weights, up to translation
by `l = k + N`.  For even `k` the theory has a fermion, and the invariant is one of spin manifolds:
the Kirby colour has two parts, told apart by the braiding with the fermion, and a spin structure,
a characteristic sublink of the surgery link, chooses one of them on each component.

## Main definitions

* `ChernSimons.unitarySMatrix`: the modular `S`-matrix of `U(N)` at level `k`.
* `ChernSimons.unitaryColours`: the colours of `U(N)` at level `k` of one degree.
* `ChernSimons.unitaryLinkValue`: the value of a coloured plumbing link.
* `ChernSimons.unitaryKirbySum`: its value summed over the colours of the components.
* `ChernSimons.unitaryPlumbingValue`: the invariant of a plumbed rational homology sphere.
* `ChernSimons.IsSurgeryChain`: a linear chain replacing a rational surgery coefficient.
* `ChernSimons.seifertStar`: the star of linear chains presenting a Seifert fibred manifold.
-/

open Finset
open scoped Real

namespace ChernSimons

/-- The entry `S_{ab}` of the modular `S`-matrix of `U(N)` at level `k`, on weights `a`, `b`
shifted by `ρ`: `i^(N(N-1)/2) l^(-N/2) det (exp (-2πi a_i b_j / l))`, `l = k + N`.  It is the
representing matrix of the single element `(p, q; r, s) = (0, 1; -1, 0)` of `SL(2, ℤ)`, the one
that evaluates unknots and Hopf links.

See more: akmv-topological-vertex p.5; marino-chern-simons-theory p.6; marino-chern-simons-theory p.10
Convention: the S-matrix alone, p.6 at `(p, q; r, s) = (0, 1; -1, 0)`: one `n`, Rademacher phase `1`; `U(N)` in orthonormal coordinates, both lattices `ℤ^N`, where the Weyl sum is a determinant; `k + N` is `l`; meant on tuples of distinct classes mod `l`, given at every real tuple. -/
noncomputable def unitarySMatrix (N k : ℕ) (a b : Fin N → ℝ) : ℂ :=
  Complex.I ^ (N * (N - 1) / 2) / ((Real.sqrt ((k + N : ℕ) : ℝ) : ℂ)) ^ N *
    (Matrix.of fun i j : Fin N =>
      Complex.exp (-(2 * π * Complex.I * ((a i : ℂ) * (b j : ℂ))) / ((k + N : ℕ) : ℂ))).det

/-- The vacuum `ρ` of `U(N)`: the centred exponents `i - (N - 1)/2`. -/
noncomputable def weylVector (N : ℕ) (i : Fin N) : ℝ :=
  (i : ℝ) - ((N : ℝ) - 1) / 2

/-- The twist `exp (πi (|a|² - |ρ|²) / l)` of the colour `a` of `U(N)` at level `k`. -/
noncomputable def unitaryTwist (N k : ℕ) (a : Fin N → ℝ) : ℂ :=
  Complex.exp (π * Complex.I *
    ((∑ i, (a i : ℂ) ^ 2) - ∑ i, (weylVector N i : ℂ) ^ 2) / ((k + N : ℕ) : ℂ))

/-- The colours of `U(N)` at level `k` of degree `s`, with `l = k + N`: the tuples
`a_1 < ⋯ < a_N < a_1 + l` that differ from `ρ + (k + 1) s / 2 (1, …, 1)` by integers.  The product
with the colour `1^N ⊗ k` moves `a_1` up by `l` to the last place and raises `⌊∑ a_i / l⌋` by `1`.
For odd `k` it is trivial, and a colour has one tuple, with `⌊∑ a_i / l⌋ = 0`; for even `k` it is
the product with a fermion, which has order `2`, and `⌊∑ a_i / l⌋` is `0` or `1`. -/
def unitaryColours (N k : ℕ) (s : ℤ) : Set (Fin N → ℝ) :=
  {a | StrictMono a ∧ (∀ i j, a j - a i < ((k + N : ℕ) : ℝ)) ∧
    (∀ i, ∃ n : ℤ, a i = weylVector N i + ((((k : ℤ) + 1) * s : ℤ) : ℝ) / 2 + n) ∧
    (⌊(∑ i, a i) / ((k + N : ℕ) : ℝ)⌋ = 0 ∨ Even k ∧ ⌊(∑ i, a i) / ((k + N : ℕ) : ℝ)⌋ = 1)}

/-- The quantum dimension `⟨a⟩ = S_{ρa} / S_{ρρ}` of the colour `a` of `U(N)` at level `k`. -/
noncomputable def unitaryDimension (N k : ℕ) (a : Fin N → ℝ) : ℂ :=
  unitarySMatrix N k (weylVector N) a / unitarySMatrix N k (weylVector N) (weylVector N)

open Classical in
/-- The value `F(L(α))` of the plumbing link `L` of a forest `Γ`, coloured by `α`, as `L` is a split
union of connected sums of framed Hopf links:
`∏_v ⟨α_v⟩^(1 - deg v) θ_{α_v}^(w_v) ∏_{uv} S_{α_u α_v} / S_{ρρ}`. -/
noncomputable def unitaryLinkValue (N k : ℕ) {s : ℕ} (Γ : Plumbing.Graph s)
    (α : Fin s → Fin N → ℝ) : ℂ :=
  (∏ v, unitaryDimension N k (α v) ^ (1 - (Γ.degree v : ℤ)) *
      unitaryTwist N k (α v) ^ Γ.weight v) *
    ∏ e ∈ univ.filter fun e : Fin s × Fin s => e.1 < e.2 ∧ Γ.graph.Adj e.1 e.2,
      unitarySMatrix N k (α e.1) (α e.2) / unitarySMatrix N k (weylVector N) (weylVector N)

/-- The value `F(L(ω_1, …, ω_s))` of the plumbing link `L` of a forest `Γ` with the sum
`ω_v = ∑ ⟨a⟩ a` over the colours `a ∈ T v` on the vertex `v`. -/
noncomputable def unitaryKirbySum (N k : ℕ) {s : ℕ} (Γ : Plumbing.Graph s)
    (T : Fin s → Set (Fin N → ℝ)) : ℂ :=
  ∑ᶠ α ∈ Set.univ.pi T, (∏ v, unitaryDimension N k (α v)) * unitaryLinkValue N k Γ α

/-- The **Witten–Reshetikhin–Turaev invariant** `τ(M, c)` of `U(N)` at level `k` for the rational
homology sphere `M` plumbed by the forest `Γ`, with the spin structure of the characteristic
sublink `c`: `F(L(ω_{c 1}, …, ω_{c s})) / (F(U₁(ω))^(b₊) F(U₋₁(ω))^(b₋))`, where `L` is the
plumbing link, `U_{±1}` are the unknots of framing `±1`, `ω` is the Kirby colour and `ω_t` its part
of degree `t`, and `b₊`, `b₋` count the positive and the negative eigenvalues of the linking matrix.
It is `1` on the 3-sphere, and `S_{ρρ}` times it is the partition function of `M`.  For odd `k` the
spin structure does not enter.

For `N ≥ 1` the colours are the simple objects of a modular category, and this is its invariant of
`M`: `ChernSimons.exists_isStabilisedSpinValue_plumbing_iff` for even `k`, and
`ChernSimons.exists_isStabilisedValue_plumbing_iff` for odd `k`.

See more: marino-chern-simons-theory p.6; marino-chern-simons-theory p.10; bbc-spin-modular-categories p.19
See more: marino-chern-simons-theory p.12; marino-chern-simons-theory p.13; bbc-spin-modular-categories p.9
Convention: bbc p.19's `τ` for `U(N)`, Mariño's theory with one more `U(1)`, whose `Z` is `S_{ρρ} τ`; forests, `det ≠ 0`, `N ≥ 1` (`1` at `N = 0`); colours are tuples mod `l`, doubled by the fermion at even `k`; there degree `s` is the translate by `s/2`; p.6's sum, `c = 0`, no invariant: `c` is characteristic. -/
noncomputable def unitaryPlumbingValue (N k : ℕ) {s : ℕ} (Γ : Plumbing.Graph s)
    (_hΓ : Γ.graph.IsAcyclic) (_hdet : Γ.linkingMatrix.det ≠ 0) (c : Fin s → ℤ)
    (_hc : ∀ v, Γ.linkingMatrix.mulVec c v ≡ Γ.weight v [ZMOD 2]) : ℂ :=
  unitaryKirbySum N k Γ (fun v => unitaryColours N k (c v)) /
    (unitaryKirbySum N k (Plumbing.singleVertex 1) (fun _ => ⋃ t, unitaryColours N k t) ^
        (Γ.linkingMatrix.map (Int.cast : ℤ → ℝ)).posInertia *
      unitaryKirbySum N k (Plumbing.singleVertex (-1)) (fun _ => ⋃ t, unitaryColours N k t) ^
        (Γ.linkingMatrix.map (Int.cast : ℤ → ℝ)).negInertia)

/-- The integers `a₁, …, a_m` are a **surgery chain** for the coefficient `p / q ∈ ℚ ∪ {∞}`: their
continued fraction `a₁ - 1/(a₂ - ⋯ - 1/a_m)`, whose numerator and denominator are
`Plumbing.chainPair`, is `p / q`, and each step of the expansion divides by a non-zero number, as
no proper tail vanishes.

See more: gpv-fivebranes-3-manifold p.30; wong-quantum-invariants-can p.4; marino-chern-simons-theory p.9
Convention: only the ratio of `p` and `q` counts, written without division as equal cross products; they are not both `0`; `q = 0`, the coefficient `∞`, has the empty chain. -/
def IsSurgeryChain (p q : ℤ) (a : List ℤ) : Prop :=
  (p, q) ≠ 0 ∧ (∀ t, t <:+ a → t ≠ a → t ≠ [] → (Plumbing.chainPair t).1 ≠ 0) ∧
    p * (Plumbing.chainPair a).2 = q * (Plumbing.chainPair a).1

/-- The leg and the place on it of a vertex of a star of chains, both counted from `1`; the centre
is at `(0, 0)`. -/
def starPosition {n : ℕ} (a : Fin n → List ℤ) (v : Fin (1 + ∑ j, (a j).length)) : ℕ × ℕ :=
  match finSumFinEquiv.symm v with
  | .inl _ => (0, 0)
  | .inr x => ((finSigmaFinEquiv.symm x).1 + 1, (finSigmaFinEquiv.symm x).2 + 1)

/-- The star-shaped plumbing graph of the Seifert fibred manifold over the sphere with central
weight `b` and exceptional fibres `p_j / q_j`: the centre has the weight `b`, and for each `j` a
linear chain whose weights expand `p_j / q_j` hangs on it by its first element.  At `b = 0` it
presents the surgery on `n` meridians of a `0`-framed unknot with coefficients `p_j / q_j`.

See more: gpv-fivebranes-3-manifold p.30; marino-chern-simons-theory p.9
Convention: the centre is the vertex `0`; the base has genus `0`; the expansions come with the proof that they are surgery chains, and the weights are the framings of the surgery, `a_i` themselves. -/
def seifertStar (b : ℤ) {n : ℕ} {p q : Fin n → ℤ} {a : Fin n → List ℤ}
    (_h : ∀ j, IsSurgeryChain (p j) (q j) (a j)) :
    Plumbing.Graph (1 + ∑ j, (a j).length) where
  graph := SimpleGraph.fromRel fun u v =>
    (starPosition a v).2 = (starPosition a u).2 + 1 ∧
      ((starPosition a u).2 = 0 ∨ (starPosition a u).1 = (starPosition a v).1)
  weight v :=
    match finSumFinEquiv.symm v with
    | .inl _ => b
    | .inr x => (a (finSigmaFinEquiv.symm x).1).get (finSigmaFinEquiv.symm x).2

end ChernSimons
