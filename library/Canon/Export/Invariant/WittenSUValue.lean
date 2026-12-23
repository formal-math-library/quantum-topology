/-
The Witten–Reshetikhin–Turaev `SU(n)` invariant of closed oriented 3-manifolds.
-/
import Canon.QuantumInvariant.WRT.Level
import Canon.Lemmas.QuantumGroup.CartanExamples

/-!
# The `SU(n)` invariant at level `k`

The category of quantum `sl_n` at the root of unity of level `k` has the simple objects `V_λ` with
`λ` of level at most `k`.  The invariant of the manifold presented by a framed link `K` is the
surgery formula `F (K; Ω) / (F (U₊; Ω) ^ σ₊ * F (U₋; Ω) ^ σ₋)` of this modular category, with
`Ω` its Kirby colour: `WRT.Lie.IsLevelValue.formula` for the simply connected group, computed at
`WRT.Lie.IsLevelValue.param`.

## Main definitions

* `Export.IsWittenSUValue n k M o z`: the number `z` is a value of this invariant of `(M, o)`.
-/

open scoped Manifold ContDiff
open QuantumGroup QuantumInvariant WRT.Lie

noncomputable section

namespace Export

/-- The surgery formula `F (K; Ω) / (F (U₊; Ω) ^ σ₊ * F (U₋; Ω) ^ σ₋)` of quantum `sl_n` at the
level `k` on the closure `K` of a braid word `w`, computed in the module `ρ` with the colours
`col` and the braiding along `w₀`. -/
def IsWittenSUValue.surgeryFormula (n k : ℕ) {N m : ℕ}
    (ρ : Uq (RatFunc ℂ) (ratParam ^ (CartanDatum.typeA (n - 1)).index)
      (RootDatum.rootLattice (CartanDatum.typeA (n - 1))) →ₐ[RatFunc ℂ]
        Matrix (Fin N) (Fin N) (RatFunc ℂ))
    (col : Fin N → Fin (n - 1) → ℤ) (w₀ : List (Fin (n - 1)))
    (w : List (Fin (m - 1) × Bool)) : ℂ :=
  IsLevelValue.formula (CartanDatum.typeA (n - 1)) k ⊤ ρ col
    (braiding (CartanDatum.typeA (n - 1)) ratParam ρ ρ w₀) w

/-- The number `z` is a value of the Witten–Reshetikhin–Turaev invariant `τ_{k + n}^{SU(n)}` of
the oriented 3-manifold `(M, o)`, `n ≥ 2`, at the level `k`: for a sum of highest weight modules
of quantum `sl_n` containing those of level at most `k`, a reduced word of the longest element and
a braid word `w` whose closure `K`, framed by the blackboard, gives `(M, o)` by surgery,

`z = F (K; Ω) / (F (U₊; Ω) ^ σ₊ * F (U₋; Ω) ^ σ₋)`.

Here `Ω` is the sum of `dim_q V_λ` times `V_λ` over the weights `λ` of level at most `k`, all at
the root `exp (π i / (n (k + n)))`, so that `q = exp (2 π i / (k + n))`, `U₊` and `U₋` are the
unknots with framings `1` and `-1`, and `σ₊`, `σ₋` count the positive and negative eigenvalues of
the linking matrix of `K`.

See more: ohtsuki-problems-invariants p.99
See more: standard textbooks
Convention: the quantum `SU(n)` invariant, `1` on `S³`: `WRT.Lie.IsLevelValue` of the simply connected group, level `0` allowed; `F` is from highest weight modules over rational functions at the root, there as in the semisimplified tilting category; a relation, presentation independence being a theorem. -/
def IsWittenSUValue (n k : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (z : ℂ) : Prop :=
  2 ≤ n ∧ ∃ (N : ℕ)
    (ρ : Uq (RatFunc ℂ) (ratParam ^ (CartanDatum.typeA (n - 1)).index)
      (RootDatum.rootLattice (CartanDatum.typeA (n - 1))) →ₐ[RatFunc ℂ]
        Matrix (Fin N) (Fin N) (RatFunc ℂ))
    (col : Fin N → Fin (n - 1) → ℤ) (w₀ : List (Fin (n - 1))) (m : ℕ)
    (w : List (Fin (m - 1) × Bool)),
    IsLevelValue.IsModule (CartanDatum.typeA (n - 1)) k ρ col w₀ ∧
      Braid.IsClosureSurgery w M o ∧
      z = IsWittenSUValue.surgeryFormula n k ρ col w₀ w

end Export

end
