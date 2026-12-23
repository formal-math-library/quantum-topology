import Canon.Combinatorics.Additive.GowersNorm.Pseudorandom

open Finset
open scoped BigOperators MeasureTheory

noncomputable section

variable {G : Type*}

namespace MeasureTheory

/-- The space `L^q(B)` of `B`-measurable real functions on `G`: the submodule of `G → ℝ` of the
functions `f` with `Measurable[B] f`. On finite `G` these are the functions constant on each atom
of `B`. The source's `L^q(B) ⊆ L^q(ℤ_N)` is this submodule with the norm `cLpNorm q` restricted.
As a vector space it does not depend on `q`. For `B = ⊥` it is the constant functions, and for
`B = ⊤` all functions.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, §7, unnumbered,
p. 26.
Catalogue: nt-def-space-of-b-measurable-functions. -/
def measurableSubmodule (B : MeasurableSpace G) : Submodule ℝ (G → ℝ) where
  carrier := {f | Measurable[B] f}
  add_mem' hf hg := hf.add hg
  zero_mem' := measurable_const
  smul_mem' c _ hf := hf.const_smul c

/-- The conditional expectation `E(f|B)` of a real function `f` on a finite type `G` with respect
to a σ-algebra `B`: `E(f|B)(x) = E(f(y) | y ∈ B(x))`, the average of `f` over the atom `B(x)` of
`x`. The atom contains `x`, so the average is never over `∅`. For `B = ⊥` it is the global average
`E(f)`, and for `B = ⊤` it is `f`. The source defines it as the orthogonal projection of
`L²(ℤ_N)` onto `L²(B)`, which is this atom average.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, §7, unnumbered,
p. 26.
Catalogue: nt-def-conditional-expectation. -/
def uniformCondExp [Fintype G] (B : MeasurableSpace G) (f : G → ℝ) (x : G) : ℝ :=
  open scoped Classical in 𝔼 y ∈ univ.filter (· ∈ @measurableAtom G B x), f y

end MeasureTheory

section EnergyIncrement

variable [AddCommGroup G] [Fintype G]

/-- The function `F_{K+1} = (1 − 1_{Ω_K})(f − E(f|B_K))` of the energy increment algorithm: the
part of `f` orthogonal to `B_K`, set to `0` on the exceptional set `Ω_K`. At `K = 0`, with
`B_0 = ⊥` and `Ω_0 = ∅`, it is `f − E(f)`.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, §8, unnumbered
(proof of Proposition 8.1, Steps 0–4).
Catalogue: nt-con-energy-increment-argument. -/
def energyIncrementResidual (f : G → ℝ) (B : MeasurableSpace G) (Ω : Set G) : G → ℝ :=
  Ωᶜ.indicator (f - MeasureTheory.uniformCondExp B f)

/-- A run of the energy increment algorithm for `f` in the setting of Theorem 3.5 with parameter
`k`. It consists of σ-algebras `B_0, B_1, …` and exceptional sets `Ω_0, Ω_1, …` such that
`B_0 = {∅, G}`, `Ω_0 = ∅` (Step 0), and for every `K`:
`B_{K+1} = B_K ∨ B_{ε,η}(DF_{K+1})`, where `DF_{K+1}` is the dual function in dimension `k − 1` of
`F_{K+1} = (1 − 1_{Ω_K})(f − E(f|B_K))` (Steps 1 and 3), and `Ω_{K+1}` is a set of the new σ-algebra
`B_{K+1}` that contains `Ω_K`. Here `gen G' = B_{ε,η}(G')` is the σ-algebra of Proposition 7.2, a
parameter. The bounds on `Ω_{K+1}` from Proposition 8.2 are not part of the run; they belong to the
statements.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, §8, unnumbered
(proof of Proposition 8.1, Steps 0–4).
Catalogue: nt-con-energy-increment-argument. -/
def IsEnergyIncrementRun (k : ℕ) (gen : (G → ℝ) → MeasurableSpace G) (f : G → ℝ)
    (B : ℕ → MeasurableSpace G) (Ω : ℕ → Set G) : Prop :=
  B 0 = ⊥ ∧ Ω 0 = ∅ ∧ ∀ K, Ω K ⊆ Ω (K + 1) ∧ MeasurableSet[B (K + 1)] (Ω (K + 1)) ∧
    B (K + 1) = B K ⊔ gen (gowersDualFunction (k - 1) (energyIncrementResidual f (B K) (Ω K)))

/-- The energy increment algorithm, run on the sequences `(B_K)` and `(Ω_K)`, halts successfully
at Step 2 with output `B := B_K`, `Ω := Ω_K`. That is: `‖F_{j+1}‖_{U^{k−1}} > ε^{1/2^k}` for every
`j < K`, `‖F_{K+1}‖_{U^{k−1}} ≤ ε^{1/2^k}`, and `K ≤ K₀`, where `K₀ = ⌊2^{2^k}/ε + 1⌋₊ + 1` is the
least integer exceeding `2^{2^k}/ε + 1` and `F_{j+1} = (1 − 1_{Ω_j})(f − E(f|B_j))`. If the
norm stays above the threshold up to `K₀`, the algorithm halts with an error at Step 4, and no `K`
satisfies this.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, §8, unnumbered
(proof of Proposition 8.1, Steps 0–4).
Catalogue: nt-con-energy-increment-argument. -/
def EnergyIncrementHaltsAt (k : ℕ) (ε : ℝ) (f : G → ℝ) (B : ℕ → MeasurableSpace G)
    (Ω : ℕ → Set G) (K : ℕ) : Prop :=
  K ≤ ⌊(2 : ℝ) ^ 2 ^ k / ε + 1⌋₊ + 1 ∧
    (∀ j < K, ε ^ ((2 : ℝ) ^ k)⁻¹ <
      gowersNorm (k - 1) (energyIncrementResidual f (B j) (Ω j))) ∧
    gowersNorm (k - 1) (energyIncrementResidual f (B K) (Ω K)) ≤ ε ^ ((2 : ℝ) ^ k)⁻¹

end EnergyIncrement
