import Canon.ChordDiagram.DrinfeldKohnoEnveloping
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The holonomy of the Knizhnik–Zamolodchikov form by iterated integrals

For a piecewise smooth path `c` of `n` distinct points of the plane the holonomy of the form
`ω = (2πi)⁻¹ ∑_{i<j} t_ij d log (z_i - z_j)` is the series
`1 + ∑_k ∫_{0<s_1<⋯<s_k<1} ω(s_1) ω(s_2) ⋯ ω(s_k)` in the degree completion of `U(t_n)`.

## Main definitions

* `KZ.IsPiecewiseSmooth c a b`: smooth on the closed pieces of a finite subdivision.
* `KZ.iteratedIntegral k f a t`: the iterated integral of the functions `f 0, …, f (k - 1)`.
* `KZ.holonomySeries n c`: the holonomy of `ω` along `c`.
-/

noncomputable section

open scoped ContDiff

namespace KZ

/-- A map of an interval `[a, b]` into a normed space is piecewise smooth: for some subdivision
`a = τ_0 ≤ τ_1 ≤ ⋯ ≤ τ_N = b` it is infinitely differentiable on each closed piece.

See more: standard textbooks -/
def IsPiecewiseSmooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ → E)
    (a b : ℝ) : Prop :=
  ∃ (N : ℕ) (τ : Fin (N + 1) → ℝ), Monotone τ ∧ τ 0 = a ∧ τ (Fin.last N) = b ∧
    ∀ i : Fin N, ContDiffOn ℝ ∞ c (Set.Icc (τ i.castSucc) (τ i.succ))

/-- The iterated integral `∫_{a<s_1<⋯<s_k<t} f_0(s_1) f_1(s_2) ⋯ f_{k-1}(s_k)`, the last function
at the latest time, as nested integrals; for `k = 0` it is `1`.

The first function stands at the earliest time, as in Chen's notation; the integrals are
Mathlib's, meant for functions integrable on the interval, such as the pull-back of a smooth form
along a piecewise smooth path. -/
def iteratedIntegral : (k : ℕ) → (Fin k → ℝ → ℂ) → ℝ → ℝ → ℂ
  | 0, _, _, _ => 1
  | k + 1, f, a, t => ∫ s in a..t, iteratedIntegral k (Fin.init f) a s * f (Fin.last k) s

/-- The term of degree `k` of the series of the iterated integrals of the form `∑_p f_p T_p` with
values in an algebra: the sum over the words `p_1 ⋯ p_k` of the iterated integral of
`f_{p_1}, …, f_{p_k}` times the product `T_{p_1} ⋯ T_{p_k}`, the earliest time on the left.

See more: simpson-1992-higgs-local-systems p.77
Convention: sources differ on the order of the factors; here the bars of Chen's `∫ ω|ω|⋯|ω` are multiplied as written, the earliest time on the left, and the series with later times on the left is this one taken in the opposite algebra. -/
def seriesTerm {P : Type*} [Fintype P] {A : Type*} [Ring A] [Algebra ℂ A]
    (f : P → ℝ → ℂ) (T : P → A) (a t : ℝ) (k : ℕ) : A :=
  ∑ w : Fin k → P, iteratedIntegral k (fun i => f (w i)) a t • (List.ofFn fun i => T (w i)).prod

variable (n : ℕ)

/-- The coefficient `(2πi)⁻¹ (c_i' - c_j') / (c_i - c_j)` of `t_ij` in the pull-back of the form
along `c`. -/
def pullbackCoeff (c : ℝ → Fin n → ℂ) (p : {p : Fin n × Fin n // p.1 < p.2}) (s : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    ((deriv c s p.1.1 - deriv c s p.1.2) / (c s p.1.1 - c s p.1.2))

open ChordDiagram DrinfeldKohnoLieAlgebra in
/-- The generator `t_ij` of a pair of strands, in the enveloping algebra. -/
def pairGen (p : {p : Fin n × Fin n // p.1 < p.2}) : UniversalEnvelopingAlgebra ℂ (DrinfeldKohnoLieAlgebra ℂ n) :=
  UniversalEnvelopingAlgebra.ι ℂ (gen ℂ p.1.1 p.1.2 p.2.ne)

open ChordDiagram DrinfeldKohnoLieAlgebra in
/-- A product of `k` generators has degree `k`. -/
theorem prod_pairGen_mem {k : ℕ} (v : Fin k → {p : Fin n × Fin n // p.1 < p.2}) :
    (List.ofFn fun i => pairGen n (v i)).prod ∈ envelopingPart ℂ n k := by
  have h := SetLike.list_prod_map_mem_graded (A := envelopingPart ℂ n) (List.finRange k)
    (fun _ => 1) (fun i => pairGen n (v i)) fun i _ => by
      rw [envelopingPart, pow_one]
      exact Submodule.subset_span ⟨Chord.mk _ _ (v i).2.ne, rfl⟩
  simpa [List.ofFn_eq_map] using h

open ChordDiagram DrinfeldKohnoLieAlgebra in
/-- The holonomy along the path `c` on `[0, 1]` of the form
`ω = (2πi)⁻¹ ∑_{i<j} t_ij d log (z_i - z_j)` with values in the degree completion of `U(t_n)`:
`1 + ∑_{k ≥ 1} ∫_{0<s_1<⋯<s_k<1} ω(s_1) ω(s_2) ⋯ ω(s_k)`, whose term of degree `k` is the `k`-th
iterated integral.  It is the transport `1 + ∫ ω + ∫ ω|ω + ⋯` of Chen.

See more: simpson-1992-higgs-local-systems p.76; simpson-1992-higgs-local-systems p.77
See more: lima-filho-schenck-holonomy-lie-algebras p.1
Convention: Chen's series in the standard special case of the KZ form `ω` above, normalised by `(2πi)⁻¹`, with completed `U(t_n)` for the matrices; sources differ on the order, here as there times increase from left to right. Meant for piecewise smooth paths of distinct points. -/
def holonomySeries (c : ℝ → Fin n → ℂ) : GradedCompletion (envelopingPart ℂ n) :=
  ⟨PowerSeries.mk fun k => seriesTerm (pullbackCoeff n c) (pairGen n) 0 1 k, fun k => by
    rw [PowerSeries.coeff_mk, seriesTerm]
    exact Submodule.sum_mem _ fun w _ => Submodule.smul_mem _ _ (prod_pairGen_mem n _)⟩

end KZ
