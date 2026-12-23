/-
Equations of Cauchy-Riemann type on a punctured surface with exactly one small solution.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.TameTerm
import Canon.Lemmas.FloerApplications.Taubes.Surface.SobolevSpaces

/-!
# Equations with exactly one small solution

On a punctured surface with a vector field `Y` without zeros we consider the equations
`df(Y) + i df(i Y) = R (z, f(z), df(Y), df(i Y))` for small functions `f` with one real condition.
If there is exactly one solution and the linearised equation is regular there, the same holds for
equations that differ only a little on most of the surface.  At the punctures the equation has to be
nearly linear, with a nondegenerate loop that may depend on the size of `f`.

## Main definitions

* `EmbeddedContact.fieldJet Y f`, `EmbeddedContact.weakJet hY K`: the values and the derivatives.
* `EmbeddedContact.IsTermSolution v Y R f`: the equation.
* `EmbeddedContact.IsRegularTerm hY θ B`: regular linear equations.
* `EmbeddedContact.IsOnlySolution hY θ r R f`: the function `f` is the only small solution.
* `EmbeddedContact.IsNearlyLinear v σ l S p N r η ε κ R`: the equation near a puncture.
* `EmbeddedContact.IsNearTerm σ l B S N Q Z K μ η z a q`: the vector `a` is near `B z q`.
* `EmbeddedContact.IsRegularSegment hY θ S η B B'`: a segment of regular linear equations.
* `EmbeddedContact.IsRegularChain hY θ S η B l B'`: a chain of such segments.
* `EmbeddedContact.IsThinLimit hY S K ε r η R R' f`: the equations `R' n` converge to `R` off small
  sets.
-/

universe u

open Complex FarFloer.Taubes Filter MeasureTheory Metric FurtherProofs.InstantonKnot Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} (v : Parametrisation M)

section Functions

variable {v}

/-- The function `f` on the surface and its derivatives along `Y` and `i Y`. -/
def fieldJet (Y f : v.Domain → ℂ) (z : v.Domain) : ℂ × ℂ × ℂ :=
  let df : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z
  (f z, df (Y z), df (I * Y z))

variable (v)

/-- The smooth function `f` solves the equation `df(Y) + i df(i Y) = R (z, f, df)`. -/
structure IsTermSolution (Y : v.Domain → ℂ) (R : v.Domain → ℂ × ℂ × ℂ → ℂ) (f : v.Domain → ℂ) :
    Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior
  operator_eq (z : v.Domain) : z ∈ v.interior → surfaceOperator v Y 0 f z = R z (fieldJet Y f z)

/-- In the part `N` of the end at `p` the equation is nearly linear for functions of each size `a`:
up to errors it is `∂f/∂S + i ∂f/∂t + S s f = 0` for one of the loops `S s`. -/
def IsNearlyLinear (σ : v.Domain → ℤˣ) (l : v.Domain → ℤ) (S : ℝ → ℝ → ℂ →L[ℝ] ℂ)
    (p : v.Domain) (N : Set v.Domain) (r η ε κ : ℝ) (R : v.Domain → ℂ × ℂ × ℂ → ℂ) : Prop :=
  ∀ a ∈ Ioc 0 r, ∃ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ N, ∀ q : ℂ × ℂ × ℂ, ‖q‖ < r → ‖q.1‖ ≤ a →
    ‖endTurn v p (σ p) (l p) z * R z q + S s (endCoordinate v p (σ p) z).im q.1‖ ≤
      η * a + ε * ‖q.2‖ + κ

/-- The vector `a` is near `B z q` if `z` is in the set `Q` but not in the small set `Z`. In the
part `N p` of the end at `p` it is near `-S p q`, for the vector field `∂/∂S`. -/
def IsNearTerm (σ : v.Domain → ℤˣ) (l : v.Domain → ℤ) (B : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ)
    (S : v.Domain → ℝ → ℂ →L[ℝ] ℂ) (N : v.Domain → Set v.Domain) (Q Z : Set v.Domain) (K μ η : ℝ)
    (z : v.Domain) (a : ℂ) (q : ℂ × ℂ × ℂ) : Prop :=
  (z ∈ Q → ‖a - B z q‖ ≤ μ * ‖q‖ + Z.indicator (fun _ => K) z * ‖q.1‖) ∧
    ∀ p ∈ v.punctures, z ∈ N p →
      ‖endTurn v p (σ p) (l p) z * a + S p (endCoordinate v p (σ p) z).im q.1‖ ≤ η * ‖q‖

end Functions

variable {v} [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] {σ : v.Domain → ℤˣ}
  {l : v.Domain → ℤ} {Y : v.Domain → ℂ} (hY : IsSurfaceField v σ l Y)

/-- The function of class `L²_1` and its derivatives along `Y` and `i Y`. -/
def weakJet (K : SobolevField hY) (z : surface v) : ℂ × ℂ × ℂ :=
  let F := MetricBundle.trivial (surfaceMetric hY) ℂ
  (F.jetValue K z, F.jetGradient K z 0, F.jetGradient K z 1)

/-- The linear equation `dk(Y) + i dk(i Y) = B (z, k, dk) + g` has exactly one solution of class
`L²_1` for each square integrable `g` and each value of the integral of `θ k`. -/
def IsRegularTerm (θ : v.Domain → ℂ) (B : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ) : Prop :=
  ∀ (g : SquareField hY) (c : ℝ), ∃! K : SobolevField hY,
    (∀ᵐ z ∂(surfaceMetric hY).volume,
      (weakJet hY K z).2.1 + I * (weakJet hY K z).2.2 = B z (weakJet hY K z) + g z) ∧
    ∫ z : surface v, (θ z * (weakJet hY K z).1).re ∂(surfaceMetric hY).volume = c

/-- Among the functions `f` with `‖f‖, ‖df‖ ≤ r` for which the integral of `θ f` is zero there is
exactly one solution. It is smaller than `r` and of class `L²_1`, and the linearised equation is
regular there. -/
structure IsOnlySolution (θ : v.Domain → ℂ) (r : ℝ) (R : v.Domain → ℂ × ℂ × ℂ → ℂ)
    (f : v.Domain → ℂ) : Prop extends IsTermSolution v Y R f where
  exists_lt : ∃ r' < r, ∀ z ∈ v.interior, ‖fieldJet Y f z‖ ≤ r'
  exists_weakJet : ∃ K : SobolevField hY, ∀ᵐ z ∂(surfaceMetric hY).volume,
    weakJet hY K z = fieldJet Y f z
  integral_eq : ∫ z : surface v, (θ z * f z).re ∂(surfaceMetric hY).volume = 0
  eq_of_isTermSolution (f' : v.Domain → ℂ) : IsTermSolution v Y R f' →
    (∀ z ∈ v.interior, ‖fieldJet Y f' z‖ ≤ r) →
    ∫ z : surface v, (θ z * f' z).re ∂(surfaceMetric hY).volume = 0 → ∀ z ∈ v.interior, f' z = f z
  isRegularTerm : IsRegularTerm hY θ fun z => fderiv ℝ (R z) (fieldJet Y f z)

/-- All linear equations between `B` and `B'` are regular, and near each puncture both are near
`∂k/∂S + i ∂k/∂t + S k = 0`. Their terms of order one are small. -/
structure IsRegularSegment (θ : v.Domain → ℂ) (S : v.Domain → ℝ → ℂ →L[ℝ] ℂ) (η : ℝ)
    (B B' : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ) : Prop where
  continuousOn : ContinuousOn B v.interior ∧ ContinuousOn B' v.interior
  exists_norm_le : ∃ C, ∀ z ∈ v.interior, ‖B z‖ ≤ C ∧ ‖B' z‖ ≤ C
  isRegularTerm (t : ℝ) : t ∈ Icc (0 : ℝ) 1 → IsRegularTerm hY θ fun z => (1 - t) • B z + t • B' z
  eventually_le (p : v.Domain) : p ∈ v.punctures → ∀ᶠ z in 𝓝[≠] p, ∀ q,
    ‖endTurn v p (σ p) (l p) z * B z q + S p (endCoordinate v p (σ p) z).im q.1‖ ≤ η * ‖q‖ ∧
    ‖endTurn v p (σ p) (l p) z * B' z q + S p (endCoordinate v p (σ p) z).im q.1‖ ≤ η * ‖q‖
  norm_apply_le (z : v.Domain) (P : ℂ × ℂ) : z ∈ v.interior →
    ‖B z (0, P)‖ ≤ 1 / 4 * ‖P‖ ∧ ‖B' z (0, P)‖ ≤ 1 / 4 * ‖P‖

/-- The linear equations `B` and `B'` are joined by segments of regular ones. Near the punctures
these are near the loops `S p s` of the parameters `s` in the list `l`. -/
def IsRegularChain (θ : v.Domain → ℂ) (S : v.Domain → ℝ → ℝ → ℂ →L[ℝ] ℂ) (η : ℝ)
    (B : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ) : List ℝ → (v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ) → Prop
  | [], B' => ∀ z ∈ v.interior, B' z = B z
  | s :: l, B' => ∃ B'', IsRegularChain θ S η B l B'' ∧ s ∈ Icc (0 : ℝ) 1 ∧
    IsRegularSegment hY θ (fun p => S p s) η B'' B'

/-- The equations `R' n` converge to `R`. Their first derivatives are bounded, but near the function
`f` they converge only off small sets, and near the punctures the linearised equations are near
`∂k/∂S + i ∂k/∂t + S k = 0`. -/
structure IsThinLimit (S : v.Domain → ℝ → ℂ →L[ℝ] ℂ) (K ε r η : ℝ)
    (R : v.Domain → ℂ × ℂ × ℂ → ℂ) (R' : ℕ → v.Domain → ℂ × ℂ × ℂ → ℂ) (f : v.Domain → ℂ) :
    Prop where
  isTameTerm : IsTameTerm v Y K ε r R
  isTameTerm_of_nat (n : ℕ) : IsTameTerm v Y K ε r (R' n)
  exists_bound : ∃ (δ : ℕ → ℝ) (g : v.Domain → ℝ), Tendsto δ atTop (𝓝 0) ∧
    MemLp (fun z : surface v => g z) 2 (surfaceMetric hY).volume ∧
    (∀ p ∈ v.punctures, Tendsto g (𝓝[≠] p) (𝓝 0)) ∧ ∀ z ∈ v.interior, ‖R z 0‖ ≤ g z ∧
      ∀ n, ∀ q : ℂ × ℂ × ℂ, ‖q‖ < r → ‖R' n z q - R z q‖ ≤ min (δ n) (K * ‖q‖ + g z) ∧
        ∀ P, ‖fderiv ℝ (R' n z) q (0, P) - fderiv ℝ (R z) q (0, P)‖ ≤ δ n * ‖P‖
  exists_end_bound (p : v.Domain) (ε' : ℝ) : p ∈ v.punctures → 0 < ε' → ∃ κ > 0, ∃ n₀ : ℕ,
    ∀ᶠ z in 𝓝[≠] p, ∀ q : ℂ × ℂ × ℂ, ‖q‖ < κ → ∀ R'' ∈ insert (R z) ((fun n => R' n z) '' Ici n₀),
      ∀ q' : ℂ × ℂ × ℂ, ‖endTurn v p (σ p) (l p) z * fderiv ℝ R'' q q' +
        S p (endCoordinate v p (σ p) z).im q'.1‖ ≤ η * ‖q'.1‖ + ε' * ‖q'‖
  exists_volume_le (Q : Set v.Domain) (ε' : ℝ) : IsCompact Q → Q ⊆ v.interior → 0 < ε' →
    ∃ κ > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀, (surfaceMetric hY).volume {z | ↑z ∈ Q ∧ ∃ q : ℂ × ℂ × ℂ,
      ‖q - fieldJet Y f z‖ < κ ∧ ¬R' n z =ᶠ[𝓝 q] R z} ≤ ENNReal.ofReal ε'

end EmbeddedContact
