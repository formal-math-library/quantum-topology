/-
Holomorphic curves near the cylinder over a closed orbit as functions with several values.
-/
import Canon.Lemmas.EmbeddedContact.Ends.Tube
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Ends with several sheets

Near a closed orbit there are coordinates in which the planes across the cylinder over the orbit are
complex lines. There a holomorphic curve that tends to the orbit is the graph of a function with
several values over a half-cylinder. The values may come together at some points; such points are
isolated, but at first there may be infinitely many of them.

## Main definitions

* `EmbeddedContact.Ends.IsFibredTube K`: the structure in these coordinates.
* `EmbeddedContact.Ends.IsNondegenerateTube N K`: the covers of the orbit of degree at most `N` are
  nondegenerate.
* `EmbeddedContact.Ends.IsComplexSlope K p L`: the graph of the linear map `L` is a complex line.
* `EmbeddedContact.Ends.IsSheetedOn K S y y'`: functions `y` with several values, and their
  derivatives `y'`, over the part of the cylinder with heights in `S`.
* `EmbeddedContact.Ends.IsSheeted K s₀ y y'`: such functions over a half-cylinder that tend to zero.
* `EmbeddedContact.Ends.separationEnergy R T y y'`: the energy of the logarithms of the distances
  between the values, cut off where the distances are very small.
-/

open Complex Filter Topology Function
open scoped ContDiff

noncomputable section

namespace EmbeddedContact.Ends

/-- A structure near a closed orbit for which the planes across the cylinder over the orbit are
complex lines. -/
structure IsFibredTube (K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) : Prop extends
    IsTubeStructure K where
  apply_fibre (p : ℝ × ℂ) (h : ℂ) : K p (0, 0, h) = (0, 0, I * h)

/-- The covers of the closed orbit of degree at most `N` are nondegenerate. -/
def IsNondegenerateTube (N : ℕ) (K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ N → ∀ hS : IsSymmetricLoop (normalTerm (pulledBack m K)),
    Injective (loopOperator hS)

/-- The graph of the linear map `L` is a complex line at the point `p`. -/
def IsComplexSlope (K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) (p : ℝ × ℂ) (L : ℝ × ℝ →L[ℝ] ℂ) :
    Prop :=
  ∀ v : ℝ × ℝ, ∃ w : ℝ × ℝ, K p (v.1, v.2, L v) = (w.1, w.2, L w)

/-- At the heights in `S` the values `y x i` are different and smooth with the derivatives `y' x i`,
and their graph is complex, except at isolated points. There some values may come together, and the
derivatives are bounded as those of a root of order `n`. -/
structure IsSheetedOn (K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) (S : Set ℝ) {n : ℕ}
    (y : ℝ × ℝ → Fin n → ℂ) (y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ) : Prop where
  map_add_one (s t : ℝ) : y (s, t + 1) = y (s, t) ∧ y' (s, t + 1) = y' (s, t)
  eventually_injective (x : ℝ × ℝ) : x.1 ∈ S → ∀ᶠ x' in 𝓝[≠] x, Injective (y x')
  exists_sheets (x : ℝ × ℝ) : x.1 ∈ S → Injective (y x) → ∃ f : Fin n → ℝ × ℝ → ℂ,
    (∀ i, ContDiffAt ℝ ∞ (f i) x) ∧ ∀ᶠ x' in 𝓝 x, ∃ σ : Equiv.Perm (Fin n), ∀ i,
      y x' (σ i) = f i x' ∧ y' x' (σ i) = fderiv ℝ (f i) x'
  isComplexSlope (x : ℝ × ℝ) (i : Fin n) : x.1 ∈ S → Injective (y x) →
    IsComplexSlope K (x.2, y x i) (y' x i)
  eventually_exists (x : ℝ × ℝ) (ε : ℝ) : x.1 ∈ S → 0 < ε →
    ∀ᶠ x' in 𝓝 x, ∀ i, ∃ j, ‖y x' i - y x j‖ < ε
  exists_norm_le (x : ℝ × ℝ) : x.1 ∈ S → ∃ C, ∀ᶠ x' in 𝓝[≠] x, ∀ i,
    ‖y' x' i‖ ≤ C * ‖x' - x‖ ^ ((n : ℝ)⁻¹ - 1)

/-- The functions with several values at heights above `s₀`, all of which tend to zero. -/
structure IsSheeted (K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) (s₀ : ℝ) {n : ℕ}
    (y : ℝ × ℝ → Fin n → ℂ) (y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ) : Prop extends
    IsSheetedOn K (Set.Ioi s₀) y y' where
  tendsto_zero : Tendsto y (comap Prod.fst atTop) (𝓝 0)

/-- The squares of the derivatives of the logarithms of the distances between the values, with a
factor that vanishes for distances below `exp (-R - T)` or above `exp (-R)`. -/
def separationEnergy (R T : ℝ) {n : ℕ} (y : ℝ × ℝ → Fin n → ℂ)
    (y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ) (x : ℝ × ℝ) : ℝ :=
  ∑ i, ∑ j, T⁻¹ * deriv Real.smoothTransition (1 + (Real.log ‖y x i - y x j‖ + R) / T) *
    (‖y' x i - y' x j‖ / ‖y x i - y x j‖) ^ 2

end EmbeddedContact.Ends
