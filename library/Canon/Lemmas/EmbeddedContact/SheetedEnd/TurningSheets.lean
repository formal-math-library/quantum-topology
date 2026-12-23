/-
Ends of holomorphic curves whose sheets turn round each other as often as possible.
-/
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Chart
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Winding

/-!
# Sheets that turn as often as possible

Near a closed orbit the ends of a holomorphic curve are the graph of a function with several values.
These turn round each other at most as often as `writheBound` allows. For a curve of index one the
bound is attained, and no other numbers of sheets with the same sum have a larger bound. If the
index does not change when cylinders over the orbit are added to the curve, the sheets turn round
the orbit as often as possible as well.

## Main definitions

* `EmbeddedContact.Ends.HasTurningSheets α X σ C Z`
* `EmbeddedContact.Ends.HasTurningEnds α X C k Z`
-/

open FarFloer.Taubes Function Set
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Ends

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- In a chart near the closed orbit `C` the set `Z` is at large heights the graph of a function
with several different values, which turn round each other as often as those of a curve can. -/
def HasTurningSheets (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (X : M → ℝ × Space →L[ℝ] ℝ × Space) (σ : ℤˣ) (C : Set M) (Z : Set (ℝ × M)) : Prop :=
  ∃ (K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) (Φ : ℝ × ℝ × ℂ → ℝ × M) (θ S : ℝ) (n : ℕ)
    (y : ℝ × ℝ → Fin n → ℂ) (y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ) (W : ℤ),
    IsFibredChart α X σ C K Φ ∧ HasRotation K θ ∧ IsSheeted K S y y' ∧
    (∀ x : ℝ × ℝ, S < x.1 → Injective (y x) ∧
      {z | ‖z‖ < 1 / 2 ∧ Φ (x.1, x.2, z) ∈ Z} = range (y x) ∧
      HasWinding (fun t => pairProduct (y (x.1, t))) 1 W) ∧
    ∀ (l : ℕ) (b : Fin l → ℕ), (∀ i, 0 < b i) → ∑ i, b i = n → writheBound θ b ≤ W

/-- In a chart near the closed orbit `C` the set `Z` is at large heights of both signs the graph of
a function with several different values, which turn round the orbit as often as those of a curve
of index one whose current contains the cylinder over `C` with the multiplicity `k`. -/
def HasTurningEnds (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (X : M → ℝ × Space →L[ℝ] ℝ × Space) (C : Set M) (k : ℕ) (Z : Set (ℝ × M)) : Prop :=
  ∃ (K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) (Φ : ℝ × ℝ × ℂ → ℝ × M) (θ S : ℝ) (n n' : ℕ)
    (y : ℝ × ℝ → Fin n → ℂ) (y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ)
    (w : ℝ × ℝ → Fin n' → ℂ) (w' : ℝ × ℝ → Fin n' → ℝ × ℝ →L[ℝ] ℂ) (W W' : ℤ),
    IsFibredChart α X 1 C K Φ ∧ HasRotation K θ ∧
    IsSheeted K S y y' ∧ IsSheeted (pulledBack (-1) K) S w w' ∧
    (∀ x : ℝ × ℝ, S < x.1 → Injective (y x) ∧ Injective (w x) ∧
      {z | ‖z‖ < 1 / 2 ∧ Φ (x.1, x.2, z) ∈ Z} = range (y x) ∧
      {z | ‖z‖ < 1 / 2 ∧ Φ (-x.1, -x.2, z) ∈ Z} = range (w x) ∧
      HasWinding (fun t => ∏ i, y (x.1, t) i) 1 W ∧
      HasWinding (fun t => ∏ i, w (x.1, t) i) 1 W') ∧
    ∀ j : ℕ, 0 < j → j ≤ k → ⌊(n + j : ℕ) * θ⌋ + ⌈(n + j : ℕ) * θ⌉ - 2 * W =
      ⌊(n' + j : ℕ) * θ⌋ + ⌈(n' + j : ℕ) * θ⌉ + 2 * W'

end EmbeddedContact.Ends
