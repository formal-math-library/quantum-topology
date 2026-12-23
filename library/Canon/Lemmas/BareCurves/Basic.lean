/-
Taut maps of Riemann surfaces with a real structure, and their limits.
-/
import Canon.Geometry.Manifold.RiemannSurface.Basic
import Canon.Geometry.Manifold.RiemannSurface.Bordered
import Canon.Lemmas.StableMappingClass.Moduli.Compact.PuncturedCover
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Measure.Real

/-!
# Taut maps of real Riemann surfaces

Holomorphic curves with boundary on a Lagrangian, also for structures that are only close to a given
one, share two properties with soap films: a part of small area with small frontier is small, and an
annulus of large modulus contains a small circle.  These two properties, on the double of the
domain, are all that the compactness of bare maps needs.  The doubles are covers of the sphere of
bounded degree, which gives them a limit.

## Main definitions

* `BareCurves.IsTaut`: the two properties.
* `BareCurves.IsResolved`: finitely many points of the plane that resolve a measure.
* `BareCurves.IsRealStructure`, `BareCurves.IsHalf`: a surface with boundary and its double.
* `BareCurves.IsBranchedCover`: functions on compact Riemann surfaces as covers of the sphere.
* `BareCurves.IsLimit`: limits of maps of real Riemann surfaces off finitely many points.
-/

open Filter Function MeasureTheory Set Topology
open StableMappingClass.Moduli (ring)
open scoped ComplexConjugate ContDiff Manifold

noncomputable section

namespace BareCurves

variable {V : Type*} [NormedAddCommGroup V] {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]

/-- The map `g` of a Riemann surface with a measure to a normed space is **taut**.

An open connected part of mass at most `ħ m` whose frontier lies in `m` sets with images of diameter
at most `η m δ` has an image of diameter at most `δ`.  A conformal annulus contains a circle round
the centre whose image has a diameter of square at most `C` times the mass of the annulus over the
logarithm of the ratio of its radii. -/
structure IsTaut [MeasurableSpace D] (ħ : ℕ → ℝ) (η : ℕ → ℝ → ℝ) (C : ℝ) (μ : Measure D)
    (g : D → V) : Prop where
  continuous : Continuous g
  norm_sub_le : ∀ (m : ℕ) (δ : ℝ), 0 < δ → ∀ O : Set D, IsOpen O → IsPreconnected O →
    ∀ F : Fin m → Set D, frontier O ⊆ ⋃ i, F i → (∀ i, ∀ p ∈ F i, ∀ q ∈ F i,
      ‖g p - g q‖ ≤ η m δ) → μ O ≤ ENNReal.ofReal (ħ m) → ∀ p ∈ O, ∀ q ∈ O, ‖g p - g q‖ ≤ δ
  exists_circle : ∀ r R : ℝ, 0 < r → r < R → ∀ φ : ℂ → D, InjOn φ (ring r R) →
    (∀ z ∈ ring r R, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ z) → ∃ t ∈ Ioo r R, ∀ z z' : ℂ,
      ‖z‖ = t → ‖z'‖ = t →
        ‖g (φ z) - g (φ z')‖ ^ 2 * Real.log (R / r) ≤ C * μ.real (φ '' ring r R)

/-- The finite set `Z` of points of the plane **resolves** the measure `ν`: discs and round annuli
without points of `Z` in annuli four times as wide have mass at most `ħ`.  For `r < 0` the annulus
is a disc. -/
def IsResolved (ħ : ℝ) (Z : Finset ℂ) (ν : Measure ℂ) : Prop :=
  ∀ (c : ℂ) (r R : ℝ), (∀ z ∈ Z, ‖z - c‖ ≤ r / 4 ∨ 4 * R ≤ ‖z - c‖) →
    ν {w | r < ‖w - c‖ ∧ ‖w - c‖ < R} ≤ ENNReal.ofReal ħ

/-- An antiholomorphic involution. -/
structure IsRealStructure (τ : D → D) : Prop where
  involutive : Involutive τ
  continuous : Continuous τ
  mdifferentiableAt_conj : ∀ p, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
    (fun q => conj (chartAt ℂ (τ p) (τ q))) p

/-- The function `f` is a **branched cover** of the sphere with `d` sheets, the poles `P` and
branch values in `Z`. -/
structure IsBranchedCover [RiemannSurface D] (f : D → ℂ) (P : Finset D) (Z : Finset ℂ) (d : ℕ) :
    Prop where
  mdifferentiableAt : ∀ x ∉ P, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x
  order_neg : ∀ p ∈ P, RiemannSurface.order f p < 0
  exists_mem : ∀ x, ∃ p ∈ P, p ∈ connectedComponent x
  isLocalDiffeomorphAt : ∀ x ∉ P, f x ∉ Z → IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω f x
  encard_eq : ∀ w ∉ Z, {x | x ∉ P ∧ f x = w}.encard = d

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The Riemann surface `S` with boundary is, by `ι`, **a half** of the Riemann surface `D` with the
real structure `τ`: the surface `D` is the double of `S`. -/
structure IsHalf (τ : D → D) (ι : S → D) : Prop where
  isClosedEmbedding : IsClosedEmbedding ι
  mem_or_mem : ∀ x, x ∈ range ι ∨ τ x ∈ range ι
  apply_eq : ∀ s, τ (ι s) ∈ range ι → τ (ι s) = ι s
  mem_boundary_iff : ∀ s, s ∈ (𝓡∂ 2).boundary S ↔ τ (ι s) = ι s
  contMDiff : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ ι
  mfderiv_ne_zero : ∀ s, (show ℂ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) ι s
    (EuclideanSpace.single 1 (1 : ℝ))) ≠ 0
  mfderiv_eq : ∀ s, (show ℂ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) ι s (EuclideanSpace.single 0 (1 : ℝ))) =
    Complex.I * (show ℂ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) ι s (EuclideanSpace.single 1 (1 : ℝ)))

/-- Along the filter `l` the maps `g a` of Riemann surfaces `D a` with real structures **tend to**
the map `h` of `Y` off the finite set `Q`: outside small neighbourhoods of `Q` the maps `ψ a` are
holomorphic embeddings that commute with the real structures, `g a ∘ ψ a` is near `h`, and the rest
of `D a` goes near the values of `h` in the neighbourhoods. -/
structure IsLimit {α : Type*} (l : Filter α) {D : α → Type*} [∀ a, TopologicalSpace (D a)]
    [∀ a, ChartedSpace ℂ (D a)] (τ : ∀ a, D a → D a) (g : ∀ a, D a → V) {Y : Type*}
    [TopologicalSpace Y] [ChartedSpace ℂ Y] (σ : Y → Y) (Q : Finset Y) (h : Y → V)
    (ψ : ∀ a, Y → D a) : Prop where
  isRealStructure : IsRealStructure σ
  mem_iff : ∀ y, σ y ∈ Q ↔ y ∈ Q
  continuous : Continuous h
  apply_apply : ∀ y, h (σ y) = h y
  eventually_embedding : ∀ W, IsOpen W → ↑Q ⊆ W → ∀ᶠ a in l, ∃ O, IsOpen O ∧ Wᶜ ⊆ O ∧
    InjOn (ψ a) O ∧ ∀ y ∈ O, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (ψ a) y ∧ ψ a (σ y) = τ a (ψ a y)
  eventually_norm_le : ∀ W, IsOpen W → ↑Q ⊆ W → ∀ δ > 0, ∀ᶠ a in l,
    (∀ y ∉ W, ‖g a (ψ a y) - h y‖ ≤ δ) ∧ ∀ x ∉ ψ a '' Wᶜ, ∃ y ∈ W, ‖g a x - h y‖ ≤ δ

end BareCurves
