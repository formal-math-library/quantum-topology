/-
Surgery on a rooted tree inside a column of the standard model, read as a tangle in a slab,
towards Habiro's Theorem 5.12 on pure braid commutators.
-/
import Canon.Bridge.Proofs.Clasper.SlabCommutator.Stack
import Canon.Lemmas.Clasper.RootedSlab.Regions

/-!
# Pictures of rooted trees

A tree clasper with a chosen disk-leaf, the root, is squeezed into the column over the cylinder
of the root and the box of its band.  The lines through the other disk-leaves are vertical lines
over points of the band.  Further vertical lines may pass through the hole of the root or outside
the column.  The surgery map carries the vertical segments to the strands of a tangle, in the
coordinates of a product chart.

## Main definitions

* `Clasper.RootedSlab.ProductChart`: charts of the slab that keep vertical lines vertical.
* `Clasper.RootedSlab.IsPicture`: a tangle is the image of vertical segments under a map.
* `Clasper.RootedSlab.IsRootPicture`: surgery on the rooted tree gives a tangle that is trivial
  modulo box moves of twice the degree, and is straight up to isotopy if no line passes the hole
  of the root.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Clasper.RootedSlab

/-- A chart `(x, y, z) ↦ (height z, plane (x + i y))` of the slab which preserves orientation.
The heights may be reversed. -/
structure ProductChart where
  /-- The map of the heights. -/
  height : ℝ ≃ₘ⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ
  /-- The map of the plane. -/
  plane : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ
  /-- The chart preserves the orientation. -/
  pos : ∀ ζ z, 0 < deriv height z * LinearMap.det (fderiv ℝ plane ζ : ℂ →ₗ[ℝ] ℂ)
  /-- The slab covers the column. -/
  covers : ∀ r, |r| ≤ 95 / 100 → ∃ z ∈ Ioo (0 : ℝ) 1, height z = r

/-- The map of a product chart. -/
def ProductChart.map (Θ : ProductChart) (x : EuclideanSpace ℝ (Fin 3)) : ℝ × ℂ :=
  (Θ.height (x 2), Θ.plane ⟨x 0, x 1⟩)

/-- In the chart `Θ` the tangle `X` is the image under `f` of the vertical segments over the
points `p i`, the straight tangle being those segments themselves. -/
def IsPicture (Θ : ProductChart) (f : ℝ × ℂ → ℝ × ℂ) {n : ℕ} (p : Fin n → ℂ)
    (X : Canon.SlabTangle n 0) : Prop :=
  (∀ i : Fin n, Θ.plane ⟨(i : ℝ) + 1, 0⟩ = p i) ∧
    ∀ i, Θ.map '' (X.toFun i '' Icc 0 1) =
      f '' (Θ.map '' ((Canon.SlabTangle.straight n 0).toFun i '' Icc 0 1))

/-- The tubes `τ`, that at `r` being the root, the lines over `Z` and the map `f` form a rooted
picture of degree `k`: `f` realises the surgery along the tubes inside the column, the tubes
other than the root lie over the band and miss the lines over `Z`, and the tangles made by `f`
from vertical segments over points of `Z`, of the hole and of the outside are congruent to
straight ones modulo box moves of weight `2 * k`, and isotopic to them if the hole is unused. -/
structure IsRootPicture {ι : Type*} (k : ℕ) (τ : ι → ℝ × ℂ → ℝ × ℂ) (r : ι) (Z : Set ℂ)
    (f : ℝ × ℂ → ℝ × ℂ) : Prop where
  exchange : ∃ ν S, IsSupportedExchange stdOr τ ν f S ∧ S ⊆ column
  root : τ r = stdTube
  branch : ∀ x, x ≠ r → ∀ t (w : ℂ), ‖w‖ ≤ 1 → (τ x (t, w)).2 ∈ band
  finite : Z.Finite
  subset_band : Z ⊆ band
  avoid : ∀ x t (w : ℂ), ‖w‖ ≤ 1 → (τ x (t, w)).2 ∉ Z
  congruent : ∀ (Θ : ProductChart) (n : ℕ) (p : Fin n → ℂ) (X : Canon.SlabTangle n 0),
    range p ⊆ Z ∪ hole ∪ outer → Z ⊆ range p → IsPicture Θ f p X →
      Canon.SlabTangle.IsCongruent (2 * k) X (Canon.SlabTangle.straight n 0)
  isotopic : ∀ (Θ : ProductChart) (n : ℕ) (p : Fin n → ℂ) (X : Canon.SlabTangle n 0),
    range p ⊆ Z ∪ outer → Z ⊆ range p → IsPicture Θ f p X →
      Canon.SlabTangle.IsIsotopic X (Canon.SlabTangle.straight n 0)

end Clasper.RootedSlab
