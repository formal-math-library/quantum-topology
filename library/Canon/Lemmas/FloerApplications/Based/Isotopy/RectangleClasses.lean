/-
The rectangles of a based diagram have index one.
-/
import Canon.Lemmas.FloerApplications.Based.BP.PlanePolygon
import Canon.Lemmas.FloerApplications.Based.NICE.PolygonBelow
import Canon.Lemmas.FloerApplications.Signs.Slide.StraightRectangle

/-!
# Rectangles in a based diagram

On a based diagram a straight rectangle between two horizontals on upper circles has squares as
regions, no flat domain below and index one.

## Main results

* `FarFloer.Based.exists_rectangleClass_one`: the square has index one.
-/

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis SymmetricProductSpace
open FarFloer.Signs (IsStraightRectangle)
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Based

variable {D : BasedDiagram} {φ : ℂ → D.Surface} {U : Set ℂ} {L : Finset ℝ} {x₀ x₁ : ℝ}
  {k s : Fin D.d}

/-- The squares of a rectangle of a based diagram. -/
theorem isPolygonRegion_rectangleCell
    (P : IsStraightRectangle D.lower D.upper φ U L x₀ x₁ k s) :
    ∀ a ∈ L, ∀ b ∈ L, a < b → x₀ ≤ a → b ≤ x₁ → (∀ c ∈ L, c ∉ Ioo a b) →
      (∀ z ∈ Ioo a b ×ℂ Ioo (0 : ℝ) 1,
        connectedComponentIn (univ \ (circleSet D.lower ∪ circleSet D.upper)) (φ z) =
          φ '' (Ioo a b ×ℂ Ioo (0 : ℝ) 1)) ∧
        IsPolygonRegion univ (circleSet D.lower) (circleSet D.upper) 4
          (φ '' (Ioo a b ×ℂ Ioo (0 : ℝ) 1)) := by
  intro a ha b hb hab ha₀ hb₁ hgap
  obtain ⟨E, C, hEc, hEi, hop, hKU, hoff, hbd, hCf, hcard, hCK, hC, hcorner⟩ :=
    P.exists_cellDisc ha hb hab ha₀ hb₁ hgap
  have hS : IsOpen (Ioo a b ×ℂ Ioo (0 : ℝ) 1) := isOpen_Ioo.reProdIm isOpen_Ioo
  exact ⟨fun z hz => BP.connectedComponentIn_plane P.isDisc hEc hop hS hKU hoff hbd hz,
    hcard ▸ BP.isPolygonRegion_plane P.isDisc hEc hop hS hKU hoff hbd hEi hCf hCK hC hcorner⟩

/-- No flat domain lies below a rectangle of a based diagram. -/
theorem hasNoFlatDomainsBelow_rectangle
    (P : IsStraightRectangle D.lower D.upper φ U L x₀ x₁ k s) :
    Cells.HasNoFlatDomainsBelow D ((φ '' (Ioo x₀ x₁ ×ℂ Ioo (0 : ℝ) 1)).indicator 1) :=
  Cells.hasNoFlatDomainsBelow_of_polygons
    (fun _ hq h => P.exists_isPolygonRegion (isPolygonRegion_rectangleCell P) hq h)
    fun _ hrc hle hne =>
      P.exists_corner_of_le (isPolygonRegion_rectangleCell P) hrc hle hne

/-- **The square of a rectangle of a based diagram** has index one. -/
theorem exists_rectangleClass_one (P : IsStraightRectangle D.lower D.upper φ U L x₀ x₁ k s)
    {x y : D.Generator} {R : Multiset D.Surface}
    (hx : points x.1 = φ x₁ ::ₘ φ (x₀ + Complex.I) ::ₘ R)
    (hy : points y.1 = φ x₀ ::ₘ φ (x₁ + Complex.I) ::ₘ R) :
    (∃ ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
      IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ
        ((φ '' (Ioo x₀ x₁ ×ℂ Ioo (0 : ℝ) 1)).indicator 1) ∧
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 1) ∧
      IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1
        ((φ '' (Ioo x₀ x₁ ×ℂ Ioo (0 : ℝ) 1)).indicator 1) := by
  obtain ⟨⟨ψ, hψ, h⟩, hpoly⟩ := P.exists_class D.isCurveFamily_lower D.isCurveFamily_upper
    D.crosses (P.eulerMeasure_eq (isPolygonRegion_rectangleCell P)
      fun G hG => (BP.cornerCount_of_isPolygonRegion hG).2) x.2 y.2 hx hy
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses ψ
  obtain rfl : μ = 1 := Int.cast_injective (α := ℚ)
    ((D.maslovIndex_eq_measures x y (μ := μ) hμ hψ).trans (h.trans Int.cast_one.symm))
  exact ⟨⟨ψ, hψ, hμ⟩, hpoly⟩

end FarFloer.Based

end
