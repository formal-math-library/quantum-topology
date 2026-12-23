import Canon.Geometry.Manifold.GeometricStructure.SmillieAffine
import Canon.Models.SmillieTorus.Quadrilaterals

namespace SmillieAffineRows

open Set Filter Topology SmillieAffine SmillieQuadrilaterals

attribute [local instance] AffineEquiv.applyMulAction

/-- The unit square is simple: its diagonal `[0, 1 + i]` separates `1` from `i`. -/
theorem square_simple : IsSimpleQuadrilateral square := by
  have s0 : square 0 = 0 := rfl
  have s1 : square 1 = 1 := rfl
  have s2 : square 2 = 1 + Complex.I := rfl
  have s3 : square 3 = Complex.I := rfl
  refine isSimpleQuadrilateral_of_diagSep ?_
  show cross (square 2 - square 0) (square 1 - square 0) *
    cross (square 2 - square 0) (square 3 - square 0) < 0
  rw [s0, s1, s2, s3]
  norm_num [cross]

/-- The trapezoid is simple: its diagonal `[0, 1 + i]` separates `2` from `i`. -/
theorem trapezoid_simple : IsSimpleQuadrilateral trapezoid := by
  have s0 : trapezoid 0 = 0 := rfl
  have s1 : trapezoid 1 = 2 := rfl
  have s2 : trapezoid 2 = 1 + Complex.I := rfl
  have s3 : trapezoid 3 = Complex.I := rfl
  refine isSimpleQuadrilateral_of_diagSep ?_
  show cross (trapezoid 2 - trapezoid 0) (trapezoid 1 - trapezoid 0) *
    cross (trapezoid 2 - trapezoid 0) (trapezoid 3 - trapezoid 0) < 0
  rw [s0, s1, s2, s3]
  norm_num [cross]

/-- At the square `σ₁` is the translation by `i`. -/
theorem square_σ₁ (u : ℂ) : σ₁ square u = u + Complex.I := by
  simp [σ₁, square]
  ring

/-- At the square `σ₂` is the translation by `1`. -/
theorem square_σ₂ (u : ℂ) : σ₂ square u = u + 1 := by
  simp [σ₂, square]
  ring

/-- At the trapezoid `σ₁` halves: `σ₁ u = i + u / 2`. -/
theorem trapezoid_σ₁ (u : ℂ) : σ₁ trapezoid u = Complex.I + u / 2 := by
  simp [σ₁, trapezoid]
  ring

/-- At the square: the structure's charts are the inclusion near each point of the square, and undo
the translation by `i` across `[0, 1]` and by `1` across `[0, i]`. No homeomorphism to `ℂ/(ℤ+ℤi)`
is proved. -/
theorem square_row : ∀ z : quadrilateralRegion square,
    ∃ φ ∈ (smillieAffineStructure square square_simple).atlas, proj square z ∈ φ.source ∧
      (∀ᶠ y in 𝓝 (z : ℂ), ∀ hy : y ∈ quadrilateralRegion square,
        φ (proj square ⟨y, hy⟩) = y) ∧
      ((z : ℂ) ∈ segment ℝ 0 1 → ∀ᶠ u in 𝓝 (z : ℂ),
        ∀ hu : u + Complex.I ∈ quadrilateralRegion square,
          φ (proj square ⟨u + Complex.I, hu⟩) = u) ∧
      ((z : ℂ) ∈ segment ℝ 0 Complex.I → ∀ᶠ u in 𝓝 (z : ℂ),
        ∀ hu : u + 1 ∈ quadrilateralRegion square, φ (proj square ⟨u + 1, hu⟩) = u) := by
  intro z
  obtain ⟨φ, hφ, h0, h1, h2, h3⟩ := smillieAffineStructure_compat square_simple z
  refine ⟨φ, hφ, h0, h1, fun hz => ?_, fun hz => ?_⟩
  · filter_upwards [h2 hz] with u hu hu'
    have e : u + Complex.I = σ₁ square u := (square_σ₁ u).symm
    rw [show (⟨u + Complex.I, hu'⟩ : quadrilateralRegion square) =
      ⟨σ₁ square u, e ▸ hu'⟩ from Subtype.ext e]
    exact hu _
  · filter_upwards [h3 hz] with u hu hu'
    have e : u + 1 = σ₂ square u := (square_σ₂ u).symm
    rw [show (⟨u + 1, hu'⟩ : quadrilateralRegion square) =
      ⟨σ₂ square u, e ▸ hu'⟩ from Subtype.ext e]
    exact hu _

/-- The gluing of the trapezoid across `[0, 2]` is not a translation. -/
theorem trapezoid_σ₁_not_translation : ¬ ∃ c : ℂ, ∀ u, σ₁ trapezoid u = u + c := by
  rintro ⟨c, hc⟩
  have a := hc 0
  have b := hc 2
  rw [trapezoid_σ₁] at a b
  have : (2 : ℂ) = 1 := by linear_combination a - b
  norm_num at this

/-- Along the edge `[0, 2]` of the trapezoid the structure's charts undo `u ↦ i + u / 2`, and no
translation is that map. Holonomy is not stated; the inclusion clause is dropped. -/
theorem trapezoid_row :
    (∀ z : quadrilateralRegion trapezoid, (z : ℂ) ∈ segment ℝ 0 2 →
      ∃ φ ∈ (smillieAffineStructure trapezoid trapezoid_simple).atlas,
        proj trapezoid z ∈ φ.source ∧
        ∀ᶠ u in 𝓝 (z : ℂ), ∀ hu : Complex.I + u / 2 ∈ quadrilateralRegion trapezoid,
          φ (proj trapezoid ⟨Complex.I + u / 2, hu⟩) = u) ∧
    ¬ ∃ c : ℂ, ∀ u, Complex.I + u / 2 = u + c := by
  refine ⟨fun z hz => ?_, fun ⟨c, hc⟩ => trapezoid_σ₁_not_translation
    ⟨c, fun u => (trapezoid_σ₁ u).trans (hc u)⟩⟩
  obtain ⟨φ, hφ, h0, -, h2, -⟩ := smillieAffineStructure_compat trapezoid_simple z
  refine ⟨φ, hφ, h0, ?_⟩
  filter_upwards [h2 hz] with u hu hu'
  have e : Complex.I + u / 2 = σ₁ trapezoid u := (trapezoid_σ₁ u).symm
  rw [show (⟨Complex.I + u / 2, hu'⟩ : quadrilateralRegion trapezoid) =
    ⟨σ₁ trapezoid u, e ▸ hu'⟩ from Subtype.ext e]
  exact hu _

end SmillieAffineRows

