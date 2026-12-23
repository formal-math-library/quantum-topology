/-
The unit vectors of a Chern–Simons line.
-/
import Canon.Lemmas.ChernSimons.LineOperations

/-!
# The unit vectors of a Chern–Simons line

The sections of unit norm form a circle in the line of a field on a closed surface: they are the
multiples of one of them by the complex numbers of modulus one.

## Main result

* `Checks.ChernSimonsLine.isUnitVector_iff_exists_smul`
-/

open scoped ContDiff

noncomputable section

namespace Checks.ChernSimonsLine

open ChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
  {S : SurfaceField I G} {u s : D.line S.surface.orientation S.connection}

/-- A multiple of a unit vector has unit norm exactly when the factor has modulus one. -/
theorem isUnitVector_smul_iff (hu : IsUnitVector D u) (c : ℂ) :
    IsUnitVector D (c • u) ↔ ‖c‖ = 1 := by
  have h : ∀ F y, ‖(c • u).1 F y‖ = ‖c‖ := fun F y =>
    (norm_mul c (u.1 F y)).trans (by rw [hu, mul_one])
  obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D S
  exact ⟨fun hc => (h F y).symm.trans (hc F y), fun hc F y => (h F y).trans hc⟩

/-- The unit vectors of a line are the multiples of one of them by the numbers of modulus one. -/
theorem isUnitVector_iff_exists_smul (hu : IsUnitVector D u) :
    IsUnitVector D s ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ s = c • u := by
  refine ⟨fun hs => ?_, fun ⟨c, hc, h⟩ => h ▸ (isUnitVector_smul_iff hu c).2 hc⟩
  obtain ⟨v, hv, hspan⟩ := exists_isUnitVector D S
  obtain ⟨a, rfl⟩ := hspan u
  obtain ⟨b, rfl⟩ := hspan s
  have ha := (isUnitVector_smul_iff hv a).1 hu
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  refine ⟨b / a, ?_, by rw [smul_smul, div_mul_cancel₀ _ ha0]⟩
  rw [norm_div, ha, (isUnitVector_smul_iff hv b).1 hs, div_one]

end Checks.ChernSimonsLine
