import Canon.Geometry.Manifold.ChernSimons.LevelClass
import Canon.Lemmas.FurtherTheory.ChernSimons.TorusModuli.Level

/-!
# Torsion classes are no levels

The invariant form of an integral class of degree four on the classifying space of a compact Lie
group is determined by the class and additive under multiples, so a torsion class has the form
zero.  When the group has positive dimension that form is degenerate, so the class is no level of
Chern–Simons theory.

## Main results

* `ChernSimons.IsFormOfLevel.eq_zero_of_zsmul_eq_zero`
* `UniversalPrincipalBundle.ChernSimonsLevel.form_eq`
* `UniversalPrincipalBundle.ChernSimonsLevel.zsmul_cls_ne_zero`
-/

open scoped Manifold ContDiff

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}

/-- The form of a torsion class is zero. -/
theorem ChernSimons.IsFormOfLevel.eq_zero_of_zsmul_eq_zero
    {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4}
    {pol : LieGroup.InvariantQuadraticForm I G}
    (h : IsFormOfLevel I G ξ lam pol) {n : ℤ} (hn : n ≠ 0) (hlam : n • lam = 0) : pol = 0 := by
  have h₁ := FurtherTheory.ChernSimons.TorusModuli.isFormOfLevel_zsmul h n
  have h₀ := FurtherTheory.ChernSimons.TorusModuli.isFormOfLevel_zsmul h 0
  rw [hlam] at h₁
  rw [zero_smul, Int.cast_zero, zero_smul] at h₀
  exact (smul_eq_zero.1 (h₁.eq h₀)).resolve_left (Int.cast_ne_zero.2 hn)

namespace UniversalPrincipalBundle.ChernSimonsLevel

/-- Two levels with one class have one form. -/
theorem form_eq {L L' : ChernSimonsLevel I G ξ} (h : L.cls = L'.cls) : L.form = L'.form :=
  L.isFormOfLevel.eq (h ▸ L'.isFormOfLevel)

/-- **The class of a level is no torsion class**, for a group of positive dimension. -/
theorem zsmul_cls_ne_zero (L : ChernSimonsLevel I G ξ) [Nontrivial (GroupLieAlgebra I G)] {n : ℤ}
    (hn : n ≠ 0) : n • L.cls ≠ 0 := fun h => by
  obtain ⟨x, hx⟩ := exists_ne (0 : GroupLieAlgebra I G)
  exact hx (L.nondegenerate x fun y => by
    rw [L.isFormOfLevel.eq_zero_of_zsmul_eq_zero hn h]
    rfl)

end UniversalPrincipalBundle.ChernSimonsLevel

end
