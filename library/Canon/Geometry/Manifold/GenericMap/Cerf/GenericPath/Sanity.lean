import Canon.Geometry.Manifold.GenericMap.Cerf.GenericPath

noncomputable section

namespace CerfPathSanity

open Set Manifold
open scoped Manifold ContDiff

/-- The map `F (x, t) = (x² + t, t)` on `ℝ × I`, a path from `x²` to `x² + 1` with `∂_t pF = 1`.
See more: Schommer-Pries, *The classification of two-dimensional extended topological field
theories* (thesis), §1.2.2, unnumbered (pdf p. 39, printed p. 13), `F (x, t) = (f_t (x), t)`.

Catalogue: qt-con-generic-path-between-morse-functions. -/
def shiftPath : C^∞⟮𝓘(ℝ, ℝ).prod (𝓡∂ 1), ℝ × unitInterval; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯ :=
  ⟨fun z => (z.1 * z.1 + (z.2 : ℝ), (z.2 : ℝ)),
    (show ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1 * q.1 + q.2, q.2) by fun_prop).contMDiff.comp
      (ContMDiff.prodMk_space contMDiff_fst (contMDiff_subtypeVal_Icc.comp contMDiff_snd))⟩

/-- The function `x ↦ x²` on `ℝ`, Morse with one critical point.
See more: Schommer-Pries, *The classification of two-dimensional extended topological field
theories* (thesis), §1.2.2, unnumbered (pdf p. 39, printed p. 13), ⸤two Morse functions⸥.

Catalogue: qt-con-generic-path-between-morse-functions. -/
def sq : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ), ℝ⟯ :=
  ⟨fun x => x * x, (show ContDiff ℝ ∞ fun x : ℝ => x * x by fun_prop).contMDiff⟩

/-- The restriction of `F (x, t) = (x² + t, t)` to the interior, at `(3, 1/2)`, is
`(19/2, 1/2)`: the point `(x, t)` is read as itself, not rescaled or moved to an end.
See more: Schommer-Pries, *The classification of two-dimensional extended topological field
theories* (thesis), §1.2.2, unnumbered (pdf p. 39, printed p. 13).
Catalogue: qt-con-generic-path-between-morse-functions. -/
theorem restrictToInterior_shiftPath :
    restrictToInterior 𝓘(ℝ, ℝ) shiftPath (3, ⟨1 / 2, by norm_num, by norm_num⟩) =
      ((19 : ℝ) / 2, (1 : ℝ) / 2) := by
  change ((3 : ℝ) * 3 + 1 / 2, (1 : ℝ) / 2) = _
  norm_num

/-- The inclusion of `(0, 1)` into `I` never meets the ends `0`, `1`: the interior clause says
nothing at `t ∈ {0, 1}`.
See more: Schommer-Pries, *The classification of two-dimensional extended topological field
theories* (thesis), §1.2.2, unnumbered (pdf p. 39, printed p. 13).
Catalogue: qt-con-generic-path-between-morse-functions. -/
theorem openUnitIntervalInclusion_ne_ends (t : Ioo (0 : ℝ) 1) :
    (openUnitIntervalInclusion t : ℝ) ≠ 0 ∧ (openUnitIntervalInclusion t : ℝ) ≠ 1 :=
  ⟨t.2.1.ne', t.2.2.ne⟩

/-- The inclusion of `(0, 1)` into `I` is injective (distinct times stay distinct).
See more: Schommer-Pries, *The classification of two-dimensional extended topological field
theories* (thesis), §1.2.2, unnumbered (pdf p. 39, printed p. 13).
Catalogue: qt-con-generic-path-between-morse-functions. -/
theorem openUnitIntervalInclusion_injective :
    Function.Injective (openUnitIntervalInclusion : Ioo (0 : ℝ) 1 → unitInterval) :=
  Set.inclusion_injective Ioo_subset_Icc_self

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

end CerfPathSanity
