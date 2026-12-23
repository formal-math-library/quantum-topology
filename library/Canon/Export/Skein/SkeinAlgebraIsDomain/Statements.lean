/-
The skein algebra of a surface of finite type is a domain.
-/
import Canon.Skein.Algebra
import Canon.Surface.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Ideal.Basic

/-!
# Skein algebras without zero divisors

The statement that the Kauffman bracket skein algebra of a surface of finite type over an
integral domain is a domain.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Export

/-- **Skein algebras of surfaces are domains.**  Let `F` be a smooth oriented surface of finite
type: a compact surface, with or without boundary, with finitely many points removed, so that its
interior is a closed surface of some genus with finitely many points removed.  For every integral
domain `R` and unit `A` of `R`, the Kauffman bracket skein algebra of `F`, with the stacking
product, is a domain.

Catalogue: qt-thm-w-export-isfinitetypesurface-isdomain-skeinalgebra
Convention: a surface is connected and Hausdorff; being of finite type is read on its interior, which is then a closed orientable surface of some genus with finitely many points removed, a class containing every compact surface with finitely many points removed. -/
theorem IsFiniteTypeSurface.isDomain_skeinAlgebra {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
    [IsManifold I ∞ F] [T2Space F] (o : Manifold.Orientation I F)
    (hE : Module.finrank ℝ E = 2) {g p : ℕ} (hF : Surface.IsOfType (I.interior F) g 0 p)
    (R : Type*) [CommRing R] [IsDomain R] (A : Rˣ) :
    IsDomain (Skein.SkeinModule (Skein.thickenedOrientation o) R A) :=
  sorry

end Export
