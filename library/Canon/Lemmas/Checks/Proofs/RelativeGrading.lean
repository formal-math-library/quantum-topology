/-
The relative gradings of one Spin^c structure differ by constants.
-/
import Canon.HeegaardFloer.RelativeGrading
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.JoinedOfClass
import Canon.Lemmas.HeegaardFloer.Proofs.RationalGrading

/-!
# The relative gradings of one structure

Two generators of a pointed Heegaard diagram in one `Spin^c` structure are joined by a class of
Whitney disks, which has an index and a multiplicity.  So all relative gradings of the structure
arise from one of them by adding a constant, modulo the indeterminacy.

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Section 4.2.

## Main results

* `Checks.RelativeGrading.isRelativeGrading_iff`: all gradings from one.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis

namespace Checks.RelativeGrading

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- If `M` is a relative grading of the generators of a `Spin^c` structure, then the relative
gradings are the functions that differ from `M` by one constant modulo the indeterminacy. -/
theorem isRelativeGrading_iff (D : AnalyticDiagram o) (s : Manifold.VectorFieldClass (𝓡 3) Y)
    {M M' : D.Generator → ℤ} (hM : D.IsRelativeGrading (D.spinGenerators s) M) :
    D.IsRelativeGrading (D.spinGenerators s) M' ↔ ∃ c : ℤ, ∀ x ∈ D.spinGenerators s,
      M' x ≡ M x + c [ZMOD (D.gradingIndeterminacy (D.spinGenerators s) : ℤ)] := by
  constructor
  · intro hM'
    rcases (D.spinGenerators s).eq_empty_or_nonempty with h | ⟨y, hy⟩
    · exact ⟨0, fun x hx => absurd (h ▸ hx) (notMem_empty x)⟩
    refine ⟨M' y - M y, fun x hx => ?_⟩
    obtain ⟨ha, hb, hab⟩ := RationalGrading.crossing_families D
    obtain ⟨hwa, hwb⟩ := notMem_of_mem_offCurves (RationalGrading.basepoint_mem_offCurves D)
    obtain ⟨φ⟩ := SpinClass.joined_of_mem_spinGenerators D hx hy
    obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab φ
    obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity hwa hwb φ
    have h := ((hM' x hx y hy φ μ n hμ hn).trans (hM x hx y hy φ μ n hμ hn).symm).add_right (M' y)
    rwa [sub_add_cancel, show M x - M y + M' y = M x + (M' y - M y) by ring] at h
  · rintro ⟨c, hc⟩ x hx y hy φ μ n hμ hn
    refine ((hc x hx).sub (hc y hy)).trans ?_
    rw [add_sub_add_right_eq_sub]
    exact hM x hx y hy φ μ n hμ hn

end Checks.RelativeGrading
