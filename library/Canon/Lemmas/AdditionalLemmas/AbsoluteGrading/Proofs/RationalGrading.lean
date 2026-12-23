/-
There is just one rational grading of Heegaard Floer homology.
-/
import Canon.Lemmas.AdditionalLemmas.AbsoluteGrading.Proofs.ExistsUnique

/-!
# The rational grading exists and is unique

Some family of rational degrees is a rational grading, and any other one agrees with it wherever
the source gives degrees: at the generators of structures with torsion first Chern class, in
diagrams of positive genus.  So each such generator has exactly one degree.

See more: Ozsváth and Szabó, *Holomorphic triangles and invariants for smooth four-manifolds*,
Theorem 7.1.

## Main results

* `AdditionalLemmas.AbsoluteGrading.existsUnique_rationalDegree`: every generator has one degree.
* `AdditionalLemmas.AbsoluteGrading.exists_isRationalGrading_and_eq`: existence and uniqueness.
-/

open scoped Manifold ContDiff
open HeegaardFloer FloerAnalysis

namespace AdditionalLemmas.AbsoluteGrading

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}

/-- **Every generator has exactly one rational degree** in a structure with torsion first Chern
class, in positive genus. -/
theorem existsUnique_rationalDegree {D : AnalyticDiagram o} {x : D.Generator}
    (hx : x ∈ D.spinGenerators s) (hs : HasTorsionChernClass o s) (hg : 0 < D.genus) :
    ∃! q, ∃ deg, IsRationalGrading deg ∧ deg D x = q := by
  obtain ⟨deg, hdeg, -⟩ := exists_isAbsoluteGrading_and_eq
  refine ⟨deg D x, ⟨deg, hdeg.toIsRationalGrading, rfl⟩, ?_⟩
  rintro _ ⟨deg', hdeg', rfl⟩
  exact eq_of_isRationalGrading hdeg' hdeg.toIsRationalGrading hg hs x hx

/-- **There is just one rational grading**, up to its values outside structures with torsion first
Chern class and in genus zero. -/
theorem exists_isRationalGrading_and_eq : ∃ deg : DegreeFamily, IsRationalGrading deg ∧
    ∀ deg' : DegreeFamily, IsRationalGrading deg' →
      ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
        {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o)
        (s : Manifold.VectorFieldClass (𝓡 3) Y), 0 < D.genus → HasTorsionChernClass o s →
          ∀ x ∈ D.spinGenerators s, deg' D x = deg D x := by
  obtain ⟨deg, hdeg, h⟩ := exists_isAbsoluteGrading_and_eq
  exact ⟨deg, hdeg.toIsRationalGrading, fun deg' hdeg' {_} _ _ _ _ _ {_} D s =>
    h deg' (isAbsoluteGrading_iff.2 hdeg') D s⟩

end AdditionalLemmas.AbsoluteGrading
