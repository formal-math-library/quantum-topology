/-
A relation of regular paths that holds within each choice of data holds between two choices.
-/
import Canon.Lemmas.FloerAnalysis.CONT.DataRefinement
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Taming

/-!
# Changing the data of a diagram

Let `Reg` be a property of paths that is generic for all data, such as the regularity of all
discs, and `R` a transitive relation between paths, such as the equivalence of the complexes,
that holds between any two regular paths of one choice of data.  Then it holds between regular
paths of two choices: both are related to a regular path near the complex structure that is
nearly symmetric for the union of the marked points and open sets with either metric, as taming
is an open condition.

## Main results

* `FloerAnalysis.AnalyticData.exists_common_path`: a regular path of both choices.
* `FloerAnalysis.AnalyticData.rel_of_two_data`: the relation between the two choices.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer Filter

namespace FloerAnalysis.NearlySymmetricData

variable {D : PointedDiagram} (A : NearlySymmetricData D)

/-- Near the complex structure every path of almost complex structures that is the complex
structure on the open set of the data is a path of the data. -/
theorem eventually_isPath : ∀ᶠ J in
    @nhdsWithin (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) _
      (complexStructurePath (SymmetricProductSpace D.Surface D.d))
      {J | IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) J ∧ ∀ s ∈ Icc (0 : ℝ) 1,
        ∀ x ∈ A.nearDiagonal, ∀ v : Fin D.d → ℂ, J s x v = Complex.I • v}, A.IsPath J := by
  have h := FloerAnalysis.eventually_isNearlySymmetricPathFor (g := A.metric)
    A.isOpen_nearDiagonal A.diagonal_subset A.isPath_complexStructurePath
  rw [show PathSpace.smoothPaths (Fin D.d → ℂ) (structureValues A.nearDiagonal) = _ from
    Set.ext fun J => mem_smoothPaths_iff] at h
  exact h

end FloerAnalysis.NearlySymmetricData

namespace FloerAnalysis.AnalyticData

variable {D : PointedDiagram} (A A' : AnalyticData D)
  (Reg : (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop)

/-- If `Reg` is generic for all data, some regular path is nearly symmetric for both choices of
data. -/
theorem exists_common_path
    (hgen : ∀ A'' : AnalyticData D, A.marked ⊆ A''.marked →
      A''.HoldsForGenericPath Reg) :
    ∃ J, A.IsPath J ∧ A'.IsPath J ∧ Reg J := by
  obtain ⟨B, hBm, hBV, -, hBA⟩ := A.exists_refinement_union A'.toNearlySymmetricData A'.disjoint_closure
  obtain ⟨B', -, hB'V, -, hB'A'⟩ := A'.exists_refinement_union A.toNearlySymmetricData A.disjoint_closure
  have hV : B'.nearDiagonal = B.nearDiagonal := by rw [hB'V, hBV, union_comm]
  obtain ⟨J, hJO, hJ, hreg⟩ := B.exists_generic_near_complexStructure
    (hgen B (hBm ▸ subset_union_left)) (eventually_nhdsWithin_iff.1 B'.eventually_isPath)
  exact ⟨J, hBA J hJ, hB'A' J (hJO ⟨hJ.1, fun s hs x hx => hJ.2.1 s hs x (hV ▸ hx)⟩), hreg⟩

/-- **Independence of the data.**  A transitive relation that holds between any two regular paths
of either choice of data holds from the regular paths of one choice to those of the other. -/
theorem rel_of_two_data
    {R : (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) →
      (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop}
    (htrans : ∀ J K L, R J K → R K L → R J L)
    (hA : ∀ J J', A.IsPath J → A.IsPath J' → Reg J → Reg J' → R J J')
    (hA' : ∀ J J', A'.IsPath J → A'.IsPath J' → Reg J → Reg J' → R J J')
    (hgen : ∀ A'' : AnalyticData D, A.marked ⊆ A''.marked →
      A''.HoldsForGenericPath Reg)
    {J J' : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hJ : A.IsPath J) (hJr : Reg J) (hJ' : A'.IsPath J') (hJ'r : Reg J') : R J J' := by
  obtain ⟨K, hK, hK', hKr⟩ := A.exists_common_path A' Reg hgen
  exact htrans J K J' (hA J K hJ hK hJr hKr) (hA' K J' hK' hJ' hKr hJ'r)

end FloerAnalysis.AnalyticData
