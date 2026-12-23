/-
Two choices of data for nearly symmetric structures on one diagram have common refinements.
-/
import Canon.FloerAnalysis.Diagram
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath

/-!
# Refinements of the data of a diagram

Of two choices of marked points and open sets the unions are again data, with either metric, and
a path that is nearly symmetric for the union is so for each choice.  A property that holds for
generic paths of some data holds for a path as close as desired to the complex structure, so,
taming being open there, for one that is nearly symmetric for two metrics at once.  In this way
independence of the data is reduced to paths for one choice of data.

## Main results

* `FloerAnalysis.NearlySymmetricData.exists_refinement`: the union.
* `FloerAnalysis.AnalyticData.exists_refinement_union`: the union with analytic data is analytic
  data.
* `FloerAnalysis.NearlySymmetricData.exists_generic_near_complexStructure`: a path with a generic
  property in any neighbourhood of the complex structure.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer

namespace FloerAnalysis.NearlySymmetricData

variable {D : PointedDiagram} (A A' : NearlySymmetricData D)

/-- The open set of the data contains the diagonal. -/
theorem diagonal_subset :
    SymmetricProductSpace.mk '' {p : Fin D.d → D.Surface | ¬ Function.Injective p} ⊆
      A.nearDiagonal := by
  obtain ⟨J, hJ⟩ := A.exists_isNearlySymmetric
  exact hJ.1.2.2.2.1

/-- The metric of the data is invariant under multiplication by `i`. -/
theorem metric_mul_I (p : D.Surface) (v w : ℂ) :
    A.metric.inner p (Complex.I * v) (Complex.I * w) = A.metric.inner p v w := by
  obtain ⟨J, hJ⟩ := A.exists_isNearlySymmetric
  exact hJ.1.2.2.2.2.2.2 p v w

/-- The complex structure is a nearly symmetric path of every data. -/
theorem isPath_complexStructurePath :
    A.IsPath (complexStructurePath (SymmetricProductSpace D.Surface D.d)) :=
  ComplexStructurePath.isNearlySymmetricPathFor_smul_I A.diagonal_subset A.metric

/-- A path that is nearly symmetric for a larger open set and the same metric is nearly symmetric
for the smaller one: where both sets differ it is the complex structure, which is tamed. -/
theorem isPath_of_subset {V : Set (SymmetricProductSpace D.Surface D.d)}
    {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hV : A.nearDiagonal ⊆ V)
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V A.metric J) : A.IsPath J := by
  refine ⟨hJ.1, fun s hs x hx => hJ.2.1 s hs x (hV hx), fun s hs p hp v w hv hw => ?_⟩
  by_cases hpV : SymmetricProductSpace.mk p ∈ V
  · refine A.isPath_complexStructurePath.2.2 s hs p hp v w hv (hw.trans ?_)
    exact hJ.2.1 s hs _ hpV _
  · exact hJ.2.2 s hs p hpV v w hv hw

/-- **Refinement.**  The unions of the marked points and of the open sets of two data, with the
metric of the first, are data, and their paths are paths of the first. -/
theorem exists_refinement : ∃ A'' : NearlySymmetricData D,
    A''.marked = A.marked ∪ A'.marked ∧
    A''.nearDiagonal = A.nearDiagonal ∪ A'.nearDiagonal ∧ A''.metric = A.metric ∧
    ∀ J, A''.IsPath J → A.IsPath J := by
  obtain ⟨J, ⟨hBfin, hBoff, hVo, hVd, hVB, hVT, hg⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨J', ⟨hB'fin, hB'off, hV'o, hV'd, hV'B, hV'T, -⟩, -⟩ := A'.exists_isNearlySymmetric
  have hdata : IsNearlySymmetric.Data SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) (A.marked ∪ A'.marked) (A.nearDiagonal ∪ A'.nearDiagonal) A.metric := by
    refine ⟨hBfin.union hB'fin, disjoint_union_left.2 ⟨hBoff, hB'off⟩, hVo.union hV'o,
      hVd.trans subset_union_left, ?_, disjoint_union_left.2 ⟨hVT, hV'T⟩, hg⟩
    rintro _ ⟨p, ⟨k, hk | hk⟩, rfl⟩
    · exact Or.inl (hVB ⟨p, ⟨k, hk⟩, rfl⟩)
    · exact Or.inr (hV'B ⟨p, ⟨k, hk⟩, rfl⟩)
  refine ⟨{ marked := A.marked ∪ A'.marked
            nearDiagonal := A.nearDiagonal ∪ A'.nearDiagonal
            metric := A.metric
            isData := hdata
            meetsEveryRegion := fun x hx => ?_ }, rfl, rfl, rfl, fun J hJ => ?_⟩
  · obtain ⟨z, hz, hz'⟩ := A.meetsEveryRegion x hx
    exact ⟨z, Or.inl hz, hz'⟩
  · exact A.isPath_of_subset subset_union_left hJ

/-- A property of generic paths holds for a nearly symmetric path in every neighbourhood of the
complex structure. -/
theorem exists_generic_near_complexStructure
    {P : (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop}
    (hP : A.HoldsForGenericPath P)
    {O : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    (hO : O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d))) :
    ∃ J ∈ O, A.IsPath J ∧ P J := by
  obtain ⟨G, -, hG, hGP⟩ := hP
  obtain ⟨K, hK⟩ := A.exists_isNearlySymmetric
  have h0 : complexStructurePath (SymmetricProductSpace D.Surface D.d) ∈
      nearlySymmetricPaths SymmetricProductSpace.mk A.nearDiagonal A.metric
        {F | IsNearlySymmetric (range ∘ D.lower) (range ∘ D.upper) A.marked A.nearDiagonal
          A.metric F} :=
    ⟨A.isPath_complexStructurePath, fun _ _ => ⟨hK.1, A.isPath_complexStructurePath⟩⟩
  obtain ⟨J, hJO, hJG⟩ := mem_closure_iff_nhds.1 (hG ⟨_, h0⟩) (Subtype.val ⁻¹' O)
    (continuous_subtype_val.continuousAt.preimage_mem_nhds hO)
  exact ⟨J.1, hJO, J.2.1, hGP J hJG⟩

end FloerAnalysis.NearlySymmetricData

namespace FloerAnalysis.AnalyticData

variable {D : PointedDiagram} (A : AnalyticData D)

/-- The union of analytic data with any data whose open set has closure off the tori is analytic
data. -/
theorem exists_refinement_union (A' : NearlySymmetricData D)
    (h' : Disjoint (closure A'.nearDiagonal) (torus (range ∘ D.lower) ∪ torus (range ∘ D.upper))) :
    ∃ A'' : AnalyticData D, A''.marked = A.marked ∪ A'.marked ∧
      A''.nearDiagonal = A.nearDiagonal ∪ A'.nearDiagonal ∧ A''.metric = A.metric ∧
      ∀ J, A''.IsPath J → A.IsPath J := by
  obtain ⟨B, hm, hV, hg, hP⟩ := A.toNearlySymmetricData.exists_refinement A'
  exact ⟨⟨B, by rw [hV, closure_union]; exact disjoint_union_left.2 ⟨A.disjoint_closure, h'⟩,
    fun i => hm.symm ▸ Or.inl (A.w_mem i)⟩, hm, hV, hg, hP⟩

end FloerAnalysis.AnalyticData
