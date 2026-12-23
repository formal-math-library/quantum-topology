/-
Lemmas on polygons for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.IND.DiagramIndexFormula
import Canon.Lemmas.FloerApplications.Based.NICE.CellsIndex
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.Shape

/-!
# The positive domains of a nice based diagram

The results of `Canon.Lemmas.FloerAnalysis.NICE.CellsIndex` and
`Canon.Lemmas.FloerAnalysis.NICE.Proofs.Shape` that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.

## Main results

* `FarFloer.Based.Cells.hasNoFlatDomainsBelow_of_isNiceDiagram`: no flat domains.
* `FarFloer.Based.Cells.isEmptyPolygon_of_index_one`: a positive domain of index one is an empty
  bigon or square.
-/

noncomputable section

open Set HeegaardFloer HeegaardFloer.CurveFamily

namespace FarFloer.Based.Cells

open FloerAnalysis FloerAnalysis.Cells

variable {D : BasedDiagram} {x y : D.Generator}
  {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
  {f : D.Surface → ℤ}
  (hnice : Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w))
  (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f) (hw : ∀ m, f (D.w m) = 0)
  (hpos : ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f q) {μ : ℤ}
  (hμ : (μ : ℚ) = eulerMeasure (range ∘ D.lower) (range ∘ D.upper) f +
    pointMeasure (range ∘ D.lower) (range ∘ D.upper) f x.1 +
    pointMeasure (range ∘ D.lower) (range ∘ D.upper) f y.1)

include hnice hf hw hpos in
open Classical in
/-- **The domain of a class on darts**: a non-negative domain that vanishes at the basepoints of
a nice diagram is a nice domain. -/
theorem isNiceDomain :
    (cellPair D).dartMap.IsNiceDomain ((cellPair D).IsMarked (range D.w))
      ((cellPair D).vertexSet x.1) ((cellPair D).vertexSet y.1) ((cellPair D).dartValue f) := by
  refine (cellPair D).isNiceDomain_of_defect (W := range D.w) hnice
    (by rintro _ ⟨m, rfl⟩; exact D.w_notMem m) (fun c q hq => ?_) x.2 y.2
    (CurvePair.isRegionConstant_of_isDomain hf)
    (fun p => by convert CurvePair.dartValue_defect (P := cellPair D) hf p) hpos
    (by rintro _ ⟨m, rfl⟩; exact hw m)
  cases c
  · obtain ⟨m, hm, -⟩ := D.lower_component q hq
    exact ⟨_, mem_range_self m, hm⟩
  · obtain ⟨m, hm, -⟩ := D.upper_component q hq
    exact ⟨_, mem_range_self m, hm⟩

include hnice hf hw hμ in
open Classical in
/-- The index sum is four times the index. -/
theorem indexSum_eq_mul [Fintype (cellPair D).Dart] :
    DartMap.indexSum (cellPair D).dartMap ((cellPair D).vertexSet x.1)
      ((cellPair D).vertexSet y.1) ((cellPair D).dartValue f) = 4 * μ := by
  have hrc : (cellPair D).IsRegionConstant f := CurvePair.isRegionConstant_of_isDomain hf
  have he := CurvePair.eulerMeasure_eq (W := range D.w) (P := cellPair D) hnice hrc
    (by rintro _ ⟨m, rfl⟩; exact hw m)
  have hx := CurvePair.sum_vertexSet_eq hrc x.2
  have hy := CurvePair.sum_vertexSet_eq hrc y.2
  have h : ((DartMap.indexSum (cellPair D).dartMap ((cellPair D).vertexSet x.1)
      ((cellPair D).vertexSet y.1) ((cellPair D).dartValue f) : ℤ) : ℚ) = 4 * (μ : ℚ) := by
    rw [hμ, DartMap.indexSum, Int.cast_add, Int.cast_add, mul_add, mul_add]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · convert he.symm <;> rfl
    · convert hx <;> rfl
    · convert hy <;> rfl
  exact_mod_cast h

include hnice hf hw hpos hμ in
/-- A non-negative domain of index at most zero is zero, and the ends of its class agree. -/
theorem eq_zero_of_index_nonpos (hμ0 : μ ≤ 0) :
    (∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f q = 0) ∧ x = y := by
  classical
  have : Fintype (cellPair D).Dart := Fintype.ofFinite _
  have h0 : (cellPair D).dartValue f = 0 := by
    by_contra hne
    have h := (isNiceDomain hnice hf hw hpos).two_le_indexSum hne
    rw [indexSum_eq_mul hnice hf hw hμ] at h
    omega
  refine ⟨fun q hq => ?_, eq_of_dartValue_eq_zero hf h0⟩
  have hrc : (cellPair D).IsRegionConstant f := CurvePair.isRegionConstant_of_isDomain hf
  have hn : (cellPair D).IsNice (range D.w) := hnice
  by_cases hW : Disjoint ((cellPair D).regionOf q) (range D.w)
  · obtain ⟨a, ha⟩ := hn.exists_corner hq hW
    rw [← hrc q hq _ (CurvePair.cornerPoint_mem_regionOf_iff (cellPair D) |>.2 ha)]
    exact congrFun h0 a
  · obtain ⟨_, hr, m, rfl⟩ := not_disjoint_iff.1 hW
    rw [← hrc q hq _ hr, hw m]

include hnice in
/-- A nice diagram has no flat domains below any function. -/
theorem hasNoFlatDomainsBelow_of_isNiceDiagram (g : D.Surface → ℤ) : HasNoFlatDomainsBelow D g :=
  fun _ _ _ _ _ hf hw hpos _ hμ hμ0 => eq_zero_of_index_nonpos hnice hf hw hpos hμ hμ0

include hnice hf hw hpos hμ in
/-- **A positive domain of index one of a nice diagram is an empty bigon or square.** -/
theorem isEmptyPolygon_of_index_one (hμ1 : μ = 1) :
    IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
      IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f := by
  classical
  have : Fintype (cellPair D).Dart := Fintype.ofFinite _
  obtain ⟨r, hr, hshape⟩ := CurvePair.polygon_of_indexSum_eq_four (P := cellPair D) hnice
    (CurvePair.isRegionConstant_of_isDomain hf)
    (W := range D.w) (by rintro _ ⟨m, rfl⟩; exact hw m) x.2 y.2 (isNiceDomain hnice hf hw hpos)
    (by rw [indexSum_eq_mul hnice hf hw hμ, hμ1, mul_one])
  rcases hr with rfl | rfl
  exacts [Or.inl ⟨⟨φ, hf⟩, hshape⟩, Or.inr ⟨⟨φ, hf⟩, hshape⟩]

end FarFloer.Based.Cells

end
