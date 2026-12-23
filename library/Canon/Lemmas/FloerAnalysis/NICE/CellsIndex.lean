/-
The index of a non-negative domain of a nice diagram.
-/
import Canon.Lemmas.FloerAnalysis.NICE.CellsNiceDomain

/-!
# Index and domain in a nice diagram

A class that avoids the basepoints of a nice diagram and has a non-negative domain has positive
index unless its domain is zero, and then its ends agree.  With index one the index sum of the
classification is four.  The index enters through the index formula, which is a hypothesis here.

## Main results

* `FloerAnalysis.Cells.eq_zero_of_index_nonpos`, `FloerAnalysis.Cells.indexSum_eq_four`.
* `FloerAnalysis.Cells.hasNoFlatDomains_of_isNiceDiagram`: nice diagrams have no flat domains.

## Main definitions

* `FloerAnalysis.Cells.HasNoFlatDomains`: only zero domains have index at most zero;
  `FloerAnalysis.Cells.HasNoFlatDomainsBelow`: the same below a given function.
-/

noncomputable section

open Set Filter Topology HeegaardFloer HeegaardFloer.CurveFamily

namespace FloerAnalysis.Cells

variable {D : PointedDiagram} {x y : D.Generator}
  {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
  {f : D.Surface → ℤ}
  (hnice : Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w))
  (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f) (hw : ∀ m, f (D.w m) = 0)

include hf in
/-- A class whose domain is zero at all corners has equal ends. -/
theorem eq_of_dartValue_eq_zero (h0 : (cellPair D).dartValue f = 0) : x = y := by
  classical
  refine Subtype.ext (SymmetricProductSpace.ext (Multiset.ext' fun p => ?_))
  by_cases hp : p ∈ (cellPair D).crossings
  · have h := CurvePair.dartValue_defect (P := cellPair D) hf ⟨p, hp⟩
    simp only [h0, Pi.zero_apply, add_zero, sub_zero] at h
    have h' : ((SymmetricProductSpace.points y.1).count p : ℤ) -
        (SymmetricProductSpace.points x.1).count p = 0 := h.symm
    omega
  · rw [Multiset.count_eq_zero_of_notMem, Multiset.count_eq_zero_of_notMem] <;>
      exact fun h => hp (CurvePair.mem_crossings_of_mem_points (P := cellPair D) (by
        first | exact x.2 | exact y.2) h)

include hnice hf hw in
/-- A function with the value zero at all corners is zero off the curves. -/
theorem apply_eq_zero_of_dartValue_eq_zero (h0 : (cellPair D).dartValue f = 0) {q : D.Surface}
    (hq : q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) : f q = 0 := by
  have hrc : (cellPair D).IsRegionConstant f := CurvePair.isRegionConstant_of_isDomain hf
  by_cases hW : Disjoint ((cellPair D).regionOf q) (range D.w)
  · obtain ⟨a, ha⟩ := (isNice_cellPair hnice).exists_corner hq hW
    rw [← hrc q hq _ (CurvePair.cornerPoint_mem_regionOf_iff (cellPair D) |>.2 ha)]
    exact congrFun h0 a
  · obtain ⟨_, hr, m, rfl⟩ := not_disjoint_iff.1 hW
    rw [← hrc q hq _ hr, hw m]

variable (hpos : ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f q) {μ : ℤ}
  (hμ : (μ : ℚ) = eulerMeasure (range ∘ D.lower) (range ∘ D.upper) f +
    pointMeasure (range ∘ D.lower) (range ∘ D.upper) f x.1 +
    pointMeasure (range ∘ D.lower) (range ∘ D.upper) f y.1)

include hnice hf hw hμ in
/-- The index sum is four times the index. -/
theorem indexSum_eq_mul [Fintype (cellPair D).Dart] :
    DartMap.indexSum (cellPair D).dartMap ((cellPair D).vertexSet x.1)
      ((cellPair D).vertexSet y.1) ((cellPair D).dartValue f) = 4 * μ := by
  have h := indexSum_eq hnice hf hw
  rw [← hμ] at h
  exact_mod_cast h

include hnice hf hw hpos hμ in
/-- A non-negative domain of index at most zero is zero, and the ends of its class agree. -/
theorem eq_zero_of_index_nonpos (hμ0 : μ ≤ 0) :
    (∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f q = 0) ∧ x = y := by
  classical
  have : Fintype (cellPair D).Dart := Fintype.ofFinite _
  have h0 : (cellPair D).dartValue f = 0 := by
    by_contra hne
    have h := (isNiceDomain hnice hf hpos hw).two_le_indexSum hne
    rw [indexSum_eq_mul hnice hf hw hμ] at h
    omega
  exact ⟨fun q hq => apply_eq_zero_of_dartValue_eq_zero hnice hf hw h0 hq,
    eq_of_dartValue_eq_zero hf h0⟩

/-- *No flat domains*: a non-negative domain that is zero at the basepoints and has index at most
zero is zero, and the ends of its class agree. -/
def HasNoFlatDomains (D : PointedDiagram) : Prop :=
  ∀ (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
    (f : D.Surface → ℤ) (μ : ℤ), IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
    (∀ m, f (D.w m) = 0) → (∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f q) →
    (μ : ℚ) = eulerMeasure (range ∘ D.lower) (range ∘ D.upper) f +
      pointMeasure (range ∘ D.lower) (range ∘ D.upper) f x.1 +
      pointMeasure (range ∘ D.lower) (range ∘ D.upper) f y.1 →
    μ ≤ 0 → (∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f q = 0) ∧ x = y

/-- *No flat domains below* `g`: the same for the domains with values at most those of `g`. -/
def HasNoFlatDomainsBelow (D : PointedDiagram) (g : D.Surface → ℤ) : Prop :=
  ∀ (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
    (f : D.Surface → ℤ) (μ : ℤ), IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
    (∀ m, f (D.w m) = 0) → (∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f q) →
    (∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f q ≤ g q) →
    (μ : ℚ) = eulerMeasure (range ∘ D.lower) (range ∘ D.upper) f +
      pointMeasure (range ∘ D.lower) (range ∘ D.upper) f x.1 +
      pointMeasure (range ∘ D.lower) (range ∘ D.upper) f y.1 →
    μ ≤ 0 → (∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f q = 0) ∧ x = y

/-- A diagram without flat domains has none below any function. -/
theorem HasNoFlatDomains.below (h : HasNoFlatDomains D) (g : D.Surface → ℤ) :
    HasNoFlatDomainsBelow D g :=
  fun x y φ f μ hf hw hpos _ hμ => h x y φ f μ hf hw hpos hμ

include hnice in
/-- A nice diagram has no flat domains. -/
theorem hasNoFlatDomains_of_isNiceDiagram : HasNoFlatDomains D :=
  fun _ _ _ _ _ hf hw hpos hμ hμ0 => eq_zero_of_index_nonpos hnice hf hw hpos hμ hμ0

include hnice hf hw hμ in
/-- Index one gives the index sum of the classification. -/
theorem indexSum_eq_four [Fintype (cellPair D).Dart] (hμ1 : μ = 1) :
    DartMap.indexSum (cellPair D).dartMap ((cellPair D).vertexSet x.1)
      ((cellPair D).vertexSet y.1) ((cellPair D).dartValue f) = 4 := by
  rw [indexSum_eq_mul hnice hf hw hμ, hμ1, mul_one]

end FloerAnalysis.Cells
