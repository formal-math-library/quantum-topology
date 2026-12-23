/-
Consequences of the index formula for classes of a diagram, nice ones in particular.
-/
import Canon.Lemmas.FloerAnalysis.BP.FingerPositive
import Canon.Lemmas.FloerAnalysis.NICE.CellsNiceDomain

/-!
# The index formula and nice diagrams

Where the index formula holds, the index of a class is determined by its domain, and in a nice
diagram the nonnegative classes of index zero that avoid the basepoints are constant: a domain
that is not zero has index at least one half.

## Main definitions

* `FloerAnalysis.BP.HasIndexFormula`: the index formula holds in a diagram.

## Main results

* `FloerAnalysis.BP.HasIndexFormula.indexDeterminedByDomain`: domains determine indices.
* `FloerAnalysis.BP.HasIndexFormula.noIndexZero`: the case of a nice diagram.
-/

open Set HeegaardFloer

noncomputable section

namespace FloerAnalysis.BP

/-- Every class between generators has one Maslov index, given by the index formula from its
domain. -/
def HasIndexFormula (E : PointedDiagram) : Prop :=
  ∀ (x y : E.Generator)
    (φ : WhitneyClass (torus (range ∘ E.lower)) (torus (range ∘ E.upper))
      (x : SymmetricProductSpace E.Surface E.d) y),
    (∃! μ : ℤ, IsMaslovIndex (range ∘ E.lower) (range ∘ E.upper) φ μ) ∧
      ∀ (μ : ℤ) (f : E.Surface → ℤ), IsMaslovIndex (range ∘ E.lower) (range ∘ E.upper) φ μ →
        IsDomain (range ∘ E.lower) (range ∘ E.upper) φ f →
          (μ : ℚ) = eulerMeasure (range ∘ E.lower) (range ∘ E.upper) f +
            pointMeasure (range ∘ E.lower) (range ∘ E.upper) f x.1 +
            pointMeasure (range ∘ E.lower) (range ∘ E.upper) f y.1

variable {E : PointedDiagram}

/-- The index of a class is determined by its domain and its ends. -/
theorem HasIndexFormula.indexDeterminedByDomain (h : HasIndexFormula E) :
    IndexDeterminedByDomain E := by
  rintro x y f μ μ' ⟨φ, hφ, hμ⟩ ⟨ψ, hψ, hμ'⟩
  exact_mod_cast ((h x y φ).2 μ f hμ hφ).trans ((h x y ψ).2 μ' f hμ' hψ).symm

open Classical in
/-- **A nice diagram has no nonnegative classes of index zero** but the constant ones. -/
theorem HasIndexFormula.noIndexZero (h : HasIndexFormula E)
    (hnice : Manifold3.IsNiceDiagram (univ : Set E.Surface) E.lower E.upper (range E.w)) :
    NoIndexZero E := by
  rintro t t' g ⟨φ, hφ, hμ⟩ hpos hw
  set C := Cells.cellPair E
  have : Fintype C.Dart := Fintype.ofFinite _
  have hrc : C.IsRegionConstant g := Cells.CurvePair.isRegionConstant_of_isDomain hφ
  have hsum := Cells.indexSum_eq hnice hφ hw
  rw [← (h t t' φ).2 0 g hμ hφ] at hsum
  norm_num at hsum
  have hzero : C.dartValue g = 0 := by
    by_contra hne
    have := (Cells.isNiceDomain hnice hφ hpos hw).two_le_indexSum hne
    omega
  have hg : EqOn g 0 (offCurves (range ∘ E.lower) (range ∘ E.upper)) := by
    intro q hq
    by_cases hd : Disjoint (C.regionOf q) (range E.w)
    · obtain ⟨e, he⟩ := (Cells.isNice_cellPair hnice).exists_corner (x := q) hq hd
      have hqm : q ∈ C.cornerRegion e := he ▸ mem_connectedComponentIn hq
      rw [hrc _ (C.cornerPoint_mem_off e) q hqm]
      exact congrFun hzero e
    · obtain ⟨_, hr, m, rfl⟩ := not_disjoint_iff.1 hd
      rw [Pi.zero_apply, ← hrc q hq _ hr, hw m]
  refine ⟨Subtype.ext (SymmetricProductSpace.ext (Multiset.ext.2 fun p => ?_)), hg⟩
  by_cases hp : p ∈ C.crossings
  · have hd := Cells.CurvePair.dartValue_defect (P := C) hφ ⟨p, hp⟩
    simp only [hzero, Pi.zero_apply] at hd
    omega
  · rw [Multiset.count_eq_zero.2 fun hm => hp (Cells.CurvePair.mem_crossings_of_mem_points t.2 hm),
      Multiset.count_eq_zero.2 fun hm => hp (Cells.CurvePair.mem_crossings_of_mem_points t'.2 hm)]

end FloerAnalysis.BP
