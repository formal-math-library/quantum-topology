import Canon.Lemmas.ComplementaryLemmas.CWExtension
import Canon.FurtherNotions.OrthogonalRing
import Canon.Topology.CWComplex.Classical.Basic

/-!
# Products of maps from CW complexes to a ring spectrum

The products of an orthogonal ring spectrum are continuous along maps from compact Hausdorff spaces,
such as the closed cells of a CW complex.

## Main results

* `ComplementaryLemmas.continuous_mul_of_cw`: the product of two continuous maps from a CW complex to the
  spaces of an orthogonal ring spectrum is continuous.
-/

open Set Metric Topology

namespace ComplementaryLemmas

/-- The product of two continuous maps from a CW complex to the spaces of an orthogonal ring
spectrum is continuous. -/
theorem continuous_mul_of_cw (A : FurtherNotions.OrthogonalRing) {X : Type*} [TopologicalSpace X]
    [CWSpace X] {n m k : ℕ} (h : n + m = k) {f : X → A.X n} {g : X → A.X m} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => A.μ n m k h (f x) (g x) := by
  refine continuous_of_closedCells fun d i => continuousOn_iff_continuous_domRestrict.2 ?_
  let K := closedBall (0 : Fin d → ℝ) 1
  have hK : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let q : K → RelCWComplex.closedCell (C := (univ : Set X)) d i :=
    fun v => ⟨RelCWComplex.map d i v, mem_image_of_mem _ v.2⟩
  have hq : Continuous q := Continuous.subtype_mk
    (continuousOn_iff_continuous_domRestrict.1 (RelCWComplex.continuousOn d i)) _
  have hq' : Function.Surjective q := by
    rintro ⟨_, v, hv, rfl⟩
    exact ⟨⟨v, hv⟩, rfl⟩
  refine (hq.isClosedMap.isQuotientMap hq hq').continuous_iff.2 ?_
  exact A.continuous_mul h (hf.comp (continuous_subtype_val.comp hq))
    (hg.comp (continuous_subtype_val.comp hq))

end ComplementaryLemmas
