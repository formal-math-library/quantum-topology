/-
The top generator of a band pair and the degree of the others below it.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandPairDiscs
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Taming

/-!
# The top of a band pair

The graphs of two different waves in common bands are a band pair with the top crossings at the
origin.  So the top generator is the choice of the first corner everywhere: a class from it that
avoids the basepoints has the number of bands with the other corner as its index, and only the
class of the top itself has index zero.  Where generic paths count as in nice diagrams the
differential vanishes.

## Main results

* `FloerAnalysis.Isotopy.eq_top_of_index_zero`: no other generator in the degree of the top.
* `FloerAnalysis.Isotopy.IsBandPair.holdsForGenericPath_eq_zero`: the differential.
-/

noncomputable section

open Set Function Filter HeegaardFloer Manifold3
open scoped Manifold ContDiff Real Topology

namespace FloerAnalysis.Isotopy

variable {D : PointedDiagram} {G : Fin D.d → ℝ × ℝ → D.Surface} {v v' : ℝ × ℝ}

namespace PairRealisation

variable (R : PairRealisation D)

/-- The index of a class that avoids the basepoints is the sum of the differences of the choices
of its ends. -/
theorem index_of_isWFree {x y : Fin D.d → Bool}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (R.generator x).1 (R.generator y).1} {μ : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hw : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ) :
    μ = ∑ i, choiceDiff x y i := by
  obtain ⟨f, hf⟩ := exists_isDomain φ
  have hconst : ∀ z ∉ curveUnion (range ∘ D.lower) ∪ curveUnion (range ∘ D.upper),
      ∀ q ∈ connectedComponentIn
        (curveUnion (range ∘ D.lower) ∪ curveUnion (range ∘ D.upper))ᶜ z, f q = f z :=
    fun z hz q hq => hf.eq_of_mem_connectedComponentIn (fun k => (D.isClosed_circles k).1)
      (fun k => (D.isClosed_circles k).2) hz hq
  have heq := R.table.eqOn_spread hconst (forall_mem_range.2 ((hf.isWFree_iff D.w_notMem).1 hw))
  set u := fun n => regionValue f (R.table.region n)
  have hfu : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ (R.table.spread u) := fun p hp n => by
    rw [← heq hp]; exact hf p hp n
  rw [R.index_eq hfu hμ]
  exact Finset.sum_congr rfl fun i _ => (R.hasCorners_spread_iff u x y).1
    (hfu.hasCorners D.isCurveFamily_lower D.isCurveFamily_upper D.crosses) i

end PairRealisation

/-- **The top is alone in its degree**: a class of index zero from the top generator of two
different small waves that avoids the basepoints ends at the top. -/
theorem eq_top_of_index_zero (hG : IsBandFamily (range D.w) G) (hv : |v.1| + |v.2| < 1)
    (hv' : |v'.1| + |v'.2| < 1) (hne : v ≠ v')
    (hl : ∀ i, range (D.lower i) = range (bandCurve G v i))
    (hu : ∀ i, range (D.upper i) = range (bandCurve G v' i)) {θ y : D.Generator}
    (hθ : θ.1 = SymmetricProductSpace.mk (topPoint G v v'))
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) θ.1 y.1}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0)
    (hw : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ) : y = θ := by
  obtain ⟨G', h, htop⟩ := exists_isBandPair_wave hG hv hv' hne hl hu
  obtain ⟨R, hR⟩ := h.exists_pairRealisation
  obtain rfl : θ = R.generator fun _ => true := Subtype.ext (hθ.trans
    (congrArg SymmetricProductSpace.mk (funext fun k => ((hR (k, true)).1.trans (htop k)).symm)))
  obtain ⟨y, rfl⟩ := R.bijective_generator.surjective y
  have hs := R.index_of_isWFree hμ hw
  have hnn : ∀ i ∈ Finset.univ, 0 ≤ choiceDiff (fun _ => true) y i := fun i _ => by
    cases hy : y i <;> simp [choiceDiff, hy]
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hs.symm
  refine congrArg R.generator (funext fun i => ?_)
  have := h0 i (Finset.mem_univ i)
  cases hy : y i <;> simp [choiceDiff, hy] at this ⊢

/-- **The differential of a band pair vanishes for generic paths** where these count as in nice
diagrams. -/
theorem IsBandPair.holdsForGenericPath_eq_zero (h : IsBandPair D G)
    (hpolygon : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) f,
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      (∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p) →
      IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
        IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f)
    {data : AnalyticData D}
    (hcounts : data.HoldsForGenericPath fun J => ∀ (x y : D.Generator)
        (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
        (∀ f, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
            (IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
              IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f) →
          Odd (⋃ (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
              (_ : IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f),
            unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
              (torus (range ∘ D.upper)) x.1 y.1 ψ).ncard) ∧
        ((¬ ∃ f, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
            (IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
              IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f)) →
          moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) x.1 y.1 φ = ∅)) :
    data.HoldsForGenericPath fun J => D.hatDifferential J = 0 := by
  obtain ⟨U, hU, hUd, hUP⟩ := hcounts
  exact ⟨U, hU, hUd, fun J hJ => h.hatDifferential_eq_zero hpolygon (hUP J hJ)⟩

end FloerAnalysis.Isotopy

end
