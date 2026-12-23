/-
An empty embedded bigon or square with no flat domain below it has an odd count of discs.
-/
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.Assembly
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.ModelOrbit
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.Parity

/-!
# Local counts

In any diagram, let a polygon domain of index one avoid the basepoints and let no non-zero
non-negative domain below it have index at most zero.  The discs with this domain have one
regular orbit at the complex structure, and their classes can only break into classes with domains
below the polygon, so for a generic path they are odd in number.

## Main results

* `FloerAnalysis.NICE.holdsForGenericPath_odd_of_below`: the odd count.
-/

noncomputable section

open Set HeegaardFloer
open scoped Manifold ContDiff ENNReal

namespace FloerAnalysis.NICE

variable {D : PointedDiagram}

/-- **A polygon without flat domains below it is counted oddly**: for a generic path the classes of
index one whose domain is an embedded bigon or square that avoids the basepoints, with no flat
domain below it, have an odd number of orbits of discs. -/
theorem holdsForGenericPath_odd_of_below (A : AnalyticData D) :
    A.HoldsForGenericPath fun J => ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
      (f : D.Surface → ℤ), IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      (∀ m, f (D.w m) = 0) → IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      Cells.HasNoFlatDomainsBelow D f →
      (IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
        IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f) →
      Odd (⋃ (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
          (_ : IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f),
        unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 ψ).ncard := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hindex : TR.HasDiscIndex A 3 := TR.hasDiscIndex_of_smooth hp hp' (TR.hasSmoothDiscs A)
  refine TR.holdsForGenericPath_regularDiscs A hp hp' hindex
    fun J hG x y φ f hf hf0 hμ hflat hpoly => ?_
  refine odd_ncard_biUnion_discs A (p := 3) J.2 hf
    ((hf.isWFree_iff fun m => D.w_notMem m).2 hf0) hμ (fun ψ hψ u hu => ?_)
    (ncard_eq_one_and_isRegularDisc_of_isEmptyPolygon A hp hp' hindex hpoly)
    fun J' hJ' ψ hψ _ hψμ => finite_and_ncard_mod_two_eq_of_below A hp hp' J.1 J' J.2 hJ' x y ψ
      hflat hψ hf0 (fun q hq => ?_) hψμ
  · obtain ⟨hdisc, hcls⟩ := TR.mem_moduliSpace_iff_isDisc.1 hu
    exact hG x y u hdisc (CPT.not_forall_eq_of_isMaslovIndex_one
      (fun ν hν => (existsUnique_isMaslovIndex_and_index_formula_proved D x y ψ).1.unique hν hψ)
      hdisc.1 hcls)
  · rcases hpoly with h | h <;> rcases h.2.1 q hq with e | e <;> simp [e]

end FloerAnalysis.NICE
