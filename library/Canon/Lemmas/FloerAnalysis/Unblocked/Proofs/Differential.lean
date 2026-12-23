/-
The hat differentials of two diagrams that agree away from the regions of the basepoints.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Proofs.HatRegular
import Canon.Lemmas.FloerAnalysis.HAT.Assembly
import Canon.Lemmas.FloerAnalysis.Unblocked.Admissible
import Canon.Lemmas.FloerAnalysis.Unblocked.Data

/-!
# The hat differential away from the regions of the basepoints

Let a biholomorphism of open pieces of the surfaces of two pointed diagrams take the circles of the
one to those of the other, and let the complement of each piece lie in the regions of the
basepoints, and meet each of them.  If the first diagram is admissible, so is the second, and for
suitable data and generic paths the two have the same hat differential.

## Main results

* `FloerAnalysis.AnalyticData.holdsForGenericPath_finite_counted`: finite counts.
* `FloerAnalysis.exists_hatDifferential_eq`: the differentials agree.
-/

noncomputable section

open Set HeegaardFloer SymmetricProductSpace
open scoped Manifold ContDiff ENNReal

namespace FloerAnalysis

open Stab

/-- For a generic path of an admissible diagram the counted discs are finite in number. -/
theorem AnalyticData.holdsForGenericPath_finite_counted {D : PointedDiagram} (A : AnalyticData D)
    (hD : D.IsAdmissible) : A.HoldsForGenericPath fun J => A.IsPath J → ∀ x y : D.Generator,
      Finite (Σ φ : {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 //
          IsCounted (range ∘ D.lower) (range ∘ D.upper) D.w φ},
        unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ.1) := by
  have hp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  obtain ⟨G, h1, h2, hG⟩ := A.holdsForGenericPath_isHatRegular (p := 4) (by norm_num) (by norm_num)
  exact ⟨G, h1, h2, fun J hJ hpath x y => HatAssembly.finite_counted
    (A.finite_classes_of_isPath hpath hD · · 1)
    (fun _ _ _ => A.finite_unparametrizedModuli_of_isHatRegular (by norm_num) (by norm_num) hpath
      (hG J hJ)) x y⟩

/-- **The hat differential sees only the unblocked parts.**  Let a biholomorphism match the
unblocked parts of two pointed diagrams, the first of them admissible.  Then the second is
admissible, the generators correspond, and for suitable data and generic paths the hat differentials
agree. -/
theorem exists_hatDifferential_eq {D D' : PointedDiagram}
    {e : OpenPartialHomeomorph D.Surface D'.Surface}
    (h : MatchesUnblocked e D.lower D.upper D.w D'.lower D'.upper D'.w)
    (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source) (hes : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target)
    (hD : D.IsAdmissible) : D'.IsAdmissible ∧
      ∃ (g : D.Generator ≃ D'.Generator) (A : AnalyticData D) (A' : AnalyticData D'),
        (∀ x, points (g x).1 = (points x.1).map e) ∧
        ∀ Q Q', A.HoldsForGenericPath Q → A'.HoldsForGenericPath Q' →
          ∃ J J', Q J ∧ Q' J' ∧ ∀ x y, D'.hatDifferential J' (Finsupp.single (g x) 1) (g y) =
            D.hatDifferential J (Finsupp.single x 1) y := by
  have hf := D.finite_generator
  have hf' := D'.finite_generator
  have hl' := D'.isCurveFamily_lower
  have hu' := D'.isCurveFamily_upper
  have hc' := D'.crosses
  obtain ⟨g', k', d', hd1', hd0', S', hS', lo', up', w', hls', hus', hld', hud', htr', hwi',
    hwn', hlc', huc'⟩ := D'
  obtain ⟨τ, -⟩ := MatchesUnblocked.exists_equiv h.lower_subset h.lower_eq D.lower_disjoint hld'
  obtain rfl := Fin.equiv_iff_eq.1 ⟨τ⟩
  have H : IsHolomorphicMatch e D.lower D.upper D.w lo' up' w' :=
    { h with
      contMDiffOn := he
      contMDiffOn_symm := hes
      lower := D.isCurveFamily_lower
      upper := D.isCurveFamily_upper
      crosses := D.crosses
      lower' := hl'
      upper' := hu'
      crosses' := hc' }
  have : CompactSpace S' := hS'.compactSpace
  obtain ⟨B, V, m, B', V', m', hA, hA', hm⟩ := H.exists_isMatched
  let A : AnalyticData D :=
    ⟨⟨B, V, m, hA.isData, hA.meetsEveryRegion⟩, hA.disjoint_closure, hA.w_mem⟩
  refine ⟨H.isAdmissible hD, H.generatorEquiv, A,
    ⟨⟨B', V', m', hA'.isData, hA'.meetsEveryRegion⟩, hA'.disjoint_closure, hA'.w_mem⟩,
    fun x => points_map e x.1, fun Q Q' hQ hQ' => ?_⟩
  obtain ⟨J, -, hJ, ⟨hQJ, hQJ'⟩, hfin⟩ := A.exists_generic_near_complexStructure
    ((hQ.and_of_compactSpace (hm.holdsForGenericPath hQ')).and_of_compactSpace
      (A.holdsForGenericPath_finite_counted hD)) Filter.univ_mem
  exact ⟨J, carriedPath e J, hQJ, hQJ', fun x y =>
    H.single_apply_eq (hm.correspond hJ) x y (hfin hJ x y)⟩

end FloerAnalysis
