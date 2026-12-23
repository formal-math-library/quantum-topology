/-
The tops of a band quadruple are cycles where generic paths count as in nice diagrams.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandCycles
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.Shape

/-!
# The cycles of a band quadruple

A positive domain of index one of a nice diagram is an empty bigon or square, so the counts in
nice diagrams alone make the differentials of the translate pairs of a band model vanish, and
with them the tops are cycles.

## Main results

* `FloerAnalysis.Isotopy.IsBandModel.holdsForGenericPath_cycle`: the cycles.
-/

open Set Function HeegaardFloer Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Isotopy

/-- **The tops are cycles** for generic paths, given the counts in nice diagrams. -/
theorem IsBandModel.holdsForGenericPath_cycle {D : PointedDiagram} {z Q : Set D.Surface}
    {G : Fin D.d → ℝ × ℝ → D.Surface} {v : Fin 3 → ℝ × ℝ} (h : IsBandModel D z Q G v)
    (hcounts : ∀ (E : PointedDiagram) (A : AnalyticData E),
      IsNiceDiagram (univ : Set E.Surface) E.lower E.upper (range E.w) →
      A.HoldsForGenericPath fun J => ∀ (x y : E.Generator)
        (φ : WhitneyClass (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x.1 y.1),
      IsWFree (range ∘ E.lower) (range ∘ E.upper) E.w φ →
      IsMaslovIndex (range ∘ E.lower) (range ∘ E.upper) φ 1 →
        (∀ f, IsDomain (range ∘ E.lower) (range ∘ E.upper) φ f →
            (IsPolygonDomain (range ∘ E.lower) (range ∘ E.upper) 1 x.1 y.1 f ∨
              IsPolygonDomain (range ∘ E.lower) (range ∘ E.upper) 2 x.1 y.1 f) →
          (¬ (E.genus = 2 ∧ E.k = 1) →
            Odd (unparametrizedModuli 𝓘(ℝ, Fin E.d → ℂ) J (torus (range ∘ E.lower))
              (torus (range ∘ E.upper)) x.1 y.1 φ).ncard) ∧
          Odd (⋃ (ψ : WhitneyClass (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x.1 y.1)
              (_ : IsDomain (range ∘ E.lower) (range ∘ E.upper) ψ f),
            unparametrizedModuli 𝓘(ℝ, Fin E.d → ℂ) J (torus (range ∘ E.lower))
              (torus (range ∘ E.upper)) x.1 y.1 ψ).ncard) ∧
        ((¬ ∃ f, IsDomain (range ∘ E.lower) (range ∘ E.upper) φ f ∧
            (IsPolygonDomain (range ∘ E.lower) (range ∘ E.upper) 1 x.1 y.1 f ∨
              IsPolygonDomain (range ∘ E.lower) (range ∘ E.upper) 2 x.1 y.1 f)) →
          moduliSpace 𝓘(ℝ, Fin E.d → ℂ) J (torus (range ∘ E.lower))
            (torus (range ∘ E.upper)) x.1 y.1 φ = ∅))
    (Δ : MultiAnalyticData (bandQuadruple h)) (l l' : Fin 3) (hl : l < l') :
    (Δ.pairData l.succ l'.succ (Fin.succ_lt_succ_iff.2 hl).ne).HoldsForGenericPath fun J =>
      ((bandQuadruple h).pair l.succ l'.succ (Fin.succ_lt_succ_iff.2 hl).ne).hatDifferential J
        (Finsupp.single (bandTop h l l') 1) = 0 :=
  h.holdsForGenericPath_bandTop Δ <| h.holdsForGenericPath_eq_zero
    (fun E hn x y _ _ hf hw hμ hpos => Cells.isEmptyPolygon_of_index_one hn hf hpos
      ((hf.isWFree_iff E.w_notMem).1 hw) (E.maslovIndex_eq_measures x y hμ hf))
    hcounts Δ l l' _

end FloerAnalysis.Isotopy
