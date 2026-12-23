/-
The translate pairs of a band quadruple: their cycles and the degree of the last top.
-/
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.ISO.BandPairTop
import Canon.Lemmas.FloerAnalysis.ISO.BandTops

/-!
# The translate pairs of a band quadruple

Two different waves of a band model make a band pair, whose regions off the basepoints are
bigons, so where generic paths count as in nice diagrams the differential of the pair vanishes,
whatever the number of circles.  In the pair of the first and the last wave a class of index zero
from the top that avoids the basepoints ends at the top.

## Main results

* `FloerAnalysis.Isotopy.IsBandModel.holdsForGenericPath_eq_zero`: the differentials vanish.
* `FloerAnalysis.Isotopy.IsBandModel.holdsForGenericPath_bandTop`: so the tops are cycles.
* `FloerAnalysis.Isotopy.IsBandModel.eq_bandTop_of_index_zero`: the degree of the last top.
-/

open Set Function HeegaardFloer Manifold3
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Isotopy

variable {D : PointedDiagram} {z Q : Set D.Surface} {G : Fin D.d → ℝ × ℝ → D.Surface}
  {v : Fin 3 → ℝ × ℝ}

/-- The bands of a band model avoid the basepoints. -/
theorem IsBandModel.bands_w (h : IsBandModel D z Q G v) : IsBandFamily (range D.w) G :=
  ⟨h.bands.isBand, h.bands.eq_of_apply_eq, fun i p hp hw => h.bands.notMem i p hp
    (Or.inl (Or.inl hw))⟩

/-- **The differentials of the translate pairs vanish** for generic paths, given the shape of
positive domains of index one and the counts in nice diagrams. -/
theorem IsBandModel.holdsForGenericPath_eq_zero (h : IsBandModel D z Q G v)
    (hpolygon : ∀ E : PointedDiagram,
      IsNiceDiagram (univ : Set E.Surface) E.lower E.upper (range E.w) →
      ∀ (x y : E.Generator)
        (φ : WhitneyClass (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x.1 y.1) f,
      IsDomain (range ∘ E.lower) (range ∘ E.upper) φ f →
      IsWFree (range ∘ E.lower) (range ∘ E.upper) E.w φ →
      IsMaslovIndex (range ∘ E.lower) (range ∘ E.upper) φ 1 →
      (∀ p ∈ offCurves (range ∘ E.lower) (range ∘ E.upper), 0 ≤ f p) →
      IsPolygonDomain (range ∘ E.lower) (range ∘ E.upper) 1 x.1 y.1 f ∨
        IsPolygonDomain (range ∘ E.lower) (range ∘ E.upper) 2 x.1 y.1 f)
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
    (Δ : MultiAnalyticData (bandQuadruple h)) (l l' : Fin 3) (hl : l.succ ≠ l'.succ) :
    (Δ.pairData l.succ l'.succ hl).HoldsForGenericPath fun J =>
      ((bandQuadruple h).pair l.succ l'.succ hl).hatDifferential J = 0 := by
  set E := (bandQuadruple h).pair l.succ l'.succ hl
  have hne : v l ≠ v l' := h.wave_ne fun e => hl (congrArg Fin.succ e)
  obtain ⟨G', hG', -⟩ := exists_isBandPair_wave (D := E) h.bands_w (h.small l) (h.small l') hne
    (fun _ => rfl) fun _ => rfl
  obtain ⟨R, -⟩ := hG'.exists_pairRealisation
  obtain ⟨U, hU, hUd, hUP⟩ := hcounts E (Δ.pairData l.succ l'.succ hl) R.isNiceDiagram
  refine ⟨U, hU, hUd, fun J hJ => hG'.hatDifferential_eq_zero
    (hpolygon E R.isNiceDiagram) fun x y φ hwf hμ => ?_⟩
  obtain ⟨h₁, h₂⟩ := hUP J hJ x y φ hwf hμ
  exact ⟨fun f hf hpoly => (h₁ f hf hpoly).2, h₂⟩

/-- The tops are cycles for generic paths of which the differential vanishes. -/
theorem IsBandModel.holdsForGenericPath_bandTop (h : IsBandModel D z Q G v)
    (Δ : MultiAnalyticData (bandQuadruple h)) {l l' : Fin 3} {hl : l.succ ≠ l'.succ}
    (h0 : (Δ.pairData l.succ l'.succ hl).HoldsForGenericPath fun J =>
      ((bandQuadruple h).pair l.succ l'.succ hl).hatDifferential J = 0) :
    (Δ.pairData l.succ l'.succ hl).HoldsForGenericPath fun J =>
      ((bandQuadruple h).pair l.succ l'.succ hl).hatDifferential J
        (Finsupp.single (bandTop h l l') 1) = 0 := by
  obtain ⟨U, hU, hUd, hUP⟩ := h0
  exact ⟨U, hU, hUd, fun J hJ => LinearMap.congr_fun (hUP J hJ) _⟩

/-- **The last top is alone in its degree.** -/
theorem IsBandModel.eq_bandTop_of_index_zero (h : IsBandModel D z Q G v)
    (y : (bandQuadruple h).Generator 1 3)
    (φ : WhitneyClass (torus (range ∘ (bandQuadruple h).curve 1))
      (torus (range ∘ (bandQuadruple h).curve 3)) (bandTop h 0 2).1 y.1)
    (hμ : IsMaslovIndex (range ∘ (bandQuadruple h).curve 1) (range ∘ (bandQuadruple h).curve 3)
      φ 0)
    (hw : IsWFree (range ∘ (bandQuadruple h).curve 1) (range ∘ (bandQuadruple h).curve 3) D.w φ) :
    y = bandTop h 0 2 :=
  eq_top_of_index_zero (D := (bandQuadruple h).pair 1 3 (by decide)) (G := G) (θ := bandTop h 0 2)
    (y := y) (φ := φ) h.bands_w (h.small 0) (h.small 2) (h.wave_ne (by decide)) (fun _ => rfl)
    (fun _ => rfl) rfl hμ hw

end FloerAnalysis.Isotopy
