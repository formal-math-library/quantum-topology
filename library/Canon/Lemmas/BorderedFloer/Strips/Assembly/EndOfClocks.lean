/-
The end at a two-story end from clocks.
-/
import Canon.Lemmas.BorderedFloer.EmbeddedCurve.Ends
import Canon.Lemmas.BorderedFloer.Strips.Assembly.TwoStoryNhds
import Canon.Lemmas.BorderedFloer.Strips.Gluing.BrokenApproximation
import Canon.Lemmas.BorderedFloer.Strips.Gluing.BrokenLength

/-!
# A two-story end from clocks

The two stories of an end are not constant and meet in the tuple of their common generator.  So
clocks of the two and, for each large half length, exactly one normalised map near the pair make
the neighbourhoods of the end one end of the orbit space.

## Main results

* `BorderedFloer.Strips.IsTwoStoryNhds.apply_topPoint_eq`: the stories meet.
* `BorderedFloer.Strips.IsTwoStoryNhds.exists_isEnd_of_clocks`: the end.
-/

open Set Filter Metric
open scoped Topology unitInterval

noncomputable section

namespace BorderedFloer.Strips.IsTwoStoryNhds

open AnalyticBorderedDiagram HeegaardFloer FloerAnalysis
open FloerAnalysis.Orbits (arcForm shiftForm IsClock IsNearPair)

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {J : H.StructureFamily} {x y : H.Generator} {n : H.Surface → ℤ}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {G : Type*} [MetricSpace G]
  {e : SymmetricProductSpace H.Surface H.genus → G}
  {v : H.imageStoryEnds J x y n ρs → Fin 2 →
    C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {N : H.imageStoryEnds J x y n ρs → ℝ → Set (Orbits.Space (tautMaps H J x y n ρs))}

/-- The two stories meet. -/
theorem apply_topPoint_eq (hN : IsTwoStoryNhds J x y n ρs e v N)
    (s : H.imageStoryEnds J x y n ρs) :
    v s 0 StripPath.topPoint = v s 1 StripPath.bottomPoint := by
  obtain ⟨n₁, n₂, -, -, -, hm₁, hm₂, -, -⟩ := hN.stories s
  obtain ⟨X₁, _, _, Pm₁, Pp₁, E₁, u₁, v₁, hc₁, -, hw₁⟩ := hm₁
  obtain ⟨X₂, _, _, Pm₂, Pp₂, E₂, u₂, v₂, hc₂, -, hw₂⟩ := hm₂
  exact (apply_topPoint_eq_bottomPoint (isSimpleCurve_of_isCurve hc₁) hw₁
    (isSimpleCurve_of_isCurve hc₂) hw₂).1

/-- **The end.**  With clocks of the stories and, for each large half length, one normalised map
near the pair and only one, the neighbourhoods of the end have a length. -/
theorem exists_isEnd_of_clocks (hN : IsTwoStoryNhds J x y n ρs e v N)
    (h : Topology.IsEmbedding e) (s : H.imageStoryEnds J x y n ρs)
    {G₁ G₁' G₂ G₂' : C(ℝ × I, SymmetricProductSpace H.Surface H.genus) → ℝ}
    (hG₁ : IsClock (v s 0) G₁ G₁') (hG₂ : IsClock (v s 1) G₂ G₂')
    (hfamily : let _ := h.comapMetricSpace
      ∀ ε > 0, ∀ᶠ a in atTop, ∃ w : tautMaps H J x y n ρs,
        IsNearPair (v s 0) (v s 1) (-a) a ε w.1 ∧
        G₁ (shiftForm (-a) (arcForm w.1)) = 0 ∧ G₂ (shiftForm a (arcForm w.1)) = 0)
    (hunique : let _ := h.comapMetricSpace
      ∃ ε > 0, ∀ᶠ a in atTop, ∀ w w' : tautMaps H J x y n ρs,
      IsNearPair (v s 0) (v s 1) (-a) a ε w.1 → IsNearPair (v s 0) (v s 1) (-a) a ε w'.1 →
      G₁ (shiftForm (-a) (arcForm w.1)) = 0 → G₂ (shiftForm a (arcForm w.1)) = 0 →
      G₁ (shiftForm (-a) (arcForm w'.1)) = 0 → G₂ (shiftForm a (arcForm w'.1)) = 0 → w = w') :
    ∃ L, Orbits.IsEnd (N s) L := by
  let := h.comapMetricSpace
  obtain ⟨n₁, n₂, -, h₁, h₂, hm₁, hm₂, -, -⟩ := hN.stories s
  rw [hN.eq_brokenNhd h s]
  exact Orbits.exists_isEnd_of_clocks translate_mem_tautMaps
    (exists_ne_of_mem_tautMaps (by rw [h₁]; norm_num) hm₁)
    (exists_ne_of_mem_tautMaps (by rw [h₂]; norm_num) hm₂) (hN.apply_topPoint_eq s) hG₁ hG₂
    hfamily hunique

end BorderedFloer.Strips.IsTwoStoryNhds
