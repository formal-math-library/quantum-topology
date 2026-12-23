/-
Nonnegative functions on the regions of the diagram with a small free pair.
-/
import Canon.Lemmas.FloerAnalysis.LINK.FreeValidity

/-!
# Nonnegative changed functions

An old function raised by a constant and changed in the three regions is determined off the
circles by its old values and the three new ones.  When it is nowhere negative there, neither the
raised old function nor the new values are.

## Main results

* `FloerAnalysis.Link.freeDomain_congr`: the old values determine it.
* `FloerAnalysis.Link.nonneg_of_freeDomain`: positivity.
-/

open Set Metric Filter Manifold3 HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.Link

variable {k : ℕ} {P : LinkPointed k} {c : BoundaryCoordinates P.D.Surface 1} {τ l : ℝ}
  (hc : (c.coord 0).target = ball 0 4)
  (hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet P.D.lower ∪ Manifold3.circleSet P.D.upper ∪ range P.D.w))
  (hs : IsFreeScale τ l)

/-- Equal old functions off the old circles give equal changed functions off all circles. -/
theorem freeDomain_congr {g g' : P.D.Surface → ℤ}
    (h : EqOn g g' (offCurves (range ∘ P.D.lower) (range ∘ P.D.upper))) (v : Fin 3 → ℤ) :
    EqOn (freeDomain c τ l g v) (freeDomain c τ l g' v)
      (offCurves (range ∘ (freePairData hc hdis hs).addPair.lower)
        (range ∘ (freePairData hc hdis hs).addPair.upper)) := fun p hp => by
  simp only [freeDomain, h ((freePairData hc hdis hs).offCurves_subset hp),
    h (source_subset_offCurves hdis (c.point_mem 0))]

/-- **Positivity**: of the raised old function and of the three values. -/
theorem nonneg_of_freeDomain (hτ : 0 < τ) {x y : P.D.Generator}
    {φ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1}
    {g : P.D.Surface → ℤ} (hg : IsDomain (range ∘ P.D.lower) (range ∘ P.D.upper) φ g) {e : ℤ}
    {v : Fin 3 → ℤ}
    (hnn : ∀ p ∈ offCurves (range ∘ (freePairData hc hdis hs).addPair.lower)
      (range ∘ (freePairData hc hdis hs).addPair.upper),
      0 ≤ freeDomain c τ l (fun p => g p + e) v p) :
    (∀ p ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper), 0 ≤ g p + e) ∧ ∀ i, 0 ≤ v i := by
  obtain ⟨hout, hmid, hin⟩ := freeDomain_values hc hdis hs hτ hg e v
  refine ⟨fun p hp => ?_, fun i => ?_⟩
  · by_cases hps : p ∈ (c.coord 0).source
    · rw [apply_eq_centre hc hdis (eventually_and_hasCorners_of_isDomain hg).1 hps]
      obtain ⟨⟨hl5, hu5⟩, hb5⟩ := five_outside hs hτ
      have h5 := (freePoint_notMem_iff hc hdis hs hτ hb5).2 ⟨hl5.ne', hu5.ne'⟩
      have hn5 : ∀ i, freePoint c l 5 ∉ freeRegion c τ l i := by
        rintro i ⟨e', he, hee⟩
        obtain rfl := (isDisc_freePoint hc hs.pos).injOn
          (freePiece_subset_scaled hs hτ i he) hb5 hee
        obtain ⟨h1, h2⟩ := he
        fin_cases i <;> simp [freeSign] at h1 h2 <;> linarith
      rw [← hmid _ (freePoint_mem_source hc hs hb5) hn5]
      exact hnn _ h5
    · rw [← hout p hps]
      exact hnn p (mem_offCurves_of_notMem_source hc hdis hs hp hps)
  · obtain ⟨h0, h1, h2⟩ := centres_mem_freeRegion hτ (c := c) (l := l)
    have : (freeRegion c τ l i).Nonempty := by
      fin_cases i
      exacts [⟨_, h0⟩, ⟨_, h1⟩, ⟨_, h2⟩]
    obtain ⟨p, hp⟩ := this
    rw [← hin i p hp]
    exact hnn p (freeRegion_subset_offCurves hc hdis hs hτ i hp)

end FloerAnalysis.Link

end
