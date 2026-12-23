/-
The ends at joins and odd shuffles at a generic structure.
-/
import Canon.Lemmas.BorderedFloer.EmbeddedCurve.Ends
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.AngularExists
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleEndNear
import Canon.Lemmas.BorderedFloer.Strips.Generic.RegularModel

/-!
# The ends at joins and odd shuffles

At a structure at which the kernels at the maps of index one move by translation, as at a generic
one, every join curve end and every odd shuffle end of a space of index two is one end of the
orbits: in the model at its curve the equation is regular and the nearby maps with the chords of
the space are glued curves.

## Main results

* `BorderedFloer.Strips.exists_isEndAt_of_weakSplit`: the end at a curve with a weak splitting or
  shuffle in the place of a set of chords.
* `BorderedFloer.Strips.exists_isEndAt_of_join_or_shuffle`: **the two kinds of ends**.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover

noncomputable section

set_option maxSynthPendingDepth 3

namespace BorderedFloer.Strips

open AnalyticBorderedDiagram CurveModel

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {V : Set H.Surface}
  {x y : H.Generator} {n : H.Surface → ℤ}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {l : ℕ}
  {τ : Finset (Fin (4 * k) × Fin (4 * k))}
  {v₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The end at a weak splitting or shuffle.**  A map of index one with the chords `ρs.set l τ`,
`ρs` of index two, whose kernels move by translation is one end of the orbits of `ρs`. -/
theorem exists_isEndAt_of_weakSplit (hVo : IsOpen V) (hpV : H.puncture ∈ V)
    (hVc : closure V ⊆ H.endChart.source) (K : H.structuresSplitOver V) {hl : l < ρs.length}
    (hτ : IsWeakSplitting (ρs[l]'hl) τ ∨ IsWeakShuffle (ρs[l]'hl) τ)
    (hρs : ∀ ρ ∈ ρs, ρ.Nonempty) (hone : H.embeddedIndex x y n (ρs.set l τ) = 1)
    (htwo : H.embeddedIndex x y n ρs = 2)
    (hv₀ : v₀ ∈ tautMaps H (K.1 : H.StructureFamily) x y n (ρs.set l τ)) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hmv : MovesByTranslation (fun K : H.structuresSplitOver V =>
      tautMaps H (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) x y n (ρs.set l τ)) p K v₀) :
    ∃ N L, Orbits.IsEndAt (M := tautMaps H (K.1 : H.StructureFamily) x y n ρs) v₀ N L := by
  obtain ⟨X, _, _, Pm, Pp, E, u, v, hc, hn, hw⟩ := hv₀
  have := hc.source.1
  have := hc.source.2
  have hs := isSimpleCurve_of_isCurve hc
  obtain ⟨t₁, lab, -, hlab, hch⟩ := hc.chords
  obtain ⟨e, he⟩ := hc.nonempty_chords _ (List.getElem_mem (n := l)
    (show l < (ρs.set l τ).length by rwa [List.length_set]))
  obtain ⟨q, -, hq⟩ := hlab.surjOn (show ((⟨l, by rwa [List.length_set]⟩ : Fin _), e) ∈
    {e : Fin (ρs.set l τ).length × _ | e.2 ∈ (ρs.set l τ)[(e.1 : ℕ)]} from he)
  have hg : 0 < H.genus := by
    obtain ⟨hfin, hline, -⟩ := hs.fibre_bounds
    rw [← hline (1 + t₁ (lab q).1 * Complex.I) (.inr (by simp)), ncard_pos (hfin _ (by simp)).1]
    exact ⟨q, fun hP => disjoint_left.1 hc.punctures.2.2.2 hP q.2, (hch q).1⟩
  have hne : ∃ q, u q ∉ x.1 := by
    refine ⟨q, fun hx => ?_⟩
    rw [← hc.asymptotic.1.2] at hx
    obtain ⟨q', hq', he⟩ := hx
    exact disjoint_left.1 hc.punctures.2.2.2 (.inl hq')
      ((hc.eq_puncture_iff q').1 (he.trans ((hc.eq_puncture_iff _).2 q.2)))
  obtain ⟨Va, hVa⟩ := Adjunction.exists_isAngularField H
  refine (exists_regularModel K (hVo.mem_nhds hpV) hVc (nonempty_flatSystem (H := H)).some hVa hg
    hc hn hw hone hne hp hp' hmv).elim fun _ h => (h.2 1 one_pos).elim fun ι h => h.elim fun _ h =>
    h.elim fun M h => h.elim fun t h => h.elim fun δ h => h.elim fun ξ h => h.elim fun hK h => ?_
  obtain ⟨-, -, ht, hcen, hsep, hE, hord, h⟩ := h
  obtain ⟨-, -, hδ, hcurve, -, hpatch, h⟩ := h
  obtain ⟨hread, hKeq, -, hzero, hsurj, hrank, h⟩ := h
  obtain ⟨hclose, hfib, hF, hmotion⟩ := h
  obtain ⟨η₀, hη₀, hclose⟩ := hclose
  exact M.exists_isEndAt_double hs.isStripMap rfl hVo hpV hVa hτ hρs hc hn hw hone htwo hord ht
    hcen (exists_centre_east hc hE) hE hsep hp hp' hδ (half_lt_self hδ.pos) hread hcurve
    (fun i q hq => ((hpatch i q hq).trans_lt (half_lt_self hδ.pos)).trans_le hδ.le_radius) hfib
    (half_pos hδ.pos) hη₀ hclose hK hKeq hzero ⟨hsurj, hrank⟩ hF hmotion

/-- **Join curve ends and odd shuffle ends are ends**, where the kernels at the maps of index one
move by translation. -/
theorem exists_isEndAt_of_join_or_shuffle (hVo : IsOpen V) (hpV : H.puncture ∈ V)
    (hVc : closure V ⊆ H.endChart.source) (K : H.structuresSplitOver V)
    (hρs : ∀ ρ ∈ ρs, ρ.Nonempty) (htwo : H.embeddedIndex x y n ρs = 2)
    (hp : 2 < p) (hp' : p ≠ ⊤)
    (hmv : ∀ σ, H.embeddedIndex x y n σ = 1 →
      ∀ w ∈ tautMaps H (K.1 : H.StructureFamily) x y n σ,
        MovesByTranslation (fun K : H.structuresSplitOver V =>
          tautMaps H (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) x y n σ) p K w)
    (hv₀ : v₀ ∈ tautMaps H (K.1 : H.StructureFamily) x y n (ρs.set l τ))
    (hend : (l, τ, H.translates (graph H v₀)) ∈
        H.imageJoinEnds (K.1 : H.StructureFamily) x y n ρs ∨
      (l, τ, H.translates (graph H v₀)) ∈
        H.imageShuffleEnds (K.1 : H.StructureFamily) x y n ρs) :
    ∃ N L, Orbits.IsEndAt (M := tautMaps H (K.1 : H.StructureFamily) x y n ρs) v₀ N L := by
  rcases hend with ⟨hl, hτ, hone, -⟩ | ⟨hl, hτ, hone, -⟩
  · exact exists_isEndAt_of_weakSplit hVo hpV hVc K (hl := hl) (.inl hτ) hρs hone htwo hv₀ hp hp'
      (hmv _ hone v₀ hv₀)
  · exact exists_isEndAt_of_weakSplit hVo hpV hVc K (hl := hl) (.inr hτ) hρs hone htwo hv₀ hp hp'
      (hmv _ hone v₀ hv₀)

end BorderedFloer.Strips
