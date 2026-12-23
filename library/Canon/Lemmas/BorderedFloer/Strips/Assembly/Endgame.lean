/-
Finiteness and parity of the ends from the orbit spaces of tautological maps.
-/
import Canon.Lemmas.BorderedFloer.EmbeddedCurve.Ends
import Canon.Lemmas.BorderedFloer.Strips.Assembly.OrbitSpace

/-!
# From orbit spaces to the counts of ends

A discrete orbit space in which sequences have convergent subsequences gives a finite moduli
space.  An orbit space that is a one-manifold, with glued ends indexed by the ends of the four
kinds, gives evenly many of them.

## Main results

* `BorderedFloer.Strips.finite_moduliSpace_of_discrete`: index one.
* `BorderedFloer.Strips.even_ends_of_gluedEnds`: index two.
* `BorderedFloer.Strips.eventually_translate_of_charts`, `BorderedFloer.Strips.exists_chart_orbits`:
  their hypotheses from charts of the space of tautological maps.
-/

open Set Filter Metric FloerAnalysis
open scoped Topology

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {J : H.StructureFamily} {x y : H.Generator} {n : H.Surface → ℤ}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}

/-- **Finiteness.**  If the maps near each one are its translates and every sequence of orbits has
a convergent subsequence, the moduli space is finite. -/
theorem finite_moduliSpace_of_discrete
    (hdisc : ∀ w : tautMaps H J x y n ρs, ∀ᶠ w' in 𝓝 w, ∃ τ, translate τ w.1 = w'.1)
    (hseq : ∀ a : ℕ → Orbits.Space (tautMaps H J x y n ρs),
      ∃ p, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (a ∘ φ) atTop (𝓝 p)) :
    (H.imageModuliSpace J x y n ρs).Finite :=
  have := Orbits.finite_of_discrete translate_mem_tautMaps hdisc hseq
  Set.finite_coe_iff.1 (Finite.of_equiv _ (orbitEquiv H J x y n ρs))

/-- Where the tautological maps form a line, those near each one are its translates. -/
theorem eventually_translate_of_charts (hindex : H.embeddedIndex x y n ρs ≠ 0)
    (hchart : ∀ w : tautMaps H J x y n ρs, ∃ Θ : OpenPartialHomeomorph (tautMaps H J x y n ρs)
      (EuclideanSpace ℝ (Fin 1)), w ∈ Θ.source) (w : tautMaps H J x y n ρs) :
    ∀ᶠ w' in 𝓝 w, ∃ τ, translate τ w.1 = w'.1 :=
  Orbits.eventually_translate translate_mem_tautMaps
    (fun _ h => exists_ne_of_mem_tautMaps hindex h) finrank_euclideanSpace_fin (hchart w)

/-- Where the tautological maps form a surface, each orbit has a chart to the line. -/
theorem exists_chart_orbits (hindex : H.embeddedIndex x y n ρs ≠ 0)
    (hchart : ∀ w : tautMaps H J x y n ρs, ∃ Θ : OpenPartialHomeomorph (tautMaps H J x y n ρs)
      (EuclideanSpace ℝ (Fin 2)), w ∈ Θ.source) (p : Orbits.Space (tautMaps H J x y n ρs)) :
    ∃ Φ : OpenPartialHomeomorph (Orbits.Space (tautMaps H J x y n ρs)) ℝ, p ∈ Φ.source :=
  Orbits.exists_chart_of_surface translate_mem_tautMaps
    (fun _ h => exists_ne_of_mem_tautMaps hindex h) finrank_euclideanSpace_fin hchart p

/-- Sequences of maps with translates converging within the set give convergent orbits. -/
theorem exists_tendsto_orbits
    (hcpt : ∀ w : ℕ → tautMaps H J x y n ρs, ∃ (φ : ℕ → ℕ) (τ : ℕ → ℝ) (v : tautMaps H J x y n ρs),
      StrictMono φ ∧ Tendsto (fun j => translate (τ j) (w (φ j)).1) atTop (𝓝 v.1))
    (a : ℕ → Orbits.Space (tautMaps H J x y n ρs)) :
    ∃ p, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (a ∘ φ) atTop (𝓝 p) := by
  choose w hw using fun j => Quotient.mk_surjective (a j)
  obtain ⟨φ, τ, v, hφ, hv⟩ := hcpt w
  exact ⟨_, φ, hφ, (Orbits.tendsto_mk_of_translates translate_mem_tautMaps hv).congr
    fun j => hw (φ j)⟩

/-- **Parity.**  If each orbit has a chart to the line and the ends of the four kinds, finitely
many, index glued ends of the orbit space, they are evenly many. -/
theorem even_ends_of_gluedEnds (hindex : H.embeddedIndex x y n ρs ≠ 0)
    (h₁ : (H.imageStoryEnds J x y n ρs).Finite) (h₂ : (H.imageJoinEnds J x y n ρs).Finite)
    (h₃ : (H.imageShuffleEnds J x y n ρs).Finite) (h₄ : (H.imageCollisionEnds J x y n ρs).Finite)
    (hchart : ∀ p : Orbits.Space (tautMaps H J x y n ρs),
      ∃ Φ : OpenPartialHomeomorph (Orbits.Space (tautMaps H J x y n ρs)) ℝ, p ∈ Φ.source)
    {N : ((H.imageStoryEnds J x y n ρs ⊕ H.imageJoinEnds J x y n ρs) ⊕
      (H.imageShuffleEnds J x y n ρs ⊕ H.imageCollisionEnds J x y n ρs)) → ℝ →
        Set (Orbits.Space (tautMaps H J x y n ρs))}
    {L : ((H.imageStoryEnds J x y n ρs ⊕ H.imageJoinEnds J x y n ρs) ⊕
      (H.imageShuffleEnds J x y n ρs ⊕ H.imageCollisionEnds J x y n ρs)) →
        Orbits.Space (tautMaps H J x y n ρs) → ℝ}
    {ε₀ : ℝ} (h : GluedEnds N L ε₀) :
    Even ((H.imageStoryEnds J x y n ρs).ncard + (H.imageJoinEnds J x y n ρs).ncard +
      (H.imageShuffleEnds J x y n ρs).ncard + (H.imageCollisionEnds J x y n ρs).ncard) := by
  have := t2Space_orbits (J := J) hindex
  have := secondCountableTopology_orbits (H := H) (J := J) (x := x) (y := y) (n := n) (ρs := ρs)
  have := h₁.to_subtype
  have := h₂.to_subtype
  have := h₃.to_subtype
  have := h₄.to_subtype
  have key := (ZMod.natCast_eq_zero_iff_even).1 (h.natCast_card_eq_zero hchart)
  simpa only [Nat.card_sum, Nat.card_coe_set_eq, ← add_assoc] using key

end BorderedFloer.Strips
