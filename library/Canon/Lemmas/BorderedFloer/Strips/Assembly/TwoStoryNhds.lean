/-
Neighbourhoods of the two-story ends.
-/
import Canon.Lemmas.BorderedFloer.EmbeddedCurve.Ends
import Canon.Lemmas.BorderedFloer.Strips.Assembly.ChainBroken
import Canon.Lemmas.BorderedFloer.Strips.Assembly.EndsApart

/-!
# Neighbourhoods of the two-story ends

Each two-story end has neighbourhoods in the orbit space of its class: the orbits near its two
tautological maps moved far apart.  They are open, shrink, leave every orbit, are apart from each
other and from single maps, and catch every sequence of maps that breaks into the two stories of
the end, whatever the representatives.

## Main definitions

* `BorderedFloer.Strips.IsTwoStoryNhds`: what the neighbourhoods of the two-story ends satisfy.

## Main results

* `BorderedFloer.Strips.exists_isTwoStoryNhds`: they exist.
-/

open Set Filter Metric
open scoped Topology unitInterval

noncomputable section

namespace BorderedFloer.Strips

open AnalyticBorderedDiagram HeegaardFloer FloerAnalysis
open StripPath (stripPoint)

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {J : H.StructureFamily} {x y : H.Generator} {n : H.Surface → ℤ}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {G : Type*} [MetricSpace G]
  {e : SymmetricProductSpace H.Surface H.genus → G}

variable (e J x y n ρs) in
/-- What neighbourhoods `N` of the two-story ends with stories represented by `v` satisfy. -/
structure IsTwoStoryNhds
    (v : H.imageStoryEnds J x y n ρs → Fin 2 →
      C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus))
    (N : H.imageStoryEnds J x y n ρs → ℝ → Set (Orbits.Space (tautMaps H J x y n ρs))) : Prop where
  /-- The representatives. -/
  stories : ∀ s, ∃ n₁ n₂ : H.Surface → ℤ,
    (∀ a ∉ H.alphaSet ∪ H.betaSet, n₁ a + n₂ a = n a) ∧
    H.embeddedIndex x s.1.1 n₁ (ρs.take s.1.2.1) = 1 ∧
    H.embeddedIndex s.1.1 y n₂ (ρs.drop s.1.2.1) = 1 ∧
    v s 0 ∈ tautMaps H J x s.1.1 n₁ (ρs.take s.1.2.1) ∧
    v s 1 ∈ tautMaps H J s.1.1 y n₂ (ρs.drop s.1.2.1) ∧
    H.translates (graph H (v s 0)) = s.1.2.2.1 ∧ H.translates (graph H (v s 1)) = s.1.2.2.2
  /-- For the metric read by `e` they are the neighbourhoods of the broken pair. -/
  eq_brokenNhd : ∀ (h : Topology.IsEmbedding e) s,
    let _ := h.comapMetricSpace
    N s = Orbits.brokenNhd (tautMaps H J x y n ρs) (v s 0) (v s 1)
  /-- The neighbourhoods are open. -/
  isOpen : ∀ s ε, IsOpen (N s ε)
  /-- They shrink. -/
  mono : ∀ s ⦃ε ε'⦄, 0 < ε → ε ≤ ε' → N s ε ⊆ N s ε'
  /-- No orbit is an end. -/
  no_limit : ∀ s p, ∃ ε > 0, ∀ᶠ q in 𝓝 p, q ∉ N s ε
  /-- Different ends are apart. -/
  apart : ∀ s s', s ≠ s' → ∃ ε > 0, Disjoint (N s ε) (N s' ε)
  /-- They are apart from single maps. -/
  apart_map : ∀ s w₀, ∃ ε > 0, ∃ U ∈ 𝓝 w₀, Disjoint (N s ε)
    (Orbits.mk (tautMaps H J x y n ρs) '' (Subtype.val ⁻¹' U))
  /-- Very near an end an orbit follows the representatives moved far apart. -/
  near : ∀ s, ∀ δ > 0, ∀ T, ∃ ε > 0, ∀ w : tautMaps H J x y n ρs, Orbits.mk _ w ∈ N s ε →
    ∃ c₁ c₂, T < c₂ - c₁ ∧ ∀ (a : I) (t : ℝ),
      (t ≤ (c₁ + c₂) / 2 →
        dist (e (w.1 (stripPoint (t, a)))) (e (v s 0 (stripPoint (t - c₁, a)))) < δ) ∧
      ((c₁ + c₂) / 2 ≤ t →
        dist (e (w.1 (stripPoint (t, a)))) (e (v s 1 (stripPoint (t - c₂, a)))) < δ)
  /-- A sequence breaking into the stories of an end runs into it. -/
  catches : ∀ s (v₁ v₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus))
    (n₁ n₂ : H.Surface → ℤ) (ρ₁ ρ₂ : List (Finset (Fin (4 * k) × Fin (4 * k))))
    (z z' z'' : H.Generator), v₁ ∈ tautMaps H J x z n₁ ρ₁ → v₂ ∈ tautMaps H J z' z'' n₂ ρ₂ →
    H.translates (graph H v₁) = s.1.2.2.1 → H.translates (graph H v₂) = s.1.2.2.2 →
    ∀ (w : ℕ → tautMaps H J x y n ρs) (Q : Fin 3 → SymmetricProductSpace H.Surface H.genus)
      (W : Fin 2 → ℝ × ℝ → SymmetricProductSpace H.Surface H.genus) (c : ℕ → Fin 2 → ℝ),
      IsChainLimit (fun j q => e (stripForm (w j).1 q)) 2 (e ∘ Q) (fun i q => e (W i q)) c →
      (∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm v₁ q = W 0 q ∧ stripForm v₂ q = W 1 q) →
      ∀ ε > 0, ∀ᶠ j in atTop, Orbits.mk _ (w j) ∈ N s ε

/-- **Neighbourhoods of the two-story ends exist.** -/
theorem exists_isTwoStoryNhds (he : Continuous e) (he' : Function.Injective e) :
    ∃ v N, IsTwoStoryNhds J x y n ρs e v N := by
  have hcs : CompactSpace (SymmetricProductSpace H.Surface H.genus) := ⟨by
    rw [← SymmetricProductSpace.mk_surjective.range_eq]
    exact isCompact_range SymmetricProductSpace.isOpenQuotientMap_mk.continuous⟩
  let := (he.isClosedEmbedding he').isEmbedding.comapMetricSpace
  have hreps : ∀ s : H.imageStoryEnds J x y n ρs, ∃ v : Fin 2 → _, ∃ n₁ n₂ : H.Surface → ℤ,
      (∀ a ∉ H.alphaSet ∪ H.betaSet, n₁ a + n₂ a = n a) ∧
      H.embeddedIndex x s.1.1 n₁ (ρs.take s.1.2.1) = 1 ∧
      H.embeddedIndex s.1.1 y n₂ (ρs.drop s.1.2.1) = 1 ∧
      v 0 ∈ tautMaps H J x s.1.1 n₁ (ρs.take s.1.2.1) ∧
      v 1 ∈ tautMaps H J s.1.1 y n₂ (ρs.drop s.1.2.1) ∧
      H.translates (graph H (v 0)) = s.1.2.2.1 ∧ H.translates (graph H (v 1)) = s.1.2.2.2 := by
    rintro ⟨p, hl, n₁, n₂, hn, h₁, h₂, ⟨C₁, hC₁, ho₁⟩, C₂, hC₂, ho₂⟩
    obtain ⟨u₁, hu₁, hg₁⟩ := exists_graph_eq hC₁
    obtain ⟨u₂, hu₂, hg₂⟩ := exists_graph_eq hC₂
    exact ⟨![u₁, u₂], n₁, n₂, hn, h₁, h₂, hu₁, hu₂, (congrArg H.translates hg₁).trans ho₁,
      (congrArg H.translates hg₂).trans ho₂⟩
  choose v hv using hreps
  have hne : ∀ s, (∃ z z', v s 0 z ≠ v s 0 z') ∧ ∃ z z', v s 1 z ≠ v s 1 z' := fun s => by
    obtain ⟨n₁, n₂, -, h₁, h₂, hm₁, hm₂, -⟩ := hv s
    exact ⟨exists_ne_of_mem_tautMaps (by rw [h₁]; norm_num) hm₁,
      exists_ne_of_mem_tautMaps (by rw [h₂]; norm_num) hm₂⟩
  refine ⟨v, fun s => Orbits.brokenNhd (tautMaps H J x y n ρs) (v s 0) (v s 1), hv,
    fun _ _ => rfl,
    fun s => Orbits.isOpen_brokenNhd translate_mem_tautMaps _ _,
    fun s _ _ h h' => Orbits.brokenNhd_mono _ _ h h',
    fun s => Orbits.exists_eventually_notMem_brokenNhd translate_mem_tautMaps (hne s).1 (hne s).2,
    fun s s' hss => ?_, fun s => Orbits.exists_disjoint_brokenNhd_nhds (hne s).1 (hne s).2,
    fun s δ hδ T => ?_, ?_⟩
  · obtain ⟨n₁, -, -, -, -, hm₁, -, he₁, he₂⟩ := hv s
    obtain ⟨n₁', -, -, -, -, hm₁', -, he₁', he₂'⟩ := hv s'
    refine Orbits.exists_disjoint_brokenNhd (hne s).1 (hne s).2
      (not_translates_of_twoStory_ne s.2.1 s'.2.1 hm₁ hm₁' ?_)
    rw [he₁, he₂, he₁', he₂']
    exact fun h => hss (Subtype.ext h)
  · have hT : (0 : ℝ) < min (δ / 2) (|T| + 1)⁻¹ := lt_min (by linarith) (by positivity)
    refine ⟨_, hT, fun w hw => ?_⟩
    obtain ⟨c₁, c₂, hc, h⟩ := Orbits.exists_maps_of_mem_brokenNhd hw w rfl
    have hle : |T| + 1 ≤ (min (δ / 2) (|T| + 1)⁻¹)⁻¹ := by
      simpa using inv_anti₀ hT (min_le_right (δ / 2) (|T| + 1)⁻¹)
    refine ⟨c₁, c₂, by linarith [le_abs_self T], fun a t => ⟨fun ht => ?_, fun ht => ?_⟩⟩
    · exact lt_of_le_of_lt (((h a t).1 ht).trans (min_le_left _ _)) (half_lt_self hδ)
    · exact lt_of_le_of_lt (((h a t).2 ht).trans (min_le_left _ _)) (half_lt_self hδ)
  · intro s v₁ v₂ n₁ n₂ ρ₁ ρ₂ z z' z'' hv₁ hv₂ he₁ he₂ w Q W c hch hW ε hε
    obtain ⟨m₁, m₂, -, -, -, hm₁, hm₂, hs₁, hs₂⟩ := hv s
    obtain ⟨a, ha⟩ := exists_translate_eq_of_translates_eq hv₁ hm₁ (he₁.trans hs₁.symm)
    obtain ⟨b, hb⟩ := exists_translate_eq_of_translates_eq hv₂ hm₂ (he₂.trans hs₂.symm)
    have := Orbits.eventually_mem_brokenNhd_translate (M := tautMaps H J x y n ρs) he he' hch
      (v := ![v₁, v₂]) (fun i q hq => by fin_cases i; exacts [(hW q hq).1, (hW q hq).2]) ![a, b] hε
    simpa [ha, hb] using this

end BorderedFloer.Strips
