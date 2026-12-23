/-
Tests for the τ-invariant of a knot through grid diagrams.
-/
import Canon.KnotFloer.GridTau
import Canon.Lemmas.Grid.Concordance.Endpoints
import Canon.Lemmas.Grid.Concordance.Saddle
import Canon.Lemmas.Grid.HatTauTrefoilFive
import Canon.Lemmas.Grid.GridCurve
import Canon.Lemmas.Grid.HatTauTrefoilFiveMirror
import Canon.Lemmas.Grid.HatTauUnknot
import Canon.Lemmas.Grid.LinkExamples
import Canon.Lemmas.Grid.TauFunction
import Canon.Lemmas.Grid.TrefoilFiveLink

/-!
# Tests for `KnotFloer.IsGridTau`

* Every knot has exactly one `τ`, isotopic knots have the same, and any diagram computes it.
* Two knots joined by a pair of saddles have invariants `τ` at most one apart; some knot has
  `τ = 1`.
* The unknot has `τ = 0`, the left-handed trefoil `-1` and not `0`, a knot with the five by five
  grid of the right-handed trefoil `1`.
-/

namespace KnotFloer.GridTauTest

open scoped Manifold

/-- Every knot has exactly one `τ`. -/
theorem existsUnique_isGridTau
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃! m : ℤ, IsGridTau K m := by
  obtain ⟨τ, hτ⟩ := Grid.exists_tauFunction
  refine ⟨τ K, ⟨(hτ K).2, (hτ K).1⟩, fun m hm => ?_⟩
  obtain ⟨n, G, hG⟩ := (hτ K).2
  obtain ⟨_, h₁⟩ := hm.2 n G hG
  obtain ⟨_, h₂⟩ := (hτ K).1 n G hG
  exact h₁.unique h₂

/-- One diagram of a knot determines `τ`. -/
theorem isGridTau_iff_of_presents
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {n : ℕ}
    {G : Grid.Diagram n} (hG : G.Presents K) (m : ℤ) : IsGridTau K m ↔ G.IsHatTau m := by
  refine ⟨fun h => h.2 n G hG, fun h => ?_⟩
  obtain ⟨τ, hτ⟩ := Grid.exists_tauFunction
  obtain ⟨_, h₁⟩ := h
  obtain ⟨_, h₂⟩ := (hτ K).1 n G hG
  obtain rfl := h₁.unique h₂
  exact ⟨(hτ K).2, (hτ K).1⟩

/-- Isotopic knots have the same `τ`. -/
theorem of_isotopic
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {m : ℤ}
    (h : K.IsotopicB K') (hm : IsGridTau K m) : IsGridTau K' m := by
  obtain ⟨n, G, hG⟩ := hm.1
  exact (isGridTau_iff_of_presents (hG.of_isotopic h) m).2 (hm.2 n G hG)

/-- The left-handed trefoil has `τ = -1`. -/
theorem leftTrefoil : IsGridTau Knot.leftTrefoil.toSphere (-1) :=
  (isGridTau_iff_of_presents Grid.Diagram.presents_leftTrefoil (-1)).2
    ((Grid.Diagram.trefoilFive.isHatTau_iff_hasHatCycle (-1)).2
      ⟨(Grid.Diagram.hasHatCycle_trefoilFive_iff _ _).2 le_rfl,
        fun hc => absurd ((Grid.Diagram.hasHatCycle_trefoilFive_iff _ _).1 hc) (by norm_num)⟩)

/-- It does not have `τ = 0`, the value of the unknot. -/
theorem leftTrefoil_ne_zero : ¬ IsGridTau Knot.leftTrefoil.toSphere 0 := fun h =>
  absurd ((existsUnique_isGridTau _).unique h leftTrefoil) (by norm_num)

/-- The unknot has `τ = 0`. -/
theorem unknot : IsGridTau Knot.unknot.toSphere 0 :=
  (isGridTau_iff_of_presents
    ((Grid.Diagram.presentsAt_toSphere Grid.Diagram.unknotTwo_bijective
      (Grid.Diagram.isGridCurve_gridLink _ _ Grid.Diagram.unknotTwo_injective)).of_isotopic
      Grid.Diagram.isotopic_gridLink_unknotTwo.toSphere).presents 0).2
    ((Grid.Diagram.unknotTwo.isHatTau_iff_hasHatCycle 0).2
      ⟨(Grid.Diagram.hasHatCycle_unknotTwo_iff _ _).2 le_rfl,
        fun h => absurd ((Grid.Diagram.hasHatCycle_unknotTwo_iff _ _).1 h) (by norm_num)⟩)

/-- A knot presented by the grid of size five of the right-handed trefoil has `τ = 1`. -/
theorem of_presents_trefoilFiveMirror
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : Grid.Diagram.trefoilFiveMirror.Presents K) : IsGridTau K 1 :=
  (isGridTau_iff_of_presents h 1).2
    ((Grid.Diagram.trefoilFiveMirror.isHatTau_iff_hasHatCycle 1).2
      ⟨(Grid.Diagram.hasHatCycle_trefoilFiveMirror_iff _ _).2 le_rfl,
        fun hc => absurd ((Grid.Diagram.hasHatCycle_trefoilFiveMirror_iff _ _).1 hc) (by norm_num)⟩)

/-- **The genus bound for one pair of saddles.**  If two grid diagrams of knots arise from one
diagram of two components by switching the `X`s of two adjacent columns each, so that the knots
bound together a surface of genus one in `S³ × [0, 1]`, their invariants `τ` are at most one
apart. -/
theorem abs_sub_le_one_of_switches {n : ℕ} {H G G' : Grid.Diagram n}
    (hH : Fintype.card H.Component = 2) {j j' k k' : Fin n} (hj : (j : ℕ) + 1 = j')
    (hk : (k : ℕ) + 1 = k') (hO : G.O = H.O) (hX : G.X = H.X * Equiv.swap j j') (hO' : G'.O = H.O)
    (hX' : G'.X = H.X * Equiv.swap k k')
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hG : G.Presents K) (hG' : G'.Presents K') {t t' : ℤ} (ht : IsGridTau K t)
    (ht' : IsGridTau K' t') : |t - t'| ≤ 1 := by
  obtain ⟨m, rfl⟩ := hG.exists_add_two
  have hcard : ∀ {D : Grid.Diagram (m + 2)}
      {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1},
      D.Presents L → Fintype.card H.Component = Fintype.card D.Component + 1 := fun hD => by
    rw [hH, hD.card_eq]
  have key : ∀ {D D' : Grid.Diagram (m + 2)}, H.IsSwitch D → H.IsSwitch D' →
      (∀ i i', D.comp i = D.comp i') → (∀ i i', D'.comp i = D'.comp i') →
      ∀ a, D.HasHatCycle 0 a → D'.HasHatCycle 0 (a + 1) := by
    intro D D' hs hs' hc hc' a ha
    have h1 := (D.hasHatCycle_iff_hasClusterFamily hc 0 a).1 ha
    have h2 := hs.split (m := fun _ => 0) 0 0 (hc _ _) h1
    exact (D'.hasHatCycle_iff_hasClusterFamily hc' 0 (a + 1)).2
      (by simpa [Function.comp_def] using hs'.merge_within 0 0 (by simp) h2)
  have hs : H.IsSwitch G := ⟨hO, ⟨j, j', hj, hX⟩, hcard hG⟩
  have hs' : H.IsSwitch G' := ⟨hO', ⟨k, k', hk, hX'⟩, hcard hG'⟩
  have e := (G.isHatTau_iff_hasHatCycle t).1 (ht.2 _ G hG)
  have e' := (G'.isHatTau_iff_hasHatCycle t').1 (ht'.2 _ G' hG')
  have h1 : t - 1 < t' + 1 := by
    by_contra hlt
    exact e.2 ((key hs' hs hG'.comp_eq hG.comp_eq t' e'.1).mono (by omega))
  have h2 : t' - 1 < t + 1 := by
    by_contra hlt
    exact e'.2 ((key hs hs' hG.comp_eq hG'.comp_eq t e.1).mono (by omega))
  exact abs_le.2 ⟨by omega, by omega⟩

/-- Some knot, that of the grid of size five of the right-handed trefoil, has `τ = 1`. -/
theorem exists_isGridTau_one :
    ∃ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1, IsGridTau K 1 := by
  have h : Fintype.card Grid.Diagram.trefoilFiveMirror.Component = 1 := by decide +kernel
  obtain ⟨K, hK⟩ : ∃ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Grid.Diagram.trefoilFiveMirror.Presents K :=
    h ▸ Grid.Diagram.trefoilFiveMirror.exists_link_presents
  exact ⟨K, of_presents_trefoilFiveMirror hK⟩

end KnotFloer.GridTauTest
