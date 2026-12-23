import Canon.Lemmas.BordismPresentation.StringNet.Marked.SameSupport

/-!
# Graphs with the same points outside a set

Two coloured graphs with the same points and vertices outside a set `K` agree there when at every
vertex outside `K` they have the same colours and their half-edges begin along the same paths, in
the same order, and every piece of an edge outside `K` reaches an end of the edge there or is known
to be a piece of the other graph.

## Main results

* `BordismPresentation.StringNets.isTraced_of_part`: an edge is traced where a piece of it is.
* `BordismPresentation.StringNets.agreeOutside_of_sdiff_eq`: graphs with the same points outside a
  set.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Function
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}
  [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U U' : Set S}

/-- An edge is traced by another graph wherever it runs along this graph, off its vertices, if a
piece of it is. -/
theorem isTraced_of_part (G : ColouredGraph C σ U) (G' : ColouredGraph C σ U') {e : Fin G.numEdges}
    {p q x y : ℝ} (hp : 0 < p) (hq : q < 1)
    (hsub : ∀ t ∈ Icc p q, G.edge e t ∈ G'.support ∧ G.edge e t ∉ range G'.vertex) (hpx : p ≤ x)
    (hxy : x < y) (hyq : y ≤ q) (ht : IsTraced G.toGraphData G'.toGraphData e x y) :
    IsTraced G.toGraphData G'.toGraphData e p q := by
  obtain ⟨e', χ, hcol, hχm, -, hχI, hχ⟩ := ht
  have hIoo : Icc p q ⊆ Ioo 0 1 := Icc_subset_Ioo hp hq
  have hI : Icc x y ⊆ Icc p q := Icc_subset_Icc hpx hyq
  obtain ⟨e'', ψ, hψc, hψ⟩ := exists_edge_time G' (hpx.trans (hxy.le.trans hyq))
    ((continuousOn_graph_edge G e).mono (hIoo.trans Ioo_subset_Icc_self)) hsub
  have hsame : ∀ t ∈ Icc x y, e' = e'' ∧ χ t = ψ t := fun t ht =>
    eq_of_edge_eq G' (hψ t (hI ht)).1 (hχI ht) ((hψ t (hI ht)).2.trans (hχ t ht).symm)
  have hx : x ∈ Icc x y := left_mem_Icc.2 hxy.le
  have hy : y ∈ Icc x y := right_mem_Icc.2 hxy.le
  obtain ⟨rfl, h1⟩ := hsame x hx
  refine ⟨e', ψ, hcol, (hψc.strictMonoOn_of_injOn_Icc' (hpx.trans (hxy.le.trans hyq))
    fun a ha b hb h => G.edge_injOn e (hIoo ha) (hIoo hb)
      ((hψ a ha).2.symm.trans ((congrArg _ h).trans (hψ b hb).2))).resolve_right fun h => ?_, hψc,
    fun t ht => Ioo_subset_Icc_self (hψ t ht).1, fun t ht => (hψ t ht).2⟩
  have h3 := h (hI hx) (hI hy) hxy
  rw [← h1, ← (hsame y hy).2] at h3
  exact h3.asymm (hχm hx hy hxy)

/-- **Graphs with the same points and vertices outside a set** and the same beginnings of half-edges
agree there. -/
theorem agreeOutside_of_sdiff_eq (G : ColouredGraph C σ U) (G' : ColouredGraph C σ U') {K : Set S}
    (hs : G.support \ K = G'.support \ K) (hr : range G.vertex \ K = range G'.vertex \ K)
    (hv : ∀ v v', G.vertex v = G'.vertex v' → G.vertex v ∉ K → ∃ he : G.ends v = G'.ends v',
      G.vertexColour v ≫ eqToHom (congrArg lineObj he) = G'.vertexColour v' ∧
      ∀ (i : ℕ) a a', (G.halfEdges v)[i]? = some a → (G'.halfEdges v')[i]? = some a' →
        SameStart (G.germ a) (G'.germ a'))
    (he : ∀ e, ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → (∀ t ∈ Icc a b, G.edge e t ∉ K) →
      IsTraced G.toGraphData G'.toGraphData e a b ∨ (∀ t ∈ Icc 0 b, G.edge e t ∉ K) ∨
        ∀ t ∈ Icc a 1, G.edge e t ∉ K)
    (he' : ∀ e, ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → (∀ t ∈ Icc a b, G'.edge e t ∉ K) →
      IsTraced G'.toGraphData G.toGraphData e a b ∨ (∀ t ∈ Icc 0 b, G'.edge e t ∉ K) ∨
        ∀ t ∈ Icc a 1, G'.edge e t ∉ K) :
    G.AgreeOutside G'.toGraphData K := by
  suffices key : ∀ {U U' : Set S} (G : ColouredGraph C σ U) (G' : ColouredGraph C σ U'),
      G.support \ K = G'.support \ K → range G.vertex \ K = range G'.vertex \ K →
      (∀ v v', G.vertex v = G'.vertex v' → G.vertex v ∉ K → ∃ he : G.ends v = G'.ends v',
        G.vertexColour v ≫ eqToHom (congrArg lineObj he) = G'.vertexColour v' ∧
        ∀ (i : ℕ) a a', (G.halfEdges v)[i]? = some a → (G'.halfEdges v')[i]? = some a' →
          SameStart (G.germ a) (G'.germ a')) →
      (∀ e, ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → (∀ t ∈ Icc a b, G.edge e t ∉ K) →
        IsTraced G.toGraphData G'.toGraphData e a b ∨ (∀ t ∈ Icc 0 b, G.edge e t ∉ K) ∨
          ∀ t ∈ Icc a 1, G.edge e t ∉ K) →
      G.OccursOutside G'.toGraphData K from
    ⟨key G G' hs hr hv he, key G' G hs.symm hr.symm (fun v' v h hK => by
      obtain ⟨he, hc, hg⟩ := hv v v' h.symm (h ▸ hK)
      exact ⟨he.symm, by rw [← hc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id],
        fun i a' a ha' ha => (hg i a a' ha ha').symm⟩) he'⟩
  clear! G G'
  intro U U' G G' hs hr hv he
  have hvertex : ∀ v, G.vertex v ∉ K → ∃ v', G'.vertex v' = G.vertex v := fun v hvK =>
    (hr.subset ⟨mem_range_self v, hvK⟩).1
  have hidx : ∀ v v' (i : ℕ) a, G.ends v = G'.ends v' → (G.halfEdges v)[i]? = some a →
      ∃ a', (G'.halfEdges v')[i]? = some a' ∧ (G'.colour a'.1, a'.2) = (G.colour a.1, a.2) := by
    intro v v' i a he ha
    have := congrArg (fun l : List (C × Bool) => l[i]?) he
    simp only [GraphData.ends, List.getElem?_map, ha, Option.map_some] at this
    obtain ⟨a', ha', h⟩ := Option.map_eq_some_iff.1 this.symm
    exact ⟨a', ha', h⟩
  -- every end of an edge off the set begins in the same way
  have hhalf : ∀ a : Fin G.numEdges × Bool, G.germ a 0 ∉ K → ∃ a' : Fin G'.numEdges × Bool,
      a'.2 = a.2 ∧ G'.colour a'.1 = G.colour a.1 ∧ SameStart (G.germ a) (G'.germ a') := by
    intro a ha
    obtain ⟨v, hva, hv0⟩ : ∃ v, a ∈ G.halfEdges v ∧ G.vertex v = G.germ a 0 := by
      obtain ⟨e, _ | _⟩ := a
      · exact ⟨G.target e, (G.mem_halfEdges _ _).2 rfl, by simp [GraphData.germ, G.edge_one]⟩
      · exact ⟨G.source e, (G.mem_halfEdges _ _).2 rfl, by simp [GraphData.germ, G.edge_zero]⟩
    obtain ⟨v', hv'⟩ := hvertex v (hv0 ▸ ha)
    obtain ⟨he, -, hg⟩ := hv v v' hv'.symm (hv0 ▸ ha)
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hva
    obtain ⟨a', ha', hcol⟩ := hidx _ _ i _ he hi
    exact ⟨a', congrArg Prod.snd hcol, congrArg Prod.fst hcol, hg i _ _ hi ha'⟩
  refine ⟨fun e a ha b hb hab hn => ?_, fun v hvK => ?_⟩
  · obtain h | h := he e a b ha.1 hab hb.2 hn
    · exact h
    have hoff : ∀ t ∈ Ioo (0 : ℝ) 1, G.edge e t ∉ K →
        G.edge e t ∈ G'.support ∧ G.edge e t ∉ range G'.vertex := fun t ht hK =>
      ⟨(hs.subset ⟨edge_mem_support _ e (Ioo_subset_Icc_self ht), hK⟩).1, fun h =>
        (G.edge_mem e t ht).2 (hr.superset ⟨h, hK⟩).1⟩
    refine isTraced_of_interior G G' ha.1 hb.2 hab (fun t ht => (hoff t
      ⟨ha.1.trans_lt ht.1, ht.2.trans_le hb.2⟩ (hn t (Ioo_subset_Icc_self ht))).2)
        fun s u has hsu hub => ?_
    have hs0 : 0 < s := ha.1.trans_lt has
    have hu1 : u < 1 := hub.trans_le hb.2
    have hmono : ∀ {p q}, p ≤ s → u ≤ q → IsTraced G.toGraphData G'.toGraphData e p q →
        IsTraced G.toGraphData G'.toGraphData e s u := fun hp hq ⟨e', ψ, h1, h2, h3, h4, h5⟩ =>
      ⟨e', ψ, h1, h2.mono (Icc_subset_Icc hp hq), h3.mono (Icc_subset_Icc hp hq),
        h4.mono_left (Icc_subset_Icc hp hq), fun t ht => h5 t (Icc_subset_Icc hp hq ht)⟩
    rcases h with h | h
    · -- from the beginning of the edge
      obtain ⟨⟨e', _⟩, rfl, hcol, hg⟩ := hhalf (e, true) (h 0 ⟨le_rfl, hb.1⟩)
      obtain ⟨ε, hε, χ, -, hχm, hχc, hχI, hχ⟩ := hg.exists_time
      have hp : 0 < min s (ε / 2) := lt_min hs0 (half_pos hε.1)
      have hI : Icc (min s (ε / 2)) (min u ε) ⊆ Icc 0 ε :=
        Icc_subset_Icc hp.le (min_le_right _ _)
      refine hmono (min_le_left _ (ε / 2)) le_rfl (isTraced_of_part G G' hp hu1 (fun t ht => hoff t
        ⟨hp.trans_le ht.1, ht.2.trans_lt hu1⟩ (h t ⟨hp.le.trans ht.1, ht.2.trans hub.le⟩)) le_rfl
          (lt_min ((min_le_left _ _).trans_lt hsu) ((min_le_right _ _).trans_lt
            (half_lt_self hε.1))) (min_le_left _ _) ⟨e', χ, hcol, hχm.mono hI, hχc.mono hI,
              hχI.mono_left hI, fun t ht => hχ t (hI ht)⟩)
    · -- from its end
      obtain ⟨⟨e', _⟩, rfl, hcol, hg⟩ := hhalf (e, false) (by
        simpa [GraphData.germ] using h 1 ⟨ha.2, le_rfl⟩)
      obtain ⟨ε, hε, χ, -, hχm, hχc, hχI, hχ⟩ := hg.exists_time
      have hq : max u (1 - ε / 2) < 1 := max_lt hu1 (by linarith [hε.1])
      have hI : MapsTo (fun t : ℝ => 1 - t) (Icc (max s (1 - ε)) (max u (1 - ε / 2))) (Icc 0 ε) :=
        fun t ht => ⟨by linarith [ht.2], by linarith [ht.1, le_max_right s (1 - ε)]⟩
      refine hmono le_rfl (le_max_left _ (1 - ε / 2)) (isTraced_of_part G G' hs0 hq (fun t ht =>
        hoff t ⟨hs0.trans_le ht.1, ht.2.trans_lt hq⟩ (h t ⟨has.le.trans ht.1, ht.2.trans hq.le⟩))
          (le_max_left _ _) (max_lt (hsu.trans_le (le_max_left _ _)) (lt_of_lt_of_le
            (by linarith [hε.1]) (le_max_right _ _))) le_rfl ⟨e', fun t => 1 - χ (1 - t), hcol,
              fun x hx y hy hxy => sub_lt_sub_left (hχm (hI hy) (hI hx) (by linarith)) 1,
              continuousOn_const.sub (hχc.comp (by fun_prop) hI), fun t ht => ?_, fun t ht => ?_⟩)
      · have := hχI (hI ht)
        exact ⟨by linarith [this.2], by linarith [this.1]⟩
      · have := hχ _ (hI ht)
        simpa [GraphData.germ] using this
  · obtain ⟨v', hv'⟩ := hvertex v hvK
    obtain ⟨he, hc, hg⟩ := hv v v' hv'.symm hvK
    refine ⟨v', hv', he, hc, fun i a ha => ?_⟩
    obtain ⟨a', ha', -⟩ := hidx _ _ i a he ha
    exact ⟨a', ha', (hg i a a' ha ha').exists_time⟩

end BordismPresentation.StringNets
