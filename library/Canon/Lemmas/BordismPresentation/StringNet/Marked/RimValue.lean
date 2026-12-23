import Canon.Lemmas.BordismPresentation.StringNet.Normal.Exists

/-!
# The value of a graph that crosses the rim of a disc in given points

A graph that meets the rim of a disc in the points of a list along the rim, where it crosses it with
given colours and directions, has a value in the disc on these legs.

## Main results

* `BordismPresentation.StringNets.exists_hasValue_of_crossings`: the value.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U U' : Set S} {h : ℂ → S}

/-- An edge of the graph of the colour of a leg crosses the rim of the disc at its point, outwards
or inwards as its sign says. -/
def CrossesAt (G : GraphData C S) (h : ℂ → S) (x : Leg C) : Prop :=
  ∃ e, ∃ τ ∈ Ioo (0 : ℝ) 1, G.colour e = x.colour.1 ∧ G.edge e τ = h x.point ∧
    ∀ᶠ s in 𝓝[≠] τ, (s < τ ↔ x.colour.2 = true) ∧ G.edge e s ∈ h '' openUnitSquare ∨
      ¬ (s < τ ↔ x.colour.2 = true) ∧ G.edge e s ∉ h '' unitSquare

/-- **A graph that crosses the rim in the points of a list has a value** on these legs. -/
theorem exists_hasValue_of_crossings [T2Space S] [PivotalCategoryB C] (G : ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U h) {L : List (Leg C)} (hL : IsRimList L)
    (hx : ∀ x ∈ L, x.point ∈ frontier unitSquare ∧ CrossesAt G.toGraphData h x)
    (hcover : ∀ z ∈ frontier unitSquare, h z ∈ G.support → ∃ x ∈ L, x.point = z) :
    ∃ c : 𝟙_ C ⟶ legsObj L, HasValue G.toGraphData h unitSquare L c := by
  have htr : IsTransverse G.toGraphData h unitSquare := by
    refine isTransverse_unitSquare G hd (fun z hz v hv => ?_) fun e τ hτ z hz he => ?_
    · obtain ⟨x, hxL, rfl⟩ := hcover z hz (hv ▸ .inl ⟨v, rfl⟩)
      obtain ⟨-, e, τ, hτ, -, he, -⟩ := hx x hxL
      exact (G.edge_mem e τ hτ).2 ⟨v, hv.trans he.symm⟩
    obtain ⟨x, hxL, rfl⟩ :=
      hcover z hz (he ▸ .inr (mem_iUnion.2 ⟨e, τ, Ioo_subset_Icc_self hτ, rfl⟩))
    obtain ⟨-, e', τ', hτ', -, he', hev⟩ := hx x hxL
    obtain ⟨rfl, rfl⟩ := eq_of_edge_eq G hτ' (Ioo_subset_Icc_self hτ) (he'.trans he.symm)
    rename' τ => τ'
    obtain ⟨ς, hς, hςo⟩ : ∃ ς : ℝ, (ς = 1 ∨ ς = -1) ∧ (ς = -1 ↔ x.colour.2 = true) := by
      cases x.colour.2
      · exact ⟨1, .inl rfl, iff_of_false (by norm_num) (by simp)⟩
      · exact ⟨-1, .inr rfl, iff_of_true rfl rfl⟩
    refine ⟨ς, hς, ?_⟩
    have hto : ∀ c : ℝ, c ≠ 0 → Tendsto (fun x => τ' + c * x) (𝓝[>] 0) (𝓝[≠] τ') := fun c hc =>
      tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
        (Continuous.tendsto' (by fun_prop) _ _ (by simp)),
        eventually_nhdsWithin_of_forall fun x hx e =>
          mul_ne_zero hc (mem_Ioi.1 hx).ne' (by simpa using e)⟩
    have hς0 : ς ≠ 0 := by rcases hς with rfl | rfl <;> norm_num
    filter_upwards [(hto ς hς0).eventually hev, (hto (-ς) (neg_ne_zero.2 hς0)).eventually hev,
      self_mem_nhdsWithin] with y h1 h2 hy
    rw [neg_mul, ← sub_eq_add_neg] at h2
    have hy0 : (0 : ℝ) < y := hy
    have hp : (τ' + ς * y < τ' ↔ x.colour.2 = true) := by
      rw [← hςo]
      rcases hς with rfl | rfl <;> norm_num <;> linarith
    have hm : ¬ (τ' - ς * y < τ' ↔ x.colour.2 = true) := by
      rw [← hςo]
      rcases hς with rfl | rfl <;> norm_num <;> linarith
    exact ⟨(h1.resolve_right fun h => h.1 hp).2, (h2.resolve_left fun h => hm h.1).2⟩
  obtain ⟨L', c, hL', hv⟩ := exists_rimValue G hd htr
  obtain rfl := eq_of_isRimList G (hasLegs_of_hasValue G hd hv isPiece_unitSquare) hL' hL
    (fun x hxL => by
      obtain ⟨hfr, e, τ, hτ, hc, he, hev⟩ := hx x hxL
      refine ⟨hfr, e, τ, hτ, he, hc, ?_⟩
      filter_upwards [hev] with s hs
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact iff_of_true (image_mono openUnitSquare_subset h2) h1
      · exact iff_of_false h2 h1) hcover
  exact ⟨c, hv⟩

end BordismPresentation.StringNets
