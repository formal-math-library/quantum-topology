/-
Agreement of coloured graphs outside a set.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.Outside
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Restrict
import Mathlib.Order.Monotone.Union
import Mathlib.Topology.Order.ExtendFrom

/-!
# Agreement outside a set

Agreement of coloured graphs outside a set is transitive.  It depends only on the part of the set
on the graphs, and a piece can be taken out of the set when the two graphs agree in the piece as
well: an edge then falls into finitely many intervals inside and outside the piece, and the traces
of the intervals in the other graph join up.

## Main definitions

* `BordismPresentation.StringNets.IsTraced`: an interval of an edge occurs in another graph.

## Main results

* `BordismPresentation.StringNets.AgreeOutside.trans`: transitivity.
* `BordismPresentation.StringNets.AgreeOutside.of_support`: only the part on the graphs matters.
* `BordismPresentation.StringNets.agreeOutside_of_piece`: a piece is taken out.
* `BordismPresentation.StringNets.isTraced_of_isStar`: intervals inside a piece with stars.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology Function
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}

/-- The interval `[a, b]` of the edge `e` of `G` occurs in `G'`, with its colour and direction. -/
def IsTraced (G G' : GraphData C S) (e : Fin G.numEdges) (a b : ℝ) : Prop :=
  ∃ e' ψ, G'.colour e' = G.colour e ∧ StrictMonoOn ψ (Icc a b) ∧ ContinuousOn ψ (Icc a b) ∧
    MapsTo ψ (Icc a b) (Icc 0 1) ∧ ∀ t ∈ Icc a b, G'.edge e' (ψ t) = G.edge e t

/-- The points of an edge are on the graph. -/
theorem edge_mem_support (G : GraphData C S) (e : Fin G.numEdges) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : G.edge e t ∈ G.support :=
  .inr (mem_iUnion.2 ⟨e, mem_image_of_mem _ ht⟩)

/-- Only the part of the set on the graph matters. -/
theorem OccursOutside.of_support {G G' : GraphData C S} {K K' : Set S}
    (ho : G.OccursOutside G' K) (hK : G.support ∩ K ⊆ K') : G.OccursOutside G' K' :=
  ⟨fun e a ha b hb hab hn => ho.1 e a ha b hb hab fun t ht hmem =>
    hn t ht (hK ⟨edge_mem_support G e (Icc_subset_Icc ha.1 hb.2 ht), hmem⟩),
  fun v hv => ho.2 v fun hmem => hv (hK ⟨.inl (mem_range_self v), hmem⟩)⟩

/-- Only the part of the set on the graphs matters. -/
theorem AgreeOutside.of_support {G G' : GraphData C S} {K K' : Set S}
    (ha : G.AgreeOutside G' K) (hK : G.support ∩ K ⊆ K') (hK' : G'.support ∩ K ⊆ K') :
    G.AgreeOutside G' K' :=
  ⟨OccursOutside.of_support ha.1 hK, OccursOutside.of_support ha.2 hK'⟩

/-- What occurs outside a set in a second graph and so in a third occurs in the third. -/
theorem OccursOutside.trans {G G' G'' : GraphData C S} {K : Set S}
    (h₁ : G.OccursOutside G' K) (h₂ : G'.OccursOutside G'' K) : G.OccursOutside G'' K := by
  refine ⟨fun e a ha b hb hab hn => ?_, fun v hv => ?_⟩
  · obtain ⟨e', ψ, hc, hmono, hcont, hmaps, heq⟩ := h₁.1 e a ha b hb hab hn
    have haI := left_mem_Icc.2 hab.le
    have hbI := right_mem_Icc.2 hab.le
    have hn' : ∀ s ∈ Icc (ψ a) (ψ b), G'.edge e' s ∉ K := fun s hs => by
      obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc hab.le hcont hs
      rw [heq t ht]
      exact hn t ht
    obtain ⟨e'', χ, hc', hmono', hcont', hmaps', heq'⟩ :=
      h₂.1 e' (ψ a) (hmaps haI) (ψ b) (hmaps hbI) (hmono haI hbI hab) hn'
    have hI : MapsTo ψ (Icc a b) (Icc (ψ a) (ψ b)) := fun t ht =>
      ⟨hmono.monotoneOn haI ht ht.1, hmono.monotoneOn ht hbI ht.2⟩
    exact ⟨e'', χ ∘ ψ, hc'.trans hc, hmono'.comp hmono hI, hcont'.comp hcont hI, hmaps'.comp hI,
      fun t ht => (heq' _ (hI ht)).trans (heq t ht)⟩
  · obtain ⟨v', hv', he, hc, hgerm⟩ := h₁.2 v hv
    obtain ⟨v'', hv'', he', hc', hgerm'⟩ := h₂.2 v' (hv'.symm ▸ hv)
    refine ⟨v'', hv''.trans hv', he.trans he', ?_, fun i a ha => ?_⟩
    · rw [← hc', ← hc, Category.assoc, eqToHom_trans]
    · obtain ⟨a', ha', ε, hε, ψ, h0, hmono, hcont, hmaps, heq⟩ := hgerm i a ha
      obtain ⟨a'', ha'', ε', hε', χ, g0, gmono, gcont, gmaps, geq⟩ := hgerm' i a' ha'
      have hψ0 : Tendsto ψ (𝓝[Icc 0 ε] 0) (𝓝 0) := by
        simpa [h0] using (hcont 0 (left_mem_Icc.2 hε.1.le)).tendsto
      have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 ε] 0 :=
        nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT hε.1) Ioo_subset_Icc_self)
      obtain ⟨δ, hδψ, hδ⟩ := (((hψ0.mono_left hle).eventually_lt_const hε'.1).and
        (Ioo_mem_nhdsGT hε.1)).exists
      have hδI : Icc (0 : ℝ) δ ⊆ Icc 0 ε := Icc_subset_Icc le_rfl hδ.2.le
      have hI : MapsTo ψ (Icc 0 δ) (Icc 0 ε') := fun t ht =>
        ⟨(hmaps (hδI ht)).1,
          (hmono.monotoneOn (hδI ht) (Ioo_subset_Icc_self hδ) ht.2).trans hδψ.le⟩
      exact ⟨a'', ha'', δ, ⟨hδ.1, hδ.2.le.trans hε.2⟩, χ ∘ ψ, by simp [h0, g0],
        gmono.comp (hmono.mono hδI) hI, gcont.comp (hcont.mono hδI) hI, gmaps.comp hI,
        fun t ht => (geq _ (hI ht)).trans (heq t (hδI ht))⟩

/-- Agreement outside a set is transitive. -/
theorem AgreeOutside.trans {G G' G'' : GraphData C S} {K : Set S}
    (h₁ : G.AgreeOutside G' K) (h₂ : G'.AgreeOutside G'' K) : G.AgreeOutside G'' K :=
  ⟨OccursOutside.trans h₁.1 h₂.1, OccursOutside.trans h₂.2 h₁.2⟩

/-- An increasing path into `[0, 1]` on an open interval extends to the closed one. -/
theorem exists_strictMonoOn_Icc {τ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hI : MapsTo τ (Ioo a b) (Icc 0 1)) (hm : StrictMonoOn τ (Ioo a b))
    (hc : ContinuousOn τ (Ioo a b)) :
    ∃ f, StrictMonoOn f (Icc a b) ∧ ContinuousOn f (Icc a b) ∧
      MapsTo f (Icc a b) (Icc 0 1) ∧ EqOn f τ (Ioo a b) := by
  obtain ⟨x, hx⟩ := exists_between hab
  have hbd : τ '' Ioo a b ⊆ Icc 0 1 := hI.image_subset
  have hla := hm.monotoneOn.tendsto_nhdsWithin_Ioo_right ⟨x, hx⟩ (bddBelow_Icc.mono hbd)
  have hlb := hm.monotoneOn.tendsto_nhdsWithin_Ioo_left ⟨x, hx⟩ (bddAbove_Icc.mono hbd)
  have hfI : EqOn (extendFrom (Ioo a b) τ) τ (Ioo a b) := fun t ht =>
    extendFrom_eq (subset_closure ht) (hc t ht)
  have hfc := continuousOn_Icc_extendFrom_Ioo hc hla hlb
  have hfa := eq_lim_at_left_extendFrom_Ioo hab hla
  have hfb := eq_lim_at_right_extendFrom_Ioo hab hlb
  have hne : (τ '' Ioo a b).Nonempty := ⟨_, mem_image_of_mem τ hx⟩
  refine ⟨_, ?_, hfc, fun t ht => ?_, hfI⟩
  · intro t ht t' ht' htt
    have lo : ∀ r ∈ Ioo a b, sInf (τ '' Ioo a b) < τ r := fun r hr => by
      obtain ⟨r', har, hr'r⟩ := exists_between hr.1
      exact (csInf_le (bddBelow_Icc.mono hbd) (mem_image_of_mem τ ⟨har, hr'r.trans hr.2⟩)).trans_lt
        (hm ⟨har, hr'r.trans hr.2⟩ hr hr'r)
    have hi : ∀ r ∈ Ioo a b, τ r < sSup (τ '' Ioo a b) := fun r hr => by
      obtain ⟨r', hrr', hr'b⟩ := exists_between hr.2
      exact (hm hr ⟨hr.1.trans hrr', hr'b⟩ hrr').trans_le
        (le_csSup (bddAbove_Icc.mono hbd) (mem_image_of_mem τ ⟨hr.1.trans hrr', hr'b⟩))
    rcases ht.1.eq_or_lt with rfl | hat
    · rcases ht'.2.eq_or_lt with rfl | htb
      · rw [hfa, hfb]
        exact (lo x hx).trans (hi x hx)
      · rw [hfa, hfI ⟨htt, htb⟩]
        exact lo t' ⟨htt, htb⟩
    · have htI : t ∈ Ioo a b := ⟨hat, htt.trans_le ht'.2⟩
      rw [hfI htI]
      rcases ht'.2.eq_or_lt with rfl | htb
      · rw [hfb]
        exact hi t htI
      · rw [hfI ⟨hat.trans htt, htb⟩]
        exact hm htI ⟨hat.trans htt, htb⟩ htt
  · have hmaps : MapsTo (extendFrom (Ioo a b) τ) (Ioo a b) (Icc 0 1) := fun r hr => by
      rw [hfI hr]
      exact hI hr
    rw [← closure_Ioo hab.ne] at hfc ht
    exact isClosed_Icc.closure_subset (hmaps.closure_of_continuousOn hfc ht)

variable [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S}

omit [T2Space S] in
/-- Two traces that follow each other are one trace. -/
theorem isTraced_append (G' : ColouredGraph C σ U') {G : GraphData C S}
    {e : Fin G.numEdges} {a m b : ℝ} (ham : a < m) (hmb : m < b)
    (hv : G.edge e m ∉ range G'.vertex) (h₁ : IsTraced G G'.toGraphData e a m)
    (h₂ : IsTraced G G'.toGraphData e m b) : IsTraced G G'.toGraphData e a b := by
  obtain ⟨e₁, ψ₁, hc₁, hm₁, hn₁, hI₁, he₁⟩ := h₁
  obtain ⟨e₂, ψ₂, hc₂, hm₂, hn₂, hI₂, he₂⟩ := h₂
  have hmA := right_mem_Icc.2 ham.le
  have hmB := left_mem_Icc.2 hmb.le
  have hin : ψ₁ m ∈ Ioo (0 : ℝ) 1 := mem_Ioo_of_edge_eq G' (hI₁ hmA) (he₁ m hmA)
    fun v hvm => hv ⟨v, hvm⟩
  obtain ⟨rfl, htime⟩ := eq_of_edge_eq G' hin (hI₂ hmB) ((he₁ m hmA).trans (he₂ m hmB).symm)
  refine ⟨e₂, fun t => if t ≤ m then ψ₁ t else ψ₂ t, hc₁, ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have e2 : EqOn ψ₂ (fun t => if t ≤ m then ψ₁ t else ψ₂ t) (Icc m b) := fun t ht => by
      dsimp only
      split_ifs with h
      · rw [le_antisymm h ht.1, htime]
      · rfl
    have e1 : EqOn ψ₁ (fun t => if t ≤ m then ψ₁ t else ψ₂ t) (Icc a m) := fun t ht =>
      (if_pos ht.2).symm
    rw [← Icc_union_Icc_eq_Icc ham.le hmb.le]
    exact StrictMonoOn.union (hm₁.congr e1) (hm₂.congr e2) (isGreatest_Icc ham.le)
      (isLeast_Icc hmb.le)
  · rw [← Icc_union_Icc_eq_Icc ham.le hmb.le]
    refine (hn₁.congr fun t ht => if_pos ht.2).union_of_isClosed
      (hn₂.congr fun t ht => ?_) isClosed_Icc isClosed_Icc
    split_ifs with h
    · rw [le_antisymm h ht.1, htime]
    · rfl
  · dsimp only
    split_ifs with h
    exacts [hI₁ ⟨ht.1, h⟩, hI₂ ⟨(not_le.1 h).le, ht.2⟩]
  · dsimp only
    split_ifs with h
    exacts [he₁ t ⟨ht.1, h⟩, he₂ t ⟨(not_le.1 h).le, ht.2⟩]

/-- An interval is traced when all closed intervals in its inside are. -/
theorem isTraced_of_interior (G : ColouredGraph C σ U) (G' : ColouredGraph C σ U')
    {e : Fin G.numEdges} {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b)
    (hv : ∀ t ∈ Ioo a b, G.edge e t ∉ range G'.vertex)
    (hsub : ∀ s u, a < s → s < u → u < b → IsTraced G.toGraphData G'.toGraphData e s u) :
    IsTraced G.toGraphData G'.toGraphData e a b := by
  obtain ⟨x, hx⟩ := exists_between hab
  obtain ⟨s₀, has₀, hs₀x⟩ := exists_between hx.1
  obtain ⟨u₀, hxu₀, hu₀b⟩ := exists_between hx.2
  obtain ⟨e₀, ψ₀, hc₀, -, -, hI₀, he₀⟩ := hsub s₀ u₀ has₀ (hs₀x.trans hxu₀) hu₀b
  have hxI : x ∈ Icc s₀ u₀ := ⟨hs₀x.le, hxu₀.le⟩
  have hin₀ : ψ₀ x ∈ Ioo (0 : ℝ) 1 := mem_Ioo_of_edge_eq G' (hI₀ hxI) (he₀ x hxI)
    fun v hvx => hv x hx ⟨v, hvx⟩
  -- every interval through `x` is traced by the same edge
  have key : ∀ s u, a < s → s < u → u < b → x ∈ Icc s u → ∃ ψ, StrictMonoOn ψ (Icc s u) ∧
      ContinuousOn ψ (Icc s u) ∧
        ∀ t ∈ Icc s u, ψ t ∈ Ioo (0 : ℝ) 1 ∧ G'.edge e₀ (ψ t) = G.edge e t := by
    intro s u has hsu hub hxs
    obtain ⟨e', ψ, -, hm, hn, hI, he⟩ := hsub s u has hsu hub
    obtain ⟨rfl, -⟩ := eq_of_edge_eq G' hin₀ (hI hxs) ((he₀ x hxI).trans (he x hxs).symm)
    exact ⟨ψ, hm, hn, fun t ht => ⟨mem_Ioo_of_edge_eq G' (hI ht) (he t ht)
      fun v hvt => hv t ⟨has.trans_le ht.1, ht.2.trans_lt hub⟩ ⟨v, hvt⟩, he t ht⟩⟩
  have hex : ∀ t ∈ Ioo a b, ∃ s u, a < s ∧ s < u ∧ u < b ∧ x ∈ Icc s u ∧ t ∈ Ioo s u := by
    intro t ht
    obtain ⟨s, has, hs⟩ := exists_between (lt_min hx.1 ht.1)
    obtain ⟨u, hu, hub⟩ := exists_between (max_lt hx.2 ht.2)
    exact ⟨s, u, has, hs.trans_le (min_le_left x t) |>.trans ((le_max_left x t).trans_lt hu), hub,
      ⟨(hs.trans_le (min_le_left x t)).le, ((le_max_left x t).trans_lt hu).le⟩,
      hs.trans_le (min_le_right x t), (le_max_right x t).trans_lt hu⟩
  let τ : ℝ → ℝ := fun t => invFunOn (G'.edge e₀) (Ioo 0 1) (G.edge e t)
  have huniq : ∀ {t r : ℝ}, r ∈ Ioo (0 : ℝ) 1 → G'.edge e₀ r = G.edge e t → τ t = r := by
    intro t r hr he
    show invFunOn (G'.edge e₀) (Ioo 0 1) (G.edge e t) = r
    rw [← he]
    exact (G'.edge_injOn e₀).leftInvOn_invFunOn hr
  have hτ : ∀ t ∈ Ioo a b, τ t ∈ Ioo (0 : ℝ) 1 ∧ G'.edge e₀ (τ t) = G.edge e t := by
    intro t ht
    obtain ⟨s, u, h1, h2, h3, h4, h5⟩ := hex t ht
    obtain ⟨ψ, -, -, hψ⟩ := key s u h1 h2 h3 h4
    obtain ⟨hr, he⟩ := hψ t (Ioo_subset_Icc_self h5)
    rw [huniq hr he]
    exact ⟨hr, he⟩
  have hmono : StrictMonoOn τ (Ioo a b) := by
    intro t ht t' ht' htt
    obtain ⟨s, u, h1, h2, h3, h4, h5⟩ := hex t ht
    obtain ⟨s', u', h1', h2', h3', h4', h5'⟩ := hex t' ht'
    obtain ⟨ψ, hm, -, hψ⟩ := key (min s s') (max u u') (lt_min h1 h1')
      ((min_le_left _ _).trans_lt (h2.trans_le (le_max_left _ _))) (max_lt h3 h3')
      ⟨(min_le_left _ _).trans h4.1, h4.2.trans (le_max_left _ _)⟩
    have htI : t ∈ Icc (min s s') (max u u') :=
      ⟨(min_le_left _ _).trans h5.1.le, h5.2.le.trans (le_max_left _ _)⟩
    have htI' : t' ∈ Icc (min s s') (max u u') :=
      ⟨(min_le_right _ _).trans h5'.1.le, h5'.2.le.trans (le_max_right _ _)⟩
    rw [huniq (hψ t htI).1 (hψ t htI).2, huniq (hψ t' htI').1 (hψ t' htI').2]
    exact hm htI htI' htt
  have hcont : ContinuousOn τ (Ioo a b) := by
    intro t ht
    obtain ⟨s, u, h1, h2, h3, h4, h5⟩ := hex t ht
    obtain ⟨ψ, -, hn, hψ⟩ := key s u h1 h2 h3 h4
    refine ((hn.continuousAt (Icc_mem_nhds h5.1 h5.2)).congr ?_).continuousWithinAt
    filter_upwards [Icc_mem_nhds h5.1 h5.2] with r hr
    exact (huniq (hψ r hr).1 (hψ r hr).2).symm
  obtain ⟨f, hfm, hfc, hfI, hfe⟩ := exists_strictMonoOn_Icc hab
    (fun t ht => Ioo_subset_Icc_self (hτ t ht).1) hmono hcont
  refine ⟨e₀, f, hc₀, hfm, hfc, hfI, fun t ht => ?_⟩
  exact EqOn.of_subset_closure (fun r hr => (congrArg (G'.edge e₀) (hfe hr)).trans (hτ r hr).2)
    ((continuousOn_graph_edge G' e₀).comp hfc hfI)
    ((continuousOn_graph_edge G e).mono (Icc_subset_Icc ha hb)) Ioo_subset_Icc_self
    (closure_Ioo hab.ne).superset ht

variable {h : ℂ → S} {U₀ : Set S} {Q : Set ℂ} {L : List (Leg C)}

/-- One direction of the removal of a piece. -/
theorem occursOutside_of_piece (G : ColouredGraph C σ U) (G' : ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U₀ h) (hQ : IsPiece Q) (hP : HasLegs G.toGraphData h Q L)
    {K K' : Set S} (hag : G.AgreeOutside G'.toGraphData K) (hK : K ⊆ K' ∪ h '' Q)
    (hvQ : range G.vertex ∩ h '' Q ⊆ K') (hvQ' : range G'.vertex ∩ h '' Q ⊆ K')
    (hin : ∀ e, ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → a < b →
      (∀ t ∈ Icc a b, G.edge e t ∈ h '' Q \ K') →
        IsTraced G.toGraphData G'.toGraphData e a b) :
    G.OccursOutside G'.toGraphData K' := by
  have hout : ∀ {y}, y ∉ K' → y ∉ h '' Q → y ∉ K := fun {y} h1 h2 h3 =>
    (hK h3).elim h1 h2
  have hnv : ∀ e, ∀ t ∈ Ioo (0 : ℝ) 1, G.edge e t ∉ K' → G.edge e t ∉ range G'.vertex := by
    rintro e t ht htK ⟨w, hw⟩
    by_cases hQm : G.edge e t ∈ h '' Q
    · exact htK (hvQ' ⟨⟨w, hw⟩, hQm⟩)
    · obtain ⟨v, hv, -⟩ := hag.2.2 w (hw.symm ▸ hout htK hQm)
      exact (G.edge_mem e t ht).2 ⟨v, hv.trans hw⟩
  refine ⟨fun e a ha b hb hab hn => ?_, fun v hv => hag.1.2 v fun hvK =>
    (hK hvK).elim hv fun hvQm => hv (hvQ ⟨mem_range_self v, hvQm⟩)⟩
  have hfin := finite_breaks hP e
  suffices ∀ (N : ℕ) (a b : ℝ), 0 ≤ a → b ≤ 1 → a < b →
      (breaks G.toGraphData h Q e ∩ Ioo a b).ncard ≤ N →
      (∀ t ∈ Icc a b, G.edge e t ∉ K') → IsTraced G.toGraphData G'.toGraphData e a b from
    this _ a b ha.1 hb.2 hab le_rfl hn
  clear ha hb hab hn a b
  intro N
  induction N with
  | zero =>
    intro a b ha hb hab hN hn
    have hno : ∀ x ∈ Ioo a b, x ∉ breaks G.toGraphData h Q e := fun x hx hxb =>
      ((Set.ncard_eq_zero (hfin.inter_of_left _)).1 (Nat.le_zero.1 hN) ▸
        (⟨hxb, hx⟩ : x ∈ breaks G.toGraphData h Q e ∩ Ioo a b) : x ∈ (∅ : Set ℝ))
    by_cases hall : ∀ t ∈ Ioo a b, G.edge e t ∈ h '' Q
    · refine hin e a b ha hb hab fun t ht => ⟨?_, hn t ht⟩
      have hc : ContinuousOn (G.edge e) (closure (Ioo a b)) := by
        rw [closure_Ioo hab.ne]
        exact (continuousOn_graph_edge G e).mono (Icc_subset_Icc ha hb)
      have hcl : IsClosed (h '' Q) :=
        (hQ.isCompact.image_of_continuousOn ((continuousOn_disc hd).mono hQ.subset)).isClosed
      exact hcl.closure_subset (MapsTo.closure_of_continuousOn (fun r hr => hall r hr) hc
        (by rw [closure_Ioo hab.ne]; exact ht))
    · push Not at hall
      obtain ⟨x₀, hx₀, hx₀Q⟩ := hall
      have houtI := forall_notMem (G := G.ofSubset (subset_univ U))
        (hd.mono (subset_univ U₀)) hQ ha hb hno hx₀ hx₀Q
      refine isTraced_of_interior G G' ha hb hab (fun t ht => hnv e t
        ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩ (hn t (Ioo_subset_Icc_self ht))) ?_
      intro s u has hsu hub
      exact hag.1.1 e s ⟨ha.trans has.le, (hsu.trans hub).le.trans hb⟩ u
        ⟨ha.trans (has.trans hsu).le, hub.le.trans hb⟩ hsu fun t ht =>
        hout (hn t ⟨has.le.trans ht.1, ht.2.trans hub.le⟩)
          (houtI t ⟨has.trans_le ht.1, ht.2.trans_lt hub⟩)
  | succ N ih =>
    intro a b ha hb hab hN hn
    rcases (breaks G.toGraphData h Q e ∩ Ioo a b).eq_empty_or_nonempty with h0 | ⟨c, hcb, hc⟩
    · exact ih a b ha hb hab (by simp [h0]) hn
    have hlt : ∀ s u, a ≤ s → u ≤ b → c ∉ Ioo s u →
        (breaks G.toGraphData h Q e ∩ Ioo s u).ncard ≤ N := fun s u has hub hcn => by
      have hss : breaks G.toGraphData h Q e ∩ Ioo s u ⊂ breaks G.toGraphData h Q e ∩ Ioo a b :=
        (Set.ssubset_iff_of_subset (inter_subset_inter_right _ (Ioo_subset_Ioo has hub))).2
          ⟨c, ⟨hcb, hc⟩, fun h => hcn h.2⟩
      have := Set.ncard_lt_ncard hss (hfin.inter_of_left _)
      omega
    refine isTraced_append G' hc.1 hc.2
      (hnv e c ⟨ha.trans_lt hc.1, hc.2.trans_le hb⟩ (hn c (Ioo_subset_Icc_self hc)))
      (ih a c ha (hc.2.le.trans hb) hc.1 (hlt a c le_rfl hc.2.le fun h => h.2.false)
        fun t ht => hn t ⟨ht.1, ht.2.trans hc.2.le⟩)
      (ih c b (ha.trans hc.1.le) hb hc.2 (hlt c b hc.1.le le_rfl fun h => h.1.false)
        fun t ht => hn t ⟨hc.1.le.trans ht.1, ht.2⟩)

/-- **A piece is taken out of the set outside which two graphs agree**, when the graphs agree in
the piece as well. -/
theorem agreeOutside_of_piece (G : ColouredGraph C σ U) (G' : ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U₀ h) (hQ : IsPiece Q) (hP : HasLegs G.toGraphData h Q L)
    {L' : List (Leg C)} (hP' : HasLegs G'.toGraphData h Q L')
    {K K' : Set S} (hag : G.AgreeOutside G'.toGraphData K) (hK : K ⊆ K' ∪ h '' Q)
    (hvQ : range G.vertex ∩ h '' Q ⊆ K') (hvQ' : range G'.vertex ∩ h '' Q ⊆ K')
    (hin : ∀ e, ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → a < b →
      (∀ t ∈ Icc a b, G.edge e t ∈ h '' Q \ K') → IsTraced G.toGraphData G'.toGraphData e a b)
    (hin' : ∀ e, ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → a < b →
      (∀ t ∈ Icc a b, G'.edge e t ∈ h '' Q \ K') →
        IsTraced G'.toGraphData G.toGraphData e a b) :
    G.AgreeOutside G'.toGraphData K' :=
  ⟨occursOutside_of_piece G G' hd hQ hP hag hK hvQ hvQ' hin,
    occursOutside_of_piece G' G hd hQ hP' ⟨hag.2, hag.1⟩ hK hvQ' hvQ hin'⟩

omit [T2Space S] in
/-- An interval inside a piece in which both graphs are stars at the same point is traced when
the legs which it can meet are legs of both, with the same colour and direction. -/
theorem isTraced_of_isStar (G : ColouredGraph C σ U) (G' : ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U₀ h) (hQ : IsPiece Q) {v : Fin G.numVertices}
    {v' : Fin G'.numVertices} {m : ℂ} {q q' : List ℂ}
    (hs : G.toGraphData.IsStar h Q v m q) (hs' : G'.toGraphData.IsStar h Q v' m q')
    (hnd : q.Nodup) {K' : Set S} (hm : h m ∈ K')
    (hcommon : ∀ (i : ℕ) (x : Fin G.numEdges × Bool) (z : ℂ),
      (G.halfEdges v)[i]? = some x → q[i]? = some z → (∃ y ∈ segment ℝ m z, h y ∉ K') →
      ∃ (j : ℕ) (x' : Fin G'.numEdges × Bool), (G'.halfEdges v')[j]? = some x' ∧
        q'[j]? = some z ∧ G'.colour x'.1 = G.colour x.1 ∧ x'.2 = x.2)
    {e : Fin G.numEdges} {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b)
    (hin : ∀ t ∈ Icc a b, G.edge e t ∈ h '' Q \ K') :
    IsTraced G.toGraphData G'.toGraphData e a b := by
  obtain ⟨hmQ, hfr, hlen, hv, hlegs, huniq, hedge⟩ := hs
  obtain ⟨-, -, -, -, hlegs', -, -⟩ := hs'
  have hnv : ∀ w, G.vertex w ∈ h '' Q → G.vertex w ∈ K' := fun w hw => by
    rw [huniq w hw, hv]
    exact hm
  have hI : ∀ t ∈ Icc a b, t ∈ Ioo (0 : ℝ) 1 := fun t ht => by
    refine mem_Ioo_of_edge_eq G (e := e) (y := G.edge e t) (Icc_subset_Icc ha hb ht) rfl
      fun w hw => ?_
    exact (hin t ht).2 (hw ▸ hnv w (hw ▸ (hin t ht).1))
  -- the legs, and the times at which `e` runs on them
  have hx : ∀ i : Fin q.length, i.1 < (G.halfEdges v).length := fun i => hlen ▸ i.2
  choose ψ hψ0 hψm hψc hψI hψ using fun i : Fin q.length =>
    hlegs i.1 _ q[i.1] (List.getElem?_eq_getElem (hx i)) (List.getElem?_eq_getElem i.2)
  let X : Fin q.length → Fin G.numEdges × Bool := fun i => (G.halfEdges v)[i.1]'(hx i)
  let g : Fin q.length → ℝ → ℝ := fun i s => cond (X i).2 (ψ i s) (1 - ψ i s)
  have hgI : ∀ i, MapsTo (g i) (Icc 0 1) (Icc 0 1) := fun i s hs => by
    simp only [g]
    cases (X i).2
    · exact ⟨by simpa using (hψI i hs).2, by simpa using (hψI i hs).1⟩
    · exact hψI i hs
  have hgc : ∀ i, ContinuousOn (g i) (Icc 0 1) := fun i => by
    simp only [g]
    cases (X i).2
    · exact continuousOn_const.sub (hψc i)
    · exact hψc i
  have hgE : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      G.edge (X i).1 (g i s) = h ((1 - s : ℝ) * m + (s : ℝ) * q[i.1]) := fun i s hs => hψ i s hs
  let A : Fin q.length → Set ℝ := fun i => {t | (X i).1 = e ∧ t ∈ g i '' Icc 0 1}
  have hcov : ∀ t ∈ Icc a b, ∃ i, t ∈ A i := fun t ht => by
    obtain ⟨z, hz, y, hy, hye⟩ := hedge e t (Icc_subset_Icc ha hb ht) (hin t ht).1
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    obtain ⟨s, hs, rfl⟩ := mem_segment_iff_exists.1 hy
    obtain ⟨e1, e2⟩ := eq_of_edge_eq G (hI t ht) (hgI ⟨i, hi⟩ hs)
      (hye.symm.trans (hgE ⟨i, hi⟩ s hs).symm)
    exact ⟨⟨i, hi⟩, e1, s, hs, e2⟩
  have hdisj : ∀ t ∈ Icc a b, ∀ i j, t ∈ A i → t ∈ A j → i = j := by
    rintro t ht i j ⟨hi, s, hs, hst⟩ ⟨hj, r, hr, hrt⟩
    have hin_seg : ∀ (i : Fin q.length) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
        ((1 - s : ℝ) * m + (s : ℝ) * q[i.1] : ℂ) ∈ Q := fun i s hs =>
      hQ.segment_subset hmQ (hfr _ (List.getElem_mem i.2)) (mem_segment_iff_exists.2 ⟨s, hs, rfl⟩)
    have hp : ((1 - s : ℝ) * m + (s : ℝ) * q[i.1] : ℂ) = (1 - r : ℝ) * m + (r : ℝ) * q[j.1] := by
      refine hd.injOn (hQ.subset (hin_seg i s hs)) (hQ.subset (hin_seg j r hr)) ?_
      rw [← hgE i s hs, ← hgE j r hr, hst, hrt, hi, hj]
    have hne : ∀ (i : Fin q.length) (s : ℝ), s ∈ Icc (0 : ℝ) 1 → (X i).1 = e → g i s = t →
        0 < s := fun i s hs hi hst => hs.1.lt_of_ne fun h0 => (hin t ht).2 <| by
      subst h0
      have h1 := hgE i 0 hs
      rw [hi, hst] at h1
      rw [h1]
      simpa using hm
    have hs0 := hne i s hs hi hst
    have hr0 := hne j r hr hj hrt
    refine Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 (eq_of_sameRay hQ.convex hmQ
      (hfr _ (List.getElem_mem i.2)) (hfr _ (List.getElem_mem j.2)) ?_))
    have e' : s • (q[i.1] - m) = r • (q[j.1] - m) := by
      simp only [Complex.real_smul]
      push_cast at hp
      linear_combination hp
    exact SameRay.trans (SameRay.sameRay_pos_smul_right _ hs0)
        (e' ▸ SameRay.sameRay_pos_smul_left _ hr0)
      fun h0 => .inl ((smul_eq_zero.1 h0).resolve_left hs0.ne')
  have hA : ∀ i, IsClosed (A i) := fun i => by
    by_cases hi : (X i).1 = e
    · have : A i = g i '' Icc 0 1 := by ext; simp [A, hi]
      exact this ▸ (isCompact_Icc.image_of_continuousOn (hgc i)).isClosed
    · have : A i = ∅ := by ext; simp [A, hi]
      exact this ▸ isClosed_empty
  obtain ⟨i, hi⟩ := hcov a (left_mem_Icc.2 hab.le)
  have hall : ∀ t ∈ Icc a b, t ∈ A i := fun t ht => by
    by_contra hni
    obtain ⟨j, hj⟩ := hcov t ht
    obtain ⟨r, hr, hri, hrj⟩ := isPreconnected_closed_iff.1 isPreconnected_Icc (A i)
      (⋃ j ∈ {j | j ≠ i}, A j) (hA i) (Set.toFinite _ |>.isClosed_biUnion fun j _ => hA j)
      (fun r hr => by
        obtain ⟨j, hj⟩ := hcov r hr
        rcases eq_or_ne j i with rfl | hne
        exacts [.inl hj, .inr (mem_biUnion hne hj)])
      ⟨a, left_mem_Icc.2 hab.le, hi⟩
      ⟨t, ht, mem_biUnion (show j ≠ i from fun h => hni (h ▸ hj)) hj⟩
    obtain ⟨k, hk, hrk⟩ := mem_iUnion₂.1 hrj
    exact hk (hdisj r hr k i hrk hri)
  have hXe : (X i).1 = e := hi.1
  have hy : ∃ y ∈ segment ℝ m q[i.1], h y ∉ K' := by
    obtain ⟨s, hs, hst⟩ := hi.2
    refine ⟨_, mem_segment_iff_exists.2 ⟨s, hs, rfl⟩, fun hK => ?_⟩
    rw [← hgE i s hs, hst, hXe] at hK
    exact (hin a (left_mem_Icc.2 hab.le)).2 hK
  obtain ⟨j, x', hj, hjz, hcol, hdir⟩ := hcommon i.1 (X i) q[i.1]
    (List.getElem?_eq_getElem (hx i)) (List.getElem?_eq_getElem i.2) hy
  obtain ⟨χ, -, hχm, hχc, hχI, hχ⟩ := hlegs' j x' _ hj hjz
  have hg_inj : InjOn (g i) (Icc 0 1) := fun s hs r hr hsr => by
    simp only [g] at hsr
    cases hb' : (X i).2 <;> rw [hb'] at hsr
    · exact (hψm i).injOn hs hr (by simpa using hsr)
    · exact (hψm i).injOn hs hr hsr
  let T : ℝ → ℝ := fun t => invFunOn (g i) (Icc 0 1) t
  have hT : ∀ t ∈ Icc a b, T t ∈ Icc (0 : ℝ) 1 ∧ g i (T t) = t := fun t ht =>
    ⟨invFunOn_mem (hall t ht).2, invFunOn_eq (hall t ht).2⟩
  have hTc : ContinuousOn T (Icc a b) :=
    (continuousOn_invFunOn_of_isCompact isCompact_Icc (hgc i) hg_inj).mono fun t ht => (hall t ht).2
  refine ⟨x'.1, fun t => cond x'.2 (χ (T t)) (1 - χ (T t)), hcol.trans (by rw [hXe]), ?_, ?_,
    fun t ht => ?_, fun t ht => ?_⟩
  · intro t ht r hr htr
    have h1 := (hT t ht).2.trans_lt (htr.trans_eq (hT r hr).2.symm)
    simp only [g] at h1
    rw [hdir]
    cases hb' : (X i).2 <;> rw [hb'] at h1
    · simp only [cond_false, sub_lt_sub_iff_left] at h1 ⊢
      exact hχm (hT r hr).1 (hT t ht).1 (((hψm i).lt_iff_lt (hT r hr).1 (hT t ht).1).1 h1)
    · simp only [cond_true] at h1 ⊢
      exact hχm (hT t ht).1 (hT r hr).1 (((hψm i).lt_iff_lt (hT t ht).1 (hT r hr).1).1 h1)
  · cases x'.2
    · exact continuousOn_const.sub (hχc.comp hTc fun t ht => (hT t ht).1)
    · exact hχc.comp hTc fun t ht => (hT t ht).1
  · cases x'.2
    · exact ⟨by simpa using (hχI (hT t ht).1).2, by simpa using (hχI (hT t ht).1).1⟩
    · exact hχI (hT t ht).1
  · refine (hχ _ (hT t ht).1).trans ?_
    rw [← hgE i _ (hT t ht).1, (hT t ht).2, hXe]

end BordismPresentation.StringNets
