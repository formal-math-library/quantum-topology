import Canon.Lemmas.BordismPresentation.StringNet.Closed.WindowStrand
import Canon.Lemmas.BordismPresentation.StringNet.Forest.Uniqueness
import Canon.Lemmas.BordismPresentation.StringNet.Value.Exists
import Canon.Lemmas.BordismPresentation.StringNet.Value.Legs

/-!
# Values read off the legs

In a piece with one vertex, with as many legs as the vertex has half-edges and no whole edge, the
value is the colour of the vertex up to a rotation, and the rotation is seen from the signs of the
legs when these are not periodic. In a piece without vertices and with two legs the value is that
of a strand.

## Main results

* `BordismPresentation.StringNets.HasLegs.hasValue_vertex`: the value of one vertex.
* `BordismPresentation.StringNets.HasLegs.hasValue_strand`: the value of one strand.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S}
  {h : ℂ → S} {Q : Set ℂ} {L : List (Leg C)}

omit [PivotalCategoryB C] [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- **A run that crosses the rim of a piece is a leg.** -/
theorem IsRun.isLegAt {G : GraphData C S} {g : ℂ → S} {p q z : ℂ} {X : C} (hr : IsRun G g p q X)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (hz : h z = g ((1 - t₀ : ℝ) * p + (t₀ : ℝ) * q)) {s : Bool}
    (hs : ∀ᶠ t in 𝓝[≠] t₀, (g ((1 - t : ℝ) * p + (t : ℝ) * q) ∈ h '' Q ↔ (t < t₀ ↔ s = true))) :
    IsLegAt G h Q ⟨z, (X, s)⟩ := by
  obtain ⟨e, φ, hX, hm, hc, hI, he⟩ := hr (t₀ / 2) ((t₀ + 1) / 2) (half_pos ht₀.1)
    (by linarith [ht₀.1]) (by linarith [ht₀.2])
  have h0 : t₀ ∈ Ioo (t₀ / 2) ((t₀ + 1) / 2) := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhdsWithin_iff.1 hs
  set a := max (t₀ / 2) (t₀ - ε / 2)
  set b := min ((t₀ + 1) / 2) (t₀ + ε / 2)
  have ha : a < t₀ := max_lt h0.1 (by linarith)
  have hb' : t₀ < b := lt_min h0.2 (by linarith)
  have hsub : Icc a b ⊆ Icc (t₀ / 2) ((t₀ + 1) / 2) :=
    Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have h0' : t₀ ∈ Icc a b := ⟨ha.le, hb'.le⟩
  have hla : a ∈ Icc a b := ⟨le_rfl, (ha.trans hb').le⟩
  have hlb : b ∈ Icc a b := ⟨(ha.trans hb').le, le_rfl⟩
  have hm' := hm.mono hsub
  have h1 := hm' hla h0' ha
  have h2 := hm' h0' hlb hb'
  refine ⟨e, φ t₀, ⟨(hI (hsub hla)).1.trans_lt h1, h2.trans_le (hI (hsub hlb)).2⟩,
    (he t₀ (Ioo_subset_Icc_self h0)).trans hz.symm, hX, ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds h1 h2), self_mem_nhdsWithin]
    with τ hτ hne
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc (ha.trans hb').le (hc.mono hsub)
    (Ioo_subset_Icc_self hτ)
  rw [he t (hsub ht), hm'.lt_iff_lt ht h0']
  refine hb ⟨?_, fun h => hne (congrArg φ h)⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
  constructor
  · linarith [ht.2, min_le_right ((t₀ + 1) / 2) (t₀ + ε / 2)]
  · linarith [ht.1, le_max_right (t₀ / 2) (t₀ - ε / 2)]

/-- A graph with legs in a piece has a value on these legs. -/
theorem HasLegs.exists_hasValue {G : ColouredGraph C σ U'} (H : HasLegs G.toGraphData h Q L)
    (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q) (hi : (interior Q).Nonempty) :
    ∃ c, HasValue G.toGraphData h Q L c := by
  obtain ⟨L₀, c₀, hv₀⟩ := StringNets.exists_hasValue G hd hQ (isTransverse_of_hasLegs G hd hQ hi H)
  obtain ⟨c, ht⟩ := exists_turned ((hasLegs_of_hasValue G hd hv₀ hQ).isRotated G hi H) c₀
  exact ⟨c, ht.hasValue hv₀⟩

/-- **The value of one vertex** whose half-edges all leave the piece, on legs whose signs are not
periodic. -/
theorem HasLegs.hasValue_vertex {G : ColouredGraph C σ U'} (H : HasLegs G.toGraphData h Q L)
    (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q) {v : Fin G.numVertices}
    (hvQ : G.vertex v ∈ h '' Q) (hone : ∀ w, G.vertex w ∈ h '' Q → w = v)
    (hwhole : ∀ e, ¬ G.edge e '' Icc 0 1 ⊆ h '' Q) (he : G.ends v = L.map Leg.colour)
    {s : List Bool} (hs : L.map (fun x => x.colour.2) = s)
    (hrot : ∀ n < s.length, s.rotate n = s → n = 0) :
    HasValue G.toGraphData h Q L (G.vertexColour v ≫ castLine he) := by
  have hi : (interior Q).Nonempty := by
    obtain ⟨z, hz, hzv⟩ := hvQ
    exact ⟨z, by_contra fun hn => H.vertex_ne z ⟨subset_closure hz, hn⟩ v hzv.symm⟩
  obtain ⟨c, hv⟩ := H.exists_hasValue hd hQ hi
  obtain ⟨sm, hsm⟩ := exists_isStopMap (h := h) G
  have hF := isForest_of_hasValue G hd hsm hv hQ
    (fun w w' hw hw' => (hone w hw).trans (hone w' hw').symm) hwhole (.vertex v hvQ)
  have hlen := congrArg List.length he
  convert hv using 1
  rcases hF.exists_turn linePairing_isCyclic with ⟨A, B, hA, hB, g, g', rfl⟩ |
    ⟨a, k, M, L₀, L₁, c₀, A, B, hc₀, -, hM, hl, -⟩
  · have e₁ : L.map Leg.colour = A.map Prod.fst ++ B.map Prod.fst := by
      rw [← he, ← map_fst_nodeLegs, hA, List.map_append]
    have h₁ : s = (A.map fun x => x.1.2) ++ B.map fun x => x.1.2 := by
      rw [← hs]
      simpa [Function.comp_def] using congrArg (List.map Prod.snd) e₁
    have h₂ : s = (B.map fun x => x.1.2) ++ A.map fun x => x.1.2 := by
      rw [← hs]
      simpa [Function.comp_def] using congrArg (List.map Prod.snd) g'
    have h₃ : s.rotate A.length = s := by
      conv_lhs => rw [h₁]
      rw [h₂]
      simpa using List.rotate_append_length_eq (A.map fun x => x.1.2) (B.map fun x => x.1.2)
    have h₄ : A = [] ∨ B = [] := by
      rw [← List.length_eq_zero_iff, ← List.length_eq_zero_iff]
      have := hrot A.length
      have h₅ := congrArg List.length h₁
      simp only [List.length_append, List.length_map] at h₅
      by_contra hn
      exact hn (.inl (this (by omega) h₃))
    rcases h₄ with rfl | rfl
    · refine Eq.trans ?_ (linePairing.turn_nil _ g g' _).symm
      rw [← castLine_eq]
      simp
    · refine Eq.trans ?_ (LetterPairing.IsForest.turn_all linePairing_isCyclic _ g g' _).symm
      rw [← castLine_eq]
      simp
  · have h1 := hc₀.length_le
    have h2 := congrArg List.length hM
    have h3 := congrArg List.length hl
    simp [keyed, nodeLegs, GraphData.ends] at h1 h2 h3 hlen
    omega

/-- **The value of a strand**: no vertex and two legs. -/
theorem HasLegs.hasValue_strand {G : ColouredGraph C σ U'} {X : C} {p q : ℂ}
    (H : HasLegs G.toGraphData h Q [⟨q, (X, true)⟩, ⟨p, (X, false)⟩])
    (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q) (hi : (interior Q).Nonempty)
    (hv : Disjoint (range G.vertex) (h '' Q)) :
    HasValue G.toGraphData h Q [⟨q, (X, true)⟩, ⟨p, (X, false)⟩] (turnOn (X, true)) := by
  obtain ⟨c, hc⟩ := H.exists_hasValue hd hQ hi
  obtain ⟨sm, hsm⟩ := exists_isStopMap (h := h) G
  have hF := isForest_of_hasValue G hd hsm hc hQ
    (fun w w' hw _ => (disjoint_left.1 hv (mem_range_self w) hw).elim)
    (fun e he => disjoint_left.1 hv (mem_range_self (G.source e))
      (G.edge_zero e ▸ he (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))))
    (.empty fun w hw => disjoint_left.1 hv (mem_range_self w) hw)
  convert hc using 1
  rcases hF.exists_turn linePairing_isCyclic with ⟨A, B, hA, hB, -⟩ |
    ⟨a, k, M, L₀, L₁, c₀, A, B, hc₀, -, hM, hl, e, e', g, g', rfl⟩
  · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hA.symm
    simp [keyed] at hB
  have h2 := congrArg List.length hM
  have h3 := congrArg List.length hl
  simp only [keyed, List.length_map, List.length_append, List.length_cons, List.length_nil] at h2 h3
  obtain rfl : M = [] := List.length_eq_zero_iff.1 (by omega)
  obtain rfl : L₀ = [] := hc₀.letters_eq
  obtain rfl : c₀ = 𝟙 _ := by
    rcases hc₀.exists_turn linePairing_isCyclic with ⟨A, B, hA, -, g, g', rfl⟩ |
      ⟨a', k', M', L₀', L₁', c₀', A', B', -, -, hM', hl', -⟩
    · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hA.symm
      exact (linePairing.turn_nil _ g g' _).trans (by simp)
    · have h4 := congrArg List.length hM'
      have h5 := congrArg List.length hl'
      simp only [List.length_append, List.length_cons, List.length_nil] at h4 h5
      omega
  rw [Category.id_comp]
  match A, B, hM, g, g' with
  | [], _, rfl, g, g' =>
    obtain rfl : a = (X, false) := by
      have := congrArg (·[1]?) g'
      simpa using this.symm
    refine Eq.trans ?_ (linePairing.turn_nil _ g g' _).symm
    rw [inWord_whole]
    simp [linePairing, castLine_eq]
    rfl
  | [_], [_], hM, g, g' =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at hM
    obtain ⟨rfl, rfl⟩ := hM
    obtain rfl : a = (X, true) := by
      have := congrArg (·[0]?) g'
      simpa using this.symm
    refine Eq.trans ?_ (LetterPairing.turn_unit (P := linePairing) (X, true) e e' g g'
      rfl).symm
    rw [inWord_whole]
    simp [linePairing, castLine_eq]
    rfl
  | [_, _], [], hM, g, g' =>
    simp only [List.append_nil, List.cons.injEq, and_true] at hM
    obtain ⟨rfl, rfl⟩ := hM
    obtain rfl : a = (X, false) := by
      have := congrArg (·[1]?) g'
      simpa using this.symm
    refine Eq.trans ?_ (LetterPairing.IsForest.turn_all linePairing_isCyclic _ g g' _).symm
    rw [inWord_whole]
    simp [linePairing, castLine_eq]
    rfl

end BordismPresentation.StringNets
