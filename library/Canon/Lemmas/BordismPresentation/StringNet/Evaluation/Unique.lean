import Canon.Lemmas.BordismPresentation.StringNet.Evaluation.Closing
import Canon.Lemmas.BordismPresentation.StringNet.Evaluation.Legs
import Canon.Lemmas.BordismPresentation.StringNet.Evaluation.Piece
import Canon.Lemmas.BordismPresentation.StringNet.Evaluation.Transfer
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.Split
import Canon.Lemmas.BordismPresentation.StringNet.Value.Split

/-!
# The evaluation is determined by its conditions

A value obtained by straight cuts is the value of every evaluation: the local relations reduce the
part of the graph in a piece to one vertex with this colour.

## Main results

* `BordismPresentation.StringNet.IsEvaluation.eq_of_hasValue`: the
  evaluation of a graph with a value.
* `BordismPresentation.StringNet.HasValue.hasEvaluation`: values by cuts are evaluations.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold ComplexConjugate

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S} {h : ℂ → S}
  {Q : Set ℂ} {L : List (Leg C)} {p : List ℂ} {V : List (C × Bool)} {n : ℂ} {b : ℝ}

/-- A vertex with straight legs, its points and colour written differently. -/
theorem IsCorolla.congr {G : ColouredGraph C σ U} {p p' : List ℂ} {V V' : List (C × Bool)}
    {φ : 𝟙_ C ⟶ lineObj V} {φ' : 𝟙_ C ⟶ lineObj V'} (H : G.IsCorolla h Q p φ) (hp : p = p')
    (hV : V = V') (hφ : φ ≫ castLine hV = φ') : G.IsCorolla h Q p' φ' := by
  subst hp hV hφ
  simpa using H

/-- Graphs that agree outside the image of a piece agree outside a subdisc. -/
theorem agreeOffSubdisc (hd : IsEmbeddedDisc σ univ h) (hQ : IsPiece Q)
    {G G' : ColouredGraph C σ univ} (ha : G.toGraphData.AgreeOutside G'.toGraphData (h '' Q)) :
    G.AgreeOffSubdisc h h Q G' :=
  ⟨⟨hd, subset_rfl, subset_rfl⟩, ⟨hQ.isClosed, hQ.convex, hQ.subset⟩, ha⟩

variable [T2Space S]

/-- **One vertex for the part in a piece**, in a graph with given legs in the disc. -/
theorem exists_corolla (hd : IsEmbeddedDisc σ univ h) (hQ : IsPiece Q) (G : GraphOn σ h p V)
    (H : HasLegs G.1.toGraphData h Q L) {z : ℂ} (hz : z ∈ interior Q) (c : 𝟙_ C ⟶ legsObj L) :
    ∃ M : GraphOn σ h p V, G.1.toGraphData.AgreeOutside M.1.toGraphData (h '' Q) ∧
      HasLegs M.1.toGraphData h Q L ∧ ∃ v, M.1.toGraphData.IsStar h Q v z (L.map Leg.point) ∧
        ∃ he : M.1.ends v = L.map Leg.colour, M.1.vertexColour v ≫ castLine he = c := by
  obtain ⟨M, v, E, hR, ha, hs⟩ := exists_replacement G.1 hd hQ H hz c
  have HM := hasLegs_of_isStar M hd hQ hR.colour_new.1 hs
  obtain ⟨L₀, rfl, rfl, H₀⟩ := exists_hasLegs G.1 G.2
  exact ⟨⟨M, (hasLegs_iff M).2 (H.of_agreeOutside_piece M hd hQ isPiece_unitSquare ha HM
    (p := True) (fun w hw => iff_true_intro (hQ.subset (interior_subset hw))) H₀)⟩, ha, HM, v, hs,
    hR.colour_new⟩

/-- In a piece with the same part a vertex with straight legs is one in the other graph. -/
theorem SamePart.isCorolla {G : ColouredGraph C σ U} {G' : ColouredGraph C σ U'} {U₀ : Set S}
    (H : SamePart G G' h Q L) (hd : IsEmbeddedDisc σ U₀ h) (hQ : IsPiece Q)
    {φ : 𝟙_ C ⟶ lineObj V} (hG : G.IsCorolla h Q p φ) : G'.IsCorolla h Q p φ := by
  obtain ⟨v, m, hs, hV, hφ⟩ := hG
  obtain ⟨v', he, hc, hs'⟩ := exists_isStar_of_support (H.symm.support_subset hd hQ)
    H.agreeOutside hQ (disjoint_compl_right) hs
  refine ⟨v', m, hs', he.symm.trans hV, ?_⟩
  rw [← hφ, ← hc, castLine, castLine, Category.assoc, eqToHom_trans]

variable [PivotalCategoryB C] {A X B : List (Leg C)}

/-- **Two vertices joined by one edge across a cut**, in a graph with given legs in the disc. -/
theorem exists_pair (hd : IsEmbeddedDisc σ univ h) (hQ : IsPiece Q) (G : GraphOn σ h p V)
    (H : HasLegs G.1.toGraphData h Q (A ++ B)) (hc : IsCutLegs Q n b A X B)
    (hl : ∃ m ∈ interior Q, (conj n * m).re = b) (a : C × Bool)
    (φ : 𝟙_ C ⟶ lineObj (A.map Leg.colour ++ [a]))
    (ψ : 𝟙_ C ⟶ lineObj (oppositeLine [a] ++ B.map Leg.colour)) :
    ∃ (N : GraphOn σ h p V) (z : ℂ), G.1.toGraphData.AgreeOutside N.1.toGraphData (h '' Q) ∧
      N.1.IsPair h Q n b (A.map Leg.point) [z] (B.map Leg.point) φ ψ := by
  obtain ⟨z, hz, hzb⟩ := hl
  obtain ⟨z₁, hz₁⟩ := nonempty_interior_inter_lowerSide hc.ne_zero hz hzb
  obtain ⟨z₂, hz₂⟩ := nonempty_interior_inter_upperSide hc.ne_zero hz hzb
  have hc' : IsCutLegs Q n b A [⟨z, a⟩] B :=
    ⟨hc.ne_zero, fun x hx => List.mem_singleton.1 hx ▸ ⟨hz, hzb⟩, hc.off_line,
      List.pairwise_singleton _ _, hc.order⟩
  obtain ⟨N, v₁, v₂, ha, hs₁, hs₂, ⟨he₁, hc₁⟩, ⟨he₂, hc₂⟩, -, -, hv⟩ := exists_splitReplace G.1 hd hQ H
    hc' hz₁ hz₂ (φ ≫ castLine (by simp)) (ψ ≫ castLine rfl)
  have HN := hasLegs_of_hasValue N hd hv hQ
  obtain ⟨L₀, rfl, rfl, H₀⟩ := exists_hasLegs G.1 G.2
  refine ⟨⟨N, (hasLegs_iff N).2 (H.of_agreeOutside_piece N hd hQ isPiece_unitSquare ha HN
    (p := True) (fun w hw => iff_true_intro (hQ.subset (interior_subset hw))) H₀)⟩, z, ha, ?_, ?_,
    ?_, by simpa using hz, List.pairwise_singleton _ _⟩
  · exact IsCorolla.congr ⟨v₁, z₁, hs₁, he₁, hc₁⟩ (by simp) (by simp) (by simp)
  · exact IsCorolla.congr ⟨v₂, z₂, hs₂, he₂, hc₂⟩ rfl rfl (by simp)
  · rw [← List.map_append]
    exact List.forall_mem_map.2 hc.off_line

variable {E : ∀ {p : List ℂ} {V : List (C × Bool)}, GraphOn σ h p V → (𝟙_ C ⟶ lineObj V)}

omit [T2Space S] in
/-- Two vertices joined by one edge that stands for parallel edges are one vertex. -/
theorem eq_of_isPair (hE : IsEvaluation σ h E) (hd : IsEmbeddedDisc σ univ h) (hQ : IsPiece Q)
    {N G : GraphOn σ h p V} (ha : N.1.toGraphData.AgreeOutside G.1.toGraphData (h '' Q))
    {y w : List ℂ} {z : ℂ} {A X B : List (C × Bool)} {φ : 𝟙_ C ⟶ lineObj (A ++ X)}
    {ψ : 𝟙_ C ⟶ lineObj (oppositeLine X ++ B)}
    (hN : N.1.IsPair h Q n b y [z] w (joinLast A X φ) (joinFirst X B ψ))
    (hG : G.1.IsCorolla h Q (y ++ w) (glueLines A X B φ ψ)) : E N = E G :=
  hE.compose N G (a := (lineObj X, true)) (joinLast A X φ) (joinFirst X B ψ)
    (agreeOffSubdisc hd hQ ha) hN ((glueLines_join A X B φ ψ).symm ▸ hG)

/-- **One vertex is as good as another** with the same legs and colour. -/
theorem eq_of_isCorolla (hE : IsEvaluation σ h E) (hd : IsEmbeddedDisc σ univ h) (hQ : IsPiece Q)
    {G G' : GraphOn σ h p V} (ha : G.1.toGraphData.AgreeOutside G'.1.toGraphData (h '' Q))
    {c : 𝟙_ C ⟶ legsObj L} (hG : G.1.IsCorolla h Q (L.map Leg.point) c)
    (hG' : G'.1.IsCorolla h Q (L.map Leg.point) c) : E G = E G' := by
  obtain ⟨v, m, hs, hV, -⟩ := id hG
  have hm := hs.1
  have H := hasLegs_of_isStar G.1 hd hQ hV hs
  rcases L with - | ⟨a, L⟩
  · obtain ⟨m', s, t, hml⟩ := exists_markedLine hQ one_ne_zero ⟨m, hm, rfl⟩
    obtain ⟨N, z, hN, hpair⟩ := exists_pair hd hQ G (A := []) (B := []) (X := []) H
      ⟨hml.ne_zero, by simp, by simp, by simp, m', hml.mem_interior, s, hml.upper_mem, t,
        hml.lower_mem, hml.upper_line, hml.lower_line, hml.lower_lt.trans hml.lt_upper, by simp⟩
      ⟨m, hm, rfl⟩ (lineObj [], true) (joinLast [] [] c) (joinFirst [] [] (𝟙 _))
    have hc : glueLines [] [] [] c (𝟙 _) = c := lineCalculus.glue_idv [] [] c
    exact (eq_of_isPair hE hd hQ ⟨hN.2, hN.1⟩ hpair (hc.symm ▸ hG)).symm.trans
      (eq_of_isPair hE hd hQ (AgreeOutside.trans ⟨hN.2, hN.1⟩ ha) hpair (hc.symm ▸ hG'))
  · obtain ⟨M, hM, -, w, hw, he, hc⟩ := exists_corolla hd hQ G
      (H.of_isRotated (List.isRotated_append (l := [a]) (l' := L))) hm
      (rotateLine a.colour (L.map Leg.colour) c ≫ castLine (by simp))
    have hcor : M.1.IsCorolla h Q (L.map Leg.point ++ [a.point])
        (rotateLine a.colour (L.map Leg.colour) c) :=
      IsCorolla.congr ⟨w, m, hw, he, hc⟩ (by simp) (by simp) (by simp)
    exact (hE.turn G M c (agreeOffSubdisc hd hQ hM) hG hcor).trans
      (hE.turn G' M c (agreeOffSubdisc hd hQ (AgreeOutside.trans ⟨ha.2, ha.1⟩ hM)) hG' hcor).symm

omit [T2Space S] [PivotalCategoryB C] in
/-- In a piece with one vertex and at least one leg the graph is the straight legs. -/
theorem support_inter_of_isStar {G : ColouredGraph C σ U} {v : Fin G.numVertices} {m : ℂ}
    {q : List ℂ} (hQ : IsPiece Q) (hs : G.toGraphData.IsStar h Q v m q) (hq : q ≠ []) :
    G.support ∩ h '' Q = h '' ⋃ z ∈ q, segment ℝ m z := by
  obtain ⟨hm, hfr, hlen, hv, hlegs, huniq, hedge⟩ := hs
  refine subset_antisymm ?_ ?_
  · rintro x ⟨⟨w, rfl⟩ | hx, hxQ⟩
    · obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil q hq
      rw [huniq w hxQ, hv]
      exact mem_image_of_mem h (mem_biUnion hz (left_mem_segment ℝ m z))
    · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨z, hz, y, hy, hyx⟩ := hedge e t ht hxQ
      exact ⟨y, mem_biUnion hz hy, hyx⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hy⟩ := mem_iUnion₂.1 hy
    refine ⟨?_, mem_image_of_mem h (hQ.segment_subset hm (hfr z hz) hy)⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    obtain ⟨t, ht, rfl⟩ := mem_segment_iff_exists.1 hy
    obtain ⟨ψ, -, -, -, hψ, hg⟩ := hlegs i _ _ (List.getElem?_eq_getElem (hlen ▸ hi))
      (List.getElem?_eq_getElem hi)
    rw [← hg t ht]
    refine edge_mem_support _ _ ?_
    have := hψ ht
    cases ((G.halfEdges v)[i]).2
    · exact ⟨sub_nonneg.2 this.2, sub_le_self _ this.1⟩
    · exact this

/-- **The part of a graph in a piece with a value is one vertex** with this colour. -/
theorem eq_of_samePart (hE : IsEvaluation σ h E) (hd : IsEmbeddedDisc σ univ h)
    {G₀ : ColouredGraph C σ U} {c : 𝟙_ C ⟶ legsObj L} (hv : HasValue G₀.toGraphData h Q L c) :
    IsPiece Q → ∀ {p : List ℂ} {V : List (C × Bool)} (G M : GraphOn σ h p V),
      SamePart G₀ G.1 h Q L → G.1.toGraphData.AgreeOutside M.1.toGraphData (h '' Q) →
      M.1.IsCorolla h Q (L.map Leg.point) c → E G = E M := by
  induction hv with
  | empty hdis =>
    intro hQ p V G M H ha hM
    refine (hE.unit M G (agreeOffSubdisc hd hQ ⟨ha.2, ha.1⟩) hM ?_).symm
    exact disjoint_left.2 fun x hx hxQ =>
      disjoint_left.1 hdis (H.symm.support_subset hd hQ ⟨hx, hxQ⟩) hxQ
  | vertex v m he hs =>
    intro hQ p V G M H ha hM
    exact eq_of_isCorolla hE hd hQ ha (H.isCorolla hd hQ ⟨v, m, hs, he, rfl⟩) hM
  | @strand Q e y m z φ χ hm hy hz hj hφ hφc hφI hχ hχc hχI hon hsub hdis =>
    intro hQ p V G M H ha hM
    obtain ⟨N, hN, -, w, hw, he, hc⟩ := exists_corolla hd hQ G H.right hm (turnOn (G₀.colour e, true))
    have hNG : N.1.toGraphData.AgreeOutside G.1.toGraphData (h '' Q) := ⟨hN.2, hN.1⟩
    refine (hE.coev N G (agreeOffSubdisc hd hQ hNG) ⟨w, m, hw, he, hc⟩ (fun v hv => ?_) ?_).symm.trans
      (eq_of_isCorolla hE hd hQ (AgreeOutside.trans hNG ha) ⟨w, m, hw, he, hc⟩ hM)
    · obtain ⟨v₀, hv₀, -⟩ := H.agreeOutside.2.2 v fun hn => hn hv
      exact disjoint_left.1 hdis ⟨v₀, hv₀⟩ hv
    · have hseg : (⋃ x ∈ [z, y], segment ℝ m x) = segment ℝ y m ∪ segment ℝ m z := by
        ext x
        simp [segment_symm ℝ y m, or_comm]
      refine Eq.trans ?_ (support_inter_of_isStar hQ hw (by simp)).symm
      refine Eq.trans (subset_antisymm (fun x hx => hsub ⟨H.symm.support_subset hd hQ hx, hx.2⟩)
        ?_) (congrArg (h '' ·) hseg.symm)
      rintro _ ⟨x, hx, rfl⟩
      have hxQ : x ∈ Q := union_subset (segment_symm ℝ m y ▸ hQ.segment_subset hm hy)
        (hQ.segment_subset hm hz) hx
      refine ⟨H.support_subset hd hQ ⟨?_, mem_image_of_mem h hxQ⟩, mem_image_of_mem h hxQ⟩
      rcases hx with hx | hx <;> obtain ⟨t, ht, rfl⟩ := mem_segment_iff_exists.1 hx
      · exact (hon t ht).1 ▸ edge_mem_support _ _ (hφI ht)
      · exact (hon t ht).2 ▸ edge_mem_support _ _ (hχI ht)
  | @rotate Q a L c hv ih =>
    intro hQ p V G M H ha hM
    obtain ⟨v₀, m, hs, -⟩ := id hM
    have hr : L ++ [a] ~r a :: L := List.isRotated_append
    obtain ⟨N, hN, -, w, hw, he, hc⟩ := exists_corolla hd hQ G (H.right.of_isRotated hr) hs.1 c
    exact (ih hQ G N ⟨H.agreeInside, H.left.of_isRotated hr, H.right.of_isRotated hr⟩ hN
      ⟨w, m, hw, he, hc⟩).trans (hE.turn N M c
        (agreeOffSubdisc hd hQ (AgreeOutside.trans ⟨hN.2, hN.1⟩ ha)) ⟨w, m, hw, he, hc⟩
        (IsCorolla.congr hM (by simp) (by simp) (by simp)))
  | @cut Q n b A X B L₁ L₂ c₁ c₂ h₁ h₂ hn hX hUW hord hex hv₁ hv₂ ih₁ ih₂ =>
    intro hQ p V G M H ha hM
    subst h₁ h₂
    have hc : IsCutLegs Q n b A X B := ⟨hn, hX, hUW, hord, hex⟩
    have hQ₁ := hQ.inter_lowerSide n b
    have hQ₂ := hQ.inter_upperSide n b
    have S₁ := H.of_subset hd hQ hQ₁.isClosed inter_subset_left (hasLegs_of_hasValue G₀ hd hv₁ hQ₁)
    have S₂ := H.of_subset hd hQ hQ₂.isClosed inter_subset_left (hasLegs_of_hasValue G₀ hd hv₂ hQ₂)
    by_cases hl : ∃ m ∈ interior Q, (conj n * m).re = b
    · obtain ⟨m, hm, hmb⟩ := id hl
      obtain ⟨z₁, hz₁⟩ := nonempty_interior_inter_lowerSide hn hm hmb
      obtain ⟨z₂, hz₂⟩ := nonempty_interior_inter_upperSide hn hm hmb
      have hd₁ : Disjoint (interior (Q ∩ lowerSide n b)) (Q ∩ upperSide n b) :=
        disjoint_left.2 fun z hz hz' => by
          rw [interior_inter, interior_lowerSide hn] at hz
          exact (show (conj n * z).re < b from hz.2).not_ge hz'.2
      have hd₂ : Disjoint (interior (Q ∩ upperSide n b)) (Q ∩ lowerSide n b) :=
        disjoint_left.2 fun z hz hz' => by
          rw [interior_inter, interior_upperSide hn] at hz
          exact (show b < (conj n * z).re from hz.2).not_ge hz'.2
      have hm : ∀ {G G' : ColouredGraph C σ univ} {T : Set ℂ},
          G.toGraphData.AgreeOutside G'.toGraphData (h '' (Q ∩ T)) →
            G.toGraphData.AgreeOutside G'.toGraphData (h '' Q) := fun ha =>
        AgreeOutside.of_support ha (inter_subset_right.trans (image_mono inter_subset_left))
          (inter_subset_right.trans (image_mono inter_subset_left))
      -- one vertex for each side, one side after the other
      obtain ⟨N₁, hN₁, HN₁, w₁, hw₁, he₁, hc₁⟩ := exists_corolla hd hQ₁ G S₁.right hz₁ c₁
      have T₂ := samePart_of_agreeOutside N₁.1 hd hQ₁ hQ₂ hN₁ S₁.right HN₁ hd₁ hd₂ S₂.right
      obtain ⟨N₂, hN₂, HN₂, w₂, hw₂, he₂, hc₂⟩ := exists_corolla hd hQ₂ N₁ T₂.right hz₂ c₂
      have T₁ := samePart_of_agreeOutside N₂.1 hd hQ₂ hQ₁ hN₂ T₂.right HN₂ hd₂ hd₁ HN₁
      have hpair : N₂.1.IsPair h Q n b (A.map Leg.point) (X.map Leg.point) (B.map Leg.point)
          (c₁ ≫ castLine (show _ = A.map Leg.colour ++ X.map Leg.colour by simp))
          (c₂ ≫ castLine (show _ = oppositeLine (X.map Leg.colour) ++ B.map Leg.colour by
            simp [Function.comp_def])) := by
        refine ⟨IsCorolla.congr (T₁.isCorolla hd hQ₁ ⟨w₁, z₁, hw₁, he₁, hc₁⟩) (by simp) (by simp)
          rfl, IsCorolla.congr ⟨w₂, z₂, hw₂, he₂, hc₂⟩ (by simp [Function.comp_def])
            (by simp [Function.comp_def]) rfl, ?_,
          List.forall_mem_map.2 fun x hx => (hX x hx).1, List.pairwise_map.2 hord⟩
        rw [← List.map_append]
        exact List.forall_mem_map.2 hUW
      -- one edge for the edges across the cut
      obtain ⟨N, z, hN, hN'⟩ := exists_pair hd hQ G H.right hc hl (lineObj (X.map Leg.colour), true)
        (joinLast (A.map Leg.colour) (X.map Leg.colour) (c₁ ≫ castLine (by simp)))
        (joinFirst (X.map Leg.colour) (B.map Leg.colour)
          (c₂ ≫ castLine (by simp [Function.comp_def])))
      calc E G = E N₁ := ih₁ hQ₁ G N₁ S₁ hN₁ ⟨w₁, z₁, hw₁, he₁, hc₁⟩
        _ = E N₂ := ih₂ hQ₂ N₁ N₂ (S₂.trans T₂) hN₂ ⟨w₂, z₂, hw₂, he₂, hc₂⟩
        _ = E N := hE.parallel N₂ N _ _ (agreeOffSubdisc hd hQ (AgreeOutside.trans
            (AgreeOutside.trans (hm ⟨hN₂.2, hN₂.1⟩) (hm ⟨hN₁.2, hN₁.1⟩)) hN)) hpair hN'
        _ = E M := eq_of_isPair hE hd hQ (AgreeOutside.trans ⟨hN.2, hN.1⟩ ha) hN'
            (IsCorolla.congr hM (by simp) (by simp) (by simp))
    · -- the line misses the interior
      obtain ⟨m, hm, -⟩ := id hex
      obtain rfl : X = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => hl ⟨_, hX x hx⟩
      have hcont : ContinuousOn (fun z : ℂ => (conj n * z).re) (interior Q) :=
        (Complex.continuous_re.comp (continuous_const.mul continuous_id)).continuousOn
      have side : (∀ z ∈ interior Q, (conj n * z).re < b) ∨
          ∀ z ∈ interior Q, b < (conj n * z).re := by
        by_contra hcon
        push Not at hcon
        obtain ⟨⟨x, hx, hxb⟩, y, hy, hyb⟩ := hcon
        exact hl (hQ.convex.interior.isPreconnected.intermediate_value hy hx hcont ⟨hyb, hxb⟩)
      rcases side with hlt | hgt
      · have hsame : Q ∩ {z | (conj n * z).re ≤ b} = Q :=
          inter_eq_left.2 (subset_lowerSide_of_interior hQ ⟨m, hm⟩ hlt)
        obtain ⟨rfl, hc₂⟩ := Sigma.mk.inj_iff.1 (eq_of_interior_eq_empty
          (eq_empty_of_forall_notMem fun z hz => by
            rw [interior_inter] at hz
            exact (hlt z hz.1).not_ge
              (show b ≤ (conj n * z).re from interior_subset (s := upperSide n b) hz.2)) hv₂)
        obtain rfl := eq_of_heq hc₂
        have ih := ih₁ hQ₁ G M S₁
        rw [hsame] at ih
        refine ih ha (IsCorolla.congr hM rfl rfl ?_)
        have e : glueLines (A.map Leg.colour) (List.map Leg.colour ([] : List (Leg C)))
            (List.map Leg.colour ([] : List (Leg C))) (c₁ ≫ castLine (by simp))
            (𝟙 (𝟙_ C) ≫ castLine (L := []) (L' := []) rfl) =
              c₁ ≫ castLine (by simp) :=
          (congrArg (glueLines (A.map Leg.colour) [] [] (c₁ ≫ castLine (by simp)))
            (Category.comp_id (𝟙 (𝟙_ C)))).trans (glueLines_unit_right _ _)
        erw [e]
        simp
      · have hsame : Q ∩ {z | b ≤ (conj n * z).re} = Q := by
          refine inter_eq_left.2 (show Q ⊆ upperSide n b from ?_)
          rw [upperSide_eq_lowerSide]
          exact subset_lowerSide_of_interior hQ ⟨m, hm⟩ fun z hz => by
            rw [conj_neg_mul, Complex.neg_re]
            exact neg_lt_neg (hgt z hz)
        obtain ⟨hA, hc₁⟩ := Sigma.mk.inj_iff.1 (eq_of_interior_eq_empty
          (eq_empty_of_forall_notMem fun z hz => by
            rw [interior_inter] at hz
            exact (hgt z hz.1).not_ge
              (show (conj n * z).re ≤ b from interior_subset (s := lowerSide n b) hz.2)) hv₁)
        rw [List.append_nil] at hA
        subst hA
        obtain rfl := eq_of_heq hc₁
        have ih := ih₂ hQ₂ G M S₂
        rw [hsame] at ih
        refine ih ha (IsCorolla.congr hM rfl rfl ?_)
        have e : glueLines (List.map Leg.colour ([] : List (Leg C)))
            (List.map Leg.colour ([] : List (Leg C))) (B.map Leg.colour)
            (𝟙 (𝟙_ C) ≫ castLine (L := []) (L' := []) rfl)
              (c₂ ≫ castLine (by simp)) = c₂ ≫ castLine (by simp) :=
          (congrArg (fun f => glueLines [] [] (B.map Leg.colour) f (c₂ ≫ castLine (by simp)))
            (Category.comp_id (𝟙 (𝟙_ C)))).trans (glueLines_unit_left _ _)
        erw [e]
        simp

omit [T2Space S] [PivotalCategoryB C] in
/-- A graph has the same part as itself. -/
theorem SamePart.refl {G : ColouredGraph C σ U} (H : HasLegs G.toGraphData h Q L) :
    SamePart G G h Q L := by
  have key : ∀ K : Set S, G.toGraphData.OccursOutside G.toGraphData K := fun K =>
    ⟨fun e a ha b hb _ _ => ⟨e, id, rfl, strictMonoOn_id, continuousOn_id,
      fun _ ht => Icc_subset_Icc ha.1 hb.2 ht, fun _ _ => rfl⟩,
    fun v _ => ⟨v, rfl, rfl, Category.comp_id _, fun i a ha => ⟨a, ha, 1, ⟨one_pos, le_rfl⟩, id, rfl,
      strictMonoOn_id, continuousOn_id, fun _ ht => ht, fun _ _ => rfl⟩⟩⟩
  exact ⟨⟨key _, key _⟩, H, H⟩

/-- **A value by cuts is the value of every evaluation.** -/
theorem _root_.BordismPresentation.StringNet.IsEvaluation.eq_of_hasValue (hE : IsEvaluation σ h E)
    (hd : IsEmbeddedDisc σ univ h) (G : GraphOn σ h (L.map Leg.point) (L.map Leg.colour))
    {c : 𝟙_ C ⟶ legsObj L} (hv : HasValue G.1.toGraphData h unitSquare L c) : E G = c := by
  have H := (hasLegs_iff G.1).1 G.2
  obtain ⟨M, hM, -, v, hs, he, hc⟩ := exists_corolla hd isPiece_unitSquare G H
    squareCentre_mem_interior c
  exact (eq_of_samePart hE hd hv isPiece_unitSquare G M (SamePart.refl H) hM
    ⟨v, _, hs, he, hc⟩).trans (hE.vertex M c ⟨v, _, hs, he, hc⟩)

/-- **There is at most one evaluation.** -/
theorem _root_.BordismPresentation.StringNet.IsEvaluation.eq
    {E' : ∀ {p : List ℂ} {V : List (C × Bool)}, GraphOn σ h p V → (𝟙_ C ⟶ lineObj V)}
    (hE : IsEvaluation σ h E) (hE' : IsEvaluation σ h E') (hd : IsEmbeddedDisc σ univ h)
    (G : GraphOn σ h p V) : E G = E' G := by
  obtain ⟨L, rfl, rfl, H⟩ := exists_hasLegs G.1 G.2
  obtain ⟨L', c, hv⟩ := exists_hasValue G.1 hd isPiece_unitSquare
    (isTransverse_of_hasLegs G.1 hd isPiece_unitSquare ⟨_, squareCentre_mem_interior⟩ H)
  obtain ⟨c', ht⟩ := exists_turned ((hasLegs_of_hasValue G.1 hd hv isPiece_unitSquare).isRotated G.1
    ⟨_, squareCentre_mem_interior⟩ H) c
  have hv' := ht.hasValue hv
  exact (hE.eq_of_hasValue hd G hv').trans (hE'.eq_of_hasValue hd G hv').symm

/-- **A value by cuts is the value that the evaluation assigns.** -/
theorem _root_.BordismPresentation.StringNet.HasValue.hasEvaluation {G : ColouredGraph C σ U}
    {c : 𝟙_ C ⟶ legsObj L} (hv : HasValue G.toGraphData h unitSquare L c)
    (hd : IsEmbeddedDisc σ univ h) : G.HasEvaluation h (L.map Leg.point) c :=
  ⟨(hasLegs_iff (G.ofSubset (subset_univ U))).2
    (hasLegs_of_hasValue (G.ofSubset (subset_univ U)) hd hv isPiece_unitSquare),
    fun _ hE => hE.eq_of_hasValue hd _ hv⟩

end BordismPresentation.StringNets
