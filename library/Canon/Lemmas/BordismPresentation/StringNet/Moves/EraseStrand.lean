import Canon.Lemmas.BordismPresentation.StringNet.Moves.CutStrand
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.StraightPoint

/-!
# An edge of a cuttable colour is left out

When the coevaluation of the colour of an edge is the composite of two values with one leg each and
every inner part of the edge lies on a straight stretch, the edge can be left out: the colours of
its ends are followed by the closing of the leg.  The strand is cut in the middle and the two
short legs are drawn back.

## Main results

* `BordismPresentation.StringNets.netClass_eq_eraseStrand`: the equation of classes.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u

section Finish

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {n : ℕ}
  (col : Fin n → C) (e : Fin n)

/-- Closing the end at the finish is the same before and after a subdivision. -/
theorem dropEnds_map_subdivHalf
    (δ : ∀ a : Fin n × Bool, _root_.StringNet.signed a.2 (col a.1) ⟶ 𝟙_ C)
    (L : List (Fin n × Bool)) :
    keptLine (fun a : Fin (n + 1) × Bool => (col (subdivEdge e a.1), a.2))
        (fun a => decide (a = (Fin.last n, false))) (L.map (subdivHalf e)) =
      keptLine (fun a => (col a.1, a.2)) (fun a => decide (a = (e, false))) L ∧
    HEq (dropEnds (fun a : Fin (n + 1) × Bool => (col (subdivEdge e a.1), a.2))
        (fun a => decide (a = (Fin.last n, false))) (fun a => δ (subdivEdge e a.1, a.2))
        (L.map (subdivHalf e)))
      (dropEnds (fun a => (col a.1, a.2)) (fun a => decide (a = (e, false))) δ L) := by
  have hg : ∀ a : Fin n × Bool, (col (subdivEdge e (subdivHalf e a).1), (subdivHalf e a).2) =
      (col a.1, a.2) := fun a => by rw [subdivEdge_subdivHalf, subdivHalf_snd]
  have hp : ∀ a : Fin n × Bool,
      decide (subdivHalf e a = (Fin.last n, false)) = decide (a = (e, false)) := fun a => by
    rw [decide_eq_decide, show (Fin.last n, false) = subdivHalf e (e, false) by simp [subdivHalf]]
    exact subdivHalf_injective.eq_iff
  refine ⟨?_, dropEnds_map_heq (fun a : Fin (n + 1) × Bool => (col (subdivEdge e a.1), a.2))
    (fun a => decide (a = (Fin.last n, false))) (fun a => δ (subdivEdge e a.1, a.2)) (subdivHalf e)
    (fun a => (col a.1, a.2)) (fun a => decide (a = (e, false))) δ L
    fun a _ => ⟨hg a, hp a, fun _ =>
    congr_arg_heq δ (Prod.ext (subdivEdge_subdivHalf e a) (subdivHalf_snd e a))⟩⟩
  rw [keptLine_eq, keptLine_eq, List.filter_map, List.map_map]
  exact (List.map_congr_left fun a _ => hg a).trans
    (congrArg (List.map _) (List.filter_congr fun a _ => congrArg (! ·) (hp a)))

end Finish

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S}

omit [Preadditive C] [PivotalCategoryB C] [T2Space S] in
/-- An equal edge left out with the same colours gives the same graph. -/
theorem eraseEdgeGraph_congr (G : ColouredGraph C σ U) {e₀ e₁ : Fin G.numEdges} (h : e₀ = e₁)
    {c : ∀ v, 𝟙_ C ⟶ lineObj (otherEnds G.toGraphData e₀ v)}
    {c' : ∀ v, 𝟙_ C ⟶ lineObj (otherEnds G.toGraphData e₁ v)} (hc : ∀ v, HEq (c v) (c' v)) :
    eraseEdgeGraph G e₀ c = eraseEdgeGraph G e₁ c' := by
  subst h
  obtain rfl : c = c' := funext fun v => eq_of_heq (hc v)
  rfl

/-- **An edge of a cuttable colour is left out.** -/
theorem netClass_eq_eraseStrand (G : ColouredGraph C σ U) (e : Fin G.numEdges)
    (hlong : ∀ a b : ℝ, 0 < a → a < b → b < 1 → ∃ (h : ℂ → S) (a' b' : ℝ),
      IsEmbeddedDisc σ U h ∧ IsStraightStretch G.toGraphData h e a' b' ∧ a' < a ∧ b < b')
    {κt : 𝟙_ C ⟶ lineObj [(G.colour e, true)]} {κf : 𝟙_ C ⟶ lineObj [(G.colour e, false)]}
    (hκ : glueLines [(G.colour e, true)] [] [(G.colour e, false)] κt κf =
      turnOn (G.colour e, true))
    (δ : ∀ a : Fin G.numEdges × Bool, _root_.StringNet.signed a.2 (G.colour a.1) ⟶ 𝟙_ C)
    (hδt : (ρ_ _).hom ≫ δ (e, true) = dropLetter (G.colour e, true) κf)
    (hδf : (ρ_ _).hom ≫ δ (e, false) = dropLetter (G.colour e, false) κt)
    (c : ∀ v, 𝟙_ C ⟶ lineObj (otherEnds G.toGraphData e v))
    (hc : ∀ v, HEq (c v) (G.vertexColour v ≫
      dropEnds (fun a => (G.colour a.1, a.2)) (fun a => decide (a.1 = e)) δ (G.halfEdges v))) :
    netClass k σ (Finsupp.single G 1) = netClass k σ (Finsupp.single (eraseEdgeGraph G e c) 1) := by
  classical
  let gG : Fin G.numEdges × Bool → C × Bool := fun a => (G.colour a.1, a.2)
  -- the end at the start and the first new vertex
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ((G.mem_halfEdges (G.source e) (e, true)).2 rfl)
  obtain ⟨T₁, q₁, φ₁, Ha, -⟩ := exists_isEndLeg G hi self_mem_nhdsWithin
  obtain ⟨g₁, a₁, b₁, hg₁, H₁, ha₁, ha₁'⟩ := hlong Ha.time ((Ha.time + 1) / 2) Ha.time_mem.1
    (by linarith [Ha.time_mem.2]) (by linarith [Ha.time_mem.2])
  have hab₁ : Ha.time ∈ Ioo a₁ b₁ := ⟨ha₁, by linarith [Ha.time_mem.2]⟩
  let col₁ : Fin (G.numEdges + 1) → C := fun j => G.colour (subdivEdge e j)
  let c₁ : ∀ v, 𝟙_ C ⟶ lineObj ((subdivHalves e G.halfEdges v).map fun a => (col₁ a.1, a.2)) :=
    fun _ => 0
  let G₁ := subdivide G hg₁ H₁ hab₁ col₁ c₁
  let l₁ : Fin (G.numEdges + 1) := Fin.last G.numEdges
  -- the end at the finish and the second new vertex
  have hmem : (l₁, false) ∈ G₁.halfEdges (G.target e).castSucc := by
    refine (G₁.mem_halfEdges _ _).2 ?_
    show (subdivData G.toGraphData e Ha.time col₁ c₁).target (Fin.last G.numEdges) = _
    simp [subdivData]
  obtain ⟨i₂, hi₂⟩ := List.mem_iff_getElem?.1 hmem
  obtain ⟨T₂, q₂, φ₂, Hb, -⟩ := exists_isEndLeg G₁ hi₂ self_mem_nhdsWithin
  have ha := Ha.time_mem
  have hτ := Hb.time_mem
  obtain ⟨h, a₀, b₀, hd, Hh, hlo, hhi⟩ := hlong Ha.time (Ha.time + (1 - Ha.time) * Hb.time)
    ha.1 (by nlinarith [ha.2, hτ.1]) (by nlinarith [ha.2, hτ.2])
  have hL := sub_pos.2 Hh.lt
  have hd1 : 0 < 1 - Ha.time := sub_pos.2 ha.2
  -- the second stretch
  obtain ⟨g₂, a₂, b₂, hg₂, H₂, hab₂⟩ := exists_isStraightStretch G₁ hd (e := l₁) hτ
    (p := ⟨1 / 2, (Ha.time - a₀) / (b₀ - a₀)⟩) (q := ⟨0, (1 - Ha.time) / (b₀ - a₀)⟩)
    (fun h0 => by
      have h1 : (1 - Ha.time) / (b₀ - a₀) = 0 := congrArg Complex.im h0
      exact (div_pos hd1 hL).ne' h1)
    (δ := min Hb.time ((b₀ - (Ha.time + (1 - Ha.time) * Hb.time)) / (1 - Ha.time)))
    (lt_min hτ.1 (div_pos (by linarith) hd1))
    (fun t ht => by
      obtain ⟨ht1, ht2⟩ := abs_le.1 ht
      have hm₁ := min_le_left Hb.time ((b₀ - (Ha.time + (1 - Ha.time) * Hb.time)) / (1 - Ha.time))
      have hm₂ := min_le_right Hb.time ((b₀ - (Ha.time + (1 - Ha.time) * Hb.time)) / (1 - Ha.time))
      have ht0 : 0 ≤ t := by linarith
      have hb' : (1 - Ha.time) * (t - Hb.time) ≤ b₀ - (Ha.time + (1 - Ha.time) * Hb.time) := by
        have h2 := mul_le_mul_of_nonneg_left (ht2.trans hm₂) hd1.le
        rwa [mul_div_cancel₀ _ hd1.ne'] at h2
      refine (subdivData_edge_last G.toGraphData e Ha.time col₁ c₁ t).trans ?_
      have hs : (Ha.time + (1 - Ha.time) * t - a₀) / (b₀ - a₀) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by nlinarith) hL.le, (div_le_one hL).2 (by nlinarith)⟩
      rw [show Ha.time + (1 - Ha.time) * t =
          a₀ + (b₀ - a₀) * ((Ha.time + (1 - Ha.time) * t - a₀) / (b₀ - a₀)) by field_simp; ring,
        Hh.line _ hs]
      congr 1
      apply Complex.ext <;> simp
      field_simp
      ring)
    (by
      have h0 := div_pos (sub_pos.2 hlo) hL
      have h1 := mul_pos hτ.1 (div_pos hd1 hL)
      have h2 : (Ha.time - a₀) / (b₀ - a₀) + Hb.time * ((1 - Ha.time) / (b₀ - a₀)) < 1 :=
        calc _ = (Ha.time - a₀ + Hb.time * (1 - Ha.time)) / (b₀ - a₀) := by ring
          _ < 1 := (div_lt_one hL).2 (by linarith)
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith)
  let col₂ : Fin (G.numEdges + 1 + 1) → C := fun j => col₁ (subdivEdge (Fin.last G.numEdges) j)
  let c₂ : ∀ v, 𝟙_ C ⟶ lineObj ((subdivHalves (Fin.last G.numEdges) G₁.halfEdges v).map
      fun a : Fin (G.numEdges + 1 + 1) × Bool => (col₂ a.1, a.2)) :=
    fun _ => 0
  let G₂ := subdivide G₁ hg₂ H₂ hab₂ col₂ c₂
  let mid : Fin G₂.numEdges := middlePiece
  -- the colours of the cut graph
  have hfil : ∀ v : Fin G.numVertices,
      ((G.halfEdges v).map (subdivHalf e)).filter
        (fun a => decide (a ≠ (Fin.last G.numEdges, true))) =
      (G.halfEdges v).map (subdivHalf e) := fun v =>
    List.filter_eq_self.2 fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
      obtain ⟨j, d⟩ := x
      rcases eq_or_ne j e with rfl | hne <;> cases d <;>
        simp [subdivHalf, (Fin.castSucc_lt_last j).ne, *]
  have hgmap : ∀ L : List (Fin G.numEdges × Bool),
      (L.map (subdivHalf e)).map (fun a => (col₁ a.1, a.2)) = L.map gG := fun L => by
    rw [List.map_map]
    refine List.map_congr_left fun a _ => ?_
    simp [col₁, gG, subdivEdge_subdivHalf, subdivHalf_snd]
  have hBends : ∀ w : Fin (G.numVertices + 1), otherEnds G₂.toGraphData mid w.castSucc =
      (List.filter (fun a : Fin (G.numEdges + 1) × Bool => decide (a ≠ (l₁, !false)))
        (G₁.halfEdges w)).map fun a : Fin (G.numEdges + 1) × Bool => (col₁ a.1, a.2) :=
    otherEnds_subdivData G₁.toGraphData l₁ Hb.time (!false) col₂ (fun _ => rfl) c₂
  have hBv : ∀ v : Fin G.numVertices,
      otherEnds G₂.toGraphData mid v.castSucc.castSucc = G.ends v := fun v => by
    refine (hBends v.castSucc).trans ?_
    erw [subdivData_halfEdges_castSucc, hfil v, hgmap]
  have hBa : otherEnds G₂.toGraphData mid (Fin.last G.numVertices).castSucc =
      [(G.colour e, false)] := by
    refine (hBends (Fin.last G.numVertices)).trans ?_
    erw [subdivData_halfEdges_last]
    simp [col₁, l₁, List.filter, (Fin.castSucc_lt_last e).ne]
  have hBb : otherEnds G₂.toGraphData mid (Fin.last (G.numVertices + 1)) =
      [(G.colour e, true)] := by
    unfold otherEnds
    erw [subdivData_halfEdges_last, otherHalves_middlePiece_last]
    show [(col₁ (subdivEdge (Fin.last G.numEdges) (Fin.last (G.numEdges + 1))), true)] = _
    simp [col₁]
  let cB : ∀ v : Fin G₂.numVertices, 𝟙_ C ⟶ lineObj (otherEnds G₂.toGraphData mid v) :=
    Fin.lastCases (κt ≫ castLine hBb.symm) (Fin.lastCases (κf ≫ castLine hBa.symm)
      fun v => G.vertexColour v ≫ castLine (hBv v).symm)
  have hcBv : ∀ v, HEq (cB v.castSucc.castSucc) (G.vertexColour v) := fun v => by
    simp only [cB]
    erw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
    exact comp_eqToHom_heq _ _
  have hcBa : HEq (cB (Fin.last G.numVertices).castSucc) κf := by
    simp only [cB]
    erw [Fin.lastCases_castSucc, Fin.lastCases_last]
    exact comp_eqToHom_heq _ _
  have hcBb : HEq (cB (Fin.last (G.numVertices + 1))) κt := by
    simp only [cB]
    erw [Fin.lastCases_last]
    exact comp_eqToHom_heq _ _
  -- the colours of the graph with one loose end
  let pf : Fin G.numEdges × Bool → Bool := fun a => decide (a = (e, false))
  have hfar : (subdivHalf e (e, !true)).1 = Fin.last G.numEdges := by simp [subdivHalf]
  have hAv : ∀ v : Fin G.numVertices,
      otherEnds G₁.toGraphData l₁ v.castSucc = keptLine gG pf (G.halfEdges v) := fun v => by
    show otherEnds G₁.toGraphData (Fin.last G.numEdges) v.castSucc = _
    rw [← hfar]
    refine (otherEnds_subdivData G.toGraphData e Ha.time (!true) col₁ (fun _ => rfl) c₁ v).trans ?_
    rw [keptLine_eq]
    refine congrArg (List.map _) (List.filter_congr fun a _ => ?_)
    simp [pf]
  have hAa : otherEnds G₁.toGraphData l₁ (Fin.last G.numVertices) = [(G.colour e, false)] := by
    unfold otherEnds
    erw [subdivData_halfEdges_last]
    show ([(e.castSucc, false), (Fin.last G.numEdges, true)].filter
      fun a => decide (a.1 ≠ Fin.last G.numEdges)).map (fun a => (col₁ a.1, a.2)) = _
    simp [col₁, (Fin.castSucc_lt_last e).ne]
  let cA : ∀ v : Fin G₁.numVertices, 𝟙_ C ⟶ lineObj (otherEnds G₁.toGraphData l₁ v) :=
    Fin.lastCases (κf ≫ castLine hAa.symm) fun v =>
      (G.vertexColour v ≫ dropEnds gG pf δ (G.halfEdges v)) ≫ castLine (hAv v).symm
  have hcAv : ∀ v, HEq (cA v.castSucc) (G.vertexColour v ≫ dropEnds gG pf δ (G.halfEdges v)) :=
    fun v => by
      simp only [cA]
      erw [Fin.lastCases_castSucc]
      exact comp_eqToHom_heq _ _
  have hcAa : HEq (cA (Fin.last G.numVertices)) κf := by
    simp only [cA]
    erw [Fin.lastCases_last]
    exact comp_eqToHom_heq _ _
  -- the first step
  have s₀ : netClass k σ (Finsupp.single G 1) = netClass k σ
      (Finsupp.single (eraseEdgeGraph G₂ mid cB) 1) :=
    netClass_eq_cutStrand hd Hh hg₁ H₁ hab₁ col₁ (fun _ => rfl) c₁ hg₂ H₂ hab₂ col₂
      (fun _ => rfl) c₂ cB hlo hhi hcBv hcBa hcBb hκ
  -- the leg at the finish
  let δ₁ : ∀ x : Fin (G.numEdges + 1) × Bool, _root_.StringNet.signed x.2 (col₁ x.1) ⟶ 𝟙_ C :=
    fun x => δ (subdivEdge e x.1, x.2)
  have hδκ : ∀ (e' : Fin G.numEdges) (κ' : 𝟙_ C ⟶ lineObj [opposite (G.colour e', false)]),
      e' = e → HEq κ' κt → (ρ_ _).hom ≫ δ (e', false) = dropLetter (G.colour e', false) κ' := by
    intro e' κ' he hκ'
    subst he
    obtain rfl := eq_of_heq hκ'
    exact hδf
  have hl₁ : subdivEdge e l₁ = e := subdivEdge_last e
  let κ₁ : 𝟙_ C ⟶ lineObj [opposite (G₁.colour l₁, false)] :=
    κt ≫ castLine (show [(G.colour e, true)] = [opposite (G₁.colour l₁, false)] from
      (congrArg (fun z => [(G.colour z, true)]) hl₁).symm)
  have hlist : ∀ v : Fin G.numVertices,
      List.filter (fun a : Fin (G.numEdges + 1) × Bool => decide (a ≠ (l₁, !false)))
          (G₁.halfEdges v.castSucc) =
        (G.halfEdges v).map (subdivHalf e) := fun v => by
    erw [subdivData_halfEdges_castSucc]
    exact hfil v
  have hend₁ : G.ends (G.target e) =
      (List.filter (fun a : Fin (G.numEdges + 1) × Bool => decide (a ≠ (l₁, !false)))
          (G₁.halfEdges (G.target e).castSucc)).map
        fun a : Fin (G.numEdges + 1) × Bool => (col₁ a.1, a.2) := by
    rw [hlist, hgmap]
  have s₁ : netClass k σ (Finsupp.single (eraseEdgeGraph G₂ mid cB) 1) = netClass k σ
      (Finsupp.single (eraseEdgeGraph G₁ l₁ cA) 1) := by
    refine Hb.netClass_eraseEdgeGraph hg₂ H₂ hab₂ col₂ (fun _ => rfl) c₂ cB cA (fun w hw => ?_)
      κ₁ (hcBb.trans (comp_eqToHom_heq _ _).symm) δ₁
      (hδκ _ κ₁ hl₁ (comp_eqToHom_heq _ _))
      (G.vertexColour (G.target e) ≫ castLine hend₁)
      ((hcBv _).trans (comp_eqToHom_heq _ _).symm) ?_
    · induction w using Fin.lastCases with
      | last => exact hcBa.trans hcAa.symm
      | cast v =>
        refine (hcBv v).trans ((hcAv v).trans ?_).symm
        have hnone : ∀ a ∈ G.halfEdges v, pf a = false := fun a ha => by
          simp only [pf, decide_eq_false_iff_not]
          rintro rfl
          exact hw (congrArg Fin.castSucc ((G.mem_halfEdges v _).1 ha).symm)
        rw [dropEnds_none gG pf δ _ hnone (by
          rw [keptLine_eq, List.filter_eq_self.2 fun a ha => by simp [hnone a ha]])]
        exact comp_eqToHom_heq _ _
    · refine (hcAv _).trans ?_
      refine comp_heq_comp rfl (congrArg lineObj hend₁) ?_ (comp_eqToHom_heq _ _).symm ?_
      · exact congrArg lineObj ((dropEnds_map_subdivHalf G.colour e δ _).1.symm.trans
          (congrArg (keptLine _ _) (hlist (G.target e)).symm))
      · exact ((congr_arg_heq _ (hlist (G.target e))).trans
          (dropEnds_map_subdivHalf G.colour e δ _).2).symm
  -- the leg at the start
  have hAends : ∀ v : Fin G.numVertices, keptLine gG pf (G.halfEdges v) =
      ((G.halfEdges v).filter fun a => decide (a ≠ (e, !true))).map gG := fun v => by
    rw [keptLine_eq]
    refine congrArg (List.map _) (List.filter_congr fun a _ => ?_)
    simp [pf]
  let cA' : ∀ v : Fin G₁.numVertices,
      𝟙_ C ⟶ lineObj (otherEnds G₁.toGraphData (subdivHalf e (e, !true)).1 v) :=
    fun v => cA v ≫ castLine (congrArg (otherEnds G₁.toGraphData · v) hfar.symm)
  have hA' : ∀ v, HEq (cA' v) (cA v) := fun v => comp_eqToHom_heq _ _
  have s₂ : netClass k σ (Finsupp.single (eraseEdgeGraph G₁ (subdivHalf e (e, !true)).1 cA') 1) =
      netClass k σ (Finsupp.single (eraseEdgeGraph G e c) 1) := by
    refine Ha.netClass_eraseEdgeGraph hg₁ H₁ hab₁ col₁ (fun _ => rfl) c₁ cA' c (fun w hw => ?_)
      κf ((hA' _).trans hcAa) δ hδt
      ((G.vertexColour (G.source e) ≫ dropEnds gG pf δ _) ≫ castLine (hAends _))
      (((hA' _).trans (hcAv _)).trans (comp_eqToHom_heq _ _).symm) ?_
    · refine ((hA' _).trans (hcAv w)).trans
        ((hc w).trans (comp_heq_comp rfl rfl ?_ HEq.rfl ?_)).symm
      · refine congrArg lineObj ?_
        rw [keptLine_eq, keptLine_eq]
        refine congrArg (List.map _) (List.filter_congr fun a ha => ?_)
        obtain ⟨j, d⟩ := a
        have : (j, d) ≠ (e, true) := fun h' => hw (by
          rw [h'] at ha; exact ((G.mem_halfEdges w _).1 ha).symm)
        cases d <;> simp_all [pf]
      · have := dropEnds_map_heq gG (fun a => decide (a.1 = e)) δ id gG pf δ (G.halfEdges w)
          fun a ha => ⟨rfl, ?_, fun _ => HEq.rfl⟩
        · rwa [List.map_id] at this
        obtain ⟨j, d⟩ := a
        have : (j, d) ≠ (e, true) := fun h' => hw (by
          rw [h'] at ha; exact ((G.mem_halfEdges w _).1 ha).symm)
        cases d <;> simp_all [pf]
    · refine (hc _).trans ?_
      let L := G.halfEdges (G.source e)
      let r : Fin G.numEdges × Bool → Bool := fun a => decide (a = (e, true))
      have hL : (L.filter fun a => !pf a) = L.filter fun a => decide (a ≠ (e, !true)) :=
        List.filter_congr fun a _ => by simp [pf]
      have e₁ : keptLine gG pf L = (L.filter fun a => !pf a).map gG := keptLine_eq gG pf L
      have e₂ : keptLine gG r (L.filter fun a => !pf a) = keptLine gG (fun a => pf a || r a) L := by
        simp [keptLine_eq, List.filter_filter, Bool.and_comm]
      have hor : (fun a : Fin G.numEdges × Bool => decide (a.1 = e)) = fun a => pf a || r a := by
        funext a
        obtain ⟨j, d⟩ := a
        cases d <;> simp [pf, r]
      refine HEq.trans (b := G.vertexColour (G.source e) ≫
        (dropEnds gG pf δ L ≫ castLine e₁ ≫ dropEnds gG r δ (L.filter fun a => !pf a) ≫
          castLine e₂)) ?_ ?_
      · rw [dropEnds_dropEnds gG δ pf r L e₁ e₂]
        exact comp_heq_comp rfl rfl (congrArg (fun p => lineObj (keptLine gG p L)) hor) HEq.rfl
          (congr_arg_heq (fun p => dropEnds gG p δ L) hor)
      · have aux : ∀ {X Y Y₁ Y₂ Z Z₁ Z₂ : C} (f : X ⟶ Y) (m : Y = Y₁) (m' : Y = Y₂)
            (g : Y₁ ⟶ Z₁) (g' : Y₂ ⟶ Z₂) (n : Z₁ = Z), Z₁ = Z₂ → HEq g g' →
            HEq (f ≫ eqToHom m ≫ g ≫ eqToHom n) ((f ≫ eqToHom m') ≫ g') := by
          intro X Y Y₁ Y₂ Z Z₁ Z₂ f m m' g g' n h₂ hg
          subst m m' n h₂ hg
          simp
        rw [← Category.assoc]
        exact aux _ _ _ _ _ _ (congrArg (fun l => lineObj (keptLine gG r l)) hL)
          (congr_arg_heq (dropEnds gG r δ) hL)
  rw [s₀, s₁, ← s₂, eraseEdgeGraph_congr G₁ hfar hA']

end BordismPresentation.StringNets
