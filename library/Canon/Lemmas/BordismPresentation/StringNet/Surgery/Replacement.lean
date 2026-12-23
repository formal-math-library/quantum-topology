/-
The combinatorics of replacing the part of a graph in a piece by one vertex.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.NewEdge

/-!
# Replacements

The graph which has one vertex in a piece, at a given point inside, and outside the vertices and
the intervals of edges of a given graph, completed by straight legs: its combinatorics.

## Main definitions

* `BordismPresentation.StringNets.IsReplacement`: what the replaced graph consists of.

## Main results

* `BordismPresentation.StringNets.exists_replaceData`: there is such a graph, as data.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology Function CategoryTheory MonoidalCategory
open BordismPresentation.StringNet
open scoped Manifold

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s}

/-- `G'` consists of the vertices of `G` outside the piece, one vertex `v` at `h z` with the colour
`c'`, and one edge `E j` for each interval of an edge of `G` outside, completed by legs, with the
half-edges at `v` in the order of the legs `L` and those of the other vertices in their order. -/
structure IsReplacement (G : GraphData C S) (h : ℂ → S) (Q : Set ℂ) (L : List (Leg C)) (z : ℂ)
    (c' : 𝟙_ C ⟶ legsObj L) (G' : GraphData C S) (v : Fin G'.numVertices)
    (E : Fin G'.numEdges → Fin G.numEdges × ℝ × ℝ) : Prop where
  vertex_new : G'.vertex v = h z
  vertex_cases : ∀ w, w ≠ v → ∃ w₀, G.vertex w₀ ∉ h '' Q ∧ G'.vertex w = G.vertex w₀
  injective : Injective E
  isOutside : ∀ j, IsOutside G h Q (E j)
  exists_edge : ∀ p, IsOutside G h Q p → ∃ j, E j = p
  colour_edge : ∀ j, G'.colour j = G.colour (E j).1
  edge_eq : ∀ j, G'.edge j = newEdge (G.edge (E j).1) h (fun _ => z) (E j).2.1 (E j).2.2
  colour_new : ∃ he : G'.ends v = L.map Leg.colour, G'.vertexColour v ≫ castLine he = c'
  leg : ∀ (i : ℕ) (hi : i < L.length), ∃ j, (G'.halfEdges v)[i]? = some (j, L[i].colour.2) ∧
    endTime (E j) L[i].colour.2 ∈ Ioo (0 : ℝ) 1 ∧
    G.edge (E j).1 (endTime (E j) L[i].colour.2) = h L[i].point
  old : ∀ w₀, G.vertex w₀ ∉ h '' Q → ∃ w, w ≠ v ∧ G'.vertex w = G.vertex w₀ ∧
    ∃ he : G.ends w₀ = G'.ends w, G.vertexColour w₀ ≫ castLine he = G'.vertexColour w ∧
      ∀ (i : ℕ) a, (G.halfEdges w₀)[i]? = some a → ∃ j, (G'.halfEdges w)[i]? = some (j, a.2) ∧
        (E j).1 = a.1 ∧ endTime (E j) a.2 = cond a.2 0 1

variable [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S} {h : ℂ → S}
  {G : ColouredGraph C σ U} {Q : Set ℂ} {L : List (Leg C)} {z : ℂ}

/-- At a vertex outside each half-edge begins an interval outside. -/
theorem exists_outside_of_halfEdge (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q)
    (hP : HasLegs G.toGraphData h Q L) {w : Fin G.numVertices} (hw : G.vertex w ∉ h '' Q)
    {a : Fin G.numEdges × Bool} (ha : a ∈ G.halfEdges w) :
    ∃ p, IsOutside G.toGraphData h Q p ∧ p.1 = a.1 ∧ endTime p a.2 = cond a.2 0 1 := by
  have hK : IsClosed (h '' Q) :=
    (hQ.isCompact.image_of_continuousOn ((continuousOn_disc hd).mono hQ.subset)).isClosed
  obtain ⟨e, b⟩ := a
  have hv : cond b (G.source e = w) (G.target e = w) := (G.mem_halfEdges w _).1 ha
  have hend : G.edge e (cond b 0 1) = G.vertex w := by
    cases b
    exacts [(G.edge_one e).trans (congrArg _ hv), (G.edge_zero e).trans (congrArg _ hv)]
  have hev : ∀ᶠ x in 𝓝[Icc 0 1] (cond b 0 1 : ℝ), G.edge e x ∉ h '' Q :=
    (continuousOn_graph_edge G e _ (by cases b <;> simp)).eventually
      (hK.isOpen_compl.mem_nhds (hend ▸ hw))
  cases b
  · obtain ⟨c, hc⟩ := exists_outside_stop hd hQ hP (e := e) (.inl (.inr rfl)) one_pos
      (hev.filter_mono (nhdsWithin_le_of_mem (Icc_mem_nhdsLT one_pos)))
    exact ⟨_, hc, rfl, rfl⟩
  · obtain ⟨c, hc⟩ := exists_outside_start hd hQ hP (e := e) (.inl (.inl rfl)) one_pos
      (hev.filter_mono (nhdsWithin_le_of_mem (Icc_mem_nhdsGT one_pos)))
    exact ⟨_, hc, rfl, rfl⟩

/-- **The replaced graph as data**, with the incidence laws. -/
theorem exists_replaceData (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q)
    (hP : HasLegs G.toGraphData h Q L) (hz : z ∈ interior Q) (c' : 𝟙_ C ⟶ legsObj L) :
    ∃ (G' : GraphData C S) (v : Fin G'.numVertices)
      (E : Fin G'.numEdges → Fin G.numEdges × ℝ × ℝ),
      IsReplacement G.toGraphData h Q L z c' G' v E ∧ Injective G'.vertex ∧
        (∀ j, G'.edge j 0 = G'.vertex (G'.source j)) ∧
        (∀ j, G'.edge j 1 = G'.vertex (G'.target j)) ∧ (∀ w, (G'.halfEdges w).Nodup) ∧
        ∀ w a, a ∈ G'.halfEdges w ↔ cond a.2 (G'.source a.1 = w) (G'.target a.1 = w) := by
  classical
  have := finite_outside hP
  obtain ⟨n, ⟨P⟩⟩ := Finite.exists_equiv_fin {p // IsOutside G.toGraphData h Q p}
  obtain ⟨m, ⟨V⟩⟩ := Finite.exists_equiv_fin {w // G.vertex w ∉ h '' Q}
  let E : Fin n → Fin G.numEdges × ℝ × ℝ := fun j => (P.symm j).1
  have hE : ∀ j, IsOutside G.toGraphData h Q (E j) := fun j => (P.symm j).2
  have hEi : Injective E := Subtype.val_injective.comp P.symm.injective
  have hEs : ∀ p, IsOutside G.toGraphData h Q p → ∃ j, E j = p := fun p hp =>
    ⟨P ⟨p, hp⟩, by simp [E]⟩
  let old : Fin m → Fin G.numVertices := fun i => (V.symm i).1
  have hold : ∀ i, G.vertex (old i) ∉ h '' Q := fun i => (V.symm i).2
  have holdi : Injective old := Subtype.val_injective.comp V.symm.injective
  let vtx : Fin (m + 1) → S := Fin.lastCases (h z) fun i => G.vertex (old i)
  -- the ends of the new edges
  have hev : ∀ j b, ∃ x : Fin (m + 1),
      (endTime (E j) b ∈ Ioo (0 : ℝ) 1 ∧ x = Fin.last m) ∨
      (endTime (E j) b = cond b 0 1 ∧ ∃ i, x = Fin.castSucc i ∧
        old i = cond b (G.source (E j).1) (G.target (E j).1)) := by
    intro j b
    rcases endTime_cases (hE j) b with hb | hb
    · exact ⟨_, .inl ⟨hb, rfl⟩⟩
    · obtain ⟨-, hn⟩ := endTime_notMem hd hQ (hE j) hP (b := b) (by rw [hb]; cases b <;> simp)
      have hw : G.vertex (cond b (G.source (E j).1) (G.target (E j).1)) ∉ h '' Q := by
        rw [hb] at hn
        cases b
        exacts [G.edge_one (E j).1 ▸ hn, G.edge_zero (E j).1 ▸ hn]
      exact ⟨_, .inr ⟨hb, V ⟨_, hw⟩, rfl, by simp [old]⟩⟩
  choose ev hev using hev
  have hval : ∀ j b, newEdge (G.edge (E j).1) h (fun _ => z) (E j).2.1 (E j).2.2 (cond b 0 1) =
      vtx (ev j b) := by
    intro j b
    rcases hev j b with ⟨hb, e⟩ | ⟨hb, i, e, hi⟩
    · have := newEdge_leg hd hQ (hE j) hb (fun _ => z) (r := 0) ⟨le_rfl, zero_le_one⟩
      simpa [vtx, e] using this
    · have := newEdge_end (hE j) hb (fun _ => z) (y := 0) ⟨le_rfl, (sub_pos.2 (hE j).2.2.1).le⟩
      cases b <;> simpa [vtx, e, hi, G.edge_zero, G.edge_one] using this
  -- the half-edges
  have hJ : ∀ i, ∀ a ∈ G.halfEdges (old i), ∃ j, (E j).1 = a.1 ∧
      endTime (E j) a.2 = cond a.2 0 1 := fun i a ha => by
    obtain ⟨p, hp, h1, h2⟩ := exists_outside_of_halfEdge hd hQ hP (hold i) ha
    obtain ⟨j, rfl⟩ := hEs p hp
    exact ⟨j, h1, h2⟩
  choose J hJ hJt using hJ
  have hK : ∀ a ∈ L, ∃ j, endTime (E j) a.colour.2 ∈ Ioo (0 : ℝ) 1 ∧
      G.colour (E j).1 = a.colour.1 ∧ G.edge (E j).1 (endTime (E j) a.colour.2) = h a.point := by
    intro a ha
    obtain ⟨p, hp, h1, h2, h3⟩ := exists_outside_of_leg hd hQ hP ha
    obtain ⟨j, rfl⟩ := hEs p hp
    exact ⟨j, h1, h2, h3⟩
  choose K hKt hKc hKp using hK
  let lnew : List (Fin n × Bool) := L.attach.map fun a => (K a.1 a.2, a.1.colour.2)
  let lold : Fin m → List (Fin n × Bool) := fun i =>
    (G.halfEdges (old i)).attach.map fun a => (J i a.1 a.2, a.1.2)
  let half : Fin (m + 1) → List (Fin n × Bool) := Fin.lastCases lnew lold
  let sig : Fin n × Bool → C × Bool := fun a => (G.colour (E a.1).1, a.2)
  have hn : lnew.map sig = L.map Leg.colour := by
    conv_rhs => rw [← List.attach_map_subtype_val L, List.map_map]
    rw [List.map_map]
    exact List.map_congr_left fun a _ => Prod.ext (hKc a.1 a.2) rfl
  have ho : ∀ i, G.ends (old i) = (lold i).map sig := fun i => by
    conv_lhs => rw [GraphData.ends, ← List.attach_map_subtype_val (G.halfEdges (old i)),
      List.map_map]
    rw [List.map_map]
    exact List.map_congr_left fun a _ => by simp [sig, hJ i a.1 a.2]
  let G' : GraphData C S :=
    { numVertices := m + 1
      numEdges := n
      vertex := vtx
      edge := fun j => newEdge (G.edge (E j).1) h (fun _ => z) (E j).2.1 (E j).2.2
      source := fun j => ev j true
      target := fun j => ev j false
      colour := fun j => G.colour (E j).1
      halfEdges := half
      vertexColour := Fin.lastCases (c' ≫ castLine (by simp [half, sig, ← hn]))
        fun i => G.vertexColour (old i) ≫ castLine (by simp [half, sig, ho]) }
  refine ⟨G', Fin.last m, E,
    { vertex_new := by simp [G', vtx]
      vertex_cases := fun w hw => ?_
      injective := hEi
      isOutside := hE
      exists_edge := hEs
      colour_edge := fun _ => rfl
      edge_eq := fun _ => rfl
      colour_new := ?_
      leg := fun i hi => ?_
      old := fun w₀ hw₀ => ?_ },
    ?_, fun j => hval j true, fun j => hval j false, fun w => ?_, fun w a => ?_⟩
  · induction w using Fin.lastCases with
    | last => exact absurd rfl hw
    | cast i => exact ⟨old i, hold i, by simp [G', vtx]⟩
  · exact ⟨by simp [G', GraphData.ends, half, sig, ← hn], by simp [G']⟩
  · refine ⟨K L[i] (List.getElem_mem hi), ?_, hKt _ _, hKp _ _⟩
    simp [G', half, lnew, hi]
  · refine ⟨Fin.castSucc (V ⟨w₀, hw₀⟩), (Fin.castSucc_lt_last _).ne, by simp [G', vtx, old], ?_⟩
    obtain ⟨i, hi⟩ : ∃ i, V ⟨w₀, hw₀⟩ = i := ⟨_, rfl⟩
    obtain rfl : old i = w₀ := by simp [old, ← hi]
    rw [hi]
    refine ⟨by simp [G', GraphData.ends, half, sig, ho], by simp [G'], fun k a ha => ?_⟩
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 ha
    exact ⟨J i _ (List.getElem_mem hk), by simp [G', half, lold, hk], hJ _ _ _, hJt _ _ _⟩
  · intro x y e
    induction x using Fin.lastCases with
    | last =>
      induction y using Fin.lastCases with
      | last => rfl
      | cast i => exact absurd ⟨z, interior_subset hz, by simpa [G', vtx] using e⟩ (hold i)
    | cast i =>
      induction y using Fin.lastCases with
      | last => exact absurd ⟨z, interior_subset hz, by simpa [G', vtx] using e.symm⟩ (hold i)
      | cast k =>
        exact congrArg Fin.castSucc (holdi (G.vertex_injective (by simpa [G', vtx] using e)))
  · induction w using Fin.lastCases with
    | last =>
      simp only [G', half, lnew, Fin.lastCases_last]
      refine List.Nodup.map (fun a a' e => ?_) (List.nodup_attach.2 hP.nodup.of_map)
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      simp only at e1 e2
      refine Subtype.ext (List.inj_on_of_nodup_map hP.nodup a.2 a'.2
        (hd.injOn (hQ.subset (hQ.frontier_subset (hP.mem_frontier _ a.2)))
          (hQ.subset (hQ.frontier_subset (hP.mem_frontier _ a'.2))) ?_))
      rw [← hKp _ a.2, ← hKp _ a'.2, e1, e2]
    | cast i =>
      simp only [G', half, lold, Fin.lastCases_castSucc]
      refine List.Nodup.map (fun a a' e => Subtype.ext (Prod.ext ?_ (Prod.ext_iff.1 e).2))
        (List.nodup_attach.2 (G.nodup_halfEdges _))
      have e1 := (Prod.ext_iff.1 e).1
      simp only at e1
      rw [← hJ i _ a.2, ← hJ i _ a'.2, e1]
  · obtain ⟨j, b⟩ := a
    have hsrc : cond b (G'.source j = w) (G'.target j = w) ↔ ev j b = w := by
      cases b <;> rfl
    rw [hsrc]
    induction w using Fin.lastCases with
    | last =>
      simp only [G', half, lnew, Fin.lastCases_last, List.mem_map, List.mem_attach, true_and,
        Subtype.exists, Prod.mk.injEq]
      constructor
      · rintro ⟨a, ha, rfl, rfl⟩
        rcases hev (K a ha) a.colour.2 with ⟨-, e⟩ | ⟨hb, -⟩
        · exact e
        · have := hKt a ha
          rw [hb] at this
          revert this
          cases a.colour.2 <;> simp
      · intro e
        rcases hev j b with ⟨hb, -⟩ | ⟨-, i, e', -⟩
        · obtain ⟨a, ha, hcol, hp⟩ := exists_leg_of_outside hP (hE j) hb
          refine ⟨a, ha, hEi ?_, congrArg Prod.snd hcol⟩
          have hab : a.colour.2 = b := congrArg Prod.snd hcol
          obtain ⟨h1, h2⟩ := eq_of_edge_eq G hb (Ioo_subset_Icc_self (hKt a ha))
            (hp.trans (hKp a ha).symm)
          exact (hE _).eq_of_endTime (hE j) h1 (b := b) (hab ▸ h2)
        · exact absurd (e'.symm.trans e) (Fin.castSucc_lt_last i).ne
    | cast i =>
      simp only [G', half, lold, Fin.lastCases_castSucc, List.mem_map, List.mem_attach, true_and,
        Subtype.exists, Prod.mk.injEq]
      constructor
      · rintro ⟨a, ha, rfl, rfl⟩
        rcases hev (J i a ha) a.2 with ⟨hb, -⟩ | ⟨-, k, e, hk⟩
        · rw [hJt i a ha] at hb
          revert hb
          cases a.2 <;> simp
        · have := (G.mem_halfEdges (old i) a).1 ha
          rw [hJ i a ha] at hk
          rw [e, holdi (hk.trans (by cases hb' : a.2 <;> simpa [hb'] using this))]
      · intro e
        rcases hev j b with ⟨-, e'⟩ | ⟨hb, k, e', hk⟩
        · exact absurd (e.symm.trans e') (Fin.castSucc_lt_last i).ne
        · obtain rfl : i = k := Fin.castSucc_inj.1 (e.symm.trans e')
          have ha : ((E j).1, b) ∈ G.halfEdges (old i) :=
            (G.mem_halfEdges _ _).2 (by cases b <;> exact hk.symm)
          refine ⟨_, ha, hEi ?_, rfl⟩
          exact (hE _).eq_of_endTime (hE j) (hJ i _ ha) (b := b) ((hJt i _ ha).trans hb.symm)

end BordismPresentation.StringNets
