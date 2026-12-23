import Canon.Lemmas.BordismPresentation.StringNet.Moves.CutStrand
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.StraightPoint

/-!
# A vertex on a strand

A point inside an edge of a coloured graph becomes a vertex that is coloured by the coevaluation.
The new graph agrees with the old one off this point, and local functions do not see the vertex.

## Main definitions and results

* `BordismPresentation.StringNets.strandData`: the data of the graph with the vertex.
* `BordismPresentation.StringNets.agreeOutside_strandData`: the graphs agree off the vertex.
* `BordismPresentation.StringNets.IsLocalIn.exists_strandGraph`: the graph with the vertex has the
  same value.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w z s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s}

/-- An old half-edge keeps its colour. -/
theorem colour_subdivHalf (G : GraphData C S) (e₀ : Fin G.numEdges) (a : Fin G.numEdges × Bool) :
    (G.colour (subdivEdge e₀ (subdivHalf e₀ a).1), (subdivHalf e₀ a).2) = (G.colour a.1, a.2) := by
  unfold subdivHalf
  split_ifs with h <;> simp [h]

variable [PivotalCategoryB C]

/-- The data of the graph with a vertex on the edge `e₀` at the time `τ`, coloured by the
coevaluation. -/
noncomputable abbrev strandData (G : GraphData C S) (e₀ : Fin G.numEdges) (τ : ℝ) :
    GraphData C S where
  numVertices := G.numVertices + 1
  numEdges := G.numEdges + 1
  vertex := Fin.lastCases (G.edge e₀ τ) G.vertex
  edge j t := G.edge (subdivEdge e₀ j) (subdivLo τ j + (subdivHi e₀ τ j - subdivLo τ j) * t)
  source := Fin.lastCases (Fin.last _) fun i => (G.source i).castSucc
  target := Fin.lastCases (G.target e₀).castSucc fun i =>
    if i = e₀ then Fin.last _ else (G.target i).castSucc
  colour j := G.colour (subdivEdge e₀ j)
  halfEdges := Fin.lastCases [(Fin.last _, true), (e₀.castSucc, false)]
    fun v => (G.halfEdges v).map (subdivHalf e₀)
  vertexColour := Fin.lastCases (turnOn (G.colour e₀, true) ≫ eqToHom (by simp [opposite]))
    fun v => G.vertexColour v ≫ eqToHom (by simp [Function.comp_def, colour_subdivHalf])

variable {G : GraphData C S} {e₀ : Fin G.numEdges} {τ : ℝ}

/-- A half-edge at an old vertex runs along the old one, slowed down. -/
theorem germ_strandData [Preadditive C] (a : Fin G.numEdges × Bool) (t : ℝ) :
    (strandData G e₀ τ).germ (subdivHalf e₀ a) t =
      G.germ a ((subdivHi e₀ τ (subdivHalf e₀ a).1 - subdivLo τ (subdivHalf e₀ a).1) * t) :=
  germ_subdivHalf G e₀ τ (fun j => G.colour (subdivEdge e₀ j)) (fun _ => 0) a t

/-- **The graph and the graph with the vertex agree off the vertex.** -/
theorem agreeOutside_strandData [Preadditive C] (hτ : τ ∈ Ioo (0 : ℝ) 1) {K : Set S}
    (hK : G.edge e₀ τ ∈ K) : G.AgreeOutside (strandData G e₀ τ) K := by
  refine ⟨occursOutside_of_affine (fun e a b ha hab hb hn => ?_) fun v _ => ?_,
    occursOutside_of_affine (fun j a b ha hab hb hn => ?_) ?_⟩
  · -- the new edge on which the interval lies
    obtain ⟨j, rfl, hlo, hhi⟩ : ∃ j : Fin (G.numEdges + 1), subdivEdge e₀ j = e ∧
        subdivLo τ j ≤ a ∧ b ≤ subdivHi e₀ τ j := by
      by_cases he : e = e₀
      · subst he
        rcases lt_or_ge b τ with h | h
        · exact ⟨e.castSucc, by simp, by simpa [subdivLo] using ha, by simpa [subdivHi] using h.le⟩
        · refine ⟨Fin.last _, by simp, ?_, by simpa [subdivHi] using hb⟩
          by_contra hlt
          exact hn τ ⟨by simpa [subdivLo] using (not_le.1 hlt).le, h⟩ hK
      · exact ⟨e.castSucc, by simp, by simpa [subdivLo] using ha, by simpa [subdivHi, he] using hb⟩
    obtain ⟨-, hlt, -⟩ := subdivInterval (e₀ := e₀) hτ j
    set lo := subdivLo τ j
    set hi := subdivHi e₀ τ j
    have hd := sub_pos.2 hlt
    have hmul : ∀ t, -(lo / (hi - lo)) + 1 / (hi - lo) * t = (t - lo) / (hi - lo) := fun t => by
      ring
    refine ⟨j, -(lo / (hi - lo)), 1 / (hi - lo), one_div_pos.2 hd, ?_, ?_, rfl, fun t _ => ?_⟩
    · rw [hmul]
      exact div_nonneg (sub_nonneg.2 hlo) hd.le
    · rw [hmul, div_le_one hd]
      exact sub_le_sub_right hhi _
    · rw [hmul]
      show G.edge _ (lo + (hi - lo) * _) = _
      rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
  · refine ⟨v.castSucc, by simp, by simp [GraphData.ends, Function.comp_def, colour_subdivHalf],
      by simp, fun i a ha => ⟨subdivHalf e₀ a, by simp [ha], ?_⟩⟩
    obtain ⟨-, hlt, -⟩ := subdivInterval (e₀ := e₀) hτ (subdivHalf e₀ a).1
    have hd := sub_pos.2 hlt
    refine ⟨_, one_div_pos.2 hd, fun t _ _ => ?_⟩
    rw [germ_strandData, one_div, mul_inv_cancel_left₀ hd.ne']
  · obtain ⟨hlo, hlt, hhi⟩ := subdivInterval (e₀ := e₀) hτ j
    have hd := sub_pos.2 hlt
    exact ⟨subdivEdge e₀ j, subdivLo τ j, _, hd, by positivity, by nlinarith, rfl, fun t _ => rfl⟩
  · refine Fin.lastCases (fun h => absurd hK (by simpa using h)) fun v _ => ?_
    refine ⟨v, by simp, by simp [GraphData.ends, Function.comp_def, colour_subdivHalf], by simp,
      fun i a ha => ?_⟩
    simp only [Fin.lastCases_castSucc, List.getElem?_map, Option.map_eq_some_iff] at ha
    obtain ⟨a, ha, rfl⟩ := ha
    obtain ⟨-, hlt, -⟩ := subdivInterval (e₀ := e₀) hτ (subdivHalf e₀ a).1
    exact ⟨a, ha, _, sub_pos.2 hlt, fun t _ _ => (germ_strandData a t).symm⟩

/-- The vertex on a strand is a star in the disc of a straight stretch. -/
theorem IsStraightStretch.isStar_strandData [Preadditive C] {h : ℂ → S} {a b : ℝ}
    (H : IsStraightStretch G h e₀ a b) (hτ : τ ∈ Ioo a b) :
    (strandData G e₀ τ).IsStar h unitSquare (Fin.last G.numVertices)
      ⟨1 / 2, (τ - a) / (b - a)⟩ [⟨1 / 2, 1⟩, ⟨1 / 2, 0⟩] := by
  obtain ⟨hm, hfr, -, hv, hlegs, huniq, hedge⟩ :=
    H.isStar_subdivData hτ (fun j => G.colour (subdivEdge e₀ j)) fun _ => 0
  refine ⟨hm, fun z hz => hfr z (by simpa [verticalEnds, or_comm] using hz), by simp, hv,
    fun i x z hx hz => ?_, huniq, fun e t ht het => ?_⟩
  · simp only [Fin.lastCases_last] at hx
    rw [subdivData_halfEdges_last] at hlegs
    match i with
    | 0 => exact hlegs 1 x z hx hz
    | 1 => exact hlegs 0 x z hx hz
    | i + 2 => simp at hz
  · obtain ⟨z, hz, hz'⟩ := hedge e t ht het
    exact ⟨z, by simpa [verticalEnds, or_comm] using hz, hz'⟩

variable [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U W : Set S}

/-- **The graph with a vertex on a strand.** -/
theorem IsStraightStretch.exists_strandGraph [Preadditive C] (G : ColouredGraph C σ U) {g : ℂ → S}
    (hd : IsEmbeddedDisc σ U g) {e₀ : Fin G.numEdges} {a b τ : ℝ}
    (H : IsStraightStretch G.toGraphData g e₀ a b) (hτ : τ ∈ Ioo a b) :
    ∃ G' : ColouredGraph C σ U, G'.toGraphData = strandData G.toGraphData e₀ τ := by
  let G₁ := subdivide G hd H hτ (fun j => G.colour (subdivEdge e₀ j)) fun _ => 0
  have hlast : G₁.halfEdges (Fin.last _) = [(e₀.castSucc, false), (Fin.last _, true)] :=
    subdivData_halfEdges_last ..
  have hcast : ∀ v : Fin G.numVertices,
      (strandData G.toGraphData e₀ τ).halfEdges v.castSucc = G₁.halfEdges v.castSucc := fun v =>
    (by simp : _ = (G.halfEdges v).map (subdivHalf e₀)).trans
      (subdivData_halfEdges_castSucc ..).symm
  refine ⟨{ toGraphData := strandData G.toGraphData e₀ τ
            vertex_injective := G₁.vertex_injective
            vertex_mem := G₁.vertex_mem
            isPLPath := G₁.isPLPath
            edge_zero := G₁.edge_zero
            edge_one := G₁.edge_one
            edge_injOn := G₁.edge_injOn
            edge_mem := G₁.edge_mem
            edge_disjoint := G₁.edge_disjoint
            nodup_halfEdges := Fin.lastCases (by simp) fun v => hcast v ▸ G₁.nodup_halfEdges _
            mem_halfEdges := Fin.lastCases (fun x => ?_) fun v x =>
              hcast v ▸ G₁.mem_halfEdges v.castSucc x
            star := Fin.lastCases ?_ fun v => ?_ }, rfl⟩
  · refine Iff.trans ?_ (G₁.mem_halfEdges (Fin.last _) x)
    rw [hlast]
    simp only [Fin.lastCases_last]
    exact (List.Perm.swap _ _ []).mem_iff
  · simp only [List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap, List.map_map,
      Function.comp_def]
    exact exists_isStar_disc hd isPiece_unitSquare (H.isStar_strandData hτ)
      (by simp [Complex.ext_iff]) (.cons (List.pairwise_singleton _ _)
        (List.triplewise_singleton _ _))
  · obtain ⟨g', hg', hm, hfr, hlen, hv, hlegs, hrest⟩ := G₁.star v.castSucc
    rw [hcast]
    exact ⟨g', hg', hm, hfr, hlen.trans (congrArg _ (hcast v)).symm, hv,
      fun i a z hi => hlegs i a z (hcast v ▸ hi), hrest⟩

variable {k : Type z} [Ring k] [Preadditive C] [Linear k C] {M : Type w} [AddCommGroup M]
  [Module k M] {f : ColouredGraph C σ U → M}

/-- **A vertex on a strand changes nothing**: local functions do not see it. -/
theorem IsLocalIn.exists_strandGraph (hf : IsLocalIn k W f) (hWU : W ⊆ U) (G : ColouredGraph C σ U)
    {g : ℂ → S} (hd : IsEmbeddedDisc σ W g) {e₀ : Fin G.numEdges} {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1)
    {p q : ℂ} (hq : q ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hline : ∀ t, |t - τ| ≤ δ → G.edge e₀ t = g (p + t • q)) (hz : p + τ • q ∈ openUnitSquare) :
    ∃ G' : ColouredGraph C σ U, G'.toGraphData = strandData G.toGraphData e₀ τ ∧ f G' = f G := by
  obtain ⟨h, a, b, hh, H, hab⟩ := exists_isStraightStretch G hd hτ hq hδ hline hz
  obtain ⟨G', hG'⟩ := H.exists_strandGraph G (hh.mono hWU) hab
  refine ⟨G', hG', (hf.eq_of_hasValue hh (H.hasValue_strand (hh.mono hWU)) ?_ ?_).symm⟩
  · rw [hG']
    convert HasValue.vertex (G := strandData G.toGraphData e₀ τ)
      (L := [⟨⟨1 / 2, 1⟩, (G.colour e₀, true)⟩, ⟨⟨1 / 2, 0⟩, (G.colour e₀, false)⟩])
      (Fin.last _) _ (by simp [GraphData.ends]) (H.isStar_strandData hab) using 1
    simp [castLine]
  · rw [hG']
    obtain ⟨hm, -, -, hv, -⟩ := H.isStar_strandData hab
    exact agreeOutside_strandData hτ ⟨_, interior_subset hm, by simpa using hv.symm⟩

end BordismPresentation.StringNets
