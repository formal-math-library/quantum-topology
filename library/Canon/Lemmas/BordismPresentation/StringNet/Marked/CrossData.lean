import Canon.Lemmas.BordismPresentation.StringNet.Moves.EraseData
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.StraightPoint
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.AddEdge
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.StraightStar

/-!
# A loop that crosses an edge of a graph once

A simple closed path that meets a graph in one inner point of an edge, and crosses the edge there
from its right to its left, is added to the graph as a loop with a vertex at this point.

## Main definitions and results

* `BordismPresentation.StringNets.crossData`: the data of the graph with the loop.
* `BordismPresentation.StringNets.agreeOutside_crossData`: it agrees with the graph off the loop.
* `BordismPresentation.StringNets.exists_crossGraph`: the graph with the loop.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u

/-- A half-edge at an old vertex in the graph with a loop across the edge `e₀`. -/
def crossHalf {n : ℕ} (e₀ : Fin n) (a : Fin n × Bool) : Fin (n + 1 + 1) × Bool :=
  ((subdivHalf e₀ a).1.castSucc, (subdivHalf e₀ a).2)

/-- The half-edges at the vertex at which the loop crosses the edge `e₀`. -/
def crossEnds {n : ℕ} (e₀ : Fin n) : List (Fin (n + 1 + 1) × Bool) :=
  [(e₀.castSucc.castSucc, false), (Fin.last _, false), ((Fin.last n).castSucc, true),
    (Fin.last _, true)]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}

/-- The colours of the edges. -/
def crossEdgeColour (G : GraphData C S) (e₀ : Fin G.numEdges) (X : C) :
    Fin (G.numEdges + 1 + 1) → C :=
  Fin.snoc (fun j => G.colour (subdivEdge e₀ j)) X

theorem crossEdgeColour_crossHalf (G : GraphData C S) (e₀ : Fin G.numEdges) (X : C)
    (a : Fin G.numEdges × Bool) :
    (crossEdgeColour G e₀ X (crossHalf e₀ a).1, (crossHalf e₀ a).2) = (G.colour a.1, a.2) := by
  unfold crossEdgeColour crossHalf subdivHalf
  split_ifs with h <;> simp [h]

/-- The data of the graph with a loop along the path `γ` added that crosses the edge `e₀` at the
time `τ`, coloured `X`, with the colour `c` of the vertex there. -/
noncomputable abbrev crossData (G : GraphData C S) (e₀ : Fin G.numEdges) (τ : ℝ) (γ : ℝ → S)
    (X : C) (c : 𝟙_ C ⟶ lineObj ((crossEnds e₀).map fun a => (crossEdgeColour G e₀ X a.1, a.2))) :
    GraphData C S where
  numVertices := G.numVertices + 1
  numEdges := G.numEdges + 1 + 1
  vertex := Fin.lastCases (G.edge e₀ τ) G.vertex
  edge := Fin.snoc (fun j t =>
    G.edge (subdivEdge e₀ j) (subdivLo τ j + (subdivHi e₀ τ j - subdivLo τ j) * t)) γ
  source := Fin.snoc (Fin.lastCases (Fin.last _) fun i => (G.source i).castSucc) (Fin.last _)
  target := Fin.snoc (Fin.lastCases (G.target e₀).castSucc fun i =>
    if i = e₀ then Fin.last _ else (G.target i).castSucc) (Fin.last _)
  colour := crossEdgeColour G e₀ X
  halfEdges := Fin.lastCases (crossEnds e₀) fun v => (G.halfEdges v).map (crossHalf e₀)
  vertexColour := Fin.lastCases (c ≫ eqToHom (by simp))
    fun v => G.vertexColour v ≫ eqToHom (by
      simp [Function.comp_def, crossEdgeColour_crossHalf])

variable {G : GraphData C S} {e₀ : Fin G.numEdges} {τ : ℝ} {γ : ℝ → S} {X : C}
  {c : 𝟙_ C ⟶ lineObj ((crossEnds e₀).map fun a => (crossEdgeColour G e₀ X a.1, a.2))}

/-- A half-edge at an old vertex runs along the old one, slowed down. -/
theorem germ_crossHalf [Preadditive C] (a : Fin G.numEdges × Bool) (t : ℝ) :
    (crossData G e₀ τ γ X c).germ (crossHalf e₀ a) t =
      G.germ a ((subdivHi e₀ τ (subdivHalf e₀ a).1 - subdivLo τ (subdivHalf e₀ a).1) * t) := by
  rw [← germ_subdivHalf G e₀ τ (fun j => G.colour (subdivEdge e₀ j)) (fun _ => 0) a t]
  simp [GraphData.germ, crossHalf, subdivData]

/-- The points of the graph with the loop are on the graph or on the loop. -/
theorem mem_support_crossData (hτ : τ ∈ Ioo (0 : ℝ) 1) (h0 : γ 0 = G.edge e₀ τ) {x : S}
    (hx : x ∈ (crossData G e₀ τ γ X c).support) :
    x ∈ G.support ∨ ∃ t ∈ Icc (0 : ℝ) 1, γ t = x := by
  rcases hx with ⟨w, rfl⟩ | hx
  · induction w using Fin.lastCases with
    | last => exact .inr ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa using h0⟩
    | cast w => exact .inl (.inl ⟨w, by simp⟩)
  · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hx
    induction j using Fin.lastCases with
    | last => exact .inr ⟨t, ht, by simp⟩
    | cast j =>
      obtain ⟨hlo, hlt, hhi⟩ := subdivInterval (e₀ := e₀) hτ j
      exact .inl (.inr (mem_iUnion.2 ⟨subdivEdge e₀ j, subdivLo τ j +
        (subdivHi e₀ τ j - subdivLo τ j) * t, ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, by simp⟩))

/-- **The graph and the graph with the loop agree outside every set that holds the loop.** -/
theorem agreeOutside_crossData [Preadditive C] (hτ : τ ∈ Ioo (0 : ℝ) 1) (h0 : γ 0 = G.edge e₀ τ)
    {K : Set S} (hK : MapsTo γ (Icc (0 : ℝ) 1) K) :
    G.AgreeOutside (crossData G e₀ τ γ X c) K := by
  have hτK : G.edge e₀ τ ∈ K := h0 ▸ hK (left_mem_Icc.2 zero_le_one)
  refine ⟨occursOutside_of_affine (fun e a b ha hab hb hn => ?_) fun v _ => ?_,
    occursOutside_of_affine ?_ ?_⟩
  · -- the new edge on which the interval lies
    obtain ⟨j, rfl, hlo, hhi⟩ : ∃ j : Fin (G.numEdges + 1), subdivEdge e₀ j = e ∧
        subdivLo τ j ≤ a ∧ b ≤ subdivHi e₀ τ j := by
      by_cases he : e = e₀
      · subst he
        rcases lt_or_ge b τ with h | h
        · exact ⟨e.castSucc, by simp, by simpa [subdivLo] using ha, by simpa [subdivHi] using h.le⟩
        · refine ⟨Fin.last _, by simp, ?_, by simpa [subdivHi] using hb⟩
          by_contra hlt
          exact hn τ ⟨by simpa [subdivLo] using (not_le.1 hlt).le, h⟩ hτK
      · exact ⟨e.castSucc, by simp, by simpa [subdivLo] using ha, by simpa [subdivHi, he] using hb⟩
    obtain ⟨-, hlt, -⟩ := subdivInterval (e₀ := e₀) hτ j
    set lo := subdivLo τ j
    set hi := subdivHi e₀ τ j
    have hd := sub_pos.2 hlt
    have hmul : ∀ t, -(lo / (hi - lo)) + 1 / (hi - lo) * t = (t - lo) / (hi - lo) := fun t => by
      ring
    refine ⟨j.castSucc, -(lo / (hi - lo)), 1 / (hi - lo), one_div_pos.2 hd, ?_, ?_,
      by simp [crossEdgeColour], fun t _ => ?_⟩
    · rw [hmul]
      exact div_nonneg (sub_nonneg.2 hlo) hd.le
    · rw [hmul, div_le_one hd]
      exact sub_le_sub_right hhi _
    · rw [hmul]
      simp only [Fin.snoc_castSucc]
      rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel]
  · refine ⟨v.castSucc, by simp, by simp [GraphData.ends, Function.comp_def,
      crossEdgeColour_crossHalf], by simp, fun i a ha => ⟨crossHalf e₀ a, by simp [ha], ?_⟩⟩
    obtain ⟨-, hlt, -⟩ := subdivInterval (e₀ := e₀) hτ (subdivHalf e₀ a).1
    have hd := sub_pos.2 hlt
    refine ⟨_, one_div_pos.2 hd, fun t _ _ => ?_⟩
    rw [germ_crossHalf, one_div, mul_inv_cancel_left₀ hd.ne']
  · refine Fin.lastCases (fun a b ha hab hb hn => ?_) fun j a b ha hab hb hn => ?_
    · exact absurd (hK ⟨ha, hab.le.trans hb⟩) (by simpa using hn a ⟨le_rfl, hab.le⟩)
    · obtain ⟨hlo, hlt, hhi⟩ := subdivInterval (e₀ := e₀) hτ j
      have hd := sub_pos.2 hlt
      exact ⟨subdivEdge e₀ j, subdivLo τ j, _, hd, by positivity, by nlinarith,
        by simp [crossEdgeColour], fun t _ => by simp⟩
  · refine Fin.lastCases (fun h => absurd hτK (by simpa using h)) fun v _ => ?_
    refine ⟨v, by simp, by simp [GraphData.ends, Function.comp_def,
      crossEdgeColour_crossHalf], by simp, fun i a ha => ?_⟩
    simp only [Fin.lastCases_castSucc, List.getElem?_map, Option.map_eq_some_iff] at ha
    obtain ⟨a, ha, rfl⟩ := ha
    obtain ⟨-, hlt, -⟩ := subdivInterval (e₀ := e₀) hτ (subdivHalf e₀ a).1
    exact ⟨a, ha, _, sub_pos.2 hlt, fun t _ _ => (germ_crossHalf a t).symm⟩

/-- Two lines that cross: their directions, in counterclockwise order. -/
theorem triplewise_ccwVec_cross {u d : ℂ} (h : 0 < cross u d) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    [-(a • u), -d, b • u, d].Triplewise CcwVec ∧
      [-(a • u), -d, b • u, d].Pairwise fun z z' => ¬ SameRay ℝ z z' := by
  have h₁ := mul_pos ha h
  have h₂ := mul_pos hb h
  simp only [cross] at h₁ h₂
  have h123 : CcwVec (-(a • u)) (-d) (b • u) := .inl ⟨by simp [cross]; linarith,
    by simp [cross]; linarith⟩
  have h124 : CcwVec (-(a • u)) (-d) d := .inr (.inr ⟨by simp [cross]; linarith,
    by simp [cross]; linarith⟩)
  have h134 : CcwVec (-(a • u)) (b • u) d := .inr (.inl ⟨by simp [cross]; linarith,
    by simp [cross]; linarith⟩)
  have h234 : CcwVec (-d) (b • u) d := .inl ⟨by simp [cross]; linarith,
    by simp [cross]; linarith⟩
  refine ⟨List.triplewise_cons.2 ⟨?_, List.triplewise_triple.2 h234⟩, ?_⟩ <;>
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq]
  · exact ⟨⟨h123, h124⟩, h134, by simp⟩
  · exact ⟨⟨h123.ne, h134.ne, fun h => h124.rotate.rotate.ne h.symm⟩, ⟨h123.rotate.ne,
      h124.rotate.ne⟩, h234.rotate.ne, by simp⟩

variable [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S} {g : ℂ → S}

/-- **The graph with a loop that crosses an edge once**, where both are straight in a disc. -/
theorem exists_crossGraph [Preadditive C] (G : ColouredGraph C σ U) (hd : IsEmbeddedDisc σ U g)
    {e₀ : Fin G.numEdges} {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) {m u d : ℂ} (hm : m ∈ openUnitSquare)
    (hud : 0 < cross u d) {δ : ℝ} (hδ : 0 < δ)
    (he : ∀ t, |t| ≤ δ → G.edge e₀ (τ + t) = g (m + t • u)) {γ : ℝ → S} (hγ : IsPLPath γ)
    (hγ0 : ∀ t ∈ Icc 0 δ, γ t = g (m + t • d) ∧ γ (1 - t) = g (m - t • d))
    (hinj : InjOn γ (Ioo 0 1)) (hoff : MapsTo γ (Ioo 0 1) (U \ G.support)) (X : C)
    (c : 𝟙_ C ⟶ lineObj ((crossEnds e₀).map fun a =>
      (crossEdgeColour G.toGraphData e₀ X a.1, a.2))) :
    ∃ L : ColouredGraph C σ U, L.toGraphData = crossData G.toGraphData e₀ τ γ X c := by
  have he0 : G.edge e₀ τ = g m := by simpa using he 0 (by simpa using hδ.le)
  have hγg := hγ0 0 ⟨le_rfl, hδ.le⟩
  simp only [zero_smul, add_zero, sub_zero] at hγg
  have hu : u ≠ 0 := by
    rintro rfl
    simp [cross] at hud
  obtain ⟨g', a, b, hg', H, hab⟩ := exists_isStraightStretch G hd hτ (p := m - τ • u) hu hδ
    (fun t ht => by rw [← add_sub_cancel τ t, he _ ht]; congr 1; module) (by simpa using hm)
  let G₁ := subdivide G hg' H hab (fun j => G.colour (subdivEdge e₀ j)) fun _ => 0
  let L := crossData G.toGraphData e₀ τ γ X c
  have hlast : G₁.vertex (Fin.last G.numVertices) = g m :=
    (subdivData_vertex_last G.toGraphData e₀ τ _ _).trans he0
  have hsupp : G₁.support ⊆ G.support := by
    rintro x (⟨v, rfl⟩ | hx)
    · refine Fin.lastCases (motive := fun v => G₁.vertex v ∈ G.support) ?_ (fun v => ?_) v
      · exact .inr (mem_iUnion.2 ⟨e₀, τ, Ioo_subset_Icc_self hτ, he0.trans hlast.symm⟩)
      · exact .inl ⟨v, (subdivData_vertex_castSucc G.toGraphData e₀ τ _ _ v).symm⟩
    · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨hlo, hlt, hhi⟩ := subdivInterval (e₀ := e₀) hτ j
      exact .inr (mem_iUnion.2 ⟨_, _, ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, rfl⟩)
  -- the half-edges
  let F : Fin (G.numEdges + 1) × Bool → Fin (G.numEdges + 1 + 1) × Bool := fun a =>
    (a.1.castSucc, a.2)
  have hF : ∀ {l : List (Fin (G.numEdges + 1) × Bool)} {a : Fin (G.numEdges + 1 + 1) × Bool},
      a ∈ l.map F ↔ ∃ x ∈ l, x.1.castSucc = a.1 ∧ x.2 = a.2 := by
    simp [F, Prod.ext_iff]
  have hcast : ∀ v : Fin G.numVertices, L.halfEdges v.castSucc =
      (subdivHalves e₀ G.halfEdges v.castSucc).map F := fun v => by
    simp [L, F, subdivHalves, crossHalf, Function.comp_def]
  have hmem : ∀ (u : Fin (G.numVertices + 1)) (j : Fin (G.numEdges + 1 + 1)) (b : Bool),
      (j, b) ∈ L.halfEdges u ↔ cond b (L.source j = u) (L.target j = u) := fun u j b => by
    induction j using Fin.lastCases with
    | last =>
      have : (Fin.last (G.numEdges + 1), b) ∈ L.halfEdges u ↔ Fin.last _ = u := by
        induction u using Fin.lastCases with
        | last => cases b <;> simp [L, crossEnds]
        | cast v =>
          rw [hcast, hF]
          simp [Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]
      cases b <;> simpa [L] using this
    | cast j =>
      have : (j.castSucc, b) ∈ L.halfEdges u ↔ (j, b) ∈ subdivHalves e₀ G.halfEdges u := by
        induction u using Fin.lastCases with
        | last => cases b <;> simp [L, crossEnds, subdivHalves, Fin.castSucc_ne_last]
        | cast v =>
          rw [hcast, hF]
          simp
      rw [this]
      refine (G₁.mem_halfEdges u (j, b)).trans ?_
      cases b <;> simp [L, G₁, subdivide, subdivData]
  have hn : ∀ u, (L.halfEdges u).Nodup := Fin.lastCases (by
    simp [L, crossEnds, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]) fun v => by
    rw [hcast]
    exact (G₁.nodup_halfEdges v.castSucc).map fun a b h =>
      Prod.ext (Fin.castSucc_injective _ (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2
  -- the star at the crossing
  have hstar : ∃ g' : ℂ → S, IsEmbeddedDisc σ U g' ∧ L.IsStar g' unitSquare (Fin.last _)
      squareCentre ((List.range (L.halfEdges (Fin.last _)).length).map fun i =>
        bottomPoint (L.halfEdges (Fin.last _)).length i) := by
    have hsq : ∀ z : ℂ, ∀ᶠ x in 𝓝 (0 : ℝ), m + x • z ∈ openUnitSquare := fun z =>
      ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' (0 : ℝ) m
        (by simp)).eventually (isOpen_openUnitSquare.mem_nhds hm)
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 (((hsq (-(τ • u))).and (hsq (-d))).and
      ((hsq ((1 - τ) • u)).and (hsq d)))
    obtain ⟨ε, hε, hε1, hεδ, hερ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε ≤ δ ∧ ε < ρ :=
      ⟨min 1 (min δ (ρ / 2)), by positivity, min_le_left _ _,
        (min_le_right _ _).trans (min_le_left _ _),
        ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hρ)⟩
    have hI : ∀ t ∈ Icc 0 ε, _ := fun t ht => hball (y := t) (by
      rw [Real.dist_0_eq_abs, abs_of_nonneg ht.1]; exact ht.2.trans_lt hερ)
    have hcross := triplewise_ccwVec_cross hud hτ.1 (sub_pos.2 hτ.2)
    have hL : HasPaths L := by
      refine ⟨G₁.vertex_injective, Fin.lastCases ?_ fun j => ?_, Fin.lastCases ?_ fun j => ?_,
        Fin.lastCases ?_ fun j => ?_, Fin.lastCases ?_ fun j => ?_, fun u a => hmem u a.1 a.2⟩
      · simpa [L] using continuousOn_iff_continuous_domRestrict.2 hγ.1
      · simp only [L, Fin.snoc_castSucc]
        exact continuousOn_graph_edge G₁ j
      · simpa [L] using hγg.1.trans he0.symm
      · simp only [L, Fin.snoc_castSucc]
        exact G₁.edge_zero j
      · simpa [L] using hγg.2.trans he0.symm
      · simp only [L, Fin.snoc_castSucc]
        exact G₁.edge_one j
      · simp only [L, Fin.snoc_last]
        exact fun t ht ⟨v, hv⟩ => (hoff ht).2 (hv ▸ hsupp (.inl ⟨v, rfl⟩))
      · simp only [L, Fin.snoc_castSucc]
        exact fun t ht => (G₁.edge_mem j t ht).2
    refine hL.exists_isStar hd hm (w := [-(τ • u), -d, (1 - τ) • u, d]) hlast
      (by simp [L, crossEnds]) ⟨hε, hε1⟩ (fun i a z ha hz t ht => ?_) (fun z hz h0 => ?_)
      hcross.2 hcross.1
    · have hI := hI t ht
      have ht' := abs_of_nonneg ht.1
      simp only [L, Fin.lastCases_last, crossEnds] at ha
      match i with
      | 0 =>
        obtain rfl := Option.some.inj ha
        obtain rfl := Option.some.inj hz
        refine ⟨openUnitSquare_subset hI.1.1, ?_⟩
        have := he (-(τ * t)) (by
          rw [abs_neg, abs_mul, ht', abs_of_pos hτ.1]; nlinarith [hτ.2, ht.1, ht.2])
        simp only [GraphData.germ, L, Fin.snoc_castSucc, subdivEdge_castSucc, subdivLo, subdivHi,
          Fin.lastCases_castSucc, cond_false, if_true]
        rw [show (0 : ℝ) + (τ - 0) * (1 - t) = τ + -(τ * t) by ring, this]
        congr 1
        module
      | 1 =>
        obtain rfl := Option.some.inj ha
        obtain rfl := Option.some.inj hz
        refine ⟨openUnitSquare_subset hI.1.2, ?_⟩
        simp only [GraphData.germ, L, Fin.snoc_last, cond_false]
        rw [(hγ0 t ⟨ht.1, ht.2.trans hεδ⟩).2, smul_neg, sub_eq_add_neg]
      | 2 =>
        obtain rfl := Option.some.inj ha
        obtain rfl := Option.some.inj hz
        refine ⟨openUnitSquare_subset hI.2.1, ?_⟩
        have := he ((1 - τ) * t) (by
          rw [abs_mul, ht', abs_of_pos (sub_pos.2 hτ.2)]; nlinarith [hτ.1, ht.1, ht.2])
        simp only [GraphData.germ, L, Fin.snoc_castSucc, subdivEdge_last, subdivLo, subdivHi,
          Fin.lastCases_last, cond_true]
        rw [this]
        congr 1
        module
      | 3 =>
        obtain rfl := Option.some.inj ha
        obtain rfl := Option.some.inj hz
        refine ⟨openUnitSquare_subset hI.2.2, ?_⟩
        simp only [GraphData.germ, L, Fin.snoc_last, cond_true]
        exact (hγ0 t ⟨ht.1, ht.2.trans hεδ⟩).1
      | i + 4 => simp at hz
    · have hd0 : d ≠ 0 := by
        rintro rfl
        simp [cross] at hud
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl
      exacts [smul_ne_zero hτ.1.ne' hu (neg_eq_zero.1 h0), hd0 (neg_eq_zero.1 h0),
        smul_ne_zero (sub_pos.2 hτ.2).ne' hu h0, hd0 h0]
  exact exists_addEdge G₁ hγ (v := Fin.last G.numVertices) (w := Fin.last G.numVertices)
    (hγg.1.trans hlast.symm) (hγg.2.trans hlast.symm) hinj
    (fun t ht => ⟨(hoff ht).1, fun h => (hoff ht).2 (hsupp h)⟩) X (H := L.halfEdges) hn
    (fun u a => hmem u a.1 a.2) (Fin.lastCases (fun h => absurd rfl h) fun v _ _ => hcast v)
    L.vertexColour fun u hu => by
      obtain rfl : u = Fin.last _ := hu.elim id id
      exact hstar

end BordismPresentation.StringNets
