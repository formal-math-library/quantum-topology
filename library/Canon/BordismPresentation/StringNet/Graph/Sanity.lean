/-
Tests for coloured graphs on surfaces.
-/
import Canon.BordismPresentation.StringNet.Graph
import Canon.BordismPresentation.StringNet.Witnesses.Dot
import Canon.BordismPresentation.StringNet.Witnesses.RimLoop
import Canon.BordismPresentation.StringNet.Witnesses.Scalars
import Canon.BordismPresentation.StringNet.Witnesses.TorusDual
import Canon.BordismPresentation.StringNet.Witnesses.Triangle
import Canon.Lemmas.BordismPresentation.StringNet.Cells.Germ
import Canon.Lemmas.BordismPresentation.StringNet.Local.PathInDisc
import Canon.Lemmas.BordismPresentation.StringNet.Local.StarOrder
import Canon.Lemmas.Supplements.StringNet.HalfEdgeOrder
import Canon.Lemmas.Supplements.StringNet.OpenPart
import Canon.Lemmas.Supplements.StringNet.Turned
import Canon.Lemmas.Published5.StringNet.NoLegs

/-!
# Tests for `GraphData` and `ColouredGraph`

A circle with one vertex, an isolated vertex and the cross on the torus are coloured graphs. The
support of a graph lies in its part, so a part with no points has only graphs without vertices and
edges, and no graph in a part that misses a point of the triangle is the triangle; data with an edge
end not listed at its vertex, with two edges that cross, with an edge through a point twice or with
a curved edge form no graph. The colours at a vertex are the outgoing ones, so a vertex on a path is
coloured by a morphism between the colours of its edges. An edge may be reversed through the pivotal
isomorphism, and a graph is no more than its data. The legs of a vertex in any disc are
counterclockwise in the order of its half-edges. Agreement outside a set is symmetric, sees
the colours of the vertices and edges, and does not see what lies in the set.

Any objects on the edges and vectors at the vertices colour an embedded graph. The half-edges at a
vertex have the cyclic order of the surface, and which of them is named first changes no value and
no class. An open part of a surface is a surface with the same coloured graphs, and on a surface
with boundary the graphs without legs are those of its interior.
-/

namespace BordismPresentation.StringNet.GraphSanity

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold

attribute [local instance] Scalars.pivotal

universe w s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S}

/-- A circle with one vertex on it and a loop at a corner are coloured graphs of the plane. -/
theorem exists_circle [PivotalCategoryB C] (X : C) :
    (∃ G : ColouredGraph C planeOrientation univ, G.toGraphData = Triangle.data X) ∧
      ∃ G : ColouredGraph C planeOrientation {RimLoop.centre}ᶜ, G.toGraphData = RimLoop.data X :=
  ⟨⟨Triangle.graph X (subset_univ _), rfl⟩, RimLoop.graph X subset_rfl, rfl⟩

/-- Some coloured graph of the plane has an edge. -/
theorem exists_edge : ∃ (σ : SurfaceOrientation ℂ) (G : ColouredGraph (Scalars ℚ) σ univ),
    0 < G.numEdges :=
  ⟨planeOrientation, Triangle.graph ⟨PUnit.unit⟩ (subset_univ _), Nat.one_pos⟩

/-- An isolated vertex is a coloured graph. -/
theorem exists_dot (f : 𝟙_ C ⟶ 𝟙_ C) :
    ∃ G : ColouredGraph C planeOrientation univ, G.numEdges = 0 ∧ G.toGraphData = Dot.data f :=
  ⟨Dot.graph f (subset_univ _), rfl, rfl⟩

/-- The cross on the torus has four half-edges at one vertex: south, east, north and west. -/
theorem exists_cross (X : Fin 2 → C) (c : 𝟙_ C ⟶ lineObj (Torus.dualEnds X)) :
    ∃ G : ColouredGraph C Torus.orientation (range Torus.decomposition.point)ᶜ,
      G.toGraphData = Torus.dualData X c :=
  ⟨Torus.dualGraph X c, rfl⟩

/-- The support of a graph lies in its part of the surface. -/
theorem support_subset (G : ColouredGraph C σ U) : G.support ⊆ U := by
  rintro x (⟨v, rfl⟩ | hx)
  · exact G.vertex_mem v
  · obtain ⟨e, t, ⟨t0, t1⟩, rfl⟩ := mem_iUnion.1 hx
    rcases t0.eq_or_lt with rfl | t0'
    · rw [G.edge_zero]; exact G.vertex_mem _
    rcases t1.eq_or_lt with rfl | t1'
    · rw [G.edge_one]; exact G.vertex_mem _
    exact (G.edge_mem e t ⟨t0', t1'⟩).1

/-- A part with no points has only graphs with no vertices and no edges. -/
theorem numVertices_of_empty (G : ColouredGraph C σ (∅ : Set S)) :
    G.numVertices = 0 ∧ G.numEdges = 0 := by
  refine ⟨Nat.eq_zero_of_not_pos fun h => G.vertex_mem ⟨0, h⟩, Nat.eq_zero_of_not_pos fun h => ?_⟩
  exact G.vertex_mem (G.source ⟨0, h⟩)

/-- Every end of an edge is listed at its vertex. -/
theorem mem_halfEdges_ends (G : ColouredGraph C σ U) (e : Fin G.numEdges) :
    (e, true) ∈ G.halfEdges (G.source e) ∧ (e, false) ∈ G.halfEdges (G.target e) :=
  ⟨(G.mem_halfEdges _ _).2 rfl, (G.mem_halfEdges _ _).2 rfl⟩

omit [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- The signed colours at a vertex are outgoing: an edge counts with its own colour at the vertex
where it starts and with the dual one where it ends. -/
theorem ends_outgoing (G : GraphData C S) (v : Fin G.numVertices) (e : Fin G.numEdges) :
    (G.halfEdges v = [(e, true)] → G.ends v = [(G.colour e, true)]) ∧
      (G.halfEdges v = [(e, false)] → G.ends v = [(G.colour e, false)]) :=
  ⟨fun h => by simp [GraphData.ends, h], fun h => by simp [GraphData.ends, h]⟩

omit [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- The colour of a vertex at which first an edge `e` leaves and then an edge `e'` arrives is the
same thing as a morphism from the colour of `e'` to that of `e`. -/
theorem existsUnique_vertexColour (G : GraphData C S) (v : Fin G.numVertices)
    (e e' : Fin G.numEdges) (h : G.halfEdges v = [(e, true), (e', false)]) :
    ∃ he : [(G.colour e, true), (G.colour e', false)] = G.ends v,
      ∃! f : G.colour e' ⟶ G.colour e, η_ (G.colour e') (G.colour e')ᘁ ≫
        (f ▷ (G.colour e')ᘁ) ≫ (G.colour e ◁ (ρ_ _).inv) ≫ castLine he = G.vertexColour v := by
  have key {X Y : C} {L : List (C × Bool)} (hL : [(X, true), (Y, false)] = L)
      (c : 𝟙_ C ⟶ lineObj L) :
      ∃! f : Y ⟶ X, η_ Y Yᘁ ≫ (f ▷ Yᘁ) ≫ (X ◁ (ρ_ Yᘁ).inv) ≫ castLine hL = c := by
    let i : X ⊗ Yᘁ ≅ lineObj L :=
      whiskerLeftIso X (ρ_ Yᘁ).symm ≪≫ eqToIso (congrArg lineObj hL)
    have h (f : Y ⟶ X) : η_ Y Yᘁ ≫ (f ▷ Yᘁ) ≫ i.hom = c ↔
        f = (λ_ Y).inv ≫ (tensorRightHomEquiv _ _ Yᘁ _).symm (c ≫ i.inv) := by
      rw [Iso.eq_inv_comp, Equiv.eq_symm_apply,
        ← tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight (Y' := Yᘁ),
        Equiv.apply_symm_apply, Iso.eq_comp_inv, Category.assoc]
    exact ⟨_, (h _).2 rfl, fun f hf => (h f).1 hf⟩
  exact ⟨by simp [GraphData.ends, h], key _ _⟩

/-- At the vertex of a circle this morphism is the identity. -/
theorem vertexColour_circle [PivotalCategoryB C] (X : C) (v : Fin (Triangle.data X).numVertices) :
    (Triangle.data X).vertexColour v = η_ X Xᘁ ≫ (𝟙 X ▷ Xᘁ) ≫ (X ◁ (ρ_ _).inv) := by
  rw [id_whiskerRight, Category.id_comp]
  rfl

/-- No graph in a part that misses a point of the triangle is the triangle. -/
theorem not_triangle [PivotalCategoryB C] (X : C) {U : Set ℂ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hU : Triangle.loop t ∉ U) :
    ¬ ∃ G : ColouredGraph C planeOrientation U, G.toGraphData = Triangle.data X := by
  rintro ⟨G, hG⟩
  refine hU (support_subset G ?_)
  rw [hG]
  exact Or.inr (mem_iUnion.2 ⟨(0 : Fin 1), t, ht, rfl⟩)

/-- The circle data without its incoming half-edge form no coloured graph. -/
theorem not_dangling (X : C) (c : 𝟙_ C ⟶ lineObj [(X, true)]) (U : Set ℂ) :
    ¬ ∃ G : ColouredGraph C planeOrientation U, G.toGraphData =
      { numVertices := 1
        numEdges := 1
        vertex := fun _ => 0
        edge := fun _ => rim
        source := fun _ => 0
        target := fun _ => 0
        colour := fun _ => X
        halfEdges := fun _ => [(0, true)]
        vertexColour := fun _ => c } := by
  rintro ⟨G, hG⟩
  obtain ⟨D, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := G
  subst hG
  have := (h10 (0 : Fin 1) ((0 : Fin 1), false)).2 rfl
  simp at this

/-- Two straight edges that cross in an inner point form no coloured graph. -/
theorem not_crossing (X : C) (c : ∀ b : Bool, 𝟙_ C ⟶ lineObj [(X, b)])
    {σ : SurfaceOrientation ℂ} (U : Set ℂ) :
    ¬ ∃ G : ColouredGraph C σ U, G.toGraphData =
      { numVertices := 4
        numEdges := 2
        vertex := ![0, 4, ⟨1, -2⟩, ⟨1, 2⟩]
        edge := fun e t => ![((4 * t : ℝ) : ℂ), ⟨1, 4 * t - 2⟩] e
        source := ![0, 2]
        target := ![1, 3]
        colour := fun _ => X
        halfEdges := fun v => [(![0, 0, 1, 1] v, decide (v = 0 ∨ v = 2))]
        vertexColour := fun _ => c _ } := by
  rintro ⟨G, hG⟩
  obtain ⟨D, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := G
  subst hG
  refine h8 (0 : Fin 2) (1 : Fin 2) (fun h => absurd (congrArg Fin.val h) Nat.zero_ne_one)
    (1 / 4) ⟨by norm_num, by norm_num⟩
    (1 / 2) ⟨by norm_num, by norm_num⟩ ?_
  apply Complex.ext <;> norm_num

/-- An edge that runs to a point and back along itself forms no coloured graph. -/
theorem not_selfMeeting (X : C) (c : 𝟙_ C ⟶ lineObj [(X, true), (X, false)])
    {σ : SurfaceOrientation ℂ} (U : Set ℂ) :
    ¬ ∃ G : ColouredGraph C σ U, G.toGraphData =
      { numVertices := 1
        numEdges := 1
        vertex := fun _ => 0
        edge := fun _ t => ((1 - |2 * t - 1| : ℝ) : ℂ)
        source := fun _ => 0
        target := fun _ => 0
        colour := fun _ => X
        halfEdges := fun _ => [(0, true), (0, false)]
        vertexColour := fun _ => c } := by
  rintro ⟨G, hG⟩
  obtain ⟨D, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := G
  subst hG
  have := h6 (0 : Fin 1) (x₁ := 1 / 4) ⟨by norm_num, by norm_num⟩ (x₂ := 3 / 4)
    ⟨by norm_num, by norm_num⟩ (by norm_num)
  norm_num at this

/-- No edge of a graph in the plane is an arc of a parabola. -/
theorem not_curved {U : Set ℂ} (G : ColouredGraph C planeOrientation U) (e : Fin G.numEdges) :
    ¬ ∀ t ∈ Icc (0 : ℝ) 1, G.edge e t = ⟨t / 2 + 1 / 4, t ^ 2 / 2 + 1 / 4⟩ := by
  intro H
  obtain ⟨ε, hε, hp⟩ := StringNets.exists_isTamePiece (U := univ)
    (isEmbeddedDisc_affine (AffineMap.id ℝ ℂ) (by simp) (mapsTo_univ _ _)) (G.isPLPath e)
    (t := 0) (d := 1) one_ne_zero (by rw [zero_add, uIcc_of_le zero_le_one])
  simp only [zero_add, mul_one, min_eq_left hε.1.le, max_eq_right hε.1.le] at hp
  have hI : ∀ x ∈ Icc 0 ε, x ∈ Icc (0 : ℝ) 1 := fun x hx => ⟨hx.1, hx.2.trans hε.2⟩
  rcases hp with hout | ⟨p, q, hpq⟩
  · have hm : ε / 2 ∈ Ioo 0 ε := ⟨half_pos hε.1, half_lt_self hε.1⟩
    refine hout _ hm ⟨G.edge e (ε / 2), ?_, rfl⟩
    rw [H _ (hI _ (Ioo_subset_Icc_self hm))]
    exact ⟨⟨show (0 : ℝ) ≤ ε / 2 / 2 + 1 / 4 by linarith [hε.1],
      show ε / 2 / 2 + 1 / 4 ≤ (1 : ℝ) by linarith [hε.2]⟩,
      show (0 : ℝ) ≤ (ε / 2) ^ 2 / 2 + 1 / 4 by positivity,
      show (ε / 2) ^ 2 / 2 + 1 / 4 ≤ (1 : ℝ) by nlinarith [hε.1, hε.2]⟩
  · have key : ∀ x ∈ Icc 0 ε, x ^ 2 / 2 + 1 / 4 = p.im + x * q.im := fun x hx => by
      have := congrArg Complex.im ((H x (hI x hx)).symm.trans (hpq x hx).2)
      simpa using this
    have h0 := key 0 (left_mem_Icc.2 hε.1.le)
    have h1 := key (ε / 2) ⟨(half_pos hε.1).le, (half_lt_self hε.1).le⟩
    have h2 := key ε (right_mem_Icc.2 hε.1.le)
    nlinarith [hε.1]

/-- Where a vertex is a star in an embedded disc the legs follow one another counterclockwise in
the order of the half-edges. -/
theorem star_counterclockwise (G : ColouredGraph C σ U) {h : ℂ → S} (hd : IsEmbeddedDisc σ U h)
    {Q : Set ℂ} {v : Fin G.numVertices} {m : ℂ} {q : List ℂ} (hm : m ∈ openUnitSquare)
    (hs : G.IsStar h Q v m q) : StringNets.IsCcwList m id q :=
  StringNets.isCcwList_of_isStar G hd hm hs

/-- Agreement outside a set is symmetric. -/
theorem agreeOutside_symm {G G' : GraphData C S} {K : Set S} (h : G.AgreeOutside G' K) :
    G'.AgreeOutside G K :=
  ⟨h.2, h.1⟩

/-- A graph agrees with itself. -/
theorem agreeOutside_self (G : ColouredGraph C σ U) (K : Set S) :
    G.AgreeOutside G.toGraphData K := by
  refine ⟨?_, ?_⟩ <;>
  · refine ⟨fun e a ha b hb hab h => ⟨e, id, rfl, strictMonoOn_id, continuousOn_id,
      fun t ht => ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩, fun _ _ => rfl⟩, fun v _ => ⟨v, rfl, rfl,
      by simp, fun i a hi => ⟨a, hi, 1, ⟨one_pos, le_rfl⟩, id, rfl, strictMonoOn_id,
        continuousOn_id, mapsTo_id _, fun _ _ => rfl⟩⟩⟩

/-- An isolated vertex does not agree with the empty graph away from it. -/
theorem not_agreeOutside_empty (f : 𝟙_ C ⟶ 𝟙_ C) :
    ¬ (ColouredGraph.empty (C := C) planeOrientation univ).AgreeOutside
      (Dot.data f) (∅ : Set ℂ) := fun h => by
  obtain ⟨v, -⟩ := h.2.2 (0 : Fin 1) (notMem_empty _)
  exact v.elim0

/-- Isolated vertices that agree have the same colour. -/
theorem agreeOutside_dot {k : Type w} [Field k] (a b : 𝟙_ (Scalars k) ⟶ 𝟙_ (Scalars k))
    (h : (Dot.data a).AgreeOutside (Dot.data b) (∅ : Set ℂ)) : a = b := by
  obtain ⟨v, -, he, hc, -⟩ := h.1.2 (0 : Fin 1) (notMem_empty _)
  refine TensorCat.PointedSkel.hom_ext ?_
  simpa [Dot.data] using congrArg Subtype.val hc

/-- Circles that agree outside the point at their vertex have the same colour. -/
theorem agreeOutside_circle [PivotalCategoryB C] {X Y : C}
    (h : (RimLoop.data X).AgreeOutside (RimLoop.data Y) ({0} : Set ℂ)) : X = Y := by
  obtain ⟨e', -, hc, -⟩ := h.1.1 (0 : Fin 1) (1 / 8) ⟨by norm_num, by norm_num⟩ (1 / 4)
    ⟨by norm_num, by norm_num⟩ (by norm_num) fun t ht => by
      simp only [RimLoop.data, mem_singleton_iff, rim]
      rw [if_pos (by linarith [ht.2])]
      intro h0
      have := congrArg Complex.re h0
      simp at this
      linarith [ht.1]
  exact hc.symm

/-- An isolated vertex agrees with the empty graph outside its point. -/
theorem agreeOutside_dot_empty (f : 𝟙_ C ⟶ 𝟙_ C) :
    (Dot.data f).AgreeOutside (ColouredGraph.empty planeOrientation univ).toGraphData
      ({Dot.centre} : Set ℂ) :=
  ⟨⟨fun e => e.elim0, fun _ hv => absurd rfl hv⟩, ⟨fun e => e.elim0, fun v => v.elim0⟩⟩

/-- A coloured graph is no more than its data: two with the same data are one, and not all data
are those of one (`not_dangling`, `not_crossing`, `not_selfMeeting`). -/
theorem toGraphData_injective :
    Function.Injective (ColouredGraph.toGraphData : ColouredGraph C σ U → GraphData C S) :=
  fun G G' h => by
    obtain ⟨D, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := G
    obtain ⟨D', g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩ := G'
    cases h
    rfl

/-- An edge may be reversed, its colour becoming the dual: the outgoing colours at every vertex
stay the same objects up to the pivotal isomorphism, which carries the vertex colours over. -/
theorem exists_reverse [PivotalCategoryB C] (G : ColouredGraph C σ U) (e : Fin G.numEdges) :
    ∃ G' : ColouredGraph C σ U, ∃ (hV : G'.numVertices = G.numVertices)
      (hE : G'.numEdges = G.numEdges) (e' : Fin G'.numEdges), e' = Fin.cast hE.symm e ∧
      G'.colour e' = ((G.colour e)ᘁ : C) ∧ (∀ t, G'.edge e' t = G.edge e (1 - t)) ∧
      (∀ f, f ≠ e' → G'.colour f = G.colour (Fin.cast hE f) ∧
        G'.edge f = G.edge (Fin.cast hE f)) ∧
      ∀ v, G'.vertex v = G.vertex (Fin.cast hV v) ∧
        ∃ φ : lineObj (G.ends (Fin.cast hV v)) ≅ lineObj (G'.ends v),
          G'.vertexColour v = G.vertexColour (Fin.cast hV v) ≫ φ.hom := by
  let flp : Fin G.numEdges × Bool → Fin G.numEdges × Bool :=
    fun a => if a.1 = e then (a.1, !a.2) else a
  let col := update G.colour e ((G.colour e)ᘁ : C)
  have hflp : ∀ a, flp (flp a) = a := fun a => by
    by_cases h : a.1 = e <;> simp [flp, h, Prod.ext_iff]
  have hfst : ∀ a, (flp a).1 = a.1 := fun a => by
    by_cases h : a.1 = e <;> simp [flp, h]
  have hiso : ∀ l : List (Fin G.numEdges × Bool), Nonempty
      (lineObj (l.map fun a => (G.colour a.1, a.2)) ≅
        lineObj ((l.map flp).map fun a => (col a.1, a.2))) := by
    intro l
    induction l with
    | nil => exact ⟨Iso.refl _⟩
    | cons a l ih =>
      obtain ⟨ι⟩ := ih
      have : Nonempty (_root_.StringNet.signed a.2 (G.colour a.1) ≅
          _root_.StringNet.signed (flp a).2 (col (flp a).1)) := by
        obtain ⟨f, b⟩ := a
        by_cases h : f = e
        · subst f
          cases b
          · exact ⟨eqToIso (by simp [flp, col, _root_.StringNet.signed])⟩
          · exact ⟨PivotalCategoryB.pivotalIso _ ≪≫
              eqToIso (by simp [flp, col, _root_.StringNet.signed]; rfl)⟩
        · exact ⟨eqToIso (by simp [flp, col, h, _root_.StringNet.signed])⟩
      exact ⟨MonoidalCategory.tensorIso this.some ι⟩
  have hgerm : ∀ a t, (fun (b : Fin G.numEdges × Bool) (t : ℝ) =>
      (update G.edge e (fun t => G.edge e (1 - t))) b.1 (cond b.2 t (1 - t))) (flp a) t =
        G.germ a t := by
    rintro ⟨f, b⟩ t
    by_cases h : f = e
    · subst f
      cases b <;> simp [flp, GraphData.germ]
    · simp [flp, GraphData.germ, h]
  let D : GraphData C S :=
    { numVertices := G.numVertices
      numEdges := G.numEdges
      vertex := G.vertex
      edge := update G.edge e fun t => G.edge e (1 - t)
      source := update G.source e (G.target e)
      target := update G.target e (G.source e)
      colour := col
      halfEdges := fun v => (G.halfEdges v).map flp
      vertexColour := fun v => G.vertexColour v ≫ (hiso (G.halfEdges v)).some.hom }
  have hone : ∀ t : ℝ, t ∈ Ioo (0 : ℝ) 1 → 1 - t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨{
    toGraphData := D
    vertex_injective := G.vertex_injective
    vertex_mem := G.vertex_mem
    isPLPath := fun f => ?_
    edge_zero := fun f => ?_
    edge_one := fun f => ?_
    edge_injOn := fun f => ?_
    edge_mem := fun f t ht => ?_
    edge_disjoint := fun f f' hff t ht t' ht' => ?_
    nodup_halfEdges := fun v => (G.nodup_halfEdges v).map (Involutive.injective hflp)
    mem_halfEdges := fun v a => ?_
    star := fun v => ?_ }, rfl, rfl, e, rfl, ?_, fun t => ?_, fun f hf => ?_,
    fun v => ⟨rfl, (hiso (G.halfEdges v)).some, rfl⟩⟩
  · by_cases h : f = e
    · subst f; simpa [D] using StringNets.isPLPath_reverse (G.isPLPath e)
    · simpa [D, h] using G.isPLPath f
  · by_cases h : f = e
    · subst f; simp [D, G.edge_one]
    · simp [D, h, G.edge_zero]
  · by_cases h : f = e
    · subst f; simp [D, G.edge_zero]
    · simp [D, h, G.edge_one]
  · by_cases h : f = e
    · subst f
      intro a ha b hb hab
      simp only [D, update_self] at hab
      have := G.edge_injOn e (hone a ha) (hone b hb) hab
      linarith
    · simpa [D, h] using G.edge_injOn f
  · by_cases h : f = e
    · subst f; simpa [D] using G.edge_mem e (1 - t) (hone t ht)
    · simpa [D, h] using G.edge_mem f t ht
  · have key : ∀ (g : Fin G.numEdges), ∀ u ∈ Ioo (0 : ℝ) 1, ∃ u' ∈ Ioo (0 : ℝ) 1,
        D.edge g u = G.edge g u' := fun g u hu => by
      by_cases h : g = e
      · subst g; exact ⟨1 - u, hone u hu, by simp [D]⟩
      · exact ⟨u, hu, by simp [D, h]⟩
    obtain ⟨u, hu, hue⟩ := key f t ht
    obtain ⟨u', hu', hue'⟩ := key f' t' ht'
    rw [hue, hue']
    exact G.edge_disjoint f f' hff u hu u' hu'
  · simp only [D, List.mem_map]
    constructor
    · rintro ⟨⟨g, b⟩, hb, rfl⟩
      have := (G.mem_halfEdges v _).1 hb
      by_cases h : g = e
      · subst g
        cases b <;> simpa [flp] using this
      · cases b <;> simpa [flp, h] using this
    · intro ha
      refine ⟨flp a, (G.mem_halfEdges v _).2 ?_, hflp a⟩
      obtain ⟨g, b⟩ := a
      by_cases h : g = e
      · subst g
        cases b <;> simpa [flp] using ha
      · cases b <;> simpa [flp, h] using ha
  · obtain ⟨h, hd, hm, hfr, hlen, hv, hg, huniq, hedge⟩ := G.star v
    refine ⟨h, hd, hm, ?_, ?_, hv, fun i a z hi hz => ?_, huniq, fun f t ht hmem => ?_⟩
    · simpa [D] using hfr
    · simp [D]
    · simp only [D, List.getElem?_map, Option.map_eq_some_iff] at hi
      obtain ⟨b, hb, rfl⟩ := hi
      obtain ⟨ψ, h0, hψ, hc, hM, hval⟩ := hg i b z hb (by simpa [D] using hz)
      exact ⟨ψ, h0, hψ, hc, hM, fun t ht => (hgerm b (ψ t)).trans (hval t ht)⟩
    · by_cases h' : f = e
      · subst f
        simp only [D, update_self] at hmem ⊢
        simpa [D] using hedge e (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ hmem
      · simp only [D, update_of_ne h'] at hmem ⊢
        simpa [D] using hedge f t ht hmem
  · simp [D, col]
  · simp [D]
  · simp [D, col, hf]

end BordismPresentation.StringNet.GraphSanity

namespace Supplements.StringNet.GraphSanity

open CategoryTheory MonoidalCategory Set TopologicalSpace
open BordismPresentation BordismPresentation.StringNet Published5.StringNet
open scoped Manifold

universe w s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S}

/-- Any choice of an object for every edge of an embedded graph and of a vector for every vertex is
a colouring. -/
theorem exists_colouring {U : Set S} (G : ColouredGraph C σ U) (V : Fin G.numEdges → C)
    (φ : ∀ v, 𝟙_ C ⟶ lineObj ((G.halfEdges v).map fun a => (V a.1, a.2))) :
    ∃ G' : ColouredGraph C σ U,
      G'.toGraphData = { G.toGraphData with colour := V, vertexColour := φ } :=
  ⟨{ G with toGraphData := { G.toGraphData with colour := V, vertexColour := φ } }, rfl⟩

/-- The cyclic order of the half-edges is no choice: coloured graphs with the same vertices, edges
and colours of the edges list the half-edges at a vertex in the same cyclic order. -/
theorem isRotated_halfEdges_of_eq {U : Set S} {G G' : ColouredGraph C σ U}
    {E : Fin G.numVertices → List (Fin G.numEdges × Bool)}
    {c : ∀ v, 𝟙_ C ⟶ lineObj ((E v).map fun a => (G.colour a.1, a.2))}
    (h : G'.toGraphData = { G.toGraphData with halfEdges := E, vertexColour := c })
    (v : Fin G.numVertices) : E v ~r G.halfEdges v :=
  isRotated_halfEdges h v

/-- Which half-edge at a vertex is named first is a harmless choice. With the half-edges at every
vertex `v` listed from the `n v`-th next one a coloured graph stays one, for colours of the vertices
with which it has the same values in all discs and the same string-net class. -/
theorem exists_turned [PivotalCategoryB C] {U : Set S} (G : ColouredGraph C σ U)
    (n : Fin G.numVertices → ℕ) :
    ∃ (c : ∀ v, 𝟙_ C ⟶ lineObj (((G.halfEdges v).rotate (n v)).map fun a => (G.colour a.1, a.2)))
      (G' : ColouredGraph C σ U),
      G'.toGraphData = { G.toGraphData with
        halfEdges := fun v => (G.halfEdges v).rotate (n v), vertexColour := c } ∧
      (∀ h Q L x, HasValue G.toGraphData h Q L x → HasValue G'.toGraphData h Q L x) ∧
      ∀ (k : Type w) [Field k] [Preadditive C] [Linear k C],
        netClass k σ (Finsupp.single G' 1) = netClass k σ (Finsupp.single G 1) :=
  ⟨_, turnGraph G n, rfl, fun _ _ _ _ => hasValue_turnData n, fun k => netClass_turnGraph k G n⟩

/-- An open part `U` of an oriented surface is an oriented surface itself, and its coloured graphs
are those in `U`, with the same vertices, edges, colours and lists of half-edges. Only the values of
a path outside `[0, 1]`, which mean nothing, may differ. -/
theorem exists_surface_of_open (U : Opens S) [Nonempty U] :
    ∃ τ : SurfaceOrientation U, IsSurfaceEmbedding τ σ Subtype.val ∧
      (∀ G : ColouredGraph C τ univ, ∃ G' : ColouredGraph C σ U,
        G'.toGraphData = StringNets.mapData Subtype.val G.toGraphData) ∧
      ∀ G' : ColouredGraph C σ U, ∃ (G : ColouredGraph C τ univ) (γ : Fin G'.numEdges → ℝ → S),
        (∀ e, EqOn (γ e) (G'.edge e) (Icc 0 1)) ∧
          StringNets.mapData Subtype.val G.toGraphData = { G'.toGraphData with edge := γ } :=
  ⟨openOrientation σ U, isSurfaceEmbedding_val σ U,
    fun G => ⟨imageGraph (isSurfaceEmbedding_val σ U) (fun x _ => x.2) G, rfl⟩, exists_graph_opens⟩

/-- On a surface with boundary, whose interior is `U`, the graphs without legs are the coloured
graphs in `U`. -/
theorem exists_equiv_graphWithLegs [Preadditive C] {U : Set S} {V : LegFamily C U} (hV : V.1 = []) :
    ∃ e : GraphWithLegs σ U V ≃ ColouredGraph C σ U, ∀ G, (e G).toGraphData = G.toGraphData :=
  ⟨noLegsEquiv hV, toGraphData_noLegsEquiv hV⟩

end Supplements.StringNet.GraphSanity
