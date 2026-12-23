import Canon.Lemmas.BordismPresentation.StringNet.Moves.EndErase

/-!
# A strand cut in two

When the coevaluation of a colour is the composite of two values with one leg each, an edge of
that colour can be cut along a straight stretch: the graph with the two loose ends has the same
class.

## Main results

* `BordismPresentation.StringNets.netClass_eq_cutStrand`: the equation of classes.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set
open _root_.BordismPresentation.StringNet
open scoped Manifold ComplexConjugate

universe w s v u

section Pieces

variable {n : ℕ} (e : Fin n)

/-- The middle one of the three pieces of an edge subdivided twice. -/
abbrev middlePiece : Fin (n + 1 + 1) :=
  (subdivHalf (Fin.last n) (Fin.last n, !false)).1

/-- The edges other than the middle piece are the last piece, the first piece and the other
edges. -/
theorem eq_piece_or_exists {j : Fin (n + 1 + 1)} (hj : j ≠ middlePiece) :
    j = Fin.last (n + 1) ∨ ∃ i : Fin n, j = i.castSucc.castSucc := by
  obtain rfl | ⟨f, hf, rfl⟩ := eq_near_or_exists_castSucc (Fin.last n) false hj
  · exact .inl (by simp [subdivHalf])
  · induction f using Fin.lastCases with
    | last => exact absurd rfl hf
    | cast i => exact .inr ⟨i, rfl⟩

/-- The first piece and the other edges are not the middle piece. -/
theorem castSucc_castSucc_ne_middlePiece (i : Fin n) : i.castSucc.castSucc ≠ middlePiece := by
  simp [middlePiece, subdivHalf, (Fin.castSucc_lt_last i).ne]

/-- The last piece is not the middle piece. -/
theorem last_ne_middlePiece : Fin.last (n + 1) ≠ (middlePiece : Fin (n + 1 + 1)) := by
  simp [middlePiece, subdivHalf, (Fin.castSucc_lt_last (Fin.last n)).ne']

/-- At the old vertices no half-edge of the middle piece starts. -/
theorem otherHalves_middlePiece (L : List (Fin n × Bool)) :
    otherHalves (middlePiece : Fin (n + 1 + 1))
        ((L.map (subdivHalf e)).map (subdivHalf (Fin.last n))) =
      (L.map (subdivHalf e)).map (subdivHalf (Fin.last n)) := by
  refine List.filter_eq_self.2 fun a ha => ?_
  simp only [List.map_map, List.mem_map] at ha
  obtain ⟨x, -, rfl⟩ := ha
  simp only [Function.comp_apply, ne_eq, decide_eq_true_eq, subdivHalf_fst_eq_iff]
  obtain ⟨i, d⟩ := x
  rcases eq_or_ne i e with rfl | hne <;> cases d <;>
    simp [subdivHalf, (Fin.castSucc_lt_last i).ne, *]

/-- At the second new vertex the last piece is left. -/
theorem otherHalves_middlePiece_last :
    otherHalves (middlePiece : Fin (n + 1 + 1))
        [((Fin.last n).castSucc, false), (Fin.last (n + 1), true)] =
      [(Fin.last (n + 1), true)] := by
  simp [otherHalves, middlePiece, subdivHalf, (Fin.castSucc_lt_last (Fin.last n)).ne']

/-- At the first new vertex the first piece is left. -/
theorem otherHalves_middlePiece_first :
    otherHalves (middlePiece : Fin (n + 1 + 1))
        ([(e.castSucc, false), (Fin.last n, true)].map (subdivHalf (Fin.last n))) =
      [(e.castSucc.castSucc, false)] := by
  simp [otherHalves, middlePiece, subdivHalf, (Fin.castSucc_lt_last e).ne]

end Pieces

section Data

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}
  (G : GraphData C S) (e : Fin G.numEdges) (τ : ℝ) (col : Fin (G.numEdges + 1) → C)
  (c : ∀ v, 𝟙_ C ⟶ lineObj ((subdivHalves e G.halfEdges v).map fun a => (col a.1, a.2)))

/-- The second half of a subdivided edge. -/
theorem subdivData_edge_last (t : ℝ) :
    (subdivData G e τ col c).edge (Fin.last G.numEdges) t = G.edge e (τ + (1 - τ) * t) := by
  simp [subdivData, subdivLo, subdivHi]

/-- The first half of a subdivided edge. -/
theorem subdivData_edge_castSucc_self (t : ℝ) :
    (subdivData G e τ col c).edge e.castSucc t = G.edge e (τ * t) := by
  simp [subdivData, subdivLo, subdivHi]

/-- The other edges are left as they are. -/
theorem subdivData_edge_castSucc_of_ne {i : Fin G.numEdges} (hi : i ≠ e) (t : ℝ) :
    (subdivData G e τ col c).edge i.castSucc t = G.edge i t := by
  simp [subdivData, subdivLo, subdivHi, hi]

end Data

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S}

omit [Preadditive C] [PivotalCategoryB C] [T2Space S] in
/-- A stretch is met only at its own times. -/
theorem IsStraightStretch.eq_of_mem
    {G : ColouredGraph C σ U} {h : ℂ → S} (hd : IsEmbeddedDisc σ U h) {e : Fin G.numEdges}
    {a b : ℝ} (H : IsStraightStretch G.toGraphData h e a b) {i : Fin G.numEdges} {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) {z : ℂ} (hz : z ∈ unitSquare) (hzx : h z = G.edge i x) :
    i = e ∧ x ∈ Icc a b ∧ z = ⟨1 / 2, (x - a) / (b - a)⟩ := by
  obtain ⟨s, hs, hse⟩ := H.only i x hx ⟨z, hz, hzx⟩
  obtain rfl := hd.injOn hz (mid_mem_unitSquare hs) (hzx.trans hse)
  have hL := sub_pos.2 H.lt
  have hx' : a + (b - a) * s ∈ Ioo (0 : ℝ) 1 :=
    ⟨by nlinarith [H.zero_lt, hs.1], by nlinarith [H.lt_one, hs.2]⟩
  obtain ⟨rfl, rfl⟩ := eq_of_edge_eq G hx' hx ((H.line s hs).trans hse.symm)
  refine ⟨rfl, ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩, ?_⟩
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hL.ne']

variable {G : ColouredGraph C σ U}

omit [Preadditive C] [T2Space S] in
/-- The value of a straight stretch is the strand. -/
theorem IsStraightStretch.hasValue_strand {G : ColouredGraph C σ U} {h : ℂ → S}
    (hd : IsEmbeddedDisc σ U h) {e : Fin G.numEdges} {a₀ b₀ : ℝ}
    (Hh : IsStraightStretch G.toGraphData h e a₀ b₀) :
    HasValue G.toGraphData h unitSquare
      [⟨⟨1 / 2, 1⟩, (G.colour e, true)⟩, ⟨⟨1 / 2, 0⟩, (G.colour e, false)⟩]
      (turnOn (G.colour e, true)) := by
  have hline : ∀ s ∈ Icc (0 : ℝ) 1, G.edge e (a₀ + (b₀ - a₀) * s) = h ⟨1 / 2, s⟩ := Hh.line
  have hL := sub_pos.2 Hh.lt
  refine .strand e ⟨1 / 2, 0⟩ ⟨1 / 2, 1 / 2⟩ ⟨1 / 2, 1⟩ (fun t => a₀ + (b₀ - a₀) * (t / 2))
    (fun t => a₀ + (b₀ - a₀) * ((1 + t) / 2)) (interior_unitSquare ▸ ⟨?_, ?_⟩)
    (verticalEnds_mem_frontier (by simp [verticalEnds]))
    (verticalEnds_mem_frontier (by simp [verticalEnds])) (by norm_num)
    (fun x _ y _ hxy => by nlinarith) (by fun_prop)
    (fun t ht => ⟨by nlinarith [Hh.zero_lt, ht.1], by nlinarith [Hh.lt_one, ht.2]⟩)
    (fun x _ y _ hxy => by nlinarith) (by fun_prop)
    (fun t ht => ⟨by nlinarith [Hh.zero_lt, ht.1], by nlinarith [Hh.lt_one, ht.2]⟩)
    (fun t ht => ⟨?_, ?_⟩) ?_ (Set.disjoint_left.2 fun x hx hx' => ?_)
  · constructor <;> norm_num
  · constructor <;> norm_num
  · rw [hline _ ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    congr 1
    apply Complex.ext <;> simp <;> ring
  · rw [hline _ ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    congr 1
    apply Complex.ext <;> simp <;> ring
  · rintro x ⟨hx | hx, z, hz, rfl⟩
    · obtain ⟨v, hv⟩ := hx
      exact absurd ⟨z, hz, hv.symm⟩ (Hh.vertex v)
    obtain ⟨i, t, ht, hit⟩ := mem_iUnion.1 hx
    obtain ⟨-, hI, rfl⟩ := Hh.eq_of_mem hd ht hz hit.symm
    refine mem_image_of_mem h ?_
    set s := (t - a₀) / (b₀ - a₀)
    have hs : s ∈ Icc (0 : ℝ) 1 := hz.2
    rcases le_total s (1 / 2) with h' | h'
    · exact .inl (mem_segment_iff_exists.2 ⟨2 * s, ⟨by linarith [hs.1], by linarith⟩,
        by apply Complex.ext <;> simp <;> ring⟩)
    · exact .inr (mem_segment_iff_exists.2 ⟨2 * s - 1, ⟨by linarith, by linarith [hs.2]⟩,
        by apply Complex.ext <;> simp <;> ring⟩)
  · obtain ⟨v, rfl⟩ := hx
    exact Hh.vertex v hx'

omit [Preadditive C] [PivotalCategoryB C] in
/-- Outside the disc the cut strand is the old one. -/
theorem agreeOutside_cutStrand {e : Fin G.numEdges} {h : ℂ → S}
    {a₀ b₀ : ℝ} (Hh : IsStraightStretch G.toGraphData h e a₀ b₀)
    {g₁ : ℂ → S} (hg₁ : IsEmbeddedDisc σ U g₁) {a₁ b₁ a : ℝ}
    (H₁ : IsStraightStretch G.toGraphData g₁ e a₁ b₁) (ha₁ : a ∈ Ioo a₁ b₁)
    (col₁ : Fin (G.numEdges + 1) → C) (hcol₁ : ∀ j, col₁ j = G.colour (subdivEdge e j))
    (c₁ : ∀ v, 𝟙_ C ⟶ lineObj ((subdivHalves e G.halfEdges v).map fun a => (col₁ a.1, a.2)))
    {g₂ : ℂ → S} (hg₂ : IsEmbeddedDisc σ U g₂) {a₂ b₂ τ : ℝ}
    (H₂ : IsStraightStretch (subdivide G hg₁ H₁ ha₁ col₁ c₁).toGraphData g₂
      (Fin.last G.numEdges) a₂ b₂) (hτ₂ : τ ∈ Ioo a₂ b₂)
    (col₂ : Fin (G.numEdges + 1 + 1) → C)
    (hcol₂ : ∀ j, col₂ j = col₁ (subdivEdge (Fin.last G.numEdges) j))
    (c₂ : ∀ v, 𝟙_ C ⟶ lineObj ((subdivHalves (Fin.last G.numEdges)
      (subdivide G hg₁ H₁ ha₁ col₁ c₁).halfEdges v).map
        fun a : Fin (G.numEdges + 1 + 1) × Bool => (col₂ a.1, a.2)))
    (c : ∀ v : Fin (subdivide (subdivide G hg₁ H₁ ha₁ col₁ c₁) hg₂ H₂ hτ₂ col₂ c₂).numVertices,
      𝟙_ C ⟶ lineObj (otherEnds
        (subdivide (subdivide G hg₁ H₁ ha₁ col₁ c₁) hg₂ H₂ hτ₂ col₂ c₂).toGraphData
          middlePiece v))
    (hlo : a₀ < a) (hhi : a + (1 - a) * τ < b₀)
    (hkeep : ∀ v : Fin G.numVertices, HEq (c v.castSucc.castSucc) (G.vertexColour v)) :
    G.AgreeOutside (eraseEdgeGraph
      (subdivide (subdivide G hg₁ H₁ ha₁ col₁ c₁) hg₂ H₂ hτ₂ col₂ c₂) middlePiece c).toGraphData
        (h '' unitSquare) := by
  classical
  let G₁ := subdivide G hg₁ H₁ ha₁ col₁ c₁
  let G₂ := subdivide G₁ hg₂ H₂ hτ₂ col₂ c₂
  let B := eraseEdgeGraph G₂ middlePiece c
  have ha : a ∈ Ioo (0 : ℝ) 1 := ⟨H₁.zero_lt.trans ha₁.1, ha₁.2.trans H₁.lt_one⟩
  have hτ : τ ∈ Ioo (0 : ℝ) 1 := ⟨H₂.zero_lt.trans hτ₂.1, hτ₂.2.trans H₂.lt_one⟩
  set b := a + (1 - a) * τ with hb
  have hab : a < b := by nlinarith [ha.2, hτ.1]
  have hb1 : b < 1 := by nlinarith [ha.2, hτ.2]
  have hL := sub_pos.2 Hh.lt
  set ra := (a - a₀) / (b₀ - a₀) with hra
  set rb := (b - a₀) / (b₀ - a₀) with hrb
  have hra0 : 0 < ra := div_pos (by linarith) hL
  have hrab : ra < rb := div_lt_div_of_pos_right (by linarith) hL
  have hrb1 : rb < 1 := (div_lt_one hL).2 (by linarith)
  have hline : ∀ s ∈ Icc (0 : ℝ) 1, G.edge e (a₀ + (b₀ - a₀) * s) = h ⟨1 / 2, s⟩ := Hh.line
  have hlinea : G.edge e a = h ⟨1 / 2, ra⟩ := by
    rw [← hline ra ⟨hra0.le, (hrab.trans hrb1).le⟩, hra, mul_div_cancel₀ _ hL.ne', add_sub_cancel]
  have hlineb : G.edge e b = h ⟨1 / 2, rb⟩ := by
    rw [← hline rb ⟨(hra0.trans hrab).le, hrb1.le⟩, hrb, mul_div_cancel₀ _ hL.ne', add_sub_cancel]
  -- the edges and vertices of the cut graph
  have htail : ∀ t, G₂.edge (Fin.last (G.numEdges + 1)) t = G.edge e (b + (1 - b) * t) := fun t =>
      by
    refine (subdivData_edge_last G₁.toGraphData (Fin.last G.numEdges) τ col₂ c₂ t).trans
      ((subdivData_edge_last G.toGraphData e a col₁ c₁ _).trans (congrArg (G.edge e) ?_))
    ring
  have hhead : ∀ t, G₂.edge e.castSucc.castSucc t = G.edge e (a * t) := fun t =>
    (subdivData_edge_castSucc_of_ne G₁.toGraphData (Fin.last G.numEdges) τ col₂ c₂
      (Fin.castSucc_lt_last e).ne t).trans
      (subdivData_edge_castSucc_self G.toGraphData e a col₁ c₁ t)
  have hother : ∀ i, i ≠ e → ∀ t, G₂.edge i.castSucc.castSucc t = G.edge i t := fun i hi t =>
    (subdivData_edge_castSucc_of_ne G₁.toGraphData (Fin.last G.numEdges) τ col₂ c₂
      (Fin.castSucc_lt_last i).ne t).trans
      (subdivData_edge_castSucc_of_ne G.toGraphData e a col₁ c₁ hi t)
  have hcol : ∀ j, G₂.colour j = G.colour (subdivEdge e (subdivEdge (Fin.last G.numEdges) j)) :=
    fun j => (hcol₂ j).trans (hcol₁ _)
  have hwa : B.vertex (Fin.last G.numVertices).castSucc = h ⟨1 / 2, ra⟩ :=
    (subdivData_vertex_castSucc G₁.toGraphData (Fin.last G.numEdges) τ col₂ c₂ _).trans
      ((subdivData_vertex_last G.toGraphData e a col₁ c₁).trans hlinea)
  have hwb : B.vertex (Fin.last (G.numVertices + 1)) = h ⟨1 / 2, rb⟩ := by
    refine (subdivData_vertex_last G₁.toGraphData (Fin.last G.numEdges) τ col₂ c₂).trans ?_
    exact (subdivData_edge_last G.toGraphData e a col₁ c₁ τ).trans hlineb
  have hwv : ∀ v : Fin G.numVertices, B.vertex v.castSucc.castSucc = G.vertex v := fun v =>
    (subdivData_vertex_castSucc G₁.toGraphData (Fin.last G.numEdges) τ col₂ c₂ _).trans
      (subdivData_vertex_castSucc G.toGraphData e a col₁ c₁ v)
  -- outside the disc
  have hends : ∀ v : Fin G.numVertices,
      (B.halfEdges v.castSucc.castSucc).map
          (fun x => (keptEdge (middlePiece : Fin G₂.numEdges) x.1, x.2)) =
        (G.halfEdges v).map fun x => subdivHalf (Fin.last G.numEdges) (subdivHalf e x)
            := fun v => by
    erw [map_eraseEdgeData_halfEdges G₂.toGraphData middlePiece c v.castSucc.castSucc,
      subdivData_halfEdges_castSucc, subdivData_halfEdges_castSucc, otherHalves_middlePiece,
      List.map_map]
    rfl
  have hlc : ∀ v : Fin G.numVertices, B.ends v.castSucc.castSucc = G.ends v := fun v => by
    have h' := congrArg (List.map fun x : Fin (G.numEdges + 1 + 1) × Bool => (G₂.colour x.1, x.2))
      (hends v)
    rw [List.map_map, List.map_map] at h'
    refine h'.trans (List.map_congr_left fun x _ => ?_)
    refine Prod.ext ((hcol _).trans ?_) ((subdivHalf_snd _ _).trans (subdivHalf_snd _ _))
    show G.colour (subdivEdge e (subdivEdge (Fin.last G.numEdges)
      (subdivHalf (Fin.last G.numEdges) (subdivHalf e x)).1)) = _
    rw [subdivEdge_subdivHalf, subdivEdge_subdivHalf]
  have hgerm : ∀ x : Fin G.numEdges × Bool, ∃ r > 0, ∀ t,
      G₂.germ (subdivHalf (Fin.last G.numEdges) (subdivHalf e x)) t =
        G.germ x (r * t) := fun x => by
    refine ⟨_, mul_pos (sub_pos.2 (subdivInterval (e₀ := e) ha (subdivHalf e x).1).2.1)
      (sub_pos.2 (subdivInterval (e₀ := Fin.last G.numEdges) hτ
        (subdivHalf (Fin.last G.numEdges) (subdivHalf e x)).1).2.1), fun t => ?_⟩
    refine (germ_subdivHalf G₁.toGraphData (Fin.last G.numEdges) τ col₂ c₂ _ t).trans
      ((germ_subdivHalf G.toGraphData e a col₁ c₁ x _).trans ?_)
    exact congrArg (G.germ x) (mul_assoc _ _ _).symm
  have hout : ∀ x ∈ Icc a₀ b₀, G.edge e x ∈ h '' unitSquare := fun x hx =>
    ⟨⟨1 / 2, (x - a₀) / (b₀ - a₀)⟩, mid_mem_unitSquare ⟨div_nonneg (by linarith [hx.1]) hL.le,
      (div_le_one hL).2 (by linarith [hx.2])⟩, by
      rw [← hline _ ⟨div_nonneg (by linarith [hx.1]) hL.le,
        (div_le_one hL).2 (by linarith [hx.2])⟩, mul_div_cancel₀ _ hL.ne', add_sub_cancel]⟩
  refine 
    ⟨occursOutside_of_affine (fun i α β hα hαβ hβ hn => ?_) fun v hv => ?_,
      occursOutside_of_affine (fun j α β hα hαβ hβ hn => ?_) fun w hw => ?_⟩
  · rcases eq_or_ne i e with rfl | hne
    · have hside : β < a ∨ b < α := by
        by_contra hc
        rw [not_or, not_lt, not_lt] at hc
        refine hn (max α a) ⟨le_max_left _ _, max_le hαβ.le hc.1⟩ (hout _ ⟨?_, ?_⟩)
        · exact hlo.le.trans (le_max_right _ _)
        · exact max_le (hc.2.trans hhi.le) (hab.le.trans hhi.le)
      rcases hside with h' | h'
      · obtain ⟨j, hj⟩ := exists_keptEdge (castSucc_castSucc_ne_middlePiece i)
        refine ⟨j, 0, 1 / a, one_div_pos.2 ha.1, ?_, ?_, ?_, fun t _ => ?_⟩
        · rw [zero_add]; exact mul_nonneg (one_div_pos.2 ha.1).le hα
        · rw [zero_add, one_div_mul_eq_div, div_le_one ha.1]; exact h'.le
        · exact (congrArg G₂.colour hj).trans ((hcol _).trans (by simp))
        · refine (congrFun (congrArg G₂.edge hj) _).trans ((hhead _).trans ?_)
          congr 1
          field_simp [ha.1.ne']
          ring
      · obtain ⟨j, hj⟩ := exists_keptEdge (last_ne_middlePiece (n := G.numEdges))
        refine ⟨j, -b / (1 - b), 1 / (1 - b), one_div_pos.2 (by linarith), ?_, ?_, ?_,
          fun t _ => ?_⟩
        · rw [one_div_mul_eq_div, ← add_div]; exact div_nonneg (by linarith) (by linarith)
        · rw [one_div_mul_eq_div, ← add_div, div_le_one (by linarith)]; linarith
        · exact (congrArg G₂.colour hj).trans ((hcol _).trans (by simp))
        · refine (congrFun (congrArg G₂.edge hj) _).trans ((htail _).trans ?_)
          congr 1
          field_simp [show (1 - b) ≠ 0 by linarith]
          ring
    · obtain ⟨j, hj⟩ := exists_keptEdge (castSucc_castSucc_ne_middlePiece i)
      refine ⟨j, 0, 1, one_pos, by linarith, by linarith, ?_, fun t _ => ?_⟩
      · exact (congrArg G₂.colour hj).trans ((hcol _).trans (by simp))
      · exact (congrFun (congrArg G₂.edge hj) _).trans ((hother i hne _).trans (by simp))
  · refine ⟨v.castSucc.castSucc, hwv v, (hlc v).symm, eq_of_heq ((comp_eqToHom_heq _ _).trans
      ((hkeep v).symm.trans (comp_eqToHom_heq _ _).symm)), fun n x hx => ?_⟩
    obtain ⟨x', hx', he⟩ := exists_getElem?_of_map_eq (hends v).symm hx
    obtain ⟨r, hr, hg⟩ := hgerm x
    refine ⟨x', hx', 1 / r, one_div_pos.2 hr, fun t _ _ => ?_⟩
    refine (congrArg (fun z => G₂.germ z (1 / r * t)) he).trans ((hg _).trans ?_)
    congr 1
    field_simp [hr.ne']
  · let f := keptEdge (middlePiece : Fin G₂.numEdges) j
    obtain ⟨p₁, q₁, r₁⟩ := subdivInterval (e₀ := e) ha (subdivEdge (Fin.last G.numEdges) f)
    obtain ⟨p₂, q₂, r₂⟩ := subdivInterval (e₀ := Fin.last G.numEdges) hτ f
    set l₁ := subdivLo a (subdivEdge (Fin.last G.numEdges) f)
    set u₁ := subdivHi e a (subdivEdge (Fin.last G.numEdges) f)
    set l₂ := subdivLo τ f
    set u₂ := subdivHi (Fin.last G.numEdges) τ f
    refine ⟨subdivEdge e (subdivEdge (Fin.last G.numEdges) f), l₁ + (u₁ - l₁) * l₂,
      (u₁ - l₁) * (u₂ - l₂), mul_pos (sub_pos.2 q₁) (sub_pos.2 q₂), ?_, ?_, (hcol f).symm,
      fun t _ => ?_⟩
    · nlinarith [mul_nonneg (mul_nonneg (sub_pos.2 q₁).le (sub_pos.2 q₂).le) hα]
    · have h1 : l₂ + (u₂ - l₂) * β ≤ 1 := by nlinarith [sub_pos.2 q₂]
      nlinarith [mul_le_mul_of_nonneg_left h1 (sub_pos.2 q₁).le]
    · show G.edge _ _ = G.edge _ (l₁ + (u₁ - l₁) * (l₂ + (u₂ - l₂) * t))
      congr 1
      ring
  · have hnw : ∀ r : ℝ, r ∈ Icc (0 : ℝ) 1 → B.vertex w ≠ h ⟨1 / 2, r⟩ := fun r hr e' =>
      hw ⟨_, mid_mem_unitSquare hr, e'.symm⟩
    induction w using Fin.lastCases with
    | last => exact absurd hwb (hnw rb ⟨(hra0.trans hrab).le, hrb1.le⟩)
    | cast w =>
      induction w using Fin.lastCases with
      | last => exact absurd hwa (hnw ra ⟨hra0.le, (hrab.trans hrb1).le⟩)
      | cast v =>
        refine ⟨v, (hwv v).symm, hlc v, eq_of_heq ((comp_eqToHom_heq _ _).trans
          ((comp_eqToHom_heq _ _).trans (hkeep v))), fun n x hx => ?_⟩
        obtain ⟨x', hx', he⟩ := exists_getElem?_of_map_eq (hends v) hx
        obtain ⟨r, hr, hg⟩ := hgerm x'
        exact ⟨x', hx', r, hr, fun t _ _ =>
          ((congrArg (fun z => G₂.germ z t) he.symm).trans (hg t)).symm⟩

/-- **A strand cut in two.** -/
theorem netClass_eq_cutStrand {e : Fin G.numEdges} {h : ℂ → S} (hd : IsEmbeddedDisc σ U h)
    {a₀ b₀ : ℝ} (Hh : IsStraightStretch G.toGraphData h e a₀ b₀)
    {g₁ : ℂ → S} (hg₁ : IsEmbeddedDisc σ U g₁) {a₁ b₁ a : ℝ}
    (H₁ : IsStraightStretch G.toGraphData g₁ e a₁ b₁) (ha₁ : a ∈ Ioo a₁ b₁)
    (col₁ : Fin (G.numEdges + 1) → C) (hcol₁ : ∀ j, col₁ j = G.colour (subdivEdge e j))
    (c₁ : ∀ v, 𝟙_ C ⟶ lineObj ((subdivHalves e G.halfEdges v).map fun a => (col₁ a.1, a.2)))
    {g₂ : ℂ → S} (hg₂ : IsEmbeddedDisc σ U g₂) {a₂ b₂ τ : ℝ}
    (H₂ : IsStraightStretch (subdivide G hg₁ H₁ ha₁ col₁ c₁).toGraphData g₂
      (Fin.last G.numEdges) a₂ b₂) (hτ₂ : τ ∈ Ioo a₂ b₂)
    (col₂ : Fin (G.numEdges + 1 + 1) → C)
    (hcol₂ : ∀ j, col₂ j = col₁ (subdivEdge (Fin.last G.numEdges) j))
    (c₂ : ∀ v, 𝟙_ C ⟶ lineObj ((subdivHalves (Fin.last G.numEdges)
      (subdivide G hg₁ H₁ ha₁ col₁ c₁).halfEdges v).map
        fun a : Fin (G.numEdges + 1 + 1) × Bool => (col₂ a.1, a.2)))
    (c : ∀ v : Fin (subdivide (subdivide G hg₁ H₁ ha₁ col₁ c₁) hg₂ H₂ hτ₂ col₂ c₂).numVertices,
      𝟙_ C ⟶ lineObj (otherEnds
        (subdivide (subdivide G hg₁ H₁ ha₁ col₁ c₁) hg₂ H₂ hτ₂ col₂ c₂).toGraphData
          middlePiece v))
    (hlo : a₀ < a) (hhi : a + (1 - a) * τ < b₀)
    (hkeep : ∀ v : Fin G.numVertices, HEq (c v.castSucc.castSucc) (G.vertexColour v))
    {κt : 𝟙_ C ⟶ lineObj [(G.colour e, true)]} {κf : 𝟙_ C ⟶ lineObj [(G.colour e, false)]}
    (hbot : HEq (c (Fin.last G.numVertices).castSucc) κf)
    (htop : HEq (c (Fin.last (G.numVertices + 1))) κt)
    (hκ : glueLines [(G.colour e, true)] [] [(G.colour e, false)] κt κf =
      turnOn (G.colour e, true)) :
    netClass k σ (Finsupp.single G 1) =
      netClass k σ (Finsupp.single (eraseEdgeGraph
        (subdivide (subdivide G hg₁ H₁ ha₁ col₁ c₁) hg₂ H₂ hτ₂ col₂ c₂) middlePiece c) 1) := by
  classical
  let G₁ := subdivide G hg₁ H₁ ha₁ col₁ c₁
  let G₂ := subdivide G₁ hg₂ H₂ hτ₂ col₂ c₂
  let B := eraseEdgeGraph G₂ middlePiece c
  have ha : a ∈ Ioo (0 : ℝ) 1 := ⟨H₁.zero_lt.trans ha₁.1, ha₁.2.trans H₁.lt_one⟩
  have hτ : τ ∈ Ioo (0 : ℝ) 1 := ⟨H₂.zero_lt.trans hτ₂.1, hτ₂.2.trans H₂.lt_one⟩
  set b := a + (1 - a) * τ with hb
  have hab : a < b := by nlinarith [ha.2, hτ.1]
  have hb1 : b < 1 := by nlinarith [ha.2, hτ.2]
  have hL := sub_pos.2 Hh.lt
  set ra := (a - a₀) / (b₀ - a₀) with hra
  set rb := (b - a₀) / (b₀ - a₀) with hrb
  have hra0 : 0 < ra := div_pos (by linarith) hL
  have hrab : ra < rb := div_lt_div_of_pos_right (by linarith) hL
  have hrb1 : rb < 1 := (div_lt_one hL).2 (by linarith)
  have hline : ∀ s ∈ Icc (0 : ℝ) 1, G.edge e (a₀ + (b₀ - a₀) * s) = h ⟨1 / 2, s⟩ := Hh.line
  have hlinea : G.edge e a = h ⟨1 / 2, ra⟩ := by
    rw [← hline ra ⟨hra0.le, (hrab.trans hrb1).le⟩, hra, mul_div_cancel₀ _ hL.ne', add_sub_cancel]
  have hlineb : G.edge e b = h ⟨1 / 2, rb⟩ := by
    rw [← hline rb ⟨(hra0.trans hrab).le, hrb1.le⟩, hrb, mul_div_cancel₀ _ hL.ne', add_sub_cancel]
  -- the edges and vertices of the cut graph
  have hmid : ∀ j : Fin B.numEdges, keptEdge (middlePiece : Fin G₂.numEdges) j = Fin.last _ ∨
      ∃ i : Fin G.numEdges, keptEdge (middlePiece : Fin G₂.numEdges) j = i.castSucc.castSucc :=
    fun j => eq_piece_or_exists (keptEdge_ne (e₀ := (middlePiece : Fin G₂.numEdges)) j)
  have htail : ∀ t, G₂.edge (Fin.last (G.numEdges + 1)) t = G.edge e (b + (1 - b) * t) := fun t =>
      by
    refine (subdivData_edge_last G₁.toGraphData (Fin.last G.numEdges) τ col₂ c₂ t).trans
      ((subdivData_edge_last G.toGraphData e a col₁ c₁ _).trans (congrArg (G.edge e) ?_))
    ring
  have hhead : ∀ t, G₂.edge e.castSucc.castSucc t = G.edge e (a * t) := fun t =>
    (subdivData_edge_castSucc_of_ne G₁.toGraphData (Fin.last G.numEdges) τ col₂ c₂
      (Fin.castSucc_lt_last e).ne t).trans
      (subdivData_edge_castSucc_self G.toGraphData e a col₁ c₁ t)
  have hother : ∀ i, i ≠ e → ∀ t, G₂.edge i.castSucc.castSucc t = G.edge i t := fun i hi t =>
    (subdivData_edge_castSucc_of_ne G₁.toGraphData (Fin.last G.numEdges) τ col₂ c₂
      (Fin.castSucc_lt_last i).ne t).trans
      (subdivData_edge_castSucc_of_ne G.toGraphData e a col₁ c₁ hi t)
  have hcol : ∀ j, G₂.colour j = G.colour (subdivEdge e (subdivEdge (Fin.last G.numEdges) j)) :=
    fun j => (hcol₂ j).trans (hcol₁ _)
  have hwa : B.vertex (Fin.last G.numVertices).castSucc = h ⟨1 / 2, ra⟩ :=
    (subdivData_vertex_castSucc G₁.toGraphData (Fin.last G.numEdges) τ col₂ c₂ _).trans
      ((subdivData_vertex_last G.toGraphData e a col₁ c₁).trans hlinea)
  have hwb : B.vertex (Fin.last (G.numVertices + 1)) = h ⟨1 / 2, rb⟩ := by
    refine (subdivData_vertex_last G₁.toGraphData (Fin.last G.numEdges) τ col₂ c₂).trans ?_
    exact (subdivData_edge_last G.toGraphData e a col₁ c₁ τ).trans hlineb
  have hwv : ∀ v : Fin G.numVertices, B.vertex v.castSucc.castSucc = G.vertex v := fun v =>
    (subdivData_vertex_castSucc G₁.toGraphData (Fin.last G.numEdges) τ col₂ c₂ _).trans
      (subdivData_vertex_castSucc G.toGraphData e a col₁ c₁ v)
  have hvert : ∀ w : Fin B.numVertices, B.vertex w ∈ h '' unitSquare →
      w = (Fin.last G.numVertices).castSucc ∨ w = Fin.last (G.numVertices + 1) := by
    intro w hw
    induction w using Fin.lastCases with
    | last => exact .inr rfl
    | cast w =>
      induction w using Fin.lastCases with
      | last => exact .inl rfl
      | cast v => exact absurd (hwv v ▸ hw) (Hh.vertex v)
  -- the points of the cut graph on the stretch
  have hpts : ∀ (j : Fin B.numEdges) (t : ℝ), t ∈ Icc (0 : ℝ) 1 → ∀ z ∈ unitSquare,
      h z = B.edge j t → z.re = 1 / 2 ∧ ((z.im ∈ Icc rb 1) ∨ (z.im ∈ Icc 0 ra)) := by
    intro j t ht z hz hzt
    obtain hj | ⟨i, hj⟩ := hmid j <;>
      replace hzt := hzt.trans (congrFun (congrArg G₂.edge hj) t)
    · replace hzt := hzt.trans (htail t)
      obtain ⟨-, hI, rfl⟩ := Hh.eq_of_mem hd
        (show b + (1 - b) * t ∈ Icc (0 : ℝ) 1 from
          ⟨by nlinarith [ha.1, ht.1], by nlinarith [ht.2]⟩) hz hzt
      refine ⟨rfl, .inl ⟨div_le_div_of_nonneg_right (by nlinarith [ht.1]) hL.le, ?_⟩⟩
      exact hz.2.2
    rcases eq_or_ne i e with rfl | hne
    · replace hzt := hzt.trans (hhead t)
      obtain ⟨-, hI, rfl⟩ := Hh.eq_of_mem hd
        (show a * t ∈ Icc (0 : ℝ) 1 from ⟨mul_nonneg ha.1.le ht.1, mul_le_one₀ ha.2.le ht.1 ht.2⟩)
        hz hzt
      exact ⟨rfl, .inr ⟨hz.2.1, div_le_div_of_nonneg_right (by nlinarith [ht.2, ha.1]) hL.le⟩⟩
    · replace hzt := hzt.trans (hother i hne t)
      exact absurd (Hh.eq_of_mem hd ht hz hzt).1 hne
  let Z := G.colour e
  let top : Leg C := ⟨⟨1 / 2, 1⟩, (Z, true)⟩
  let bot : Leg C := ⟨⟨1 / 2, 0⟩, (Z, false)⟩
  have hG : HasValue G.toGraphData h unitSquare [top, bot] (turnOn (Z, true)) :=
    Hh.hasValue_strand hd
  -- the two loose ends
  set d := (ra + rb) / 2 with hd'
  have hup : {z : ℂ | (conj (-Complex.I) * z).re ≤ -d} = {z : ℂ | d ≤ z.im} := by ext z; simp
  have hdown : {z : ℂ | -d ≤ (conj (-Complex.I) * z).re} = {z : ℂ | z.im ≤ d} := by ext z; simp
  have hmI : ∀ r : ℝ, 0 < r → r < 1 → (⟨1 / 2, r⟩ : ℂ) ∈ interior unitSquare := fun r h0 h1 =>
    interior_unitSquare ▸ ⟨⟨by norm_num, by norm_num⟩, h0, h1⟩
  have hfrq : ∀ {x : ℂ} (P : Set ℂ), x ∈ frontier unitSquare → x ∈ P →
      x ∈ frontier (unitSquare ∩ P) := fun P hx hP =>
    ⟨subset_closure ⟨isPiece_unitSquare.frontier_subset hx, hP⟩,
      fun hi => hx.2 (interior_mono inter_subset_left hi)⟩
  have hseg : ∀ (r s' x : ℝ), (min r s' ≤ x ∧ x ≤ max r s') → r ≠ s' →
      (⟨1 / 2, x⟩ : ℂ) ∈ segment ℝ (⟨1 / 2, r⟩ : ℂ) ⟨1 / 2, s'⟩ := by
    intro r s' x hx hne
    refine mem_segment_iff_exists.2 ⟨(x - r) / (s' - r), ?_, ?_⟩
    · rcases lt_or_gt_of_ne hne with h' | h'
      · rw [min_eq_left h'.le, max_eq_right h'.le] at hx
        exact ⟨div_nonneg (by linarith) (by linarith),
          (div_le_one (by linarith)).2 (by linarith)⟩
      · rw [min_eq_right h'.le, max_eq_left h'.le] at hx
        exact ⟨div_nonneg_of_nonpos (by linarith) (by linarith),
          (div_le_one_of_neg (by linarith)).2 (by linarith)⟩
    · have hu := div_mul_cancel₀ (x - r) (sub_ne_zero.2 hne.symm)
      generalize (x - r) / (s' - r) = u at hu
      apply Complex.ext <;> simp
      · ring
      · linear_combination hu
  obtain ⟨⟨jt, βt⟩, hhalf₂, hxt⟩ : ∃ x : Fin B.numEdges × Bool,
      B.halfEdges (Fin.last (G.numVertices + 1)) = [x] ∧
        (keptEdge (middlePiece : Fin G₂.numEdges) x.1, x.2) = (Fin.last (G.numEdges + 1), true)
            := by
    refine List.map_eq_singleton_iff.1 ((map_eraseEdgeData_halfEdges G₂.toGraphData middlePiece c
      (Fin.last (G.numVertices + 1))).trans ?_)
    erw [subdivData_halfEdges_last]
    exact otherHalves_middlePiece_last
  obtain ⟨⟨jb, βb⟩, hhalf₁, hxb⟩ : ∃ x : Fin B.numEdges × Bool,
      B.halfEdges (Fin.last G.numVertices).castSucc = [x] ∧
        (keptEdge (middlePiece : Fin G₂.numEdges) x.1, x.2) = (e.castSucc.castSucc, false) := by
    refine List.map_eq_singleton_iff.1 ((map_eraseEdgeData_halfEdges G₂.toGraphData middlePiece c
      (Fin.last G.numVertices).castSucc).trans ?_)
    erw [subdivData_halfEdges_castSucc, subdivData_halfEdges_last]
    exact otherHalves_middlePiece_first e
  obtain ⟨hjt, rfl⟩ := Prod.mk.injEq .. ▸ hxt
  obtain ⟨hjb, rfl⟩ := Prod.mk.injEq .. ▸ hxb
  have he₂ : B.ends (Fin.last (G.numVertices + 1)) = [top].map Leg.colour := by
    refine (congrArg (List.map fun x : Fin B.numEdges × Bool => (B.colour x.1, x.2)) hhalf₂
        ).trans ?_
    show [(G₂.colour (keptEdge middlePiece jt), true)] = [(Z, true)]
    refine congrArg (fun z => [(z, true)]) (((congrArg G₂.colour hjt).trans (hcol _)).trans ?_)
    simp [Z]
  have he₁ : B.ends (Fin.last G.numVertices).castSucc = [bot].map Leg.colour := by
    refine (congrArg (List.map fun x : Fin B.numEdges × Bool => (B.colour x.1, x.2)) hhalf₁
        ).trans ?_
    show [(G₂.colour (keptEdge middlePiece jb), false)] = [(Z, false)]
    refine congrArg (fun z => [(z, false)]) (((congrArg G₂.colour hjb).trans (hcol _)).trans ?_)
    simp [Z]
  have hs₂ : B.IsStar h (unitSquare ∩ {z | d ≤ z.im}) (Fin.last (G.numVertices + 1))
      ⟨1 / 2, rb⟩ [(⟨1 / 2, 1⟩ : ℂ)] := by
    refine ⟨?_, fun z hz => ?_, ?_, hwb, fun i x z hx hz => ?_, fun w hw => ?_,
      fun j t ht hjt => ?_⟩
    · rw [interior_inter, Complex.interior_setOfPred_le_im]
      exact ⟨hmI rb (hra0.trans hrab) hrb1, by show d < rb; linarith⟩
    · obtain rfl := List.mem_singleton.1 hz
      exact hfrq _ (verticalEnds_mem_frontier (by simp [verticalEnds]))
        (show d ≤ (1 : ℝ) by linarith)
    · rw [hhalf₂]
      rfl
    · rw [hhalf₂] at hx
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hx
      obtain rfl : i = 0 := by simpa using hi
      obtain rfl : (⟨1 / 2, 1⟩ : ℂ) = z := by simpa using hz
      have hk : 0 < (b₀ - b) / (1 - b) := div_pos (by linarith) (by linarith)
      refine ⟨fun t => (b₀ - b) / (1 - b) * t, mul_zero _,
        (strictMono_mul_left_of_pos hk).strictMonoOn _, by fun_prop,
        fun t ht => ⟨mul_nonneg hk.le ht.1,
          mul_le_one₀ ((div_le_one (by linarith)).2 (by linarith [Hh.lt_one])) ht.1 ht.2⟩,
        fun t ht => ?_⟩
      refine (congrFun (congrArg G₂.edge hjt) ((b₀ - b) / (1 - b) * t)).trans ((htail _).trans ?_)
      rw [show b + (1 - b) * ((b₀ - b) / (1 - b) * t) = a₀ + (b₀ - a₀) * (rb + (1 - rb) * t) by
        rw [hrb]; field_simp [show (1 - b) ≠ 0 by linarith]; ring,
        hline _ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩]
      congr 1
      apply Complex.ext <;> simp <;> ring
    · obtain ⟨z, ⟨hz, hzd⟩, hzw⟩ := hw
      rcases hvert w ⟨z, hz, hzw⟩ with rfl | rfl
      · rw [hwa] at hzw
        rw [hd.injOn hz (interior_subset (hmI ra hra0 (hrab.trans hrb1))) hzw] at hzd
        exact absurd (show d ≤ ra from hzd) (by linarith)
      · rfl
    · obtain ⟨z, ⟨hz, hzd⟩, hzt⟩ := hjt
      refine ⟨_, List.mem_singleton.2 rfl, z, ?_, hzt⟩
      obtain ⟨hre, hI | hI⟩ := hpts j t ht z hz hzt
      · rw [show z = ⟨1 / 2, z.im⟩ from Complex.ext hre rfl]
        exact hseg rb 1 _ ⟨(min_le_left _ _).trans hI.1, hI.2.trans (le_max_right _ _)⟩ hrb1.ne
      · exact absurd (show d ≤ z.im from hzd) (by linarith [hI.2])
  have hs₁ : B.IsStar h (unitSquare ∩ {z | z.im ≤ d}) (Fin.last G.numVertices).castSucc
      ⟨1 / 2, ra⟩ [(⟨1 / 2, 0⟩ : ℂ)] := by
    refine ⟨?_, fun z hz => ?_, ?_, hwa, fun i x z hx hz => ?_, fun w hw => ?_,
      fun j t ht hjt => ?_⟩
    · rw [interior_inter, Complex.interior_setOfPred_im_le]
      exact ⟨hmI ra hra0 (hrab.trans hrb1), by show ra < d; linarith⟩
    · obtain rfl := List.mem_singleton.1 hz
      exact hfrq _ (verticalEnds_mem_frontier (by simp [verticalEnds]))
        (show (0 : ℝ) ≤ d by linarith)
    · rw [hhalf₁]
      rfl
    · rw [hhalf₁] at hx
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hx
      obtain rfl : i = 0 := by simpa using hi
      obtain rfl : (⟨1 / 2, 0⟩ : ℂ) = z := by simpa using hz
      have hk : 0 < (a - a₀) / a := div_pos (by linarith) ha.1
      refine ⟨fun t => (a - a₀) / a * t, mul_zero _,
        (strictMono_mul_left_of_pos hk).strictMonoOn _, by fun_prop,
        fun t ht => ⟨mul_nonneg hk.le ht.1,
          mul_le_one₀ ((div_le_one ha.1).2 (by linarith [Hh.zero_lt])) ht.1 ht.2⟩,
        fun t ht => ?_⟩
      refine (congrFun (congrArg G₂.edge hjb) (1 - (a - a₀) / a * t)).trans ((hhead _).trans ?_)
      rw [show a * (1 - (a - a₀) / a * t) = a₀ + (b₀ - a₀) * (ra * (1 - t)) by
        rw [hra]; field_simp [ha.1.ne']; ring,
        hline _ ⟨mul_nonneg hra0.le (by linarith [ht.2]),
          mul_le_one₀ (hrab.trans hrb1).le (by linarith [ht.2]) (by linarith [ht.1])⟩]
      congr 1
      apply Complex.ext <;> simp <;> ring
    · obtain ⟨z, ⟨hz, hzd⟩, hzw⟩ := hw
      rcases hvert w ⟨z, hz, hzw⟩ with rfl | rfl
      · rfl
      · rw [hwb] at hzw
        rw [hd.injOn hz (interior_subset (hmI rb (hra0.trans hrab) hrb1)) hzw] at hzd
        exact absurd (show rb ≤ d from hzd) (by linarith)
    · obtain ⟨z, ⟨hz, hzd⟩, hzt⟩ := hjt
      refine ⟨_, List.mem_singleton.2 rfl, z, ?_, hzt⟩
      obtain ⟨hre, hI | hI⟩ := hpts j t ht z hz hzt
      · exact absurd (show z.im ≤ d from hzd) (by linarith [hI.1])
      · rw [show z = ⟨1 / 2, z.im⟩ from Complex.ext hre rfl]
        exact hseg ra 0 _ ⟨(min_le_right _ _).trans hI.1, hI.2.trans (le_max_left _ _)⟩ hra0.ne'
  have v₂ : HasValue B.toGraphData h (unitSquare ∩ {z | (conj (-Complex.I) * z).re ≤ -d}) [top]
      κt := by
    rw [hup]
    refine (congrArg (HasValue B.toGraphData h _ [top]) ?_).mp (.vertex _ _ he₂ hs₂)
    exact eq_of_heq (((comp_eqToHom_heq _ _).trans (comp_eqToHom_heq _ _)).trans htop)
  have v₁ : HasValue B.toGraphData h (unitSquare ∩ {z | -d ≤ (conj (-Complex.I) * z).re}) [bot]
      κf := by
    rw [hdown]
    refine (congrArg (HasValue B.toGraphData h _ [bot]) ?_).mp (.vertex _ _ he₁ hs₁)
    exact eq_of_heq (((comp_eqToHom_heq _ _).trans (comp_eqToHom_heq _ _)).trans hbot)
  have hB : HasValue B.toGraphData h unitSquare [top, bot] (turnOn (Z, true)) := by
    have hcut := HasValue.cut (U := [top]) (X := []) (W := [bot]) (-Complex.I) (-d)
      (List.append_nil [top]).symm rfl (neg_ne_zero.2 Complex.I_ne_zero) (fun x hx => by simp at hx)
      (fun x hx => ?_) .nil ⟨⟨1 / 2, d⟩, hmI d (by linarith) (by linarith), ⟨1, d⟩, ?_, ⟨0, d⟩, ?_,
        by simp, by simp, by simp, ?_⟩ v₂ v₁
    · refine (congrArg (HasValue B.toGraphData h unitSquare [top, bot]) ?_).mp hcut
      refine Eq.trans ?_ hκ
      erw [Category.comp_id, Category.comp_id, Category.comp_id]
      rfl
    · simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [top, bot] <;> linarith
    · refine ⟨subset_closure ⟨⟨zero_le_one, le_rfl⟩, by linarith, by linarith⟩, fun hi => ?_⟩
      rw [interior_unitSquare] at hi
      exact lt_irrefl _ hi.1.2
    · refine ⟨subset_closure ⟨⟨le_rfl, zero_le_one⟩, by linarith, by linarith⟩, fun hi => ?_⟩
      rw [interior_unitSquare] at hi
      exact lt_irrefl _ hi.1.1
    · have e1 : -(((⟨1 / 2, 1⟩ : ℂ) - ⟨1 / 2, d⟩) / (⟨1, d⟩ - ⟨1 / 2, d⟩)) =
          ((2 * (1 - d) : ℝ) : ℂ) * -Complex.I := by
        (apply Complex.ext <;> simp [Complex.div_re, Complex.div_im, Complex.normSq]); ring
      have e2 : -(((⟨0, d⟩ : ℂ) - ⟨1 / 2, d⟩) / (⟨1, d⟩ - ⟨1 / 2, d⟩)) = 1 := by
        apply Complex.ext <;> norm_num [Complex.div_re, Complex.div_im, Complex.normSq]
      have e3 : -(((⟨1 / 2, 0⟩ : ℂ) - ⟨1 / 2, d⟩) / (⟨1, d⟩ - ⟨1 / 2, d⟩)) =
          ((2 * d : ℝ) : ℂ) * Complex.I := by
        (apply Complex.ext <;> simp [Complex.div_re, Complex.div_im, Complex.normSq]); ring
      simp only [List.map_cons, List.map_nil, List.singleton_append, List.pairwise_cons,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, IsEmpty.forall_iff,
        forall_const, and_true, List.Pairwise.nil, top, bot, e1, e2, e3,
        Complex.arg_real_mul _ (show (0 : ℝ) < 2 * (1 - d) by linarith),
        Complex.arg_real_mul _ (show (0 : ℝ) < 2 * d by linarith), Complex.arg_neg_I,
        Complex.arg_I, Complex.arg_one]
      constructor <;> [constructor; skip] <;> linarith [Real.pi_pos]
  exact netClass_eq_of_hasValue hd hG hB
    (agreeOutside_cutStrand Hh hg₁ H₁ ha₁ col₁ hcol₁ c₁ hg₂ H₂ hτ₂ col₂ hcol₂ c₂ c hlo hhi
      hkeep)

end BordismPresentation.StringNets
