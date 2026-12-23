import Canon.Lemmas.BordismPresentation.StringNet.Marked.CrossGlue
import Canon.Lemmas.BordismPresentation.StringNet.Marked.MarkedCorner

/-!
# A marked polygon with a strand across the edge from the marked point

If a strand crosses the edge from the marked point before the vertex of the polygon, the value of
the polygon is the value of the vertex with this strand round it.

## Main results

* `BordismPresentation.StringNets.hasValue_starLegs`: the value of a vertex alone.
* `BordismPresentation.StringNets.hasValue_crossedCorner`: the vertex and the crossing.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped ComplexConjugate

universe s r v u

/-- A rotation that keeps the two parts of a list apart is the identity. -/
theorem eq_of_isRotated_append {α : Type*} {p : α → Prop} {V W V' W' : List α}
    (hV : ∀ x ∈ V, p x) (hW : ∀ x ∈ W, ¬ p x) (hV' : ∀ x ∈ V', p x) (hW' : ∀ x ∈ W', ¬ p x)
    (h1 : V' ≠ []) (h2 : W' ≠ []) (h : (V ++ W) ~r (V' ++ W')) : V = V' ∧ W = W' := by
  classical
  have key : V ++ W = V' ++ W' → V = V' ∧ W = W' := fun e => by
    have h3 := congrArg (List.filter fun x => decide (p x)) e
    have h4 : ∀ {P Q : List α}, (∀ x ∈ P, p x) → (∀ x ∈ Q, ¬ p x) →
        (P ++ Q).filter (fun x => decide (p x)) = P := fun hP hQ => by
      rw [List.filter_append, List.filter_eq_self.2 fun x hx => decide_eq_true (hP x hx),
        List.filter_eq_nil_iff.2 fun x hx => by simpa using hQ x hx, List.append_nil]
    rw [h4 hV hW, h4 hV' hW'] at h3
    exact ⟨h3, List.append_cancel_left (h3 ▸ e)⟩
  obtain ⟨i, hi⟩ := h
  rw [List.rotate_eq_drop_append_take_mod] at hi
  have hAB := List.take_append_drop (i % (V ++ W).length) (V ++ W)
  generalize (V ++ W).take (i % (V ++ W).length) = A at hi hAB
  generalize (V ++ W).drop (i % (V ++ W).length) = B at hi hAB
  rcases List.append_eq_append_iff.1 hAB with ⟨T, rfl, rfl⟩ | ⟨T, rfl, rfl⟩
  · rcases A with - | ⟨x, A⟩
    · exact key (by simpa using hi)
    · have h3 := congrArg List.getLast? hi
      rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_append_of_ne_nil _ h2,
        List.getLast?_eq_some_getLast (List.cons_ne_nil x A), List.getLast?_eq_some_getLast h2,
        Option.some_inj] at h3
      exact absurd (hV _ (List.mem_append_left T (List.getLast_mem (List.cons_ne_nil x A))))
        (h3 ▸ hW' _ (List.getLast_mem h2))
  · rcases B with - | ⟨x, B⟩
    · exact key (by simpa using hi)
    · obtain ⟨y, V', rfl⟩ := List.exists_cons_of_ne_nil h1
      obtain rfl : x = y := (List.cons.inj hi).1
      exact absurd (hV' x List.mem_cons_self) (hW x (List.mem_append_right T List.mem_cons_self))

/-- A list without repetitions of one item. -/
theorem eq_singleton_of_nodup {α : Type*} {l : List α} {a : α} (hn : l.Nodup) (ha : a ∈ l)
    (h : ∀ b ∈ l, b = a) : l = [a] := by
  rw [List.eq_replicate_of_mem h] at hn ⊢
  rw [List.nodup_replicate] at hn
  rw [hn.antisymm (List.length_pos_of_mem ha)]
  rfl

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- Without arcs the value of a vertex is its colour. -/
theorem cornerCups_false {J : Type r} (A : C) (x : J → C × Bool) (l : List J) (j : J)
    (ψ : 𝟙_ C ⟶ lineObj ((l ++ [j]).map x)) :
    HEq (cornerCups A x (fun _ => false) l j ψ) ψ := by
  have h1 := cornerCups_eq_insertArcs A x (fun _ => false) (l := l) (j := j) rfl ψ (by simp)
  obtain ⟨h, e⟩ := blockLift_eq_castIso (o := lineLetter) (fun i : J =>
    inWord (o := lineLetter) (X := []) (L := [x i]) (L' := [x i] ++ cupLegs A false) [x i] []
      (by simp) (by simp) (cornerArc A false)) (l := l ++ [j]) fun i _ => ⟨rfl, inWord_id _ _ _ _⟩
  refine (comp_eqToHom_heq _ _).symm.trans ((heq_of_eq h1).trans ?_)
  refine (heq_of_eq (congrArg (fun z => ψ ≫ castLine List.map_eq_flatMap ≫ z) e)).trans ?_
  rw [← castLine_eq]
  simp [castLine]

/-- The value of the two sides of a cut between the crossing and the vertex, turned. -/
theorem rotateLine_crossing_heq (A : C) (y : Center C) {L L' : List (C × Bool)} (hL : L = L')
    (g : y.1 ⟶ lineObj L)
    (c₁ : 𝟙_ C ⟶ lineObj ([(A, true), (y.1, false), (A, false)] ++ [(y.1, true)]))
    (h₁ : rotateLine (A, true) [(y.1, false), (A, false), (y.1, true)] c₁ =
      letterCrossing y (A, false)) {N : List (C × Bool)}
    (k₁ : [(A, true), (y.1, false), (A, false)] ++ [(y.1, true)] =
      [(A, true), (y.1, false), (A, false)] ++ [(y.1, true)])
    (k₂ : (y.1, false) :: L = (y.1, false) :: L')
    (k₃ : (y.1, false) :: L' = oppositeLine [(y.1, true)] ++ L')
    (k₄ : [(A, true), (y.1, false), (A, false)] ++ L' =
      (A, true) :: ([(y.1, false), (A, false)] ++ L'))
    (k₅ : ([(y.1, false), (A, false)] ++ L') ++ [(A, true)] = N) :
    HEq (rotateLine (A, true) ([(y.1, false), (A, false)] ++ L')
        (glueLines [(A, true), (y.1, false), (A, false)] [(y.1, true)] L' (c₁ ≫ castLine k₁)
          ((bendDisc (some y) g ≫ castLine k₂) ≫ castLine k₃) ≫ castLine k₄) ≫ castLine k₅)
      (bendDisc (some y) (crossArc A y g true)) := by
  subst hL k₅
  refine heq_of_eq ((Category.comp_id _).trans ?_)
  refine Eq.trans ?_ (rotateLine_glueLines_letterCrossing A y g c₁ h₁)
  congr 1
  refine (Category.comp_id _).trans ?_
  exact congrArg₂ (glueLines [(A, true), (y.1, false), (A, false)] [(y.1, true)] L)
    (Category.comp_id c₁) ((Category.comp_id _).trans (Category.comp_id _))

open scoped Manifold

variable {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U U' : Set S}
  {h : ℂ → S} {Q : Set ℂ}

/-- **The value of a vertex alone** whose half-edges leave the piece by the legs is its colour. -/
theorem hasValue_starLegs (hC : IsUnitCentral C) (G : ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U h) (hQ : IsPiece Q) {v : Fin G.numVertices}
    (hvQ : G.vertex v ∈ h '' Q) (hone : ∀ w, G.vertex w ∈ h '' Q → w = v)
    (l : List ((Fin G.numEdges × Bool) × Leg C)) (j : (Fin G.numEdges × Bool) × Leg C)
    (hhe : G.halfEdges v = (l ++ [j]).map Prod.fst)
    (he : G.ends v = ((l ++ [j]).map Prod.snd).map Leg.colour)
    (hstar : ∀ i ∈ l ++ [j], ∃ τ ∈ Icc (0 : ℝ) 1, G.germ i.1 τ = h i.2.point ∧
      G.germ i.1 '' Icc 0 τ ⊆ h '' Q)
    (H : HasLegs G.toGraphData h Q ((l ++ [j]).map Prod.snd)) :
    HasValue G.toGraphData h Q ((l ++ [j]).map Prod.snd) (G.vertexColour v ≫ castLine he) := by
  have hwhole : ∀ e, ¬ G.edge e '' Icc 0 1 ⊆ h '' Q := by
    intro e hsub
    have hm : (e, true) ∈ G.halfEdges v := (G.mem_halfEdges v (e, true)).2
      (hone (G.source e) (hsub ⟨0, by simp, G.edge_zero e⟩))
    rw [hhe, List.mem_map] at hm
    obtain ⟨i, hi, hi'⟩ := hm
    obtain ⟨τ, hτ, hg, -⟩ := hstar i hi
    exact H.not_edge_subset hQ (List.mem_map_of_mem hi) hτ hg (by rw [hi']; exact hsub)
  have hl : cornerLegs (𝟙_ C) (fun i : (Fin G.numEdges × Bool) × Leg C => i.2.colour)
      (fun _ => false) (fun i => i.2.point) (fun i => i.2.point) (fun i => i.2.point) l j =
        (l ++ [j]).map Prod.snd := by
    simp [cornerRow, List.map_eq_flatMap]
  have hv := hasValue_cornerLegs hC G hd hQ hvQ hone hwhole (𝟙_ C) (fun i => i.2.colour)
    (fun _ => false) l j Prod.fst (fun i => i.2.point) (fun i => i.2.point) (fun i => i.2.point) hhe
    (he.trans (List.map_map ..)) hstar (fun _ _ h => absurd h Bool.false_ne_true) (hl.symm ▸ H)
  exact hasValue_congr hv hl _ _ ((comp_eqToHom_heq _ _).trans ((cornerCups_false ..).trans
    (comp_eqToHom_heq _ _)))

/-- **The value of a vertex with an edge from a marked point that a strand crosses.**  The strand
`l` starts and ends at the crossing `q` on the edge and leaves the square by its two ends. A strip
of the square, in which there is only the edge between the two vertices, separates the crossing
from the vertex. -/
theorem hasValue_crossedCorner (hC : IsUnitCentral C) (G : ColouredGraph C σ U')
    (hd : IsEmbeddedDisc σ U h) {q v : Fin G.numVertices} {e l e₀ e' : Fin G.numEdges}
    {q₀ v₀ n : ℂ} {b₁ b₂ : ℝ} (hn : n ≠ 0) (hb : b₁ < b₂)
    (hq : q₀ ∈ unitSquare ∧ (conj n * q₀).re ≤ b₁ ∧ G.vertex q = h q₀)
    (hv : v₀ ∈ unitSquare ∧ b₂ ≤ (conj n * v₀).re ∧ G.vertex v = h v₀)
    (hone : ∀ w, G.vertex w ∈ h '' unitSquare → w = q ∨ w = v)
    (hstrip : ∀ z ∈ unitSquare, (conj n * z).re ∈ Icc b₁ b₂ → h z ∈ G.support →
      z ∈ segment ℝ q₀ v₀)
    (hlead : ∀ z ∈ segment ℝ q₀ v₀, (conj n * z).re ∈ Ioo b₁ b₂ →
      ∃ τ ∈ Icc (0 : ℝ) 1, G.germ (e', false) τ = h z ∧
        G.germ (e', false) '' Icc 0 τ ⊆ h '' segment ℝ z v₀)
    (A : C) (y : Center C) (hhq : G.halfEdges q = [(e, false), (l, false), (e₀, true), (l, true)])
    (heq : G.ends q = [(y.1, false), (A, false), (y.1, true), (A, true)])
    (hcq : G.vertexColour q ≫ castLine heq = letterCrossing y (A, false)) {J : Type r}
    (x : J → C × Bool) (t : J → Bool) (w : List J) (j : J) (hj : t j = false)
    (a : J → Fin G.numEdges × Bool) (z₁ z₂ z₃ : ℂ) (star stop start : J → ℂ)
    (hhv : G.halfEdges v = (e', false) :: (w ++ [j]).map a)
    (hev : G.ends v = (y.1, false) :: (w ++ [j]).map x)
    {ψ : y.1 ⟶ lineObj ((w ++ [j]).map x)}
    (hcv : G.vertexColour v ≫ castLine hev = bendDisc (some y) ψ)
    (hlow : ∀ c ∈ [((e, false), z₁), ((l, false), z₂), ((l, true), z₃)], ∃ τ ∈ Icc (0 : ℝ) 1,
      G.germ c.1 τ = h c.2 ∧ G.germ c.1 '' Icc 0 τ ⊆ h '' (unitSquare ∩ lowerSide n b₁))
    (hstar : ∀ i ∈ w ++ [j], ∃ τ ∈ Icc (0 : ℝ) 1, G.germ (a i) τ = h (star i) ∧
      G.germ (a i) '' Icc 0 τ ⊆ h '' (unitSquare ∩ upperSide n b₂))
    (harc : ∀ i ∈ w ++ [j], t i = true → ∃ e, ∃ τ₀ ∈ Icc (0 : ℝ) 1, ∃ τ₁ ∈ Icc (0 : ℝ) 1,
      τ₀ < τ₁ ∧ G.edge e τ₀ = h (start i) ∧ G.edge e τ₁ = h (stop i) ∧
        G.edge e '' Icc τ₀ τ₁ ⊆ h '' (unitSquare ∩ upperSide n b₂))
    (H : HasLegs G.toGraphData h unitSquare (⟨z₁, (y.1, false)⟩ :: ⟨z₂, (A, false)⟩ ::
      (arcLegs A x t star stop start (w ++ [j]) ++ [⟨z₃, (A, true)⟩]))) :
    HasValue G.toGraphData h unitSquare (⟨z₁, (y.1, false)⟩ :: ⟨z₂, (A, false)⟩ ::
        (arcLegs A x t star stop start (w ++ [j]) ++ [⟨z₃, (A, true)⟩]))
      (bendDisc (some y) (crossArc A y
          (ψ ≫ castLine (List.map_eq_flatMap ..) ≫ insertArcs A x t (w ++ [j])) true) ≫
        castLine (show (y.1, false) :: ([(A, false)] ++
            (((w ++ [j]).flatMap fun i => [x i] ++ cupLegs A (t i)) ++ [(A, true)])) = _ by
          simp only [List.map_cons, List.map_append, List.map_nil, map_colour_arcLegs]
          rfl)) := by
  have hQ := isPiece_unitSquare
  have hi : (interior unitSquare).Nonempty := ⟨squareCentre, squareCentre_mem_interior⟩
  have hn' : conj n ≠ 0 := by simpa using hn
  -- both vertices are inside the square
  have hqi : q₀ ∈ interior unitSquare := by_contra fun hni =>
    H.vertex_ne q₀ ⟨subset_closure hq.1, hni⟩ q hq.2.2
  have hvi : v₀ ∈ interior unitSquare := by_contra fun hni =>
    H.vertex_ne v₀ ⟨subset_closure hv.1, hni⟩ v hv.2.2
  have hseg : segment ℝ q₀ v₀ ⊆ interior unitSquare := hQ.convex.interior.segment_subset hqi hvi
  -- a generic line between them
  obtain ⟨B, hB, hsides⟩ := exists_badPoints G hd
  obtain ⟨b, hbI, hbB⟩ : ∃ b ∈ Ioo b₁ b₂, ∀ z ∈ B, (conj n * z).re ≠ b := by
    obtain ⟨b, hb, hb'⟩ := (Ioo_infinite hb).exists_notMem_finite
      (hB.image fun z => (conj n * z).re)
    exact ⟨b, hb, fun z hz e => hb' ⟨z, hz, e⟩⟩
  -- it crosses the edge once
  have hline : ∀ s : ℝ, (conj n * AffineMap.lineMap q₀ v₀ s).re =
      (conj n * q₀).re + s * ((conj n * v₀).re - (conj n * q₀).re) := fun s => by
    rw [AffineMap.lineMap_apply_module', Complex.real_smul, mul_add, Complex.add_re,
      mul_left_comm, Complex.re_ofReal_mul, mul_sub, Complex.sub_re]
    ring
  have hpos : 0 < (conj n * v₀).re - (conj n * q₀).re := by linarith [hq.2.1, hv.2.1]
  obtain ⟨w₀, hw₀, hw₀b, huniq⟩ : ∃ z ∈ segment ℝ q₀ v₀, (conj n * z).re = b ∧
      ∀ z' ∈ segment ℝ q₀ v₀, (conj n * z').re = b → z' = z := by
    rw [segment_eq_image_lineMap]
    refine ⟨_, ⟨(b - (conj n * q₀).re) / ((conj n * v₀).re - (conj n * q₀).re), ⟨?_, ?_⟩, rfl⟩,
      ?_, ?_⟩
    · exact div_nonneg (by linarith [hq.2.1, hbI.1]) hpos.le
    · exact (div_le_one hpos).2 (by linarith [hv.2.1, hbI.2])
    · rw [hline, div_mul_cancel₀ _ hpos.ne', add_sub_cancel]
    · rintro _ ⟨s, -, rfl⟩ hs
      rw [hline] at hs
      rw [← hs, add_sub_cancel_left, mul_div_cancel_right₀ _ hpos.ne']
  have hfr : ∀ z ∈ frontier unitSquare, h z ∈ G.support → (conj n * z).re ≠ b := fun z hz hs e =>
    hz.2 (hseg (hstrip z (hQ.frontier_subset hz) (e ▸ Ioo_subset_Icc_self hbI) hs))
  have hl : ∃ m ∈ interior unitSquare, (conj n * m).re = b := ⟨w₀, hseg hw₀, hw₀b⟩
  obtain ⟨t₁, t₂⟩ := hsides unitSquare hQ (isTransverse_of_hasLegs G hd hQ hi H) n b hn hl hbB hfr
  obtain ⟨L₁, c₁, u₁⟩ := exists_hasValue G hd (hQ.inter_lowerSide n b) t₁
  obtain ⟨L₂, c₂, u₂⟩ := exists_hasValue G hd (hQ.inter_upperSide n b) t₂
  have H₁ := hasLegs_of_hasValue G hd u₁ (hQ.inter_lowerSide n b)
  have H₂ := hasLegs_of_hasValue G hd u₂ (hQ.inter_upperSide n b)
  obtain ⟨V, X, W, hc, r₁, r₂, H₃⟩ := exists_cutLegs G hd hQ hn hl H₁ H₂ hfr
  -- the legs on both sides
  have hside : ∀ {z : ℂ} {T : Set ℂ}, z ∈ frontier unitSquare → h z ∈ h '' (unitSquare ∩ T) →
      z ∈ T := by
    rintro z T hz ⟨z', hz', e⟩
    exact hd.injOn hz'.1 (hQ.frontier_subset hz) e ▸ hz'.2
  have hz : ∀ c ∈ [((e, false), z₁), ((l, false), z₂), ((l, true), z₃)],
      c.2 ∈ frontier unitSquare → (conj n * c.2).re < b := by
    intro c hc' hcf
    obtain ⟨τ, hτ, hg, hsub⟩ := hlow c hc'
    exact (hside hcf (hg ▸ hsub ⟨τ, right_mem_Icc.2 hτ.1, rfl⟩) : (conj n * c.2).re ≤ b₁).trans_lt
      hbI.1
  have hr : V ++ W ~r [⟨z₃, (A, true)⟩, ⟨z₁, (y.1, false)⟩, ⟨z₂, (A, false)⟩] ++
      arcLegs A x t star stop start (w ++ [j]) :=
    (H₃.isRotated G hi H).trans (List.isRotated_append (l := _ :: _ :: _) (l' := [_]))
  have hVW : V = [⟨z₃, (A, true)⟩, ⟨z₁, (y.1, false)⟩, ⟨z₂, (A, false)⟩] ∧
      W = arcLegs A x t star stop start (w ++ [j]) := by
    refine eq_of_isRotated_append (p := fun x : Leg C => (conj n * x.point).re < b)
      (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (by simp) ?_ hr
    · have h1 := ((hQ.inter_lowerSide n b).frontier_subset
        (H₁.mem_frontier x (r₁.mem_iff.2 (List.mem_append_left X hx)))).2
      exact lt_of_le_of_ne h1 (hc.off_line x (List.mem_append_left W hx))
    · exact not_lt.2 ((hQ.inter_upperSide n b).frontier_subset
        (H₂.mem_frontier x (r₂.mem_iff.2 (List.mem_append_right _ hx)))).2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact hz ((l, true), z₃) (by simp) (H.mem_frontier ⟨z₃, (A, true)⟩ (by simp))
      · exact hz ((e, false), z₁) (by simp) (H.mem_frontier ⟨z₁, (y.1, false)⟩ (by simp))
      · exact hz ((l, false), z₂) (by simp) (H.mem_frontier ⟨z₂, (A, false)⟩ (by simp))
    · have hxf := H.mem_frontier x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_left _ hx)))
      obtain ⟨i, hi, hx⟩ := List.mem_flatMap.1 hx
      have hup : x.point ∈ upperSide n b₂ := by
        rcases List.mem_cons.1 hx with rfl | hx
        · obtain ⟨τ, hτ, hg, hsub⟩ := hstar i hi
          exact hside hxf (hg ▸ hsub ⟨τ, right_mem_Icc.2 hτ.1, rfl⟩)
        · cases hti : t i
          · simp [hti] at hx
          · obtain ⟨e, τ₀, hτ₀, τ₁, hτ₁, hlt, h₀, h₁, hsub⟩ := harc i hi hti
            simp only [hti, cond_true, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact hside hxf (h₁ ▸ hsub ⟨τ₁, right_mem_Icc.2 hlt.le, rfl⟩)
            · exact hside hxf (h₀ ▸ hsub ⟨τ₀, left_mem_Icc.2 hlt.le, rfl⟩)
      exact not_lt.2 (hbI.2.le.trans hup)
    · simp [arcLegs]
  obtain ⟨rfl, rfl⟩ := hVW
  -- the leg on the line
  obtain ⟨τ, hτ, hg, hsub⟩ := hlead w₀ hw₀ (hw₀b.symm ▸ hbI)
  have hwf := mem_frontier_inter_lowerSide hn (interior_subset (hseg hw₀)) hw₀b
  have hτ' : 1 - τ ∈ Ioo (0 : ℝ) 1 := mem_Ioo_of_edge_eq G ⟨sub_nonneg.2 hτ.2,
    sub_le_self _ hτ.1⟩ hg (H₁.vertex_ne _ hwf)
  have hsegu : segment ℝ w₀ v₀ ⊆ unitSquare ∩ upperSide n b :=
    (hQ.inter_upperSide n b).convex.segment_subset ⟨interior_subset (hseg hw₀), hw₀b.ge⟩
      ⟨hv.1, hbI.2.le.trans hv.2.1⟩
  have hce : G.colour e' = y.1 := by
    have := hev
    rw [GraphData.ends, hhv, List.map_cons] at this
    exact congrArg Prod.fst (List.cons.inj this).1
  have hXw : ∀ x ∈ X, x = ⟨w₀, (y.1, true)⟩ := by
    rintro ⟨z, c, s⟩ hx
    obtain ⟨hzi, hzb⟩ := hc.interior_line _ hx
    have hxL := H₁.isLegAt _ (r₁.mem_iff.2 (List.mem_append_right _ hx))
    obtain rfl : z = w₀ := huniq z (hstrip z (interior_subset hzi)
      (hzb.symm ▸ Ioo_subset_Icc_self hbI) (mem_support_of_isLegAt hxL)) hzb
    obtain ⟨e₁, τ₁, hτ₁, he₁, hc₁, hev₁⟩ := hxL
    obtain ⟨rfl, rfl⟩ := eq_of_edge_eq G hτ₁ (Ioo_subset_Icc_self hτ') (he₁.trans hg.symm)
    obtain rfl : y.1 = c := hce.symm.trans hc₁
    cases s
    · obtain ⟨t, ⟨ht₁, ht₂⟩, ht₃⟩ := (((hev₁.filter_mono (nhdsGT_le_nhdsNE _)).and
        (Ioo_mem_nhdsGT hτ'.2)).and self_mem_nhdsWithin).exists
      obtain ⟨z', hz', hze⟩ := ht₁.2 (by simp [ht₂.1.le])
      obtain ⟨z'', hz'', hze'⟩ := hsub ⟨1 - t, ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩, rfl⟩
      replace hze' : h z'' = G.edge e' t := hze'.trans (by simp [GraphData.germ])
      have hzu := hsegu hz''
      obtain rfl := hd.injOn hz'.1 hzu.1 (hze.trans hze'.symm)
      obtain rfl := huniq z' ((convex_segment q₀ v₀).segment_subset hw₀ (right_mem_segment ..) hz'')
        (le_antisymm hz'.2 hzu.2)
      exact absurd (eq_of_edge_eq G hτ' ⟨by linarith [ht₂.1, hτ'.1], ht₂.2.le⟩
        (hg.trans hze)).2 ht₂.1.ne'
    · rfl
  have hX : X = [⟨w₀, (y.1, true)⟩] := by
    obtain ⟨x, hx, hxw⟩ := H₁.exists_leg w₀ hwf
      (hg ▸ edge_mem_support _ e' (Ioo_subset_Icc_self hτ'))
    have hxX := (List.mem_append.1 (r₁.mem_iff.1 hx)).resolve_left fun hx' =>
      hc.off_line x (List.mem_append_left _ hx') (hxw ▸ hw₀b)
    exact eq_singleton_of_nodup (r₁.nodup_iff.1 H₁.nodup.of_map).of_append_right
      (hXw x hxX ▸ hxX) hXw
  subst hX
  -- the value of the upper side
  have hqb : (conj n * q₀).re < b := hq.2.1.trans_lt hbI.1
  have hvb : b < (conj n * v₀).re := hbI.2.trans_le hv.2.1
  have hone₂ : ∀ u, G.vertex u ∈ h '' (unitSquare ∩ upperSide n b) → u = v := by
    rintro u ⟨z, hz, hzu⟩
    refine (hone u ⟨z, hz.1, hzu⟩).resolve_left ?_
    rintro rfl
    obtain rfl := hd.injOn hz.1 hq.1 (hzu.trans hq.2.2)
    exact hqb.not_ge hz.2
  have hmono₂ : h '' (unitSquare ∩ upperSide n b₂) ⊆ h '' (unitSquare ∩ upperSide n b) :=
    image_mono (inter_subset_inter_right _ fun z hz => hbI.2.le.trans hz)
  have v₂ := hasValue_markedCorner hC G hd (hQ.inter_upperSide n b)
    ⟨v₀, ⟨hv.1, hvb.le⟩, hv.2.2.symm⟩ hone₂ A y x t w j hj (e', false) a w₀ star stop start hhv hev
    hcv ⟨τ, hτ, hg, hsub.trans (image_mono hsegu)⟩
    (fun i hi => let ⟨τ, hτ, hg, hs⟩ := hstar i hi; ⟨τ, hτ, hg, hs.trans hmono₂⟩)
    (fun i hi hti => let ⟨e, τ₀, hτ₀, τ₁, hτ₁, hlt, h₀, h₁, hs⟩ := harc i hi hti
      ⟨e, τ₀, hτ₀, τ₁, hτ₁, hlt, h₀, h₁, hs.trans hmono₂⟩) (H₂.of_isRotated r₂)
  -- the value of the lower side
  have hone₁ : ∀ u, G.vertex u ∈ h '' (unitSquare ∩ lowerSide n b) → u = q := by
    rintro u ⟨z, hz, hzu⟩
    refine (hone u ⟨z, hz.1, hzu⟩).resolve_right ?_
    rintro rfl
    obtain rfl := hd.injOn hz.1 hv.1 (hzu.trans hv.2.2)
    exact hvb.not_ge hz.2
  have hmono₁ : h '' (unitSquare ∩ lowerSide n b₁) ⊆ h '' (unitSquare ∩ lowerSide n b) :=
    image_mono (inter_subset_inter_right _ fun z hz => hz.trans hbI.1.le)
  have htv : ∀ {c : Fin G.numEdges}, (c, false) ∈ G.halfEdges q → e' ≠ c := by
    rintro c hcq rfl
    have h1 : G.target e' = q := (G.mem_halfEdges q (e', false)).1 hcq
    have h2 : G.target e' = v := (G.mem_halfEdges v (e', false)).1 (hhv ▸ List.mem_cons_self)
    obtain rfl := h1.symm.trans h2
    obtain rfl := hd.injOn hq.1 hv.1 (hq.2.2.symm.trans hv.2.2)
    exact hqb.not_gt hvb
  have hne : e' ≠ e ∧ e' ≠ l := ⟨htv (by simp [hhq]), htv (by simp [hhq])⟩
  have H₁' := H₁.of_isRotated (r₁.trans (List.isRotated_append (l := [_]) (l' := [_, _, _])))
  have hsrc : G.edge e' '' Icc 0 (1 - τ) ⊆ h '' (unitSquare ∩ lowerSide n b) := by
    have hQ₁ := hQ.inter_lowerSide n b
    obtain ⟨sm, hs⟩ := exists_isStopMap (h := h) G
    have hkey : ∀ c ∈ [((e, false), z₁), ((l, false), z₂), ((l, true), z₃)],
        c.2 ∈ frontier (unitSquare ∩ lowerSide n b) → ∀ r, sm c.2 ≠ ((e' : ℕ), r) := by
      intro c hc hcf r hr
      obtain ⟨τ₁, hτ₁, hg₁, -⟩ := hlow c hc
      have hτc : cond c.1.2 τ₁ (1 - τ₁) ∈ Icc (0 : ℝ) 1 := by
        cases c.1.2
        · exact ⟨sub_nonneg.2 hτ₁.2, sub_le_self _ hτ₁.1⟩
        · exact hτ₁
      rw [hs _ (hQ₁.subset (hQ₁.frontier_subset hcf)) c.1.1 _
        (mem_Ioo_of_edge_eq G hτc hg₁ (H₁'.vertex_ne _ hcf)) hg₁, Prod.mk.injEq] at hr
      have := (Fin.ext hr.1).symm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      exacts [hne.1 this, hne.2 this, hne.2 this]
    have hno : ∀ r ∈ Ioo 0 (1 - τ), ((e' : ℕ), r) ∉ legStops sm
        ([⟨z₁, (y.1, false)⟩, ⟨z₂, (A, false)⟩, ⟨w₀, (y.1, true)⟩] ++ [⟨z₃, (A, true)⟩]) := by
      intro r hr hm
      obtain ⟨x, hx, hxs⟩ := mem_legStops.1 hm
      have hxf := H₁'.mem_frontier x hx
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hkey ((e, false), z₁) (by simp) hxf r hxs
      · exact hkey ((l, false), z₂) (by simp) hxf r hxs
      · rw [hs w₀ (interior_subset (hseg hw₀)) e' _ hτ' hg, Prod.mk.injEq] at hxs
        exact hr.2.ne' hxs.2
      · exact hkey ((l, true), z₃) (by simp) hxf r hxs
    obtain ⟨e₁, τ₁, hτ₁, he₁, -, hev₁⟩ := H₁'.isLegAt ⟨w₀, (y.1, true)⟩ (by simp)
    obtain ⟨rfl, rfl⟩ := eq_of_edge_eq G hτ₁ (Ioo_subset_Icc_self hτ') (he₁.trans hg.symm)
    obtain ⟨t₀, ht₀, ht₀I⟩ := ((hev₁.filter_mono (nhdsLT_le_nhdsNE _)).and
      (Ioo_mem_nhdsLT hτ'.1)).exists
    have hin := H₁'.mem_interior_of_noStop hd hQ₁ hs e' isPreconnected_Ioo
      (fun t ht => ⟨ht.1, ht.2.trans hτ'.2⟩) hno ht₀I (ht₀.2 (by simp [ht₀I.2]))
    have hcl : IsClosed (h '' (unitSquare ∩ lowerSide n b)) :=
      (hQ₁.isCompact.image_of_continuousOn ((continuousOn_disc hd).mono hQ₁.subset)).isClosed
    rw [← closure_Ioo hτ'.1.ne]
    refine ((continuousOn_graph_edge G e').mono ?_).image_closure.trans
      (hcl.closure_subset_iff.2 ?_)
    · rw [closure_Ioo hτ'.1.ne]
      exact Icc_subset_Icc_right hτ'.2.le
    · rintro _ ⟨t, ht, rfl⟩
      exact image_mono interior_subset (hin t ht)
  have hee : e₀ = e' := by
    have h1 : (e', true) ∈ G.halfEdges q := (G.mem_halfEdges q (e', true)).2
      (hone₁ _ (hsrc ⟨0, left_mem_Icc.2 hτ'.1.le, G.edge_zero e'⟩))
    simp only [hhq, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, and_true,
      Bool.true_eq_false, and_false, false_or] at h1
    exact (h1.resolve_right hne.2).symm
  subst hee
  have v₁ := hasValue_starLegs hC G hd (hQ.inter_lowerSide n b)
    ⟨q₀, ⟨hq.1, hqb.le⟩, hq.2.2.symm⟩ hone₁
    [((e, false), ⟨z₁, (y.1, false)⟩), ((l, false), ⟨z₂, (A, false)⟩),
      ((e₀, true), ⟨w₀, (y.1, true)⟩)] ((l, true), ⟨z₃, (A, true)⟩) hhq heq (fun i hi => by
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · obtain ⟨τ, hτ, hg, hs⟩ := hlow ((e, false), z₁) (by simp)
          exact ⟨τ, hτ, hg, hs.trans hmono₁⟩
        · obtain ⟨τ, hτ, hg, hs⟩ := hlow ((l, false), z₂) (by simp)
          exact ⟨τ, hτ, hg, hs.trans hmono₁⟩
        · exact ⟨1 - τ, Ioo_subset_Icc_self hτ', hg, hsrc⟩
        · obtain ⟨τ, hτ, hg, hs⟩ := hlow ((l, true), z₃) (by simp)
          exact ⟨τ, hτ, hg, hs.trans hmono₁⟩) H₁'
  rw [hcq] at v₁
  have u₁ := hasValue_rot [⟨z₁, (y.1, false)⟩, ⟨z₂, (A, false)⟩, ⟨w₀, (y.1, true)⟩]
    [⟨z₃, (A, true)⟩] v₁
  have hrot : rotateLine (A, true) [(y.1, false), (A, false), (y.1, true)]
      (legCalculus.rot [⟨z₁, (y.1, false)⟩, ⟨z₂, (A, false)⟩, ⟨w₀, (y.1, true)⟩]
        [⟨z₃, (A, true)⟩] (letterCrossing y (A, false))) = letterCrossing y (A, false) := by
    have h1 := legCalculus.rot_rot
      [⟨z₁, (y.1, false)⟩, ⟨z₂, (A, false)⟩, ⟨w₀, (y.1, true)⟩] [⟨z₃, (A, true)⟩]
      (letterCrossing y (A, false))
    exact (Category.comp_id _).symm.trans ((legCalculus_rot_singleton ⟨z₃, (A, true)⟩
      [⟨z₁, (y.1, false)⟩, ⟨z₂, (A, false)⟩, ⟨w₀, (y.1, true)⟩] _).symm.trans h1)
  -- both together
  have v₃ := HasValue.cut n b (U := [⟨z₃, (A, true)⟩, ⟨z₁, (y.1, false)⟩, ⟨z₂, (A, false)⟩])
    (X := [⟨w₀, (y.1, true)⟩]) (W := arcLegs A x t star stop start (w ++ [j])) rfl rfl hc.ne_zero
    hc.interior_line hc.off_line hc.ascending hc.order u₁ v₂
  refine hasValue_congr (L' := ⟨z₁, (y.1, false)⟩ :: ⟨z₂, (A, false)⟩ ::
    (arcLegs A x t star stop start (w ++ [j]) ++ [⟨z₃, (A, true)⟩])) (HasValue.rotate v₃) rfl
    (a := (y.1, false) :: ([(A, false)] ++
      (((w ++ [j]).flatMap fun i => [x i] ++ cupLegs A (t i)) ++ [(A, true)]))) _ _ ?_
  exact rotateLine_crossing_heq A y (map_colour_arcLegs A x t star stop start (w ++ [j])).symm
    (ψ ≫ castLine (List.map_eq_flatMap ..) ≫ insertArcs A x t (w ++ [j])) _ hrot rfl
      (by rw [map_colour_arcLegs]) rfl rfl _

end BordismPresentation.StringNets
