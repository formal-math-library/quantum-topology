/-
Every `C¹` triangulation of a closed oriented surface has a drawing of its dual graph.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.DualDrawing.EdgeCurve
import Canon.Lemmas.DefectTQFT.RTDefect.DualDrawing.EdgeEnds
import Canon.Lemmas.FieldTheoryResults.RTDefect.CurvePorts

/-!
# Drawings of dual graphs exist

Every `C¹` triangulation of a closed oriented surface, with totally ordered vertices, has a
drawing of its dual graph: squares at the middles of the triangles and ribbons across the edges,
each met by one ribbon only and attached in the prescribed order.

## Main results

* `FieldTheoryResults.RTDefect.exists_isDualGraphDrawing`: the drawing.
-/

open Set Filter Topology DefectTQFT.RTDefect TriangulationB Module
open DefectTQFT.RTDefect.IsEvaluatedByGraphs (IsDualGraphDrawing)
open RibbonGraphB (level outward unitSquare)
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.RTDefect

/-- Three vertices in increasing order are determined by their set. -/
theorem eq_of_triple_eq {n : ℕ} {a b c a' b' c' : Fin n} (h1 : a < b) (h2 : b < c) (h1' : a' < b')
    (h2' : b' < c') (h : ({a, b, c} : Finset (Fin n)) = {a', b', c'}) :
    (a, b, c) = (a', b', c') := by
  have hs : ∀ l, l = a' ∨ l = b' ∨ l = c' → l = a ∨ l = b ∨ l = c := fun l hl => by
    have : l ∈ ({a, b, c} : Finset (Fin n)) := h ▸ by simpa using hl
    simpa using this
  rcases hs a' (Or.inl rfl) with rfl | rfl | rfl <;>
    rcases hs b' (Or.inr (Or.inl rfl)) with rfl | rfl | rfl <;>
    rcases hs c' (Or.inr (Or.inr rfl)) with rfl | rfl | rfl <;>
    first
    | rfl
    | (exfalso; order)

/-- A point of the unit interval outside its inside is an end. -/
theorem exists_level_of_not_mem_Ioo {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h : s ∉ Ioo (0 : ℝ) 1) :
    ∃ b, s = level b := by
  rcases hs.1.eq_or_lt with h0 | h0
  · exact ⟨false, by simp [level, h0]⟩
  · exact ⟨true, by simpa [level] using hs.2.antisymm (not_lt.1 fun h1 => h ⟨h0, h1⟩)⟩

variable {M : Type*} [TopologicalSpace M] {T : TriangulationB M}

/-- The coordinates at a point of an open face. -/
theorem coord_pos_iff_of_mem_openFace {s : Finset (Fin T.numVertices)} {x : M}
    (h : x ∈ openFace T s) (i : Fin T.numVertices) : 0 < T.coord x i ↔ i ∈ s := by
  obtain ⟨y, hy, rfl⟩ := h
  simpa [TriangulationB.coord] using hy i

/-- An open face is met by no other. -/
theorem eq_of_mem_openFace {s s' : Finset (Fin T.numVertices)} {x : M} (h : x ∈ openFace T s)
    (h' : x ∈ openFace T s') : s = s' :=
  Finset.ext fun i =>
    (coord_pos_iff_of_mem_openFace h i).symm.trans (coord_pos_iff_of_mem_openFace h' i)

/-- An edge of a triangle is a face. -/
theorem pair_mem_faces {a b c i j : Fin T.numVertices} (h : T.IsTriangle a b c)
    (hi : i = a ∨ i = b ∨ i = c) (hj : j = a ∨ j = b ∨ j = c) :
    ({i, j} : Finset _) ∈ T.faces :=
  (T.complex.isRelLowerSet_faces h.mem).2 (by simp [Finset.insert_subset_iff, hi, hj]) (by simp)

/-- The third vertex of an edge on the side of a sign. -/
theorem exists_third [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M]
    [CompactSpace M] [T2Space M] (hT : T.IsOfClass (𝓡 2) 1) (o : Manifold.Orientation (𝓡 2) M)
    {i j : Fin T.numVertices} (hij : i ≠ j) (he : ({i, j} : Finset _) ∈ T.faces) :
    ∃ k : Bool → Fin T.numVertices, k false ≠ k true ∧ ∀ b, T.IsTriangle i j (k b) ∧
      HasSimplexSign T o ![i, j, k b] (if b then -1 else 1) ∧
      ∀ u, T.IsTriangle i j u → HasSimplexSign T o ![i, j, u] (if b then -1 else 1) → u = k b := by
  obtain ⟨k, k', hne, h, h', hs, hs', hall⟩ := exists_tail_head hT hij he (o := o)
  refine ⟨fun b => if b then k' else k, hne, fun b => ?_⟩
  cases b
  · refine ⟨h, hs, fun u hu hu' => (hall u hu).resolve_right ?_⟩
    rintro rfl
    exact absurd (hasSimplexSign_inj hT h' hu' hs') (by decide)
  · refine ⟨h', hs', fun u hu hu' => (hall u hu).resolve_left ?_⟩
    rintro rfl
    exact absurd (hasSimplexSign_inj hT h hu' hs) (by decide)

variable {F : BordismB.ClosedOrientedManifold 2} {T : TriangulationB F.carrier}

/-- The triangles of `T`, listed in increasing order. -/
def OrderedTriangle (T : TriangulationB F.carrier) : Type :=
  {t : Fin T.numVertices × Fin T.numVertices × Fin T.numVertices //
    T.IsTriangle t.1 t.2.1 t.2.2 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2}

/-- The edges of `T`, listed in increasing order. -/
def OrderedEdge (T : TriangulationB F.carrier) : Type :=
  {p : Fin T.numVertices × Fin T.numVertices //
    p.1 < p.2 ∧ ({p.1, p.2} : Finset (Fin T.numVertices)) ∈ T.faces}

/-- There are finitely many ordered triangles. -/
instance : Finite (OrderedTriangle T) := inferInstanceAs (Finite (Subtype _))

/-- There are finitely many ordered edges. -/
instance : Finite (OrderedEdge T) := inferInstanceAs (Finite (Subtype _))

/-- The set of vertices of an ordered triangle. -/
def OrderedTriangle.vertices (t : OrderedTriangle T) : Finset (Fin T.numVertices) :=
  {t.1.1, t.1.2.1, t.1.2.2}

/-- An ordered triangle is determined by its set of vertices. -/
theorem OrderedTriangle.ext_vertices {t t' : OrderedTriangle T} (h : t.vertices = t'.vertices) :
    t = t' :=
  Subtype.ext (eq_of_triple_eq t.2.2.1 t.2.2.2 t'.2.2.1 t'.2.2.2 h)

/-- The curves and charts of the dual graph of `T`. -/
theorem exists_curveNet (hT : T.IsOfClass (𝓡 2) 1) :
    ∃ (net : CurveNet F.orientation (OrderedEdge T) (OrderedTriangle T))
      (third : OrderedEdge T → Bool → Fin T.numVertices),
      (∀ t : OrderedTriangle T, (net.chart t).source ⊆ openFace T t.vertices) ∧
      (∀ e b, (net.node e b).vertices = {e.1.1, e.1.2, third e b} ∧
        net.side e b = edgeSide e.1.1 e.1.2 (third e b) ∧
        ∀ u, T.IsTriangle e.1.1 e.1.2 u →
          HasSimplexSign T F.orientation ![e.1.1, e.1.2, u] (if b then -1 else 1) →
            u = third e b) ∧
      (∀ e, InjOn (net.curve e) (Icc 0 1)) ∧
      (∀ e, net.curve e (1 / 2) ∈ openFace T {e.1.1, e.1.2}) ∧
      ∀ e, ∀ s ∈ Ioo (0 : ℝ) 1, s ≠ 1 / 2 →
        ∃ u, T.IsTriangle e.1.1 e.1.2 u ∧ net.curve e s ∈ openFace T {e.1.1, e.1.2, u} := by
  set o := F.orientation
  choose σ hσ using fun t : OrderedTriangle T => exists_hasSimplexSign hT t.2.1 (o := o)
  choose χ h0 hc hsm hsm' hpres hsub hd using fun t : OrderedTriangle T =>
    exists_triangleChart hT t.2.1 (hσ t)
  choose third hne3 hthird using fun e : OrderedEdge T => exists_third hT o e.2.1.ne e.2.2
  have hsorted : ∀ e b, ∃ t : OrderedTriangle T, t.vertices = {e.1.1, e.1.2, third e b} ∧
      T.triangleMap e.1.1 e.1.2 (third e b) !₂[1 / 3, 1 / 3] =
        T.triangleMap t.1.1 t.1.2.1 t.1.2.2 !₂[1 / 3, 1 / 3] ∧
      ∃ D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
        HasFDerivAt (χ t ∘ T.triangleMap e.1.1 e.1.2 (third e b)) D !₂[1 / 3, 1 / 3] ∧
        D !₂[1 / 3, -(2 / 3)] 0 = edgeSide e.1.1 e.1.2 (third e b) ∧
        0 < (((if b then -1 else 1 : ℤˣ) : ℤ) : ℝ) * D !₂[1 / 3, -(2 / 3)] 1 := fun e b => by
    obtain ⟨a, b', c, s, hab, hbc, ht, hs, hset, hmap, hD⟩ :=
      exists_sorted_triangle hT e.2.1 (hthird e b).1 (hthird e b).2.1
    refine ⟨⟨(a, b', c), ht, hab, hbc⟩, hset, hmap, hD _ ?_⟩
    rw [← hasSimplexSign_inj hT ht (hσ ⟨(a, b', c), ht, hab, hbc⟩) hs]
    exact hd _
  choose node hverts hmap D hD hDx hDy using hsorted
  have hmem : ∀ t, (χ t).symm 0 ∈ (χ t).source := fun t => (χ t).map_target (h0 t)
  have hsmooth : ∀ e b, ContMDiffAt (𝓡 2) (𝓡 2) ∞ (χ (node e b))
      (T.triangleMap e.1.1 e.1.2 (third e b) !₂[1 / 3, 1 / 3]) := fun e b => by
    rw [hmap, ← hc]
    exact (hsm _).contMDiffAt ((χ _).open_source.mem_nhds (hmem _))
  have hcurve := fun e : OrderedEdge T => exists_edgeCurve hT (hthird e false).1 (hthird e true).1
    (hne3 e) (hsmooth e false) (hsmooth e true) (hD e false) (hD e true)
    (by simpa using hDy e false) (by simpa using hDy e true)
  choose γ hγ hinj hreg hγ0 hγh hγ1 hregion hpos hy hx hy' hx' using hcurve
  have hdisj : ∀ t t', t ≠ t' → Disjoint (χ t).source (χ t').source := fun t t' hne =>
    disjoint_left.2 fun x hx hx' => hne (OrderedTriangle.ext_vertices
      (eq_of_mem_openFace (hsub t hx) (hsub t' hx')))
  have hlevel : ∀ e b, γ e (level b) = (χ (node e b)).symm 0 := fun e b => by
    rw [hc, ← hmap]
    cases b <;> simp [level, hγ0, hγ1]
  have hcentre : ∀ e t, ∀ s ∈ Icc (0 : ℝ) 1, γ e s = (χ t).symm 0 →
      ∃ b, s = level b ∧ node e b = t := by
    intro e t s hs hst
    by_cases hin : s ∈ Ioo (0 : ℝ) 1
    · exfalso
      obtain ⟨hi, hj, hl⟩ := hregion e s hin
      rw [hst] at hi hj hl
      have hco : ∀ l ∈ t.vertices, T.coord ((χ t).symm 0) l = 1 / 3 := fun l hl => by
        rw [hc, coord_triangleMap t.2.1 mem_cornerTriangle_third]
        obtain ⟨ha, hb, hcc, -⟩ := trianglePoint_apply t.2.1 !₂[1 / 3, 1 / 3]
        simp only [OrderedTriangle.vertices, Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl
        · rw [ha]; norm_num
        · rw [hb]; simp
        · rw [hcc]; simp
      have hiff := coord_pos_iff_of_mem_openFace (hsub t (hmem t))
      obtain ⟨l, hl', hl1, hl2⟩ : ∃ l ∈ t.vertices, l ≠ e.1.1 ∧ l ≠ e.1.2 := by
        by_contra! hno
        have hsub2 : t.vertices ⊆ {e.1.1, e.1.2} := fun l hl => by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact or_iff_not_imp_left.2 (hno l hl)
        have hcard : t.vertices.card = 3 :=
          Finset.card_eq_three.2 ⟨_, _, _, t.2.1.ne_ab, t.2.1.ne_ac, t.2.1.ne_bc, rfl⟩
        have := (Finset.card_le_card hsub2).trans Finset.card_le_two
        omega
      have := (hl l hl1 hl2).1
      rw [hco l hl', hco _ ((hiff _).1 hi)] at this
      exact lt_irrefl _ this
    · obtain ⟨b, rfl⟩ := exists_level_of_not_mem_Ioo hs hin
      refine ⟨b, rfl, by_contra fun hne => disjoint_left.1 (hdisj _ _ hne) (hmem _) ?_⟩
      rw [← hlevel, hst]
      exact hmem t
  have hkey : ∀ e (b : Bool), 0 < deriv (fun u => χ (node e b) (γ e u) 1) (level b) ∧
      (edgeSide e.1.1 e.1.2 (third e b) ≠ 0 → 0 < edgeSide e.1.1 e.1.2 (third e b) * -outward b *
        deriv (fun u => χ (node e b) (γ e u) 0) (level b)) := by
    intro e b
    cases b
    · refine ⟨by simpa [level] using hy e, fun h => ?_⟩
      have := hx e (by rwa [hDx])
      rw [hDx] at this
      simpa [level, outward] using this
    · refine ⟨by simpa [level] using hy' e, fun h => ?_⟩
      have := hx' e (by rwa [hDx])
      rw [hDx] at this
      simpa [level, outward] using neg_pos.2 this
  let net : CurveNet o (OrderedEdge T) (OrderedTriangle T) :=
    { curve := γ
      chart := χ
      node := node
      side := fun e b => edgeSide e.1.1 e.1.2 (third e b)
      contMDiff_curve := hγ
      regular_curve := hreg
      zero_mem_target := h0
      contMDiffOn_chart := hsm
      contMDiffOn_symm := hsm'
      preservesAt_symm := hpres
      disjoint_source := hdisj
      curve_level := hlevel
      eq_level_of_centre := hcentre
      eq_or_level := by
        intro e e' s hs s' hs' he
        by_cases hin : s ∈ Ioo (0 : ℝ) 1
        · by_cases hin' : s' ∈ Ioo (0 : ℝ) 1
          · obtain ⟨h1, h2⟩ := eq_of_mem_edgeRegion e.2.1 e'.2.1 (hregion e s hin)
              (he ▸ hregion e' s' hin')
            obtain rfl : e = e' := Subtype.ext (Prod.ext h1 h2)
            exact Or.inl ⟨rfl, hinj e hs hs' he⟩
          · obtain ⟨b', hb'⟩ := exists_level_of_not_mem_Ioo hs' hin'
            subst hb'
            obtain ⟨b, rfl, -⟩ := hcentre e _ s hs (he.trans (hlevel e' b'))
            cases b <;> simp [level] at hin
        · obtain ⟨b, hb⟩ := exists_level_of_not_mem_Ioo hs hin
          subst hb
          obtain ⟨b', rfl, -⟩ := hcentre e' _ s' hs' (he.symm.trans (hlevel e b))
          exact Or.inr ⟨⟨b, rfl⟩, b', rfl⟩
      height_pos := fun e b => by
        rw [deriv_comp_const_add (f := fun u => χ (node e b) (γ e u) 1), add_zero]
        exact (hkey e b).1
      side_mem := fun e b => edgeSide_mem _ _ _
      side_velocity := fun e b hb => by
        rw [deriv_comp_const_add (f := fun u => χ (node e b) (γ e u) 0), add_zero]
        exact (hkey e b).2 hb
      side_mul := fun e e' b hne hnode =>
        edgeSide_mul hT e.2.1 e'.2.1 (hthird e b).1 (hthird e' b).1
          (by rw [← hverts, ← hverts, hnode])
          (fun h => hne (Subtype.ext (Prod.ext h.1 h.2))) (hthird e b).2.1 (hthird e' b).2.1 }
  refine ⟨net, third, hsub, fun e b => ⟨hverts e b, rfl, (hthird e b).2.2⟩, hinj, fun e => ?_,
    fun e s hs hne => ?_⟩
  · change γ e (1 / 2) ∈ _
    rw [hγh]
    refine mem_openFace_of_coord fun l => ?_
    have hk := (hthird e false).1
    obtain ⟨ha, hb, hcc, ho⟩ := trianglePoint_apply hk !₂[1 / 2, 0]
    rw [coord_triangleMap hk mem_cornerTriangle_half]
    by_cases hl : l ∈ ({e.1.1, e.1.2, third e false} : Finset _)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl | rfl
      · rw [ha]; norm_num
      · rw [hb]; simp
      · rw [hcc]; simp [hk.ne_ac.symm, hk.ne_bc.symm]
    · rw [ho l hl]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      simp [hl.1, hl.2.1]
  · obtain ⟨u, hu1, hu2, hu⟩ := hpos e s (Ioo_subset_Icc_self hs) hne
    obtain ⟨hi, hj, -⟩ := hregion e s hs
    exact ⟨u, mem_openFace_triangle hT e.2.1.ne hu1.symm hu2.symm hi hj hu⟩

/-- **Every `C¹` triangulation of a closed oriented surface has a drawing of its dual graph.** -/
theorem exists_isDualGraphDrawing (hT : T.IsOfClass (𝓡 2) 1) :
    ∃ square core, IsDualGraphDrawing T square core := by
  obtain ⟨net, third, hsub, hnode, hinjc, hmid, hside⟩ := exists_curveNet hT
  obtain ⟨core, sq, port, hcore, hP, hhalf, hcase, hoff, hsq, hport, hlt, hatt⟩ := net.exists_ports
  classical
  refine ⟨fun a b c => if h : T.IsTriangle a b c ∧ a < b ∧ b < c then sq ⟨(a, b, c), h⟩
      else fun _ => T.toHomeomorph (T.vertexPoint a),
    fun i j => if h : i < j ∧ ({i, j} : Finset _) ∈ T.faces then core ⟨(i, j), h⟩
      else fun _ => T.toHomeomorph (T.vertexPoint i), ?_⟩
  have htri : ∀ {a b c σ}, HasTriangleSign T a b c σ → T.IsTriangle a b c ∧ a < b ∧ b < c := by
    rintro a b c σ ⟨hab, hbc, hinj, hs, -⟩
    exact ⟨isTriangle_of_listing hinj hs, hab, hbc⟩
  refine ⟨fun a b c σ h => ?_, fun i j hij he => ?_, fun i j i' j' h h' he he' s hs s' hs' hx => ?_,
    fun i j a b c σ h he ht s hs hx => ?_, fun a b c h => ?_, fun a b c h => ?_⟩
  · simp only [dif_pos (htri h)]
    obtain ⟨h1, h2, h3, h4⟩ := hsq ⟨(a, b, c), htri h⟩
    exact ⟨h1, h2, h3.trans (hsub _), fun q _ => h4 q (by simp [Module.finrank_prod])⟩
  · beta_reduce
    rw [dif_pos (And.intro hij he)]
    set e : OrderedEdge T := ⟨(i, j), hij, he⟩
    have hend : ∀ b x, x ∈ (net.chart (net.node e b)).source →
        ∃ t ∈ T.faces, t.card = 3 ∧ i ∈ t ∧ j ∈ t ∧ x ∈ openFace T t := fun b x hx => by
      refine ⟨_, (net.node e b).2.1.mem, Finset.card_eq_three.2 ⟨_, _, _, (net.node e b).2.1.ne_ab,
        (net.node e b).2.1.ne_ac, (net.node e b).2.1.ne_bc, rfl⟩, ?_, ?_, hsub _ hx⟩
      all_goals
        change _ ∈ (net.node e b).vertices
        rw [(hnode e b).1]
        simp [e]
    refine ⟨(hcore e).1, fun s hs s' hs' hx => (hP e e s hs s' hs' hx).2, (hcore e).2, ?_,
      fun s hs hne => ?_⟩
    · rw [hhalf]
      exact hmid e
    rcases hcase e s hs with hs' | ⟨-, b, hb, -⟩
    · rw [hs']
      by_cases hin : s ∈ Ioo (0 : ℝ) 1
      · obtain ⟨u, hu, hmem⟩ := hside e s hin hne
        exact ⟨_, hu.mem, Finset.card_eq_three.2 ⟨_, _, _, hu.ne_ab, hu.ne_ac, hu.ne_bc, rfl⟩,
          by simp [e], by simp [e], hmem⟩
      · obtain ⟨b, rfl⟩ := exists_level_of_not_mem_Ioo hs hin
        rw [net.curve_level]
        exact hend b _ (net.centre_mem _)
    · exact hend b _ hb
  · simp only [dif_pos (And.intro h he), dif_pos (And.intro h' he')] at hx
    have := congrArg Subtype.val (hP _ _ s hs s' hs' hx).1
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  · simp only [dif_pos (And.intro h he), dif_pos (htri ht)] at hx
    obtain ⟨b', rfl, -⟩ := hoff _ _ s hs hx
    cases b' <;> simp [level]
  all_goals
    obtain ⟨ht, hab, hbc⟩ := htri h
    have hmem := h.2.2
    set t : OrderedTriangle T := ⟨(a, b, c), ht, hab, hbc⟩
    have hend : ∀ (i j u : Fin T.numVertices) (hij : i < j) (he : ({i, j} : Finset _) ∈ T.faces)
        (b' : Bool), T.IsTriangle i j u →
        HasSimplexSign T F.orientation ![i, j, u] (if b' then -1 else 1) →
        ({a, b, c} : Finset _) = {i, j, u} →
        net.side ⟨(i, j), hij, he⟩ b' = edgeSide i j u ∧
          IsAttachedAt (core ⟨(i, j), hij, he⟩) (sq t) (level b') (port ⟨(i, j), hij, he⟩ b')
            (!b') := by
      intro i j u hij he b' hu hsg hset
      have hu' := (hnode ⟨(i, j), hij, he⟩ b').2.2 u hu hsg
      have hn : net.node ⟨(i, j), hij, he⟩ b' = t := OrderedTriangle.ext_vertices
        ((hnode ⟨(i, j), hij, he⟩ b').1.trans (hu' ▸ hset.symm))
      refine ⟨hu' ▸ (hnode ⟨(i, j), hij, he⟩ b').2.1, ?_⟩
      obtain ⟨h1, α, β, hβ, h2⟩ := hatt ⟨(i, j), hij, he⟩ b'
      rw [hn] at h1 h2
      exact ⟨h1, α, β, hβ, h2⟩
    have hperm : ∀ {x y z : Fin T.numVertices}, ({x, y, z} : Finset _) = {a, b, c} →
        x ≠ y → x ≠ z → y ≠ z → T.IsTriangle x y z :=
      fun hs h1 h2 h3 => ⟨h1, h2, h3, hs ▸ ht.mem⟩
    have eac : ({a, c, b} : Finset _) = {a, b, c} := by
      ext l
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have ebc : ({b, c, a} : Finset _) = {a, b, c} := by
      ext l
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have fac := pair_mem_faces ht (i := a) (j := c) (Or.inl rfl) (Or.inr (Or.inr rfl))
    have fbc := pair_mem_faces ht (i := b) (j := c) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
    have fab := pair_mem_faces ht (i := a) (j := b) (Or.inl rfl) (Or.inr (Or.inl rfl))
    simp only [dif_pos (And.intro ht (And.intro hab hbc)), dif_pos (And.intro (hab.trans hbc) fac),
      dif_pos (And.intro hbc fbc), dif_pos (And.intro hab fab)]
  · obtain ⟨-, h1⟩ := hend a c b (hab.trans hbc) fac true (hperm eac ht.ne_ac ht.ne_ab
      ht.ne_bc.symm) (by simpa using hmem.swap) eac.symm
    obtain ⟨s2, h2⟩ := hend b c a hbc fbc false (hperm ebc ht.ne_bc ht.ne_ab.symm ht.ne_ac.symm)
      (by simpa using hmem.rotate hT ht) ebc.symm
    obtain ⟨s3, h3⟩ := hend a b c hab fab false ht (by simpa using hmem) rfl
    refine ⟨_, _, _, hport _ _, hport _ _, hport _ _, ?_, by simpa [level] using h1,
      by simpa [level] using h2, by simpa [level] using h3⟩
    refine hlt _ _ _ _ ?_
    rw [s2, s3, edgeSide, edgeSide, if_neg (hab.trans hbc).not_gt, if_pos hab, if_pos hbc]
    norm_num
  · obtain ⟨-, h1⟩ := hend a c b (hab.trans hbc) fac false (hperm eac ht.ne_ac ht.ne_ab
      ht.ne_bc.symm) (by simpa using hmem.swap) eac.symm
    obtain ⟨s2, h2⟩ := hend b c a hbc fbc true (hperm ebc ht.ne_bc ht.ne_ab.symm ht.ne_ac.symm)
      (by simpa using hmem.rotate hT ht) ebc.symm
    obtain ⟨s3, h3⟩ := hend a b c hab fab true ht (by simpa using hmem) rfl
    refine ⟨_, _, _, hport _ _, hport _ _, hport _ _, ?_, by simpa [level] using h1,
      by simpa [level] using h2, by simpa [level] using h3⟩
    refine hlt _ _ _ _ ?_
    rw [s2, s3, edgeSide, edgeSide, if_neg (hab.trans hbc).not_gt, if_pos hab, if_pos hbc]
    norm_num

end FieldTheoryResults.RTDefect

end
