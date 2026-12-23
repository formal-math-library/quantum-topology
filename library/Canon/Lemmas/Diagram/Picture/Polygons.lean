/-
The polygonal link of a picture.
-/
import Canon.Lemmas.Diagram.Picture.Chains
import Canon.Lemmas.Diagram.Realization.FromDrawing
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The polygons of a picture

A picture of a code is the shadow of a polygonal link with this diagram: the polygons run along
the paths, straight across the crossings and around the loops, all at height `0` except the over
strands, which cross at height `1`.

## Main results

* `Diagram.PD.IsDiagramOfCycles.sum_plane`: polygons added apart from the given ones.
* `Diagram.PD.IsPicture.exists_isDiagramOfPolygons`: the polygonal link over a picture.
-/

open Set

namespace Diagram

variable {V W X : Type*}

theorem finRotate_val {n : ℕ} (i : Fin n) : (finRotate n i).1 = (i.1 + 1) % n := by
  cases n with
  | zero => exact i.elim0
  | succ n => rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

theorem finRotate_pow_val {n : ℕ} (i : Fin n) (q : ℕ) :
    ((finRotate n ^ q) i).1 = (i.1 + q) % n := by
  induction q with
  | zero => simp [Nat.mod_eq_of_lt i.2]
  | succ q ih => rw [pow_succ', Equiv.Perm.mul_apply, finRotate_val, ih, Nat.mod_add_mod, add_assoc]

theorem getElem_loop (l : List V) (r : ℕ) (hr : r < (l ++ l.take 1).length) :
    (l ++ l.take 1)[r] = l[r % l.length]'(Nat.mod_lt _ (by
      rcases l with _ | ⟨x, l⟩
      · simp at hr
      · simp)) := by
  rcases Nat.lt_or_ge r l.length with h | h
  · simp [List.getElem_append_left h, Nat.mod_eq_of_lt h]
  · rw [List.getElem_append_right h, List.getElem_take]
    simp only [List.length_append, List.length_take] at hr
    congr 1
    rw [show r = l.length by omega]
    simp

/-- The steps of a closed list. -/
theorem consec_loop {l : List V} {p q : V} :
    Consec (l ++ l.take 1) p q ↔ ∃ i : Fin l.length,
      p = l[i.1] ∧ q = l[(finRotate _ i).1] ∨ p = l[(finRotate _ i).1] ∧ q = l[i.1] := by
  rw [consec_iff_getElem]
  constructor
  · rintro ⟨r, hr, h⟩
    have hl : r < l.length := by simp only [List.length_append, List.length_take] at hr; omega
    refine ⟨⟨r, hl⟩, ?_⟩
    simp only [getElem_loop, Nat.mod_eq_of_lt hl] at h
    simp only [finRotate_val]
    exact h
  · rintro ⟨i, h⟩
    have hi := i.2
    refine ⟨i.1, by simp only [List.length_append, List.length_take]; omega, ?_⟩
    simp only [getElem_loop, Nat.mod_eq_of_lt hi]
    simp only [finRotate_val] at h
    exact h

namespace PD

variable {D : PD} {σ : Equiv.Perm W} {P : W → EuclideanSpace ℝ (Fin 3)}
  {a b : D.Crossing → W × ℝ} {out : D.Dart → Bool}

/-- The points of the listed polygons are those of the closed edges. -/
theorem polygonCarrier_cycleVertices {k : ℕ} {m : Fin k → ℕ}
    (φ : (Σ j : Fin k, Fin (m j + 1)) ≃ W)
    (hφ : ∀ j (i : Fin (m j + 1)), φ ⟨j, i + 1⟩ = σ (φ ⟨j, i⟩)) :
    polygonCarrier (cycleVertices P φ) = cyclePoint σ P '' (univ ×ˢ Icc (0 : ℝ) 1) := by
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(φ p.1, p.2), ⟨mem_univ _, hp.2.1, hp.2.2.le⟩,
      (polygonPoint_cycleVertices φ hφ p).symm⟩
  · rintro ⟨⟨w, s⟩, ⟨-, h0, h1⟩, rfl⟩
    rcases h1.lt_or_eq with h1 | rfl
    · exact ⟨(φ.symm w, s), ⟨mem_univ _, h0, h1⟩, by
        rw [polygonPoint_cycleVertices φ hφ]; simp⟩
    · refine ⟨(φ.symm (σ w), 0), ⟨mem_univ _, le_rfl, zero_lt_one⟩, ?_⟩
      rw [polygonPoint_cycleVertices φ hφ]
      simp [cyclePoint]

theorem isCompact_cyclePoints [Finite W] (σ : Equiv.Perm W) (P : W → EuclideanSpace ℝ (Fin 3)) :
    IsCompact (cyclePoint σ P '' (univ ×ˢ Icc (0 : ℝ) 1)) := by
  rw [show (univ : Set W) ×ˢ Icc (0 : ℝ) 1 = ⋃ w, Prod.mk w '' Icc (0 : ℝ) 1 by ext ⟨w, s⟩; simp,
    image_iUnion]
  refine isCompact_iUnion fun w => ?_
  rw [image_image]
  have hc : Continuous fun s : ℝ => P w + s • (P (σ w) - P w) :=
    continuous_const.add (continuous_id.smul continuous_const)
  refine isCompact_Icc.image (hc.congr fun s => ?_)
  rw [cyclePoint, AffineMap.lineMap_apply_module', add_comm]

theorem sumCongr_pow_inl (τ : Equiv.Perm X) (w : W) (q : ℕ) :
    ((Equiv.Perm.sumCongr σ τ) ^ q) (Sum.inl w) = Sum.inl ((σ ^ q) w) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
    rfl

/-- Polygons whose shadows are simple and apart from those of the given ones may be added. -/
theorem IsDiagramOfCycles.sum_plane (h : D.IsDiagramOfCycles σ P a b out) (τ : Equiv.Perm X)
    (Q : X → EuclideanSpace ℝ (Fin 3))
    (hQ : InjOn (polygonShadow ∘ cyclePoint τ Q) (univ ×ˢ Ico (0 : ℝ) 1))
    (hne : ∀ w x, ∀ s ∈ Ico (0 : ℝ) 1, ∀ s' ∈ Ico (0 : ℝ) 1,
      polygonShadow (cyclePoint σ P (w, s)) ≠ polygonShadow (cyclePoint τ Q (x, s'))) :
    D.IsDiagramOfCycles (Equiv.Perm.sumCongr σ τ) (Sum.elim P Q)
      (fun c => (Sum.inl (a c).1, (a c).2)) (fun c => (Sum.inl (b c).1, (b c).2)) out where
  injOn := by
    rintro ⟨x | x, s⟩ hp ⟨y | y, s'⟩ hq hpq
    · have := h.injOn (x₁ := (x, s)) ⟨mem_univ _, hp.2⟩ (x₂ := (y, s')) ⟨mem_univ _, hq.2⟩ hpq
      rw [Prod.mk.injEq] at this
      rw [this.1, this.2]
    · exact absurd (congrArg polygonShadow hpq) (hne x y s hp.2 s' hq.2)
    · exact absurd (congrArg polygonShadow hpq).symm (hne y x s' hq.2 s hp.2)
    · have := hQ (x₁ := (x, s)) ⟨mem_univ _, hp.2⟩ (x₂ := (y, s')) ⟨mem_univ _, hq.2⟩
        (congrArg polygonShadow hpq)
      rw [Prod.mk.injEq] at this
      rw [this.1, this.2]
  edge_injective := by
    intro x y hxy
    refine h.edge_injective ?_
    rcases x with c | c <;> rcases y with c' | c' <;> exact Sum.inl.inj hxy
  mem_a := h.mem_a
  mem_b := h.mem_b
  shadow_eq := h.shadow_eq
  turn_pos := h.turn_pos
  over_iff := h.over_iff
  eq_passage := by
    rintro ⟨x | x, s⟩ hp ⟨y | y, s'⟩ hq hne' hsh
    · obtain ⟨c, hc⟩ := h.eq_passage (x, s) ⟨mem_univ _, hp.2⟩ (y, s') ⟨mem_univ _, hq.2⟩
        (fun heq => hne' (by rw [Prod.mk.injEq] at heq; rw [heq.1, heq.2])) hsh
      refine ⟨c, ?_⟩
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨by rw [← h1], by rw [← h2]⟩
      · exact Or.inr ⟨by rw [← h1], by rw [← h2]⟩
    · exact absurd hsh (hne x y s hp.2 s' hq.2)
    · exact absurd hsh.symm (hne y x s' hq.2 s hp.2)
    · have := hQ (x₁ := (x, s)) ⟨mem_univ _, hp.2⟩ (x₂ := (y, s')) ⟨mem_univ _, hq.2⟩ hsh
      rw [Prod.mk.injEq] at this
      exact absurd (by rw [this.1, this.2]) hne'
  out_edge := h.out_edge
  out_opp := h.out_opp
  next := by
    intro d hd
    obtain ⟨r, hr, hσ, hfree⟩ := h.next d hd
    refine ⟨r, hr, ?_, fun q hq0 hq d' hdd => ?_⟩
    · unfold cyclePassage at hσ ⊢
      split_ifs at hσ ⊢ <;> rw [sumCongr_pow_inl, hσ]
    · refine hfree q hq0 hq d' ?_
      unfold cyclePassage at hdd ⊢
      split_ifs at hdd ⊢ <;>
      · rw [sumCongr_pow_inl] at hdd
        exact Sum.inl.inj hdd

variable {path : D.Dart → List (ℝ × ℝ)} {loops : List (List (ℝ × ℝ))}

/-- A point of the plane at height `0`. -/
def floorPoint (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p.1, p.2, 0]

/-- The vertices of the loops. -/
abbrev LoopVertex (loops : List (List (ℝ × ℝ))) : Type :=
  Σ i : Fin loops.length, Fin (loops[i.1]).length

/-- The successor of the vertices of the loops. -/
def loopSucc (loops : List (List (ℝ × ℝ))) : Equiv.Perm (LoopVertex loops) :=
  Equiv.Perm.sigmaCongrRight fun _ => finRotate _

/-- The point of a vertex of the loops. -/
def loopVertexPoint (x : LoopVertex loops) : ℝ × ℝ :=
  (loops[x.1.1])[x.2.1]

theorem polygonShadow_loopVertex (x : LoopVertex loops) (s : ℝ) :
    polygonShadow (cyclePoint (loopSucc loops) (floorPoint ∘ loopVertexPoint) (x, s)) =
      segPoint (loopVertexPoint x) (loopVertexPoint (loopSucc loops x)) s := by
  refine Prod.ext ?_ ?_
  · show cyclePoint _ _ (x, s) 0 = _
    rw [cyclePoint_apply]
    simp [floorPoint, segPoint]
    ring
  · show cyclePoint _ _ (x, s) 1 = _
    rw [cyclePoint_apply]
    simp [floorPoint, segPoint]
    ring

namespace IsPicture

variable (h : D.IsPicture path loops)

include h

omit h in
theorem adj_loopVertex (x : LoopVertex loops) :
    (D.threads path loops).Adj (loopVertexPoint x) (loopVertexPoint (loopSucc loops x)) :=
  Or.inr ⟨_, List.getElem_mem x.1.2, consec_loop.2 ⟨x.2, Or.inl ⟨rfl, rfl⟩⟩⟩

theorem loopVertexPoint_injective : Function.Injective (loopVertexPoint (loops := loops)) := by
  rintro ⟨i, r⟩ ⟨i', r'⟩ he
  simp only [loopVertexPoint] at he
  have hii : i = i' := by
    by_contra hne
    have hd := List.pairwise_iff_getElem.1 h.threaded.loop_loop
    rcases Nat.lt_or_gt_of_ne fun e => hne (Fin.ext e) with hlt | hlt
    · exact hd _ _ i.2 i'.2 hlt (List.getElem_mem r.2) (he ▸ List.getElem_mem r'.2)
    · exact hd _ _ i'.2 i.2 hlt (List.getElem_mem r'.2) (he ▸ List.getElem_mem r.2)
  subst hii
  rw [(h.threaded.loop_three _ (List.getElem_mem i.2)).2.getElem_inj_iff] at he
  rw [Fin.ext he]

theorem loopVertexPoint_notMem (x : LoopVertex loops) (d : D.Dart) :
    loopVertexPoint x ∉ path d :=
  h.threaded.loop_path _ (List.getElem_mem x.1.2) d (mem_univ d) _ (List.getElem_mem x.2.2)

theorem loopSucc_loopSucc_ne (x : LoopVertex loops) : loopSucc loops (loopSucc loops x) ≠ x := by
  obtain ⟨i, r⟩ := x
  have h3 := (h.threaded.loop_three _ (List.getElem_mem i.2)).1
  intro e
  have e' : (finRotate _ (finRotate _ r)).1 = r.1 := by
    have := congrArg (fun z : LoopVertex loops => (z.2 : ℕ)) e
    exact this
  rw [finRotate_val, finRotate_val, Nat.mod_add_mod] at e'
  have hr := r.2
  by_cases h2 : r.1 + 1 + 1 < (loops[i.1]).length
  · rw [Nat.mod_eq_of_lt h2] at e'
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at e'
    omega

theorem loopVertexPoint_ne_succ (x : LoopVertex loops) :
    loopVertexPoint x ≠ loopVertexPoint (loopSucc loops x) := fun e => by
  have e' := h.loopVertexPoint_injective e
  exact h.loopSucc_loopSucc_ne x (by rw [← e', ← e'])

theorem injOn_loopShadow :
    InjOn (polygonShadow ∘ cyclePoint (loopSucc loops) (floorPoint ∘ loopVertexPoint))
      (univ ×ˢ Ico (0 : ℝ) 1) := by
  rintro ⟨x, s⟩ hs ⟨y, s'⟩ hs' he
  simp only [Function.comp_apply, polygonShadow_loopVertex] at he
  have hinj := h.loopVertexPoint_injective
  have s0 : ∀ {s : ℝ}, s ∈ Ico (0 : ℝ) 1 → s ∈ Icc (0 : ℝ) 1 := fun hs => ⟨hs.1, hs.2.le⟩
  rcases h.separated _ _ _ _ (adj_loopVertex x) (adj_loopVertex y) s (s0 hs.2) s'
      (s0 hs'.2) he with (⟨e1, e2⟩ | ⟨e1, e2⟩) | ⟨g, g'⟩
  · obtain rfl := hinj e1
    rw [segPoint_injective (h.loopVertexPoint_ne_succ x) he]
  · have e1' := hinj e1
    exact absurd (by rw [hinj e2]; exact e1'.symm) (h.loopSucc_loopSucc_ne x)
  · obtain rfl := g.resolve_right hs.2.2.ne
    obtain rfl := g'.resolve_right hs'.2.2.ne
    rw [segPoint_zero, segPoint_zero] at he
    rw [hinj he]

section

variable {out : D.Dart → Bool} (hoe : ∀ d, out (D.edge d) = !out d)
  (hoo : ∀ d, out (D.opp d) = !out d)

/-- The shadow of an edge of the polygons is a step or a diagonal. -/
theorem vertex_step_or_diagonal (w : DrawingVertex path out) :
    (D.threads path loops).Adj (vertexPoint w)
        (vertexPoint (vertexNext h.isDrawing hoe hoo w)) ∨
      ∃ c j, vertexPoint w = D.frame path c (cornerCoord j) ∧
        vertexPoint (vertexNext h.isDrawing hoe hoo w) = D.frame path c (cornerCoord (j + 2)) := by
  by_cases hi : (vertexCode w).2 + 1 < (path (vertexCode w).1).length
  · left
    rw [vertexPoint_eq w rfl (vertexCode_lt w),
      vertexPoint_vertexNext_of_lt h.isDrawing hoe hoo w hi]
    exact adj_getElem _ hi
  · right
    obtain ⟨c, i⟩ := D.edge (vertexCode w).1
    refine ⟨(D.edge (vertexCode w).1).1, (D.edge (vertexCode w).1).2 -
      D.overIndex (D.edge (vertexCode w).1).1, ?_, ?_⟩
    · rw [vertexPoint_of_not_lt h.isDrawing w hi, h.frame_corner, add_sub_cancel]
    · rw [vertexPoint_vertexNext_of_not_lt h.isDrawing hoe hoo w hi, h.frame_corner,
        ← add_assoc, add_sub_cancel]
      rfl

omit h in
theorem vertexPoint_mem (w : DrawingVertex path out) : ∃ d, vertexPoint w ∈ path d :=
  ⟨w.1.1, List.getElem_mem w.2.2⟩

theorem shadow_ne_loop (w : DrawingVertex path out) (x : LoopVertex loops) {s s' : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) (hs' : s' ∈ Ico (0 : ℝ) 1) :
    polygonShadow (cyclePoint (vertexPerm h.isDrawing hoe hoo) vertexPosition (w, s)) ≠
      polygonShadow (cyclePoint (loopSucc loops) (floorPoint ∘ loopVertexPoint) (x, s')) := by
  intro he
  rw [polygonShadow_cyclePoint, polygonShadow_loopVertex] at he
  have mem : ∀ (d : D.Dart), (path d).headI ∈ path d := fun d =>
    List.mem_of_mem_head? (h.head?_eq d)
  obtain ⟨d0, hd0⟩ := vertexPoint_mem w
  obtain ⟨d1, hd1⟩ := vertexPoint_mem (vertexNext h.isDrawing hoe hoo w)
  rcases h.vertex_step_or_diagonal hoe hoo w with hw | ⟨c, j, e1, e2⟩
  · rcases h.separated _ _ _ _ hw (adj_loopVertex x) s ⟨hs.1, hs.2.le⟩ s' ⟨hs'.1, hs'.2.le⟩ he
      with (⟨g, -⟩ | ⟨-, g⟩) | ⟨g, g'⟩
    · exact h.loopVertexPoint_notMem x d0 (g ▸ hd0)
    · exact h.loopVertexPoint_notMem x d1 (g ▸ hd1)
    · obtain rfl := g.resolve_right hs.2.ne
      obtain rfl := g'.resolve_right hs'.2.ne
      rw [segPoint_zero, segPoint_zero] at he
      exact h.loopVertexPoint_notMem x d0 (he ▸ hd0)
  · rw [e1, e2, ← frame_segPoint] at he
    obtain ⟨g, k, hk⟩ := h.clear_corner (adj_loopVertex x) ⟨hs'.1, hs'.2.le⟩
      (norm_segPoint_le ⟨hs.1, hs.2.le⟩ (cornerCoord_norm _).le (cornerCoord_norm _).le) he.symm
    obtain rfl := g.resolve_right hs'.2.ne
    rw [segPoint_zero, hk, h.frame_corner] at he
    exact h.loopVertexPoint_notMem x _ (he ▸ mem _)

end

section

variable {out : D.Dart → Bool} (hoe : ∀ d, out (D.edge d) = !out d)
  (hoo : ∀ d, out (D.opp d) = !out d)

/-- The successor of the vertices of the polygons over a picture. -/
noncomputable def pictureSucc : Equiv.Perm (DrawingVertex path out ⊕ LoopVertex loops) :=
  Equiv.Perm.sumCongr (vertexPerm h.isDrawing hoe hoo) (loopSucc loops)

end

omit h

/-- The vertices of the polygons over a picture. -/
noncomputable def picturePosition (path : D.Dart → List (ℝ × ℝ)) (loops : List (List (ℝ × ℝ)))
    (out : D.Dart → Bool) : DrawingVertex path out ⊕ LoopVertex loops → EuclideanSpace ℝ (Fin 3) :=
  Sum.elim vertexPosition (floorPoint ∘ loopVertexPoint)

include h

section

variable {out : D.Dart → Bool} (hoe : ∀ d, out (D.edge d) = !out d)
  (hoo : ∀ d, out (D.opp d) = !out d)

/-- The points of the polygons over a picture. -/
noncomputable def pictureEdges : Set (EuclideanSpace ℝ (Fin 3)) :=
  cyclePoint (h.pictureSucc hoe hoo) (picturePosition path loops out) '' (univ ×ˢ Icc (0 : ℝ) 1)

theorem polygonShadow_pictureSucc (w : DrawingVertex path out ⊕ LoopVertex loops) (s : ℝ) :
    polygonShadow (cyclePoint (h.pictureSucc hoe hoo) (picturePosition path loops out) (w, s)) =
      segPoint (polygonShadow (picturePosition path loops out w))
        (polygonShadow (picturePosition path loops out (h.pictureSucc hoe hoo w))) s := by
  refine Prod.ext ?_ ?_
  · show cyclePoint (h.pictureSucc hoe hoo) (picturePosition path loops out) (w, s) 0 = _
    rw [cyclePoint_apply]
    simp [polygonShadow, segPoint]
    ring
  · show cyclePoint (h.pictureSucc hoe hoo) (picturePosition path loops out) (w, s) 1 = _
    rw [cyclePoint_apply]
    simp [polygonShadow, segPoint]
    ring

theorem isDiagramOfCycles_picture :
    D.IsDiagramOfCycles (h.pictureSucc hoe hoo) (picturePosition path loops out)
      (fun c => (Sum.inl (passageVertex h.isDrawing hoe hoo (c, 0)), (1 / 2 : ℝ)))
      (fun c => (Sum.inl (passageVertex h.isDrawing hoe hoo (c, 1)), (1 / 2 : ℝ))) out :=
  (h.isDrawing.isDiagramOfCycles hoe hoo).sum_plane _ _ h.injOn_loopShadow
    fun w x _ hs _ hs' => h.shadow_ne_loop hoe hoo w x hs hs'

/-- The diagonals of the polygons. -/
theorem diagonal_mem_cycles (c : D.Crossing) (j : ZMod 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    !₂[(D.frame path c (segPoint (cornerCoord j) (cornerCoord (j + 2)) t)).1,
      (D.frame path c (segPoint (cornerCoord j) (cornerCoord (j + 2)) t)).2,
      if D.isOver (c, D.overIndex c + j) = true then 1 else 0] ∈
        h.pictureEdges hoe hoo := by
  set d : D.Dart := (c, D.overIndex c + j)
  have e2 : D.opp d = (c, D.overIndex c + (j + 2)) :=
    Prod.ext rfl (add_assoc (D.overIndex c) j 2)
  obtain ⟨u, hu, hpt⟩ : ∃ u ∈ Icc (0 : ℝ) 1,
      segPoint (path (inDart out d)).headI (path (D.opp (inDart out d))).headI u =
        D.frame path c (segPoint (cornerCoord j) (cornerCoord (j + 2)) t) := by
    rw [frame_segPoint, h.frame_corner, h.frame_corner, ← e2]
    unfold inDart
    split_ifs
    · exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by rw [D.opp_opp, segPoint_swap]⟩
    · exact ⟨t, ht, rfl⟩
  refine ⟨(Sum.inl (passageVertex h.isDrawing hoe hoo d), u), ⟨mem_univ _, hu⟩, ?_⟩
  show cyclePoint (vertexPerm h.isDrawing hoe hoo) vertexPosition (_, u) = _
  have hsh := polygonShadow_cyclePoint h.isDrawing hoe hoo (passageVertex h.isDrawing hoe hoo d) u
  rw [vertexPoint_passageVertex, vertexPoint_vertexNext_passageVertex, hpt] at hsh
  ext i
  fin_cases i
  · exact congrArg Prod.fst hsh
  · exact congrArg Prod.snd hsh
  · exact cyclePoint_passageVertex_two h.isDrawing hoe hoo d u

/-- The over diagonals lie at height `1`, the under diagonals at height `0`. -/
theorem strand_mem_cycles (c : D.Crossing) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    !₂[(D.frame path c (t, 0)).1, (D.frame path c (t, 0)).2, (1 : ℝ)] ∈
        h.pictureEdges hoe hoo ∧
      !₂[(D.frame path c (0, t)).1, (D.frame path c (0, t)).2, (0 : ℝ)] ∈
        h.pictureEdges hoe hoo := by
  have hover : ∀ j, D.isOver (c, D.overIndex c + j) = decide (j = 0 ∨ j = 2) := fun j => by
    rw [D.isOver_eq, overIndex]
    revert j
    cases D.oddOver c <;> decide
  have hu : (t + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hz : segPoint (cornerCoord 0) (cornerCoord (0 + 2)) ((t + 1) / 2) = (t, 0) ∧
      segPoint (cornerCoord 1) (cornerCoord (1 + 2)) ((t + 1) / 2) = (0, t) := by
    simp only [cornerCoord, segPoint, show (0 : ZMod 4) + 2 = 2 from rfl,
      show (1 : ZMod 4) + 2 = 3 from rfl, if_true, if_false,
      show (2 : ZMod 4) ≠ 0 by decide, show (2 : ZMod 4) ≠ 1 by decide,
      show (1 : ZMod 4) ≠ 0 by decide, show (3 : ZMod 4) ≠ 0 by decide,
      show (3 : ZMod 4) ≠ 1 by decide, show (3 : ZMod 4) ≠ 2 by decide]
    constructor <;> refine Prod.ext ?_ ?_ <;> simp <;> ring
  constructor
  · have := h.diagonal_mem_cycles hoe hoo c 0 hu
    rw [hz.1, hover] at this
    simpa using this
  · have := h.diagonal_mem_cycles hoe hoo c 1 hu
    rw [hz.2, hover, if_neg (by decide)] at this
    exact this

theorem polygonShadow_cycles :
    polygonShadow '' (h.pictureEdges hoe hoo) =
      D.stateShadow path loops (fun _ => none) := by
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨⟨w, s⟩, ⟨-, hs⟩, rfl⟩, rfl⟩
    rw [polygonShadow_pictureSucc]
    rcases w with w | x
    · rcases h.vertex_step_or_diagonal hoe hoo w with hw | ⟨c, j, e1, e2⟩
      · exact Or.inl ⟨_, _, hw, s, hs, rfl⟩
      · refine Or.inr (mem_iUnion.2 ⟨c, segPoint (cornerCoord j) (cornerCoord (j + 2)) s, ?_, ?_⟩)
        · obtain rfl | rfl | rfl | rfl := zmod_four j
          · exact Or.inl ⟨s, hs, rfl⟩
          · exact Or.inr ⟨s, hs, rfl⟩
          · exact Or.inl (segSet_comm (-1, 0) (1, 0) ▸ ⟨s, hs, rfl⟩)
          · exact Or.inr (segSet_comm (0, -1) (0, 1) ▸ ⟨s, hs, rfl⟩)
        · rw [frame_segPoint, ← e1, ← e2]
          rfl
    · exact Or.inl ⟨_, _, adj_loopVertex x, s, hs, rfl⟩
  · have hedge : ∀ w, segSet (polygonShadow (picturePosition path loops out w))
        (polygonShadow (picturePosition path loops out (h.pictureSucc hoe hoo w))) ⊆
        polygonShadow '' (h.pictureEdges hoe hoo) := by
      rintro w _ ⟨s, hs, rfl⟩
      exact ⟨_, ⟨(w, s), ⟨mem_univ _, hs⟩, rfl⟩, h.polygonShadow_pictureSucc hoe hoo w s⟩
    have hedge' : ∀ w, segSet
        (polygonShadow (picturePosition path loops out (h.pictureSucc hoe hoo w)))
        (polygonShadow (picturePosition path loops out w)) ⊆
        polygonShadow '' (h.pictureEdges hoe hoo) :=
      fun w => segSet_comm _ _ ▸ hedge w
    have hout : ∀ d, out d = true → ∀ p q, Consec (path d) p q → segSet p q ⊆
        polygonShadow '' (h.pictureEdges hoe hoo) := by
      intro d hd1 p q hc
      obtain ⟨r, hr, e⟩ := consec_iff_getElem.1 hc
      have e2 : polygonShadow ((picturePosition path loops out) ((h.pictureSucc hoe hoo) (Sum.inl
          (vertexOf path out d hd1 r (Nat.lt_of_succ_lt hr))))) = (path d)[r + 1] :=
        vertexPoint_vertexNext_of_lt h.isDrawing hoe hoo
          (vertexOf path out d hd1 r (Nat.lt_of_succ_lt hr)) hr
      rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [← e2]
      · exact hedge (Sum.inl (vertexOf path out d hd1 r _))
      · exact hedge' (Sum.inl (vertexOf path out d hd1 r _))
    rintro z (⟨p, q, hpq, hz⟩ | hz)
    · rcases hpq with ⟨d, -, hd'⟩ | ⟨l, hl, hl'⟩
      · cases hd1 : out d
        · refine hout (D.edge d) (by rw [hoe, hd1]; rfl) p q ?_ hz
          rw [show path (D.edge d) = (path d).reverse from h.threaded.path_edge d (mem_univ d),
            consec_reverse]
          exact hd'
        · exact hout d hd1 p q hd' hz
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hl
        obtain ⟨r, e⟩ := consec_loop.1 hl'
        rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hedge (Sum.inr ⟨⟨i, hi⟩, r⟩) hz
        · exact hedge' (Sum.inr ⟨⟨i, hi⟩, r⟩) hz
    · obtain ⟨c, v, hv, rfl⟩ := mem_iUnion.1 hz
      have hl : ∀ t : ℝ, segPoint (-1, 0) (1, 0) t = (2 * t - 1, (0 : ℝ)) ∧
          segPoint (0, -1) (0, 1) t = ((0 : ℝ), 2 * t - 1) := fun t => by
        constructor <;> refine Prod.ext ?_ ?_ <;> simp [segPoint] <;> ring
      rcases hv with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · rw [(hl t).1]
        exact ⟨_, (h.strand_mem_cycles hoe hoo c ⟨by linarith [ht.1], by linarith [ht.2]⟩).1, rfl⟩
      · rw [(hl t).2]
        exact ⟨_, (h.strand_mem_cycles hoe hoo c ⟨by linarith [ht.1], by linarith [ht.2]⟩).2, rfl⟩

/-- The middle of a crossing under the passages, and their heights. -/
theorem passage_values (c : D.Crossing) (i : ZMod 4) (hi : i = 0 ∨ i = 1) :
    polygonShadow (cyclePoint (h.pictureSucc hoe hoo) (picturePosition path loops out)
        (Sum.inl (passageVertex h.isDrawing hoe hoo (c, i)), 1 / 2)) = D.centre path c ∧
      cyclePoint (h.pictureSucc hoe hoo) (picturePosition path loops out)
        (Sum.inl (passageVertex h.isDrawing hoe hoo (c, i)), 1 / 2) 2 =
        if D.isOver (c, i) = true then 1 else 0 := by
  refine ⟨?_, cyclePoint_passageVertex_two h.isDrawing hoe hoo (c, i) _⟩
  show polygonShadow (cyclePoint (vertexPerm h.isDrawing hoe hoo) vertexPosition
    (passageVertex h.isDrawing hoe hoo (c, i), 1 / 2)) = _
  rw [polygonShadow_cyclePoint, vertexPoint_passageVertex,
    vertexPoint_vertexNext_passageVertex, segPoint_half_inDart]
  have ha := h.corner_add c
  have a1 := congrArg Prod.fst ha
  have a2 := congrArg Prod.snd ha
  simp only [Prod.fst_add, Prod.snd_add] at a1 a2
  have e0 : D.opp ((c, 0) : D.Dart) = (c, 2) := rfl
  have e1 : D.opp ((c, 1) : D.Dart) = (c, 3) := rfl
  rcases hi with rfl | rfl <;>
  · simp only [e0, e1, centre, overIndex]
    cases D.oddOver c <;>
      simp [segPoint, show (1 : ZMod 4) + 2 = 3 from rfl] <;> exact ⟨by linarith, by linarith⟩

end

/-- **The polygons over a picture.**  A picture is the shadow of a polygonal link with the code
as diagram: two of its points lie over the middle of each crossing, one over every other point,
and the diagonals of the over strands are at height `1`, those of the under strands at `0`. -/
theorem exists_isDiagramOfPolygons :
    ∃ (k : ℕ) (m : Fin k → ℕ) (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)),
      D.IsDiagramOfPolygons v ∧ IsCompact (polygonCarrier v) ∧
      polygonShadow '' polygonCarrier v = D.stateShadow path loops (fun _ => none) ∧
      (∀ x ∈ polygonCarrier v, ∀ y ∈ polygonCarrier v, polygonShadow x = polygonShadow y →
        x ≠ y → ∃ c, polygonShadow x = D.centre path c ∧
          (x 2 = 1 ∧ y 2 = 0 ∨ x 2 = 0 ∧ y 2 = 1)) ∧
      ∀ c, ∀ t ∈ Icc (-1 : ℝ) 1,
        !₂[(D.frame path c (t, 0)).1, (D.frame path c (t, 0)).2, (1 : ℝ)] ∈ polygonCarrier v ∧
          !₂[(D.frame path c (0, t)).1, (D.frame path c (0, t)).2, (0 : ℝ)] ∈ polygonCarrier v := by
  obtain ⟨o⟩ := D.nonempty_orientation
  set σ := h.pictureSucc o.out_edge o.out_opp
  set P' := picturePosition path loops o.out
  have hcyc := h.isDiagramOfCycles_picture o.out_edge o.out_opp
  obtain ⟨k, m, φ, hφ⟩ := exists_cycle_enumeration σ
  have hzero : ∀ i : Fin loops.length, 0 < (loops[i.1]).length := fun i =>
    lt_of_lt_of_le (by norm_num) (h.threaded.loop_three _ (List.getElem_mem i.2)).1
  have hlen : D.loops = loops.length := h.length_loops.symm
  let f : Fin D.loops → DrawingVertex path o.out ⊕ LoopVertex loops := fun i =>
    Sum.inr ⟨Fin.cast hlen i, ⟨0, hzero _⟩⟩
  have hg : ∀ z, Sum.elim (fun _ => (none : Option ℕ)) (fun x : LoopVertex loops => some x.1.1)
      (σ z) = Sum.elim (fun _ => none) (fun x => some x.1.1) z := by
    rintro (w | x) <;> rfl
  have hpolys := hcyc.isDiagramOfPolygons_cycleVertices φ hφ f (fun i i' e => by
      have := eq_of_sameCycle hg e
      simp only [f, Sum.elim_inr, Option.some.injEq, Fin.val_cast] at this
      exact Fin.ext this)
    (fun i c => ⟨fun e => by simpa [f] using eq_of_sameCycle hg e,
      fun e => by simpa [f] using eq_of_sameCycle hg e⟩) (by
    rintro (w | ⟨i, r⟩)
    · obtain ⟨c, hc⟩ := exists_sameCycle_passageVertex h.isDrawing o.out_edge o.out_opp w
      refine Or.inr ⟨c, hc.imp ?_ ?_⟩ <;> intro hc <;> obtain ⟨q, hq⟩ := hc.exists_nat_pow_eq <;>
        exact ⟨(q : ℤ), by
          rw [zpow_natCast]; exact (sumCongr_pow_inl _ _ q).trans (congrArg Sum.inl hq)⟩
    · refine Or.inl ⟨Fin.cast hlen.symm i, (r.1 : ℤ), ?_⟩
      rw [zpow_natCast]
      have key : ∀ q, (σ ^ q) (Sum.inr ⟨i, ⟨0, hzero i⟩⟩) =
          Sum.inr ⟨i, (finRotate _ ^ q) ⟨0, hzero i⟩⟩ := by
        intro q
        induction q with
        | zero => rfl
        | succ q ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
          rfl
      refine (key r.1).trans ?_
      congr 2
      exact Fin.ext (by rw [finRotate_pow_val, zero_add, Nat.mod_eq_of_lt r.2]))
  have hC : polygonCarrier (cycleVertices P' φ) = cyclePoint σ P' '' (univ ×ˢ Icc (0 : ℝ) 1) :=
    polygonCarrier_cycleVertices φ hφ
  refine ⟨k, m, cycleVertices P' φ, hpolys, ?_, hC ▸ h.polygonShadow_cycles _ _, ?_,
    fun c t ht => hC ▸ h.strand_mem_cycles _ _ c ht⟩
  · rw [hC]
    exact isCompact_cyclePoints σ P'
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hsh hne
    simp only [polygonPoint_cycleVertices φ hφ] at hsh hne ⊢
    obtain ⟨c, hc⟩ := hcyc.eq_passage (φ p.1, p.2) ⟨mem_univ _, hp.2⟩ (φ q.1, q.2)
      ⟨mem_univ _, hq.2⟩ (fun e => hne (congrArg _ e)) hsh
    obtain ⟨a0, a2⟩ := h.passage_values o.out_edge o.out_opp c 0 (Or.inl rfl)
    obtain ⟨b0, b2⟩ := h.passage_values o.out_edge o.out_opp c 1 (Or.inr rfl)
    rcases hc with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · refine ⟨c, by rw [e1]; exact a0, ?_⟩
      rw [e1, e2, a2, b2, show D.isOver (c, 1) = !D.isOver (c, 0) from D.isOver_rot c 0]
      cases D.isOver (c, 0) <;> simp
    · refine ⟨c, by rw [e1]; exact b0, ?_⟩
      rw [e1, e2, a2, b2, show D.isOver (c, 1) = !D.isOver (c, 0) from D.isOver_rot c 0]
      cases D.isOver (c, 0) <;> simp

end IsPicture

end PD

end Diagram
