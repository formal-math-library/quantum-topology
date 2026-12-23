/-
A diagram as a face of a connected one in which every state is linked.
-/
import Canon.Diagram.Reduced
import Canon.Lemmas.Diagram.FaceExtension.Kink

/-!
# Connected extensions with linked states

A diagram with a marked arc is a face of a diagram with two split kinks on the marked arc, and
this one is a face of a connected diagram, with a crossing in each of its corners, in which the
circles of every state of the face are linked by crossings with the `0`-smoothing: every outgoing
edge of the cube that merges two circles joins them, and these edges join all circles.  This is
the extension used in Ozsváth and Szabó's comparison of the cube of branched double covers with
the reduced Khovanov complex.

## Main results

* `Diagram.PD.exists_loops_zero`: a diagram is a face of one without free circles.
* `Diagram.PD.exists_joined`: then of a connected one.
* `Diagram.PD.exists_linked`: then of one in which its states are linked.
* `Diagram.PD.exists_faceExtension`: all together, with two kinks on a marked arc.
-/

namespace Diagram

namespace PD

/-! ### Pieces -/

/-- Darts of one crossing belong to one piece. -/
theorem joined_crossing (D : PD) (c : D.Crossing) (i j : ZMod 4) : D.Joined (c, i) (c, j) := by
  have step : ∀ k : ZMod 4, D.Joined (c, k) (c, k + 1) := fun k =>
    Relation.EqvGen.rel _ _ (Or.inr rfl)
  have all : ∀ k : ZMod 4, D.Joined (c, 0) (c, k) := by
    have h1 : D.Joined (c, 0) (c, 1) := step 0
    have h2 : D.Joined (c, 0) (c, 2) := h1.trans _ _ _ (step 1)
    have h3 : D.Joined (c, 0) (c, 3) := h2.trans _ _ _ (step 2)
    intro k
    obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 :=
      (by decide : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) k
    exacts [Relation.EqvGen.refl _, h1, h2, h3]
  exact (Relation.EqvGen.symm _ _ (all i)).trans _ _ _ (all j)

/-- The two ends of an arc belong to one piece. -/
theorem joined_edge (D : PD) (d : D.Dart) : D.Joined d (D.edge d) :=
  Relation.EqvGen.rel _ _ (Or.inl rfl)

variable {D : PD} {x y : D.Dart} {hp : IsPlanarPairing (insEdge D.edge x y)}

/-- The darts of the new crossing of a pinch are in the piece of the pinched darts. -/
theorem joined_pinch_last (hxy : x ≠ y) (i : ZMod 4) :
    (D.pinch x y hp).Joined (liftDart x) (Fin.last D.numCrossings, i) ∧
      (D.pinch x y hp).Joined (liftDart y) (Fin.last D.numCrossings, i) := by
  obtain ⟨v0, v1, vx, vy, v3, v2, vd⟩ := insEdge_values D.edge_edge D.edge_ne hxy
  have hx : (D.pinch x y hp).Joined (liftDart x) (Fin.last D.numCrossings, 0) := by
    have h := (D.pinch x y hp).joined_edge (liftDart x)
    rwa [show (D.pinch x y hp).edge (liftDart x) = (Fin.last D.numCrossings, 0) from vx] at h
  have hy : (D.pinch x y hp).Joined (liftDart y) (Fin.last D.numCrossings, 1) := by
    have h := (D.pinch x y hp).joined_edge (liftDart y)
    rwa [show (D.pinch x y hp).edge (liftDart y) = (Fin.last D.numCrossings, 1) from vy] at h
  exact ⟨hx.trans _ _ _ (joined_crossing _ _ 0 i), hy.trans _ _ _ (joined_crossing _ _ 1 i)⟩

/-- A pinch joins the pieces of the pinched darts. -/
theorem joined_pinch (hxy : x ≠ y) : (D.pinch x y hp).Joined (liftDart x) (liftDart y) :=
  (joined_pinch_last hxy 0).1.trans _ _ _ (Relation.EqvGen.symm _ _ (joined_pinch_last hxy 0).2)

/-- A pinch keeps darts of one piece in one piece. -/
theorem joined_pinch_liftDart (hxy : x ≠ y) {a b : D.Dart} (h : D.Joined a b) :
    (D.pinch x y hp).Joined (liftDart a) (liftDart b) := by
  obtain ⟨v0, v1, vx, vy, v3, v2, vd⟩ := insEdge_values D.edge_edge D.edge_ne hxy
  set E := D.pinch x y hp with hE
  have hl := fun i => joined_pinch_last (hp := hp) hxy i
  have hx : E.Joined (liftDart x) (liftDart (D.edge x)) := by
    by_cases h : D.edge x = y
    · rw [h]
      exact joined_pinch hxy
    · rw [if_neg h] at v3
      have h' := E.joined_edge (Fin.last D.numCrossings, 3)
      rw [show E.edge (Fin.last D.numCrossings, 3) = liftDart (D.edge x) from v3] at h'
      exact (hl 3).1.trans _ _ _ h'
  have hy : E.Joined (liftDart y) (liftDart (D.edge y)) := by
    by_cases h : D.edge y = x
    · rw [h]
      exact Relation.EqvGen.symm _ _ (joined_pinch hxy)
    · rw [if_neg h] at v2
      have h' := E.joined_edge (Fin.last D.numCrossings, 2)
      rw [show E.edge (Fin.last D.numCrossings, 2) = liftDart (D.edge y) from v2] at h'
      exact (hl 2).2.trans _ _ _ h'
  induction h with
  | rel d d' hd =>
    rcases hd with rfl | rfl
    · by_cases h1 : d = x
      · rw [h1]; exact hx
      by_cases h2 : d = y
      · rw [h2]; exact hy
      by_cases h3 : D.edge d = x
      · rw [h3, show d = D.edge x from by rw [← h3, D.edge_edge]]
        exact Relation.EqvGen.symm _ _ hx
      by_cases h4 : D.edge d = y
      · rw [h4, show d = D.edge y from by rw [← h4, D.edge_edge]]
        exact Relation.EqvGen.symm _ _ hy
      have hv := vd d h1 h2
      rw [if_neg h3, if_neg h4] at hv
      have h' := E.joined_edge (liftDart d)
      rwa [show E.edge (liftDart d) = liftDart (D.edge d) from hv] at h'
    · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- A pinch of a diagram in one piece is in one piece. -/
theorem joined_pinch_of_joined (hxy : x ≠ y) (hD : ∀ a b, D.Joined a b)
    (a b : (D.pinch x y hp).Dart) : (D.pinch x y hp).Joined a b := by
  have key : ∀ e : (D.pinch x y hp).Dart, (D.pinch x y hp).Joined (liftDart x) e := fun e => by
    rcases exists_liftDart_or_last e with ⟨d, rfl⟩ | ⟨i, rfl⟩
    exacts [joined_pinch_liftDart hxy (hD x d), (joined_pinch_last hxy i).1]
  exact (Relation.EqvGen.symm _ _ (key a)).trans _ _ _ (key b)

/-! ### No free circles -/

/-- **A diagram is a face of one without components without crossings.** -/
theorem exists_loops_zero (D : PD) :
    ∃ (E : PD) (f : FaceMap D E), E.loops = 0 ∧ SmoothsTo E D f.cr fun _ => false := by
  suffices h : ∀ (n : ℕ) (D : PD), D.loops = n →
      ∃ (E : PD) (f : FaceMap D E), E.loops = 0 ∧ SmoothsTo E D f.cr fun _ => false from
    h _ D rfl
  intro n
  induction n with
  | zero => exact fun D h => ⟨D, FaceMap.refl D, h, SmoothsTo.refl D _⟩
  | succ n ih =>
    intro D h
    have hl : 0 < D.loops := by omega
    obtain ⟨E, g, hg, hs⟩ := ih (D.curlTop hl) (show D.loops - 1 = n by omega)
    exact ⟨E, (D.curlTopFace hl).trans g, hg, hs.trans (D.smoothsTo_curlTop hl) fun _ _ => rfl⟩

/-! ### One piece -/

/-- **A diagram without free circles is a face of one in one piece.** -/
theorem exists_joined (D : PD) :
    ∃ (E : PD) (f : FaceMap D E), E.loops = D.loops ∧ (∀ a b, E.Joined a b) ∧
      SmoothsTo E D f.cr fun _ => false := by
  rcases isEmpty_or_nonempty D.Dart with hD | ⟨⟨x₀⟩⟩
  · exact ⟨D, FaceMap.refl D, rfl, fun a => hD.elim a, SmoothsTo.refl D _⟩
  suffices h : ∀ l : List D.Dart, ∃ (E : PD) (f : FaceMap D E), E.loops = D.loops ∧
      (∀ e : E.Dart, ∃ d : D.Dart, E.Joined (f.cr d.1, d.2) e) ∧
      (SmoothsTo E D f.cr fun _ => false) ∧
      ∀ d ∈ l, E.Joined (f.cr x₀.1, x₀.2) (f.cr d.1, d.2) by
    obtain ⟨E, f, hl, hcover, hs, hall⟩ := h Finset.univ.toList
    refine ⟨E, f, hl, ?_, hs⟩
    have key : ∀ e, E.Joined (f.cr x₀.1, x₀.2) e := fun e => by
      obtain ⟨d, hd⟩ := hcover e
      exact (hall d (Finset.mem_toList.2 (Finset.mem_univ d))).trans _ _ _ hd
    exact fun a b => (Relation.EqvGen.symm _ _ (key a)).trans _ _ _ (key b)
  intro l
  induction l with
  | nil =>
    exact ⟨D, FaceMap.refl D, rfl, fun e => ⟨e, Relation.EqvGen.refl _⟩, SmoothsTo.refl D _,
      fun d hd => by simp at hd⟩
  | cons d l ih =>
    obtain ⟨E, f, hl, hcover, hs, hall⟩ := ih
    by_cases hj : E.Joined (f.cr x₀.1, x₀.2) (f.cr d.1, d.2)
    · exact ⟨E, f, hl, hcover, hs, List.forall_mem_cons.2 ⟨hj, hall⟩⟩
    have hxy : ((f.cr x₀.1, x₀.2) : E.Dart) ≠ (f.cr d.1, d.2) := fun e =>
      hj (e ▸ Relation.EqvGen.refl _)
    let g := pinchFace E _ _ (E.isPlanarPairing_pinch_of_not_joined _ _ hj) hxy
    refine ⟨_, f.trans g, hl, fun e => ?_,
      (E.smoothsTo_pinch _ hxy).trans hs fun _ _ => rfl, List.forall_mem_cons.2
      ⟨joined_pinch hxy, fun d' hd' => joined_pinch_liftDart hxy (hall d' hd')⟩⟩
    rcases exists_liftDart_or_last e with ⟨a, rfl⟩ | ⟨i, rfl⟩
    · obtain ⟨b, hb⟩ := hcover a
      exact ⟨b, joined_pinch_liftDart hxy hb⟩
    · exact ⟨x₀, (joined_pinch_last hxy i).1⟩

/-! ### Linked states -/

/-- A face keeps linked points linked. -/
theorem Linked.map_pt {E F : PD} (f : FaceMap D E) (g : FaceMap E F) {s : D.State}
    {a b : D.Point}
    (h : E.Linked (f.ext s) (E.circleAt (f.ext s) (f.pt a)) (E.circleAt (f.ext s) (f.pt b))) :
    F.Linked ((f.trans g).ext s) (F.circleAt ((f.trans g).ext s) ((f.trans g).pt a))
      (F.circleAt ((f.trans g).ext s) ((f.trans g).pt b)) := by
  have h' := h.map g
  rw [g.circMap_circleAt, g.circMap_circleAt] at h'
  rw [FaceMap.trans_pt, FaceMap.trans_pt]
  exact linked_congr (FaceMap.trans_ext f g s).symm h'

/-- **A diagram in one piece is a face of one in which its states are linked**: there is a
crossing in each corner. -/
theorem exists_linked (D : PD) (hloops : D.loops = 0) (hD : ∀ a b, D.Joined a b) :
    ∃ (E : PD) (f : FaceMap D E), E.loops = 0 ∧ (∀ a b, E.Joined a b) ∧
      (SmoothsTo E D f.cr fun _ => false) ∧
      ∀ (s : D.State) (A B : E.Circle (f.ext s)), E.Linked (f.ext s) A B := by
  suffices h : ∀ l : List D.Dart, ∃ (E : PD) (f : FaceMap D E), E.loops = 0 ∧
      (∀ a b, E.Joined a b) ∧ (SmoothsTo E D f.cr fun _ => false) ∧
      ∀ y ∈ l, ∀ s, E.Linked (f.ext s)
        (E.circleAt (f.ext s) (f.pt (Sum.inl (D.rot y))))
        (E.circleAt (f.ext s) (f.pt (Sum.inl y))) by
    obtain ⟨E, f, hl, hE, hs, hall⟩ := h Finset.univ.toList
    refine ⟨E, f, hl, hE, hs, fun s A B => ?_⟩
    have key : ∀ {a b : D.Dart}, D.Joined a b → E.Linked (f.ext s)
        (E.circleAt (f.ext s) (f.pt (Sum.inl a))) (E.circleAt (f.ext s) (f.pt (Sum.inl b))) := by
      intro a b hab
      induction hab with
      | rel a b hab =>
        rcases hab with rfl | rfl
        · rw [← f.circMap_circleAt, ← f.circMap_circleAt]
          rw [show D.circleAt s (Sum.inl (D.edge a)) = D.circleAt s (Sum.inl a) from
            D.dartCircle_edge s a]
          exact Linked.refl _
        · exact (hall a (Finset.mem_toList.2 (Finset.mem_univ a)) s).symm
      | refl a => exact Linked.refl _
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih ih' => exact ih.trans ih'
    obtain ⟨a, rfl⟩ := f.surj s A
    obtain ⟨b, rfl⟩ := f.surj s B
    rcases a with a | a
    · rcases b with b | b
      · exact key (hD a b)
      · exact (Fin.cast hloops b).elim0
    · exact (Fin.cast hloops a).elim0
  intro l
  induction l with
  | nil =>
    exact ⟨D, FaceMap.refl D, hloops, hD, SmoothsTo.refl D _, fun y hy => by simp at hy⟩
  | cons y l ih =>
    obtain ⟨E, f, hl, hE, hs, hall⟩ := ih
    set y' : E.Dart := (f.cr y.1, y.2)
    have hxy : E.rot y' ≠ y' := fun h =>
      (by decide : ∀ j : ZMod 4, j + 1 ≠ j) _ (congrArg Prod.snd h)
    let g := pinchFace E (E.rot y') y' (E.isPlanarPairing_pinch_rot y') hxy
    refine ⟨_, f.trans g, hl, joined_pinch_of_joined hxy hE,
      (E.smoothsTo_pinch _ hxy).trans hs fun _ _ => rfl, List.forall_mem_cons.2
      ⟨fun s => ?_, fun z hz s => (hall z hz s).map_pt f g⟩⟩
    rw [FaceMap.trans_pt, FaceMap.trans_pt]
    exact linked_congr (FaceMap.trans_ext f g s).symm (linked_pinch E _ _ _ hxy
      (FaceMap.ext_of_notMem g (f.ext s) (pinchFace_last_notMem E _ _ _ hxy)))

/-! ### The extension -/

/-- A diagram in one piece with a crossing is connected. -/
theorem isConnected_of_joined (D : PD) (hloops : D.loops = 0) (c : D.Crossing)
    (hD : ∀ a b, D.Joined a b) : D.IsConnected := by
  refine Or.inr ⟨hloops, ?_⟩
  set G := SimpleGraph.fromRel fun c c' : D.Crossing => ∃ i, (D.edge (c, i)).1 = c'
  have hreach : ∀ {a b : D.Dart}, D.Joined a b → G.Reachable a.1 b.1 := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      rcases hab with rfl | rfl
      · by_cases h : a.1 = (D.edge a).1
        · rw [← h]
        · exact SimpleGraph.Adj.reachable
            ((SimpleGraph.fromRel_adj _ _ _).2 ⟨h, Or.inl ⟨a.2, rfl⟩⟩)
      · exact SimpleGraph.Reachable.refl _
    | refl a => exact SimpleGraph.Reachable.refl _
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  exact (SimpleGraph.connected_iff _).2 ⟨fun a b => hreach (hD (a, 0) (b, 0)), ⟨c⟩⟩

/-- A connected diagram is in one piece. -/
theorem joined_of_isConnected {D : PD} (h : D.IsConnected) (a b : D.Dart) : D.Joined a b := by
  obtain ⟨h0, _⟩ | ⟨_, h⟩ := h
  · exact absurd a.1.isLt (by omega)
  · have key : ∀ {c c' : D.Crossing},
        (SimpleGraph.fromRel fun c c' : D.Crossing => ∃ i, (D.edge (c, i)).1 = c').Reachable c c' →
          D.Joined (c, 0) (c', 0) := by
      intro c c' hr
      rw [SimpleGraph.reachable_iff_reflTransGen] at hr
      induction hr with
      | refl => exact Relation.EqvGen.refl _
      | @tail d d' _ hadj ih =>
        refine ih.trans _ _ _ ?_
        rcases ((SimpleGraph.fromRel_adj _ _ _).1 hadj).2 with ⟨i, hi⟩ | ⟨i, hi⟩ <;> subst hi
        · exact ((D.joined_crossing d 0 i).trans _ _ _ (D.joined_edge _)).trans _ _ _
            (D.joined_crossing _ _ 0)
        · exact Relation.EqvGen.symm _ _
            (((D.joined_crossing d' 0 i).trans _ _ _ (D.joined_edge _)).trans _ _ _
              (D.joined_crossing _ _ 0))
    exact ((D.joined_crossing a.1 a.2 0).trans _ _ _ (key (h.preconnected a.1 b.1))).trans _ _ _
      (D.joined_crossing b.1 0 b.2)

/-- An arc has a point. -/
theorem exists_circleAt_eq_circleOf (D : PD) (p : D.Edge) :
    ∃ a, ∀ s, D.circleAt s a = D.circleOf s p := by
  rcases p with p | l
  · obtain ⟨d, rfl⟩ := Quotient.exists_rep p
    exact ⟨Sum.inl d, fun _ => rfl⟩
  · exact ⟨Sum.inr l, fun _ => rfl⟩

/-- **The extension of a diagram with a marked arc**: the diagram is a face of a diagram `D₁` with
two split kinks outside it on the arc of a dart `q` that lies on the marked circle, and `D₁` is a
face of a connected diagram without free circles in which the circles of every state of `D₁` are
linked; smoothing the crossings off either face by `0` gives its diagram back. -/
theorem exists_faceExtension (D : PD) (p : D.Edge) :
    ∃ (D₁ E : PD) (f : FaceMap D D₁) (g : FaceMap D₁ E) (q : D₁.Dart) (k₁ k₂ : D₁.Crossing),
      k₁ ≠ k₂ ∧ k₁ ∉ Set.range f.cr ∧ k₂ ∉ Set.range f.cr ∧
      D₁.IsSplitKink k₁ q ∧ D₁.IsSplitKink k₂ q ∧
      (∀ s, D₁.dartCircle (f.ext s) q = f.circMap s (D.circleOf s p)) ∧
      D₁.loops = 0 ∧ E.loops = 0 ∧ E.IsConnected ∧
      (∀ (t : D₁.State) (A B : E.Circle (g.ext t)), E.Linked (g.ext t) A B) ∧
      (SmoothsTo D₁ D f.cr fun _ => false) ∧ SmoothsTo E D₁ g.cr fun _ => false := by
  obtain ⟨a, ha⟩ := D.exists_circleAt_eq_circleOf p
  obtain ⟨D₀, f₀, h₀, hs₀⟩ := D.exists_loops_zero
  obtain ⟨x, hx⟩ : ∃ x, f₀.pt a = Sum.inl x := by
    rcases f₀.pt a with x | l
    exacts [⟨x, rfl⟩, (Fin.cast h₀ l).elim0]
  obtain ⟨D₁, f₁, k₁, k₂, hk, hk₁, hk₂, hl₁, hK₁, hK₂, hs₁⟩ := D₀.exists_two_kinks x
  obtain ⟨D₂, g₁, hl₂, hD₂, hs₂⟩ := D₁.exists_joined
  obtain ⟨E, g₂, hlE, hE, hs₃, hlink⟩ := D₂.exists_linked (hl₂.trans (hl₁.trans h₀)) hD₂
  refine ⟨D₁, E, f₀.trans f₁, g₁.trans g₂, (f₁.cr x.1, x.2), k₁, k₂, hk, ?_, ?_, hK₁, hK₂,
    fun s => ?_, hl₁.trans h₀, hlE, E.isConnected_of_joined hlE (g₂.cr (g₁.cr k₁)) hE, ?_,
    hs₁.trans hs₀ fun _ _ => rfl, hs₃.trans hs₂ fun _ _ => rfl⟩
  · exact fun ⟨c, hc⟩ => hk₁ ⟨f₀.cr c, hc⟩
  · exact fun ⟨c, hc⟩ => hk₂ ⟨f₀.cr c, hc⟩
  · rw [← ha, FaceMap.circMap_circleAt, FaceMap.trans_pt, hx]
    rfl
  · intro t
    rw [FaceMap.trans_ext]
    exact hlink _

end PD

end Diagram
