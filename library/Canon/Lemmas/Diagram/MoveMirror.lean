/-
Mirror images and reversed strands of the Reidemeister moves on plane diagrams.
-/
import Canon.Lemmas.Diagram.BigonSigns
import Canon.Lemmas.Diagram.MoveCrossings
import Canon.Lemmas.Diagram.PlaneSymmetry

/-!
# Mirror images and reversed strands of the Reidemeister moves

The mirror image of a plane diagram has the same curves and the other branch on top at every
crossing.  The mirror images of two diagrams that differ by a third Reidemeister move differ by a
third move again, in which the former bottom arc is the top arc; its oriented form is obtained by
reading the three signs in the opposite order and changing them.

Reversing the direction of one strand of a third move, on a circle that carries no other strand
of the move, gives a third move again, in which the two crossings of that strand have changed
their signs.  A third move that moves only its top strand, between three different circles,
removes the two crossings of that strand, so every other reading of the two diagrams as a third
move has the same two crossings on its top arc.

Reversing the circle of the kink of a first move gives a first move whose loop turns the other
way and whose first passage is the former second passage; reversing the upper or the lower strand
of a second move gives a second move in which the strands are parallel exactly if they were not,
and reversing the lower strand also changes the sign of the first crossing.

## Main results

* `Diagram.PlaneDiagram.mirror_isOver_of_isOver`: in the mirror image the lower branch of a
  crossing passes over.
* `Diagram.PlaneDiagram.SlidesTriangle.mirror`: the mirror image of a third move.
* `Diagram.PlaneDiagram.SlidesTriangle.isForwardMove_mirror`: its oriented form.
* `Diagram.PlaneDiagram.SlidesTriangle.reorient_top`: a third move with its top strand reversed.
* `Diagram.PlaneDiagram.SlidesTriangle.isForwardMove_reorient_top`: its oriented form.
* `Diagram.PlaneDiagram.SlidesTriangle.pos_iff_reorient_top`,
  `Diagram.PlaneDiagram.SlidesTriangle.pos_iff_reorient_middle`: the signs of the three crossings
  when the top or the middle strand is reversed.
* `Diagram.PlaneDiagram.SlidesTriangle.eq_or_eq_of_isForwardMove`,
  `Diagram.PlaneDiagram.SlidesTriangle.eq_or_eq_of_isForwardMove_reorient_top`: if a third move
  between three different circles keeps the middle and the bottom arc, then every reading of the
  same two diagrams as a third move has the two signs of the top arc, in one order or the other.
* `Diagram.PlaneDiagram.AddsKink.reorient`, `Diagram.PlaneDiagram.AddsKink.isForwardMove_reorient`:
  a first move with its circle reversed, and its oriented form.
* `Diagram.PlaneDiagram.AddsBigon.reorient_upper`,
  `Diagram.PlaneDiagram.AddsBigon.isForwardMove_reorient_upper`: a second move with its upper
  strand reversed, and its oriented form.
* `Diagram.PlaneDiagram.AddsBigon.reorient_lower`,
  `Diagram.PlaneDiagram.AddsBigon.isForwardMove_reorient_lower`: a second move with its lower
  strand reversed, and its oriented form.
-/

open Set

namespace Diagram

namespace PlaneDiagram

variable {n : ℕ}

/-- In the mirror image of a diagram, the branch that passes under at a crossing passes over. -/
theorem mirror_isOver_of_isOver (D : PlaneDiagram n) {i j : Fin n} {s t : ℝ} (h : D i s = D j t)
    (hne : ¬ SameParam i j s t) (ho : D.IsOver j t) : D.mirror.IsOver i s :=
  ⟨⟨j, t, h, hne⟩, fun hi => (D.isOver_xor h hne).1 hi ho⟩

/-- The meeting points of two arcs, with the two arcs exchanged. -/
theorem swap_mem_arcMeet_iff (D : PlaneDiagram n) {i j : Fin n} {a b a' b' : ℝ} {p : ℝ × ℝ} :
    p.swap ∈ D.arcMeet j a' b' i a b ↔ p ∈ D.arcMeet i a b j a' b' :=
  ⟨fun h => ⟨h.2.1, h.1, h.2.2.symm⟩, fun h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩

/-- If two arcs meet in a single point, then so do the two arcs in the other order. -/
theorem arcMeet_eq_singleton_swap {D : PlaneDiagram n} {i j : Fin n} {a b a' b' : ℝ} {p : ℝ × ℝ}
    (h : D.arcMeet i a b j a' b' = {p}) : D.arcMeet j a' b' i a b = {p.swap} := by
  ext q
  rw [mem_singleton_iff, ← q.swap_swap, D.swap_mem_arcMeet_iff, h, mem_singleton_iff]
  exact ⟨fun e => by rw [e], fun e => by rw [← q.swap.swap_swap, e, Prod.swap_swap]⟩

section Triangle

variable {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {i j k : Fin n}
  {a b a' b' a'' b'' : ℝ} {x y z x' y' z' : ℝ × ℝ}

/-- **The mirror image of a triangle**: if a disc meets a diagram in a triangle whose three
crossings are passed at different points of the circles, then it meets the mirror image in the
triangle with the bottom arc on top and the top arc at the bottom. -/
theorem IsTriangle.mirror (h : D.IsTriangle c r i j k a b a' b' a'' b'' x y z)
    (hx : ¬ SameParam i j x.1 x.2) (hy : ¬ SameParam i k y.1 y.2) (hz : ¬ SameParam j k z.1 z.2) :
    D.mirror.IsTriangle c r k j i a'' b'' a' b' a b z.swap y.swap x.swap := by
  have mx := h.mem_top_middle
  have my := h.mem_top_bottom
  have mz := h.mem_middle_bottom
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨⟨fun l u => (h1.1 l u).trans (by tauto), fun l u => (h1.2 l u).trans (by tauto)⟩,
    h4, h3, h2, arcMeet_eq_singleton_swap h7, arcMeet_eq_singleton_swap h6,
    arcMeet_eq_singleton_swap h5, ?_, ?_, ?_⟩
  · exact D.mirror_isOver_of_isOver mz.2.2.symm (fun e => hz e.symm) h10
  · exact D.mirror_isOver_of_isOver my.2.2.symm (fun e => hy e.symm) h9
  · exact D.mirror_isOver_of_isOver mx.2.2.symm (fun e => hx e.symm) h8

/-- **The mirror image of a third move is a third move**, in which the bottom arc of the given
move is the top arc and its top arc the bottom arc. -/
theorem SlidesTriangle.mirror
    (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') :
    SlidesTriangle D.mirror D'.mirror c r k j i a'' b'' a' b' a b z.swap y.swap x.swap
      z'.swap y'.swap x'.swap := by
  have hr := h.reverse
  refine ⟨fun l u hk hj hi => ?_,
    h.2.1.mirror h.not_sameParam_top_middle h.not_sameParam_top_bottom
      h.not_sameParam_middle_bottom,
    h.2.2.1.mirror hr.not_sameParam_top_middle hr.not_sameParam_top_bottom
      hr.not_sameParam_middle_bottom,
    h.2.2.2.2.2.symm, h.2.2.2.2.1.symm, h.2.2.2.1.symm⟩
  have hO : ∀ m t, D m t ∉ Metric.ball c r → D' m t = D m t ∧ (D'.IsOver m t ↔ D.IsOver m t) := by
    intro m t hball
    refine h.1 m t (fun e => hball ?_) (fun e => hball ?_) (fun e => hball ?_)
    · exact (h.2.1.1.2 m t).2 (Or.inl e)
    · exact (h.2.1.1.2 m t).2 (Or.inr (Or.inl e))
    · exact (h.2.1.1.2 m t).2 (Or.inr (Or.inr e))
  have hO' : ∀ m t, D' m t ∉ Metric.ball c r → D' m t = D m t := by
    intro m t hball
    refine (h.1 m t (fun e => hball ?_) (fun e => hball ?_) (fun e => hball ?_)).1
    · exact (h.2.2.1.1.2 m t).2 (Or.inl e)
    · exact (h.2.2.1.1.2 m t).2 (Or.inr (Or.inl e))
    · exact (h.2.2.1.1.2 m t).2 (Or.inr (Or.inr e))
  have hball : D l u ∉ Metric.ball c r := by
    intro hb
    rcases (h.2.1.1.2 l u).1 hb with e | e | e
    · exact hi e
    · exact hj e
    · exact hk e
  obtain ⟨e1, e2⟩ := hO l u hball
  refine ⟨e1, ?_⟩
  rw [mirror_over_iff, mirror_over_iff, e2]
  refine and_congr_left fun _ => ⟨?_, ?_⟩
  · rintro ⟨m, t, hm, hne⟩
    have hb : D' m t ∉ Metric.ball c r := by
      rw [← hm, e1]
      exact hball
    exact ⟨m, t, by rw [← e1, hm, hO' m t hb], hne⟩
  · rintro ⟨m, t, hm, hne⟩
    have hb : D m t ∉ Metric.ball c r := by
      rw [← hm]
      exact hball
    exact ⟨m, t, by rw [e1, hm, (hO m t hb).1], hne⟩

/-- **The oriented form of the mirror image of a third move**: if a third move has the oriented
form `(tm, tb, mb)`, then its mirror image, read with the former bottom arc on top, has the
oriented form `(!mb, !tb, !tm)`: the three crossings change their signs, and the crossing of the
top with the middle arc becomes the crossing of the middle with the bottom arc. -/
theorem SlidesTriangle.isForwardMove_mirror
    (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') {tm tb mb : Bool}
    (htm : tm = true ↔ 0 < planeDet (deriv (D i) x.1) (deriv (D j) x.2))
    (htb : tb = true ↔ 0 < planeDet (deriv (D i) y.1) (deriv (D k) y.2))
    (hmb : mb = true ↔ 0 < planeDet (deriv (D j) z.1) (deriv (D k) z.2)) :
    IsForwardMove (.inr (.inr (!mb, !tb, !tm))) D.mirror D'.mirror := by
  have key : ∀ {l m : Fin n} {s t : ℝ} {e : Bool}, D l s = D m t → ¬ SameParam l m s t →
      (e = true ↔ 0 < planeDet (deriv (D l) s) (deriv (D m) t)) →
      ((!e) = true ↔ 0 < planeDet (deriv (D.mirror m) t) (deriv (D.mirror l) s)) := by
    intro l m s t e hst hne he
    have h0 := D.planeDet_deriv_ne_zero hst hne
    have hsw : planeDet (deriv (D.mirror m) t) (deriv (D.mirror l) s) =
        -planeDet (deriv (D l) s) (deriv (D m) t) := planeDet_swap _ _
    rw [hsw]
    cases e
    · have hn : ¬ 0 < planeDet (deriv (D l) s) (deriv (D m) t) := fun hp => by simpa using he.2 hp
      exact ⟨fun _ => by
        have := lt_of_le_of_ne (not_lt.1 hn) h0
        linarith, fun _ => rfl⟩
    · have hp := he.1 rfl
      exact ⟨fun e' => by simp at e', fun hneg => by linarith⟩
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h.mirror,
    key h.2.1.mem_middle_bottom.2.2 h.not_sameParam_middle_bottom hmb,
    key h.2.1.mem_top_bottom.2.2 h.not_sameParam_top_bottom htb,
    key h.2.1.mem_top_middle.2.2 h.not_sameParam_top_middle htm⟩

end Triangle

/-! ### Reversing a strand of a third move -/

section Reverse

variable {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {i j k : Fin n}
  {a b a' b' a'' b'' : ℝ} {x y z x' y' z' : ℝ × ℝ}

/-- **Reversing the top strand of a triangle.**  If the direction of the top strand is reversed,
the three arcs still form a triangle with the same top, middle and bottom arc; the arc `[a, b]`
of the top strand becomes the arc `[-b, -a]`, and the parameters of its two crossings change
sign. -/
theorem IsTriangle.reorient_top (hij : i ≠ j) (hik : i ≠ k)
    (h : D.IsTriangle c r i j k a b a' b' a'' b'' x y z) :
    (D.reorient fun l => decide (l = i)).IsTriangle c r i j k (-b) (-a) a' b' a'' b''
      (-x.1, x.2) (-y.1, y.2) z := by
  obtain ⟨hM, h1, h2, h3, hx, hy, hz, ox, oy, oz⟩ := h
  have hji : j ≠ i := fun e => hij e.symm
  have hki : k ≠ i := fun e => hik e.symm
  have hon : ∀ l u, (OnArc i (-b) (-a) l u ∨ OnArc j a' b' l u ∨ OnArc k a'' b'' l u) ↔
      (OnArc i a b l (flipParam (decide (l = i)) u) ∨
        OnArc j a' b' l (flipParam (decide (l = i)) u) ∨
        OnArc k a'' b'' l (flipParam (decide (l = i)) u)) := by
    intro l u
    by_cases hl : l = i
    · subst hl
      have e1 : ∀ v, ¬ OnArc j a' b' l v := fun v hv => hij hv.1
      have e2 : ∀ v, ¬ OnArc k a'' b'' l v := fun v hv => hik hv.1
      simp [flipParam, e1, e2, onArc_neg]
    · have e1 : ∀ a₀ b₀ v, ¬ OnArc i a₀ b₀ l v := fun _ _ v hv => hl hv.1
      simp [flipParam, hl, e1]
  have hin : ∀ l u, (InArc i (-b) (-a) l u ∨ InArc j a' b' l u ∨ InArc k a'' b'' l u) ↔
      (InArc i a b l (flipParam (decide (l = i)) u) ∨
        InArc j a' b' l (flipParam (decide (l = i)) u) ∨
        InArc k a'' b'' l (flipParam (decide (l = i)) u)) := by
    intro l u
    by_cases hl : l = i
    · subst hl
      have e1 : ∀ v, ¬ InArc j a' b' l v := fun v hv => hij hv.1
      have e2 : ∀ v, ¬ InArc k a'' b'' l v := fun v hv => hik hv.1
      simp [flipParam, e1, e2, inArc_neg]
    · have e1 : ∀ a₀ b₀ v, ¬ InArc i a₀ b₀ l v := fun _ _ v hv => hl hv.1
      simp [flipParam, hl, e1]
  refine ⟨⟨fun l u => ?_, fun l u => ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hM.1 l (flipParam (decide (l = i)) u)).trans (hon l u).symm
  · exact (hM.2 l (flipParam (decide (l = i)) u)).trans (hin l u).symm
  · refine Set.eq_empty_of_forall_notMem fun p hp => ?_
    have hp' : (-p.2, -p.1) ∈ D.arcSelfMeet i a b := by
      refine ⟨⟨by linarith [hp.2.1.2], by linarith [hp.2.1.1]⟩,
        ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, by linarith [hp.2.2.1], ?_⟩
      have e := hp.2.2.2
      rw [reorient_decide_apply_self, reorient_decide_apply_self] at e
      exact e.symm
    rw [h1] at hp'
    exact hp'
  · refine Set.eq_empty_of_forall_notMem fun p hp => ?_
    have hp' : p ∈ D.arcSelfMeet j a' b' := by
      refine ⟨hp.1, hp.2.1, hp.2.2.1, ?_⟩
      have e := hp.2.2.2
      rwa [reorient_decide_apply_of_ne D hji, reorient_decide_apply_of_ne D hji] at e
    rw [h2] at hp'
    exact hp'
  · refine Set.eq_empty_of_forall_notMem fun p hp => ?_
    have hp' : p ∈ D.arcSelfMeet k a'' b'' := by
      refine ⟨hp.1, hp.2.1, hp.2.2.1, ?_⟩
      have e := hp.2.2.2
      rwa [reorient_decide_apply_of_ne D hki, reorient_decide_apply_of_ne D hki] at e
    rw [h3] at hp'
    exact hp'
  · ext p
    constructor
    · intro hp
      have hp' : (-p.1, p.2) ∈ D.arcMeet i a b j a' b' := by
        refine ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2.1, ?_⟩
        have e := hp.2.2
        rwa [reorient_decide_apply_self, reorient_decide_apply_of_ne D hji] at e
      rw [hx] at hp'
      have e : (-p.1, p.2) = x := hp'
      rw [Set.mem_singleton_iff, ← e]
      simp
    · intro hp
      rw [Set.mem_singleton_iff] at hp
      subst hp
      have hx' : x ∈ D.arcMeet i a b j a' b' := by
        rw [hx]
        exact Set.mem_singleton _
      refine ⟨⟨by linarith [hx'.1.2], by linarith [hx'.1.1]⟩, hx'.2.1, ?_⟩
      show (D.reorient fun l => decide (l = i)) i (-x.1) =
        (D.reorient fun l => decide (l = i)) j x.2
      rw [reorient_decide_apply_self, reorient_decide_apply_of_ne D hji, neg_neg]
      exact hx'.2.2
  · ext p
    constructor
    · intro hp
      have hp' : (-p.1, p.2) ∈ D.arcMeet i a b k a'' b'' := by
        refine ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hp.2.1, ?_⟩
        have e := hp.2.2
        rwa [reorient_decide_apply_self, reorient_decide_apply_of_ne D hki] at e
      rw [hy] at hp'
      have e : (-p.1, p.2) = y := hp'
      rw [Set.mem_singleton_iff, ← e]
      simp
    · intro hp
      rw [Set.mem_singleton_iff] at hp
      subst hp
      have hy' : y ∈ D.arcMeet i a b k a'' b'' := by
        rw [hy]
        exact Set.mem_singleton _
      refine ⟨⟨by linarith [hy'.1.2], by linarith [hy'.1.1]⟩, hy'.2.1, ?_⟩
      show (D.reorient fun l => decide (l = i)) i (-y.1) =
        (D.reorient fun l => decide (l = i)) k y.2
      rw [reorient_decide_apply_self, reorient_decide_apply_of_ne D hki, neg_neg]
      exact hy'.2.2
  · ext p
    constructor
    · intro hp
      have hp' : p ∈ D.arcMeet j a' b' k a'' b'' := by
        refine ⟨hp.1, hp.2.1, ?_⟩
        have e := hp.2.2
        rwa [reorient_decide_apply_of_ne D hji, reorient_decide_apply_of_ne D hki] at e
      rwa [hz] at hp'
    · intro hp
      have hp' : p ∈ D.arcMeet j a' b' k a'' b'' := by
        rw [hz]
        exact hp
      refine ⟨hp'.1, hp'.2.1, ?_⟩
      show (D.reorient fun l => decide (l = i)) j p.1 =
        (D.reorient fun l => decide (l = i)) k p.2
      rw [reorient_decide_apply_of_ne D hji, reorient_decide_apply_of_ne D hki]
      exact hp'.2.2
  · show (D.reorient fun l => decide (l = i)).IsOver i (-x.1)
    rw [reorient_decide_isOver_self, neg_neg]
    exact ox
  · show (D.reorient fun l => decide (l = i)).IsOver i (-y.1)
    rw [reorient_decide_isOver_self, neg_neg]
    exact oy
  · exact (reorient_decide_isOver_of_ne D hji _).2 oz

/-- **Reversing the top strand of a third move** gives a third move between the diagrams with
that strand reversed, in the same disc and with the same top, middle and bottom arc. -/
theorem SlidesTriangle.reorient_top (hij : i ≠ j) (hik : i ≠ k)
    (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') :
    SlidesTriangle (D.reorient fun l => decide (l = i)) (D'.reorient fun l => decide (l = i))
      c r i j k (-b) (-a) a' b' a'' b'' (-x.1, x.2) (-y.1, y.2) z (-x'.1, x'.2) (-y'.1, y'.2)
      z' := by
  obtain ⟨h0, hT, hT', o1, o2, o3⟩ := h
  refine ⟨fun l u hi hj hk => ?_, hT.reorient_top hij hik, hT'.reorient_top hij hik, ?_, o2,
    o3⟩
  · by_cases hl : l = i
    · subst hl
      have e := h0 l (-u) (fun hv => hi (inArc_neg.2 hv)) (fun hv => hij hv.1)
        (fun hv => hik hv.1)
      rw [reorient_decide_apply_self, reorient_decide_apply_self, reorient_decide_isOver_self,
        reorient_decide_isOver_self]
      exact e
    · have e := h0 l u (fun hv => hl hv.1) hj hk
      rw [reorient_decide_apply_of_ne D' hl, reorient_decide_apply_of_ne D hl,
        reorient_decide_isOver_of_ne D' hl, reorient_decide_isOver_of_ne D hl]
      exact e
  · rcases o1 with ⟨p, q⟩ | ⟨p, q⟩
    · exact Or.inr ⟨by show -y.1 < -x.1; linarith, by show -x'.1 < -y'.1; linarith⟩
    · exact Or.inl ⟨by show -x.1 < -y.1; linarith, by show -y'.1 < -x'.1; linarith⟩

/-- A boolean that records whether a non-zero number is positive records, negated, whether its
opposite is positive. -/
theorem not_eq_true_iff_neg_pos {e : Bool} {d : ℝ} (h0 : d ≠ 0) (he : e = true ↔ 0 < d) :
    (!e) = true ↔ 0 < -d := by
  cases e
  · have hn : ¬ 0 < d := fun hp => by simpa using he.2 hp
    exact ⟨fun _ => by
      have := lt_of_le_of_ne (not_lt.1 hn) h0
      linarith, fun _ => rfl⟩
  · have hp := he.1 rfl
    exact ⟨fun e' => by simp at e', fun hneg => by linarith⟩

/-- The determinant of two plane vectors changes sign when the first vector does. -/
theorem planeDet_neg_left (u v : EuclideanSpace ℝ (Fin 2)) : planeDet (-u) v = -planeDet u v := by
  show (-u) 0 * v 1 - (-u) 1 * v 0 = -(u 0 * v 1 - u 1 * v 0)
  simp only [PiLp.neg_apply]
  ring

/-- The determinant of two plane vectors changes sign when the second vector does. -/
theorem planeDet_neg_right (u v : EuclideanSpace ℝ (Fin 2)) :
    planeDet u (-v) = -planeDet u v := by
  show u 0 * (-v) 1 - u 1 * (-v) 0 = -(u 0 * v 1 - u 1 * v 0)
  simp only [PiLp.neg_apply]
  ring

/-- **The signs of the crossings when the top strand of a third move is reversed**: the two
crossings of the top strand change their signs and the crossing of the middle and the bottom
strand keeps its sign. -/
theorem SlidesTriangle.pos_iff_reorient_top (hij : i ≠ j) (hik : i ≠ k)
    (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') {tm tb mb : Bool}
    (htm : tm = true ↔ 0 < planeDet (deriv (D i) x.1) (deriv (D j) x.2))
    (htb : tb = true ↔ 0 < planeDet (deriv (D i) y.1) (deriv (D k) y.2))
    (hmb : mb = true ↔ 0 < planeDet (deriv (D j) z.1) (deriv (D k) z.2)) :
    ((!tm) = true ↔ 0 < planeDet (deriv ((D.reorient fun l => decide (l = i)) i) (-x.1))
        (deriv ((D.reorient fun l => decide (l = i)) j) x.2)) ∧
      ((!tb) = true ↔ 0 < planeDet (deriv ((D.reorient fun l => decide (l = i)) i) (-y.1))
        (deriv ((D.reorient fun l => decide (l = i)) k) y.2)) ∧
      (mb = true ↔ 0 < planeDet (deriv ((D.reorient fun l => decide (l = i)) j) z.1)
        (deriv ((D.reorient fun l => decide (l = i)) k) z.2)) := by
  have hji : j ≠ i := fun e => hij e.symm
  have hki : k ≠ i := fun e => hik e.symm
  refine ⟨?_, ?_, ?_⟩
  · rw [deriv_reorient_decide_self, deriv_reorient_decide_of_ne D hji, neg_neg, planeDet_neg_left]
    exact not_eq_true_iff_neg_pos
      (D.planeDet_deriv_ne_zero h.2.1.mem_top_middle.2.2 h.not_sameParam_top_middle) htm
  · rw [deriv_reorient_decide_self, deriv_reorient_decide_of_ne D hki, neg_neg, planeDet_neg_left]
    exact not_eq_true_iff_neg_pos
      (D.planeDet_deriv_ne_zero h.2.1.mem_top_bottom.2.2 h.not_sameParam_top_bottom) htb
  · rw [deriv_reorient_decide_of_ne D hji, deriv_reorient_decide_of_ne D hki]
    exact hmb

/-- **Reversing the top strand of an oriented third move**: if a third move has the oriented
form `(tm, tb, mb)` and its top strand lies on another circle than the two other strands, then
the diagrams with the top strand reversed differ by a third move of the oriented form
`(!tm, !tb, mb)`. -/
theorem SlidesTriangle.isForwardMove_reorient_top (hij : i ≠ j) (hik : i ≠ k)
    (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') {tm tb mb : Bool}
    (htm : tm = true ↔ 0 < planeDet (deriv (D i) x.1) (deriv (D j) x.2))
    (htb : tb = true ↔ 0 < planeDet (deriv (D i) y.1) (deriv (D k) y.2))
    (hmb : mb = true ↔ 0 < planeDet (deriv (D j) z.1) (deriv (D k) z.2)) :
    IsForwardMove (.inr (.inr (!tm, !tb, mb))) (D.reorient fun l => decide (l = i))
      (D'.reorient fun l => decide (l = i)) := by
  obtain ⟨e1, e2, e3⟩ := h.pos_iff_reorient_top hij hik htm htb hmb
  exact ⟨c, r, i, j, k, -b, -a, a', b', a'', b'', (-x.1, x.2), (-y.1, y.2), z, (-x'.1, x'.2),
    (-y'.1, y'.2), z', h.reorient_top hij hik, e1, e2, e3⟩

/-- **The signs of the crossings when the middle strand of a third move is reversed**: the two
crossings of the middle strand change their signs and the crossing of the top and the bottom
strand keeps its sign. -/
theorem SlidesTriangle.pos_iff_reorient_middle (hij : i ≠ j) (hjk : j ≠ k)
    (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') {tm tb mb : Bool}
    (htm : tm = true ↔ 0 < planeDet (deriv (D i) x.1) (deriv (D j) x.2))
    (htb : tb = true ↔ 0 < planeDet (deriv (D i) y.1) (deriv (D k) y.2))
    (hmb : mb = true ↔ 0 < planeDet (deriv (D j) z.1) (deriv (D k) z.2)) :
    ((!tm) = true ↔ 0 < planeDet (deriv ((D.reorient fun l => decide (l = j)) i) x.1)
        (deriv ((D.reorient fun l => decide (l = j)) j) (-x.2))) ∧
      (tb = true ↔ 0 < planeDet (deriv ((D.reorient fun l => decide (l = j)) i) y.1)
        (deriv ((D.reorient fun l => decide (l = j)) k) y.2)) ∧
      ((!mb) = true ↔ 0 < planeDet (deriv ((D.reorient fun l => decide (l = j)) j) (-z.1))
        (deriv ((D.reorient fun l => decide (l = j)) k) z.2)) := by
  have hkj : k ≠ j := fun e => hjk e.symm
  refine ⟨?_, ?_, ?_⟩
  · rw [deriv_reorient_decide_of_ne D hij, deriv_reorient_decide_self, neg_neg,
      planeDet_neg_right]
    exact not_eq_true_iff_neg_pos
      (D.planeDet_deriv_ne_zero h.2.1.mem_top_middle.2.2 h.not_sameParam_top_middle) htm
  · rw [deriv_reorient_decide_of_ne D hij, deriv_reorient_decide_of_ne D hkj]
    exact htb
  · rw [deriv_reorient_decide_self, deriv_reorient_decide_of_ne D hkj, neg_neg, planeDet_neg_left]
    exact not_eq_true_iff_neg_pos
      (D.planeDet_deriv_ne_zero h.2.1.mem_middle_bottom.2.2 h.not_sameParam_middle_bottom) hmb

end Reverse

/-! ### Two readings of one third move -/

section Rigid

variable {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {i j k : Fin n}
  {a b a' b' a'' b'' : ℝ} {x y z x' y' z' : ℝ × ℝ}

/-- The upper and the lower branch of a crossing are determined by the crossing point: two
descriptions of one crossing, each with its upper branch first, name the same two points of the
circles in the same order. -/
theorem sameParam_of_isOver (D : PlaneDiagram n) {l m l₂ m₂ : Fin n} {u v u₂ v₂ : ℝ}
    (h : D l u = D m v) (hne : ¬ SameParam l m u v) (ho : D.IsOver l u)
    (h₂ : D l₂ u₂ = D m₂ v₂) (hne₂ : ¬ SameParam l₂ m₂ u₂ v₂) (ho₂ : D.IsOver l₂ u₂)
    (he : D l₂ u₂ = D l u) : SameParam l₂ l u₂ u ∧ SameParam m₂ m v₂ v := by
  have hun : ¬ D.IsOver m v := (D.isOver_xor h hne).1 ho
  have hun₂ : ¬ D.IsOver m₂ v₂ := (D.isOver_xor h₂ hne₂).1 ho₂
  constructor
  · rcases D.sameParam_or_sameParam h he hne with s | s
    · exact s
    · exact absurd ((D.over_iff_of_sameParam s).1 ho₂) hun
  · rcases D.sameParam_or_sameParam h (h₂.symm.trans he) hne with s | s
    · exact absurd ((D.over_iff_of_sameParam s).2 ho) hun₂
    · exact s

/-- **A third move that moves only the top strand removes both crossings of the top strand.**
If the middle and the bottom arc of a third move are the same in both diagrams, then the two
crossings of the top arc of the first diagram are not crossings of the second diagram. -/
theorem SlidesTriangle.notMem_crossings_of_eqOn
    (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z')
    (hj : ∀ u ∈ Icc a' b', D' j u = D j u) (hk : ∀ u ∈ Icc a'' b'', D' k u = D k u) :
    D i x.1 ∉ D'.crossings ∧ D i y.1 ∉ D'.crossings := by
  have hx := h.2.1.mem_top_middle
  have hy := h.2.1.mem_top_bottom
  have hz := h.2.1.mem_middle_bottom
  have hx' := h.2.2.1.mem_top_middle
  have hy' := h.2.2.1.mem_top_bottom
  -- the crossing of the middle and the bottom arc is the same in both diagrams
  have ez : z' = z := by
    have hmem : z ∈ D'.arcMeet j a' b' k a'' b'' :=
      ⟨hz.1, hz.2.1, by rw [hj _ hz.1, hk _ hz.2.1]; exact hz.2.2⟩
    rw [h.2.2.1.2.2.2.2.2.2.1, mem_singleton_iff] at hmem
    exact hmem.symm
  have ex : x.2 ≠ x'.2 := by
    rcases h.2.2.2.2.1 with ⟨p, q⟩ | ⟨p, q⟩
    · rw [ez] at q
      exact (p.trans q).ne
    · rw [ez] at q
      exact (q.trans p).ne'
  have ey : y.2 ≠ y'.2 := by
    rcases h.2.2.2.2.2 with ⟨p, q⟩ | ⟨p, q⟩
    · rw [ez] at q
      exact (p.trans q).ne
    · rw [ez] at q
      exact (q.trans p).ne'
  constructor
  · intro hc
    rcases h.2.2.1.eq_of_mem_crossings hc
      (Metric.ball_subset_closedBall h.apply_top_middle_mem_ball) with e | e | e
    · have e2 : D j x.2 = D j x'.2 := by rw [← hx.2.2, e, hx'.2.2, hj _ hx'.2.1]
      exact apply_ne_of_arcSelfMeet_eq_empty h.2.1.2.2.1 hx.2.1 hx'.2.1 ex e2
    · have e2 : D j x.2 = D k y'.2 := by rw [← hx.2.2, e, hy'.2.2, hk _ hy'.2.1]
      have hmem : (x.2, y'.2) ∈ D.arcMeet j a' b' k a'' b'' := ⟨hx.2.1, hy'.2.1, e2⟩
      rw [h.2.1.2.2.2.2.2.2.1, mem_singleton_iff] at hmem
      have e3 := congrArg Prod.fst hmem
      exact h.middle_ne e3
    · rw [ez, hj _ hz.1] at e
      exact h.apply_middle_ne e
  · intro hc
    rcases h.2.2.1.eq_of_mem_crossings hc
      (Metric.ball_subset_closedBall h.apply_top_bottom_mem_ball) with e | e | e
    · have e2 : D j x'.2 = D k y.2 := by rw [← hy.2.2, e, hx'.2.2, hj _ hx'.2.1]
      have hmem : (x'.2, y.2) ∈ D.arcMeet j a' b' k a'' b'' := ⟨hx'.2.1, hy.2.1, e2⟩
      rw [h.2.1.2.2.2.2.2.2.1, mem_singleton_iff] at hmem
      have e3 := congrArg Prod.snd hmem
      exact h.bottom_ne e3
    · have e2 : D k y.2 = D k y'.2 := by rw [← hy.2.2, e, hy'.2.2, hk _ hy'.2.1]
      exact apply_ne_of_arcSelfMeet_eq_empty h.2.1.2.2.2.1 hy.2.1 hy'.2.1 ey e2
    · rw [ez, hj _ hz.1] at e
      exact h.apply_bottom_ne e

/-- **Two readings of one third move.**  Let a third move between two diagrams have its three arcs
on three different circles, and let the two crossings of its top arc not be crossings of the
second diagram.  Then in every other reading of the same pair of diagrams as a third move, with
whatever disc and arcs, the two crossings of the top arc are these two crossings, in one order or
the other: the senses of the crossings of the top arc with the middle and with the bottom arc are
the two given senses, in one order or the other. -/
theorem SlidesTriangle.planeDet_pos_iff_of_slidesTriangle {c₂ : EuclideanSpace ℝ (Fin 2)}
    {r₂ : ℝ} {i₂ j₂ k₂ : Fin n} {a₂ b₂ a₂' b₂' a₂'' b₂'' : ℝ} {x₂ y₂ z₂ x₂' y₂' z₂' : ℝ × ℝ}
    (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z')
    (h₂ : SlidesTriangle D D' c₂ r₂ i₂ j₂ k₂ a₂ b₂ a₂' b₂' a₂'' b₂'' x₂ y₂ z₂ x₂' y₂' z₂')
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hX : D i x.1 ∉ D'.crossings) (hY : D i y.1 ∉ D'.crossings) :
    ((0 < planeDet (deriv (D i₂) x₂.1) (deriv (D j₂) x₂.2) ↔
          0 < planeDet (deriv (D i) x.1) (deriv (D j) x.2)) ∧
        (0 < planeDet (deriv (D i₂) y₂.1) (deriv (D k₂) y₂.2) ↔
          0 < planeDet (deriv (D i) y.1) (deriv (D k) y.2))) ∨
      ((0 < planeDet (deriv (D i₂) x₂.1) (deriv (D j₂) x₂.2) ↔
          0 < planeDet (deriv (D i) y.1) (deriv (D k) y.2)) ∧
        (0 < planeDet (deriv (D i₂) y₂.1) (deriv (D k₂) y₂.2) ↔
          0 < planeDet (deriv (D i) x.1) (deriv (D j) x.2))) := by
  have hx := h.2.1.mem_top_middle
  have hy := h.2.1.mem_top_bottom
  have hnx := h.not_sameParam_top_middle
  have hny := h.not_sameParam_top_bottom
  have ox : D.IsOver i x.1 := h.2.1.2.2.2.2.2.2.2.1
  have oy : D.IsOver i y.1 := h.2.1.2.2.2.2.2.2.2.2.1
  have hx₂ := h₂.2.1.mem_top_middle
  have hy₂ := h₂.2.1.mem_top_bottom
  have hz₂ := h₂.2.1.mem_middle_bottom
  have hnx₂ := h₂.not_sameParam_top_middle
  have hny₂ := h₂.not_sameParam_top_bottom
  have hnz₂ := h₂.not_sameParam_middle_bottom
  have ox₂ : D.IsOver i₂ x₂.1 := h₂.2.1.2.2.2.2.2.2.2.1
  have oy₂ : D.IsOver i₂ y₂.1 := h₂.2.1.2.2.2.2.2.2.2.2.1
  have oz₂ : D.IsOver j₂ z₂.1 := h₂.2.1.2.2.2.2.2.2.2.2.2
  -- a crossing of the first diagram that the move removes lies in the second disc
  have mem : ∀ {p : EuclideanSpace ℝ (Fin 2)}, p ∈ D.crossings → p ∉ D'.crossings →
      p = D i₂ x₂.1 ∨ p = D i₂ y₂.1 ∨ p = D j₂ z₂.1 := by
    intro p hp hp'
    have hb : p ∈ Metric.closedBall c₂ r₂ := by
      by_contra hb
      exact hp' ((h₂.changedInDisc.mem_crossings_iff
        fun hb' => hb (Metric.ball_subset_closedBall hb')).2 hp)
    exact h₂.2.1.eq_of_mem_crossings hp hb
  have key : ∀ {l m l' m' : Fin n} {u v u' v' : ℝ}, D l u = D m v → ¬ SameParam l m u v →
      D.IsOver l u → D l' u' = D m' v' → ¬ SameParam l' m' u' v' → D.IsOver l' u' →
      D l u = D l' u' → SameParam l' l u' u ∧ SameParam m' m v' v :=
    fun h1 h2 h3 h4 h5 h6 h7 => D.sameParam_of_isOver h1 h2 h3 h4 h5 h6 h7.symm
  rcases mem (D.mem_crossings hx.2.2 hnx) hX with eX | eX | eX <;>
    rcases mem (D.mem_crossings hy.2.2 hny) hY with eY | eY | eY
  · exact absurd (eX.trans eY.symm) h.apply_top_ne
  · obtain ⟨s1, s2⟩ := key hx.2.2 hnx ox hx₂.2.2 hnx₂ ox₂ eX
    obtain ⟨s3, s4⟩ := key hy.2.2 hny oy hy₂.2.2 hny₂ oy₂ eY
    left
    rw [D.deriv_eq_of_sameParam s1, D.deriv_eq_of_sameParam s2, D.deriv_eq_of_sameParam s3,
      D.deriv_eq_of_sameParam s4]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · obtain ⟨-, s2⟩ := key hx.2.2 hnx ox hx₂.2.2 hnx₂ ox₂ eX
    obtain ⟨s3, -⟩ := key hy.2.2 hny oy hz₂.2.2 hnz₂ oz₂ eY
    exact absurd (s3.1.symm.trans s2.1) hij
  · obtain ⟨s1, s2⟩ := key hx.2.2 hnx ox hy₂.2.2 hny₂ oy₂ eX
    obtain ⟨s3, s4⟩ := key hy.2.2 hny oy hx₂.2.2 hnx₂ ox₂ eY
    right
    rw [D.deriv_eq_of_sameParam s3, D.deriv_eq_of_sameParam s4, D.deriv_eq_of_sameParam s1,
      D.deriv_eq_of_sameParam s2]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · exact absurd (eX.trans eY.symm) h.apply_top_ne
  · obtain ⟨-, s2⟩ := key hx.2.2 hnx ox hy₂.2.2 hny₂ oy₂ eX
    obtain ⟨-, s4⟩ := key hy.2.2 hny oy hz₂.2.2 hnz₂ oz₂ eY
    exact absurd (s2.1.symm.trans s4.1) hjk
  · obtain ⟨s1, -⟩ := key hx.2.2 hnx ox hz₂.2.2 hnz₂ oz₂ eX
    obtain ⟨-, s4⟩ := key hy.2.2 hny oy hx₂.2.2 hnx₂ ox₂ eY
    exact absurd (s1.1.symm.trans s4.1) hik
  · obtain ⟨-, s2⟩ := key hx.2.2 hnx ox hz₂.2.2 hnz₂ oz₂ eX
    obtain ⟨-, s4⟩ := key hy.2.2 hny oy hy₂.2.2 hny₂ oy₂ eY
    exact absurd (s2.1.symm.trans s4.1) hjk
  · exact absurd (eX.trans eY.symm) h.apply_top_ne

/-- **The oriented form of a third move that moves only the top strand.**  Let a third move have
its three arcs on three different circles and keep the middle and the bottom arc, and let `tm₀`
and `tb₀` be the signs of the crossings of its top arc with the middle and with the bottom arc.
Then in every reading of the move as a third move of an oriented form `(tm, tb, mb)`, the signs
`tm` and `tb` are `tm₀` and `tb₀`, in one order or the other. -/
theorem SlidesTriangle.eq_or_eq_of_isForwardMove
    (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z')
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hj : ∀ u ∈ Icc a' b', D' j u = D j u) (hk : ∀ u ∈ Icc a'' b'', D' k u = D k u)
    {tm₀ tb₀ tm tb mb : Bool}
    (h1 : tm₀ = true ↔ 0 < planeDet (deriv (D i) x.1) (deriv (D j) x.2))
    (h2 : tb₀ = true ↔ 0 < planeDet (deriv (D i) y.1) (deriv (D k) y.2))
    (hm : D.IsForwardMove (.inr (.inr (tm, tb, mb))) D') :
    tm = tm₀ ∧ tb = tb₀ ∨ tm = tb₀ ∧ tb = tm₀ := by
  obtain ⟨c₂, r₂, i₂, j₂, k₂, a₂, b₂, a₂', b₂', a₂'', b₂'', x₂, y₂, z₂, x₂', y₂', z₂', h₂, htm,
    htb, -⟩ := hm
  obtain ⟨hX, hY⟩ := h.notMem_crossings_of_eqOn hj hk
  have key : ∀ p q : Bool, (p = true ↔ q = true) → p = q := by decide
  rcases h.planeDet_pos_iff_of_slidesTriangle h₂ hij hik hjk hX hY with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact Or.inl ⟨key _ _ (htm.trans (e1.trans h1.symm)), key _ _ (htb.trans (e2.trans h2.symm))⟩
  · exact Or.inr ⟨key _ _ (htm.trans (e1.trans h2.symm)), key _ _ (htb.trans (e2.trans h1.symm))⟩

/-- **The oriented form of a third move with the top strand reversed is rigid.**  Let a third move
have its three arcs on three different circles and keep the middle and the bottom arc, and let
`tm₀` and `tb₀` be the signs of the crossings of its top arc with the middle and with the bottom
arc.  Then in every reading of the move between the diagrams with the top strand reversed as a
third move of an oriented form `(tm, tb, mb)`, the signs `tm` and `tb` are `!tm₀` and `!tb₀`, in
one order or the other. -/
theorem SlidesTriangle.eq_or_eq_of_isForwardMove_reorient_top
    (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z')
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hj : ∀ u ∈ Icc a' b', D' j u = D j u) (hk : ∀ u ∈ Icc a'' b'', D' k u = D k u)
    {tm₀ tb₀ tm tb mb : Bool}
    (h1 : tm₀ = true ↔ 0 < planeDet (deriv (D i) x.1) (deriv (D j) x.2))
    (h2 : tb₀ = true ↔ 0 < planeDet (deriv (D i) y.1) (deriv (D k) y.2))
    (hm : (D.reorient fun l => decide (l = i)).IsForwardMove (.inr (.inr (tm, tb, mb)))
      (D'.reorient fun l => decide (l = i))) :
    tm = (!tm₀) ∧ tb = (!tb₀) ∨ tm = (!tb₀) ∧ tb = (!tm₀) := by
  classical
  have hji : j ≠ i := fun e => hij e.symm
  have hki : k ≠ i := fun e => hik e.symm
  obtain ⟨e1, e2, -⟩ := h.pos_iff_reorient_top hij hik h1 h2
    (mb := decide (0 < planeDet (deriv (D j) z.1) (deriv (D k) z.2))) (by simp)
  refine (h.reorient_top hij hik).eq_or_eq_of_isForwardMove hij hik hjk (fun u hu => ?_)
    (fun u hu => ?_) e1 e2 hm
  · rw [reorient_decide_apply_of_ne D' hji, reorient_decide_apply_of_ne D hji]
    exact hj u hu
  · rw [reorient_decide_apply_of_ne D' hki, reorient_decide_apply_of_ne D hki]
    exact hk u hu

end Rigid

/-! ### Reversing the strand of a first move -/

section ReverseKink

variable {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {i : Fin n}
  {a b s t : ℝ}

/-- The double points of an arc of a reversed circle are the double points of the arc, with the
two parameters exchanged and their signs changed. -/
theorem mem_arcSelfMeet_reorient_iff (E : PlaneDiagram n) (i : Fin n) (a b : ℝ) (p : ℝ × ℝ) :
    p ∈ (E.reorient fun l => decide (l = i)).arcSelfMeet i (-b) (-a) ↔
      (-p.2, -p.1) ∈ E.arcSelfMeet i a b := by
  constructor
  · intro hp
    refine ⟨⟨by linarith [hp.2.1.2], by linarith [hp.2.1.1]⟩,
      ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, by linarith [hp.2.2.1], ?_⟩
    have e := hp.2.2.2
    rw [reorient_decide_apply_self, reorient_decide_apply_self] at e
    exact e.symm
  · intro hp
    refine ⟨⟨by linarith [hp.2.1.2], by linarith [hp.2.1.1]⟩,
      ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, by linarith [hp.2.2.1], ?_⟩
    rw [reorient_decide_apply_self, reorient_decide_apply_self]
    exact hp.2.2.2.symm

/-- **Reversing the strand of a first move** gives a first move between the diagrams with that
circle reversed: the arc `[a, b]` becomes the arc `[-b, -a]` and the kink, passed at `s < t`, is
passed at `-t < -s`. -/
theorem AddsKink.reorient (h : AddsKink D D' c r i a b s t) :
    AddsKink (D.reorient fun l => decide (l = i)) (D'.reorient fun l => decide (l = i)) c r i
      (-b) (-a) (-t) (-s) := by
  obtain ⟨⟨h0, hM, hM'⟩, h1, h2⟩ := h
  have hon : ∀ l u, OnArc i (-b) (-a) l u ↔ OnArc i a b l (flipParam (decide (l = i)) u) := by
    intro l u
    by_cases hl : l = i
    · subst hl
      simp [flipParam, onArc_neg]
    · have e1 : ∀ a₀ b₀ v, ¬ OnArc i a₀ b₀ l v := fun _ _ v hv => hl hv.1
      simp [e1]
  have hin : ∀ l u, InArc i (-b) (-a) l u ↔ InArc i a b l (flipParam (decide (l = i)) u) := by
    intro l u
    by_cases hl : l = i
    · subst hl
      simp [flipParam, inArc_neg]
    · have e1 : ∀ a₀ b₀ v, ¬ InArc i a₀ b₀ l v := fun _ _ v hv => hl hv.1
      simp [e1]
  refine ⟨⟨fun l u hO => ?_, ⟨fun l u => ?_, fun l u => ?_⟩, ⟨fun l u => ?_, fun l u => ?_⟩⟩,
    ?_, ?_⟩
  · exact h0 l (flipParam (decide (l = i)) u) fun hv => hO ((hin l u).2 hv)
  · exact (hM.1 l (flipParam (decide (l = i)) u)).trans (hon l u).symm
  · exact (hM.2 l (flipParam (decide (l = i)) u)).trans (hin l u).symm
  · exact (hM'.1 l (flipParam (decide (l = i)) u)).trans (hon l u).symm
  · exact (hM'.2 l (flipParam (decide (l = i)) u)).trans (hin l u).symm
  · refine Set.eq_empty_of_forall_notMem fun p hp => ?_
    have hp' := (mem_arcSelfMeet_reorient_iff D i a b p).1 hp
    rw [h1] at hp'
    exact hp'
  · ext p
    rw [mem_arcSelfMeet_reorient_iff, h2, Set.mem_singleton_iff, Set.mem_singleton_iff]
    constructor
    · intro e
      have e1 : -p.2 = s := congrArg Prod.fst e
      have e2 : -p.1 = t := congrArg Prod.snd e
      exact Prod.ext (by show p.1 = -t; linarith) (by show p.2 = -s; linarith)
    · rintro rfl
      simp

/-- **Reversing the strand of an oriented first move**: if a first move has the oriented form
`(ccw, firstOver)`, then the diagrams with the circle of the kink reversed differ by a first move
of the oriented form `(!ccw, !firstOver)`: the loop turns the other way, and the branch that was
passed first is passed second. -/
theorem AddsKink.isForwardMove_reorient (h : AddsKink D D' c r i a b s t) {ccw firstOver : Bool}
    (hccw : ccw = true ↔ planeDet (deriv (D' i) s) (deriv (D' i) t) < 0)
    (hfo : firstOver = true ↔ D'.IsOver i s) :
    IsForwardMove (.inl (!ccw, !firstOver)) (D.reorient fun l => decide (l = i))
      (D'.reorient fun l => decide (l = i)) := by
  have hne : ¬ SameParam i i s t := fun hsame =>
    h.lt.ne (eq_of_sameParam_of_mem_Icc h.lt_add_two_pi (Set.Ioo_subset_Icc_self h.mem_Ioo.1)
      (Set.Ioo_subset_Icc_self h.mem_Ioo.2) hsame)
  have hd := D'.planeDet_deriv_ne_zero h.apply_eq hne
  refine ⟨c, r, i, -b, -a, -t, -s, h.reorient, ?_, ?_⟩
  · rw [deriv_reorient_decide_self, deriv_reorient_decide_self, neg_neg, neg_neg,
      planeDet_neg_left, planeDet_neg_right, neg_neg, planeDet_swap]
    cases ccw
    · have hn : ¬ planeDet (deriv (D' i) s) (deriv (D' i) t) < 0 := fun hp => by
        simpa using hccw.2 hp
      exact ⟨fun _ => by
        have := lt_of_le_of_ne (not_lt.1 hn) hd.symm
        linarith, fun _ => rfl⟩
    · have hp := hccw.1 rfl
      exact ⟨fun e' => by simp at e', fun hneg => by linarith⟩
  · rw [reorient_decide_isOver_self, neg_neg]
    have hx := D'.isOver_xor h.apply_eq hne
    cases firstOver
    · have hn : ¬ D'.IsOver i s := fun hp => by simpa using hfo.2 hp
      exact ⟨fun _ => by
        by_contra hc
        exact hn (hx.2 hc), fun _ => rfl⟩
    · have hp := hfo.1 rfl
      exact ⟨fun e' => by simp at e', fun ho => absurd ho (hx.1 hp)⟩

end ReverseKink

/-! ### Reversing a strand of a second move -/

section ReverseBigon

variable {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {i j : Fin n}
  {a b a' b' : ℝ} {p q : ℝ × ℝ}

/-- **Reversing the upper strand of a second move** gives a second move between the diagrams with
that circle reversed: the arc `[a, b]` of the upper strand becomes the arc `[-b, -a]`, and the
upper strand meets the two crossings in the other order. -/
theorem AddsBigon.reorient_upper (hij : i ≠ j) (h : AddsBigon D D' c r i j a b a' b' p q) :
    AddsBigon (D.reorient fun l => decide (l = i)) (D'.reorient fun l => decide (l = i)) c r i j
      (-b) (-a) a' b' (-q.1, q.2) (-p.1, p.2) := by
  obtain ⟨⟨h0, hM, hM'⟩, h1, h2, h3, h1', h2', hpq, hlt, op, oq⟩ := h
  have hji : j ≠ i := fun e => hij e.symm
  have hon : ∀ l u, (OnArc i (-b) (-a) l u ∨ OnArc j a' b' l u) ↔
      (OnArc i a b l (flipParam (decide (l = i)) u) ∨
        OnArc j a' b' l (flipParam (decide (l = i)) u)) := by
    intro l u
    by_cases hl : l = i
    · subst hl
      have e1 : ∀ v, ¬ OnArc j a' b' l v := fun v hv => hij hv.1
      simp [flipParam, e1, onArc_neg]
    · have e1 : ∀ a₀ b₀ v, ¬ OnArc i a₀ b₀ l v := fun _ _ v hv => hl hv.1
      simp [flipParam, hl, e1]
  have hin : ∀ l u, (InArc i (-b) (-a) l u ∨ InArc j a' b' l u) ↔
      (InArc i a b l (flipParam (decide (l = i)) u) ∨
        InArc j a' b' l (flipParam (decide (l = i)) u)) := by
    intro l u
    by_cases hl : l = i
    · subst hl
      have e1 : ∀ v, ¬ InArc j a' b' l v := fun v hv => hij hv.1
      simp [flipParam, e1, inArc_neg]
    · have e1 : ∀ a₀ b₀ v, ¬ InArc i a₀ b₀ l v := fun _ _ v hv => hl hv.1
      simp [flipParam, hl, e1]
  have hself : ∀ E : PlaneDiagram n, E.arcSelfMeet i a b = ∅ →
      (E.reorient fun l => decide (l = i)).arcSelfMeet i (-b) (-a) = ∅ := by
    intro E hE
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    have hx' := (mem_arcSelfMeet_reorient_iff E i a b x).1 hx
    rw [hE] at hx'
    exact hx'
  have hself' : ∀ E : PlaneDiagram n, E.arcSelfMeet j a' b' = ∅ →
      (E.reorient fun l => decide (l = i)).arcSelfMeet j a' b' = ∅ := by
    intro E hE
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    have hx' : x ∈ E.arcSelfMeet j a' b' := by
      refine ⟨hx.1, hx.2.1, hx.2.2.1, ?_⟩
      have e := hx.2.2.2
      rwa [reorient_decide_apply_of_ne E hji, reorient_decide_apply_of_ne E hji] at e
    rw [hE] at hx'
    exact hx'
  have hmeet : ∀ (E : PlaneDiagram n) (x : ℝ × ℝ),
      x ∈ (E.reorient fun l => decide (l = i)).arcMeet i (-b) (-a) j a' b' ↔
        (-x.1, x.2) ∈ E.arcMeet i a b j a' b' := by
    intro E x
    constructor
    · intro hx
      refine ⟨⟨by linarith [hx.1.2], by linarith [hx.1.1]⟩, hx.2.1, ?_⟩
      have e := hx.2.2
      rwa [reorient_decide_apply_self, reorient_decide_apply_of_ne E hji] at e
    · intro hx
      refine ⟨⟨by linarith [hx.1.2], by linarith [hx.1.1]⟩, hx.2.1, ?_⟩
      rw [reorient_decide_apply_self, reorient_decide_apply_of_ne E hji]
      exact hx.2.2
  refine ⟨⟨fun l u hO => ?_, ⟨fun l u => ?_, fun l u => ?_⟩, ⟨fun l u => ?_, fun l u => ?_⟩⟩,
    hself D h1, hself' D h2, ?_, hself D' h1', hself' D' h2', ?_, ?_, ?_, ?_⟩
  · exact h0 l (flipParam (decide (l = i)) u) fun hv => hO ((hin l u).2 hv)
  · exact (hM.1 l (flipParam (decide (l = i)) u)).trans (hon l u).symm
  · exact (hM.2 l (flipParam (decide (l = i)) u)).trans (hin l u).symm
  · exact (hM'.1 l (flipParam (decide (l = i)) u)).trans (hon l u).symm
  · exact (hM'.2 l (flipParam (decide (l = i)) u)).trans (hin l u).symm
  · refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    have hx' := (hmeet D x).1 hx
    rw [h3] at hx'
    exact hx'
  · ext x
    rw [hmeet, hpq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro (e | e)
      · right
        have e1 : -x.1 = p.1 := congrArg Prod.fst e
        have e2 : (-x.1, x.2).2 = p.2 := congrArg Prod.snd e
        exact Prod.ext (by show x.1 = -p.1; linarith) e2
      · left
        have e1 : -x.1 = q.1 := congrArg Prod.fst e
        have e2 : (-x.1, x.2).2 = q.2 := congrArg Prod.snd e
        exact Prod.ext (by show x.1 = -q.1; linarith) e2
    · rintro (rfl | rfl)
      · right
        simp
      · left
        simp
  · show -q.1 < -p.1
    linarith
  · show (D'.reorient fun l => decide (l = i)).IsOver i (-q.1)
    rw [reorient_decide_isOver_self, neg_neg]
    exact oq
  · show (D'.reorient fun l => decide (l = i)).IsOver i (-p.1)
    rw [reorient_decide_isOver_self, neg_neg]
    exact op

/-- **The oriented form of a second move with its upper strand reversed**, as conditions on the
reversed diagrams. -/
theorem AddsBigon.form_reorient_upper (hij : i ≠ j)
    (h : AddsBigon D D' c r i j a b a' b' p q) {parallel firstPositive : Bool}
    (hpar : parallel = true ↔ p.2 < q.2)
    (hfp : firstPositive = true ↔ 0 < planeDet (deriv (D' i) p.1) (deriv (D' j) p.2)) :
    ((!parallel) = true ↔ q.2 < p.2) ∧
      (firstPositive = true ↔
        0 < planeDet (deriv ((D'.reorient fun l => decide (l = i)) i) (-q.1))
          (deriv ((D'.reorient fun l => decide (l = i)) j) q.2)) := by
  have hji : j ≠ i := fun e => hij e.symm
  constructor
  · have hne := h.snd_ne
    cases parallel
    · have hn : ¬ p.2 < q.2 := fun hp => by simpa using hpar.2 hp
      exact ⟨fun _ => lt_of_le_of_ne (not_lt.1 hn) (Ne.symm hne), fun _ => rfl⟩
    · have hp := hpar.1 rfl
      exact ⟨fun e' => by simp at e', fun hlt => absurd hp (not_lt.2 hlt.le)⟩
  · rw [deriv_reorient_decide_self, deriv_reorient_decide_of_ne D' hji, neg_neg,
      planeDet_neg_left, hfp, h.planeDet_pos_iff_neg]
    exact ⟨fun e => by linarith, fun e => by linarith⟩

/-- **Reversing the upper strand of an oriented second move**: if a second move has the oriented
form `(parallel, firstPositive)` and its two strands lie on different circles, then the diagrams
with the upper strand reversed differ by a second move of the oriented form
`(!parallel, firstPositive)`: the two crossings change their signs, and the upper strand now
meets first the crossing that it met second. -/
theorem AddsBigon.isForwardMove_reorient_upper (hij : i ≠ j)
    (h : AddsBigon D D' c r i j a b a' b' p q) {parallel firstPositive : Bool}
    (hpar : parallel = true ↔ p.2 < q.2)
    (hfp : firstPositive = true ↔ 0 < planeDet (deriv (D' i) p.1) (deriv (D' j) p.2)) :
    IsForwardMove (.inr (.inl (!parallel, firstPositive)))
      (D.reorient fun l => decide (l = i)) (D'.reorient fun l => decide (l = i)) := by
  obtain ⟨e1, e2⟩ := h.form_reorient_upper hij hpar hfp
  exact ⟨c, r, i, j, -b, -a, a', b', (-q.1, q.2), (-p.1, p.2), h.reorient_upper hij, e1, e2⟩

/-- **Reversing the lower strand of a second move** gives a second move between the diagrams with
that circle reversed: the arc `[a', b']` of the lower strand becomes the arc `[-b', -a']`, and
the upper strand meets the two crossings in the same order as before. -/
theorem AddsBigon.reorient_lower (hij : i ≠ j) (h : AddsBigon D D' c r i j a b a' b' p q) :
    AddsBigon (D.reorient fun l => decide (l = j)) (D'.reorient fun l => decide (l = j)) c r i j
      a b (-b') (-a') (p.1, -p.2) (q.1, -q.2) := by
  obtain ⟨⟨h0, hM, hM'⟩, h1, h2, h3, h1', h2', hpq, hlt, op, oq⟩ := h
  have hon : ∀ l u, (OnArc i a b l u ∨ OnArc j (-b') (-a') l u) ↔
      (OnArc i a b l (flipParam (decide (l = j)) u) ∨
        OnArc j a' b' l (flipParam (decide (l = j)) u)) := by
    intro l u
    by_cases hl : l = j
    · subst hl
      have e1 : ∀ v, ¬ OnArc i a b l v := fun v hv => hij hv.1.symm
      simp [flipParam, e1, onArc_neg]
    · have e1 : ∀ a₀ b₀ v, ¬ OnArc j a₀ b₀ l v := fun _ _ v hv => hl hv.1
      simp [flipParam, hl, e1]
  have hin : ∀ l u, (InArc i a b l u ∨ InArc j (-b') (-a') l u) ↔
      (InArc i a b l (flipParam (decide (l = j)) u) ∨
        InArc j a' b' l (flipParam (decide (l = j)) u)) := by
    intro l u
    by_cases hl : l = j
    · subst hl
      have e1 : ∀ v, ¬ InArc i a b l v := fun v hv => hij hv.1.symm
      simp [flipParam, e1, inArc_neg]
    · have e1 : ∀ a₀ b₀ v, ¬ InArc j a₀ b₀ l v := fun _ _ v hv => hl hv.1
      simp [flipParam, hl, e1]
  have hself : ∀ E : PlaneDiagram n, E.arcSelfMeet i a b = ∅ →
      (E.reorient fun l => decide (l = j)).arcSelfMeet i a b = ∅ := by
    intro E hE
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    have hx' : x ∈ E.arcSelfMeet i a b := by
      refine ⟨hx.1, hx.2.1, hx.2.2.1, ?_⟩
      have e := hx.2.2.2
      rwa [reorient_decide_apply_of_ne E hij, reorient_decide_apply_of_ne E hij] at e
    rw [hE] at hx'
    exact hx'
  have hself' : ∀ E : PlaneDiagram n, E.arcSelfMeet j a' b' = ∅ →
      (E.reorient fun l => decide (l = j)).arcSelfMeet j (-b') (-a') = ∅ := by
    intro E hE
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    have hx' := (mem_arcSelfMeet_reorient_iff E j a' b' x).1 hx
    rw [hE] at hx'
    exact hx'
  have hmeet : ∀ (E : PlaneDiagram n) (x : ℝ × ℝ),
      x ∈ (E.reorient fun l => decide (l = j)).arcMeet i a b j (-b') (-a') ↔
        (x.1, -x.2) ∈ E.arcMeet i a b j a' b' := by
    intro E x
    constructor
    · intro hx
      refine ⟨hx.1, ⟨by linarith [hx.2.1.2], by linarith [hx.2.1.1]⟩, ?_⟩
      have e := hx.2.2
      rwa [reorient_decide_apply_of_ne E hij, reorient_decide_apply_self] at e
    · intro hx
      refine ⟨hx.1, ⟨by linarith [hx.2.1.2], by linarith [hx.2.1.1]⟩, ?_⟩
      rw [reorient_decide_apply_of_ne E hij, reorient_decide_apply_self]
      exact hx.2.2
  refine ⟨⟨fun l u hO => ?_, ⟨fun l u => ?_, fun l u => ?_⟩, ⟨fun l u => ?_, fun l u => ?_⟩⟩,
    hself D h1, hself' D h2, ?_, hself D' h1', hself' D' h2', ?_, hlt, ?_, ?_⟩
  · exact h0 l (flipParam (decide (l = j)) u) fun hv => hO ((hin l u).2 hv)
  · exact (hM.1 l (flipParam (decide (l = j)) u)).trans (hon l u).symm
  · exact (hM.2 l (flipParam (decide (l = j)) u)).trans (hin l u).symm
  · exact (hM'.1 l (flipParam (decide (l = j)) u)).trans (hon l u).symm
  · exact (hM'.2 l (flipParam (decide (l = j)) u)).trans (hin l u).symm
  · refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    have hx' := (hmeet D x).1 hx
    rw [h3] at hx'
    exact hx'
  · ext x
    rw [hmeet, hpq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro (e | e)
      · left
        have e1 : (x.1, -x.2).1 = p.1 := congrArg Prod.fst e
        have e2 : -x.2 = p.2 := congrArg Prod.snd e
        exact Prod.ext e1 (by show x.2 = -p.2; linarith)
      · right
        have e1 : (x.1, -x.2).1 = q.1 := congrArg Prod.fst e
        have e2 : -x.2 = q.2 := congrArg Prod.snd e
        exact Prod.ext e1 (by show x.2 = -q.2; linarith)
    · rintro (rfl | rfl)
      · left
        simp
      · right
        simp
  · exact (reorient_decide_isOver_of_ne D' hij _).2 op
  · exact (reorient_decide_isOver_of_ne D' hij _).2 oq

/-- **The oriented form of a second move with its lower strand reversed**, as conditions on the
reversed diagrams. -/
theorem AddsBigon.form_reorient_lower (hij : i ≠ j)
    (h : AddsBigon D D' c r i j a b a' b' p q) {parallel firstPositive : Bool}
    (hpar : parallel = true ↔ p.2 < q.2)
    (hfp : firstPositive = true ↔ 0 < planeDet (deriv (D' i) p.1) (deriv (D' j) p.2)) :
    ((!parallel) = true ↔ -p.2 < -q.2) ∧
      ((!firstPositive) = true ↔
        0 < planeDet (deriv ((D'.reorient fun l => decide (l = j)) i) p.1)
          (deriv ((D'.reorient fun l => decide (l = j)) j) (-p.2))) := by
  constructor
  · have hne := h.snd_ne
    cases parallel
    · have hn : ¬ p.2 < q.2 := fun hp => by simpa using hpar.2 hp
      exact ⟨fun _ => by
        have := lt_of_le_of_ne (not_lt.1 hn) (Ne.symm hne)
        linarith, fun _ => rfl⟩
    · have hp := hpar.1 rfl
      exact ⟨fun e' => by simp at e', fun hlt => by linarith⟩
  · rw [deriv_reorient_decide_of_ne D' hij, deriv_reorient_decide_self, neg_neg,
      planeDet_neg_right]
    exact not_eq_true_iff_neg_pos (D'.planeDet_deriv_ne_zero h.fst_mem_arcMeet.2.2
      (h.not_sameParam h.fst_mem_arcMeet.1 h.fst_mem_arcMeet.2.1)) hfp

/-- **Reversing the lower strand of an oriented second move**: if a second move has the oriented
form `(parallel, firstPositive)` and its two strands lie on different circles, then the diagrams
with the lower strand reversed differ by a second move of the oriented form
`(!parallel, !firstPositive)`. -/
theorem AddsBigon.isForwardMove_reorient_lower (hij : i ≠ j)
    (h : AddsBigon D D' c r i j a b a' b' p q) {parallel firstPositive : Bool}
    (hpar : parallel = true ↔ p.2 < q.2)
    (hfp : firstPositive = true ↔ 0 < planeDet (deriv (D' i) p.1) (deriv (D' j) p.2)) :
    IsForwardMove (.inr (.inl (!parallel, !firstPositive)))
      (D.reorient fun l => decide (l = j)) (D'.reorient fun l => decide (l = j)) := by
  obtain ⟨e1, e2⟩ := h.form_reorient_lower hij hpar hfp
  exact ⟨c, r, i, j, a, b, -b', -a', (p.1, -p.2), (q.1, -q.2), h.reorient_lower hij, e1, e2⟩

end ReverseBigon

end PlaneDiagram

end Diagram
