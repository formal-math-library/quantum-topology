/-
The third Reidemeister move on plane diagrams keeps the signs of the three crossings; the writhe
is an invariant of framed Reidemeister equivalence.
-/
import Canon.Lemmas.Diagram.BigonSigns
import Canon.Lemmas.Diagram.PlaneArcCrossings

/-!
# The signs of the three crossings of a third move, and the writhe under framed moves

If a plane diagram is obtained from another by moving a strand across a crossing inside a disc
(`Diagram.PlaneDiagram.SlidesTriangle`), then each of the three crossings in the disc has the same
sign before and after the move, so the third Reidemeister move keeps the writhe.

The definition of the move only says that the three arcs in the disc meet pairwise exactly once,
before and after the move; that the crossings keep their senses is a fact about the plane.  Two of
the arcs are two chords of the disc that cross once, and the sense of the crossing of two such
chords is determined by their four end points
(`Diagram.PlaneDiagram.sum_sign_planeDet_eq_of_ends_eq`), which the move does not change.

Together with the second move (`Diagram.PlaneDiagram.IsOmega2.writhe_eq`), the framed first move
and the isotopies of the plane, this shows that the writhe is an invariant of framed Reidemeister
equivalence of plane diagrams, with any number of components.

## Main results

* `Diagram.PlaneDiagram.SlidesTriangle.planeDet_pos_iff`: the three crossings keep their senses.
* `Diagram.PlaneDiagram.SlidesTriangle.localWrithe_eq`: the three crossings keep their local
  writhes.
* `Diagram.PlaneDiagram.SlidesTriangle.writhe_eq`, `Diagram.PlaneDiagram.IsOmega3.writhe_eq`:
  the third move keeps the writhe.
* `Diagram.PlaneDiagram.FramedReidemeisterEquivalent.writhe_eq`: framed Reidemeister equivalent
  diagrams have the same writhe.
-/

open Set

namespace Diagram

namespace PlaneDiagram

variable {n : ℕ}

/-- The local writhe of a crossing in terms of the determinant of the tangent vectors of the lower
and of the upper branch: it is the opposite of the sign of this determinant. -/
theorem localWrithe_eq_neg_sign (E : PlaneDiagram n) {i j : Fin n} {s t : ℝ} (h : E i s = E j t)
    (hne : ¬ SameParam i j s t) (ho : E.IsOver i s) :
    (E.localWrithe (E i s) : ℝ) = -Real.sign (planeDet (deriv (E j) t) (deriv (E i) s)) := by
  rw [E.localWrithe_of_over h hne ho, planeDet_swap (deriv (E i) s) (deriv (E j) t)]
  rcases lt_or_gt_of_ne (E.planeDet_deriv_ne_zero h hne) with hneg | hpos
  · rw [if_neg (not_lt.2 hneg.le), Real.sign_of_pos (neg_pos.2 hneg)]
    norm_num
  · rw [if_pos hpos, Real.sign_of_neg (neg_neg_of_pos hpos)]
    norm_num

/-- An arc without double points is injectively parametrized. -/
private theorem injOn_of_arcSelfMeet_eq_empty {E : PlaneDiagram n} {m : Fin n} {α β : ℝ}
    (h0 : E.arcSelfMeet m α β = ∅) : InjOn (E m) (Icc α β) := by
  intro u hu v hv e
  by_contra hne
  exact SlidesTriangle.apply_ne_of_arcSelfMeet_eq_empty h0 hu hv hne e

/-- A point of a closed ball that is not in the open ball lies on the sphere. -/
private theorem mem_sphere_of_notMem_ball {c x : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (h1 : x ∈ Metric.closedBall c r) (h2 : x ∉ Metric.ball c r) : x ∈ Metric.sphere c r := by
  rw [Metric.mem_sphere]
  rw [Metric.mem_closedBall] at h1
  rw [Metric.mem_ball, not_lt] at h2
  exact le_antisymm h1 h2

/-- Two determinants of the same sign: if one is positive after the vectors are exchanged, so is
the other. -/
private theorem planeDet_pos_iff_of_sign_eq {u v u' v' : EuclideanSpace ℝ (Fin 2)}
    (h : Real.sign (planeDet v' u') = Real.sign (planeDet v u)) :
    0 < planeDet u v ↔ 0 < planeDet u' v' := by
  rw [planeDet_swap v u, planeDet_swap v' u', neg_pos, neg_pos]
  constructor
  · intro hneg
    by_contra hc
    rw [Real.sign_of_neg hneg] at h
    rcases (not_lt.1 hc).eq_or_lt with e | e
    · rw [← e, Real.sign_zero] at h
      norm_num at h
    · rw [Real.sign_of_pos e] at h
      norm_num at h
  · intro hneg
    by_contra hc
    rw [Real.sign_of_neg hneg] at h
    rcases (not_lt.1 hc).eq_or_lt with e | e
    · rw [← e, Real.sign_zero] at h
      norm_num at h
    · rw [Real.sign_of_pos e] at h
      norm_num at h

/-! ### The third move -/

/-- Two arcs that meet at a single pair of parameters, which are different points of the circles,
have no point of the circles in common. -/
private theorem not_sameParam_of_arcMeet_eq_singleton {E : PlaneDiagram n} {l m : Fin n}
    {α β α' β' : ℝ} {w : ℝ × ℝ} (hm : E.arcMeet l α β m α' β' = {w})
    (hw : ¬ SameParam l m w.1 w.2) {u v : ℝ} (hu : u ∈ Icc α β) (hv : v ∈ Icc α' β') :
    ¬ SameParam l m u v := by
  intro hs
  have hmem : (u, v) ∈ E.arcMeet l α β m α' β' := ⟨hu, hv, E.apply_eq_of_sameParam hs⟩
  rw [hm, mem_singleton_iff] at hmem
  rw [← hmem] at hw
  exact hw hs

/-- Two arcs in a round disc that meet exactly once, in two diagrams that agree off the open disc:
the crossing has the same sign in both diagrams.  The arcs lie in the closed disc, and only their
inner parameters are mapped into the open disc. -/
private theorem sign_eq_of_arcMeet_eq_singleton {D D' : PlaneDiagram n}
    {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {l m : Fin n} {α β α' β' : ℝ} {w w' : ℝ × ℝ}
    (hc : ∀ u ∈ Icc α β, D l u ∈ Metric.closedBall c r)
    (hc' : ∀ u ∈ Icc α β, D' l u ∈ Metric.closedBall c r)
    (hd : ∀ v ∈ Icc α' β', D m v ∈ Metric.closedBall c r)
    (hd' : ∀ v ∈ Icc α' β', D' m v ∈ Metric.closedBall c r)
    (hb : ∀ u ∈ Icc α β, D l u ∈ Metric.ball c r → u ∈ Ioo α β)
    (hb₂ : ∀ v ∈ Icc α' β', D m v ∈ Metric.ball c r → v ∈ Ioo α' β')
    (hb' : ∀ u ∈ Icc α β, D' l u ∈ Metric.ball c r → u ∈ Ioo α β)
    (hb₂' : ∀ v ∈ Icc α' β', D' m v ∈ Metric.ball c r → v ∈ Ioo α' β')
    (heq : ∀ o u, D o u ∉ Metric.ball c r → D' o u = D o u)
    (hs : D.arcSelfMeet m α' β' = ∅) (hs' : D'.arcSelfMeet m α' β' = ∅)
    (hm : D.arcMeet l α β m α' β' = {w}) (hm' : D'.arcMeet l α β m α' β' = {w'})
    (hw : D l w.1 ∈ Metric.ball c r) (hw' : D' l w'.1 ∈ Metric.ball c r) :
    Real.sign (planeDet (deriv (D' m) w'.2) (deriv (D' l) w'.1)) =
      Real.sign (planeDet (deriv (D m) w.2) (deriv (D l) w.1)) := by
  have hwm : w ∈ D.arcMeet l α β m α' β' := by
    rw [hm]
    exact mem_singleton _
  have hwm' : w' ∈ D'.arcMeet l α β m α' β' := by
    rw [hm']
    exact mem_singleton _
  have hαβ : α ≤ β := hwm.1.1.trans hwm.1.2
  have hαβ' : α' ≤ β' := hwm.2.1.1.trans hwm.2.1.2
  have h1 : α ∈ Icc α β := left_mem_Icc.2 hαβ
  have h2 : β ∈ Icc α β := right_mem_Icc.2 hαβ
  have h3 : α' ∈ Icc α' β' := left_mem_Icc.2 hαβ'
  have h4 : β' ∈ Icc α' β' := right_mem_Icc.2 hαβ'
  have e1 : D l α ∉ Metric.ball c r := fun e => lt_irrefl α (hb α h1 e).1
  have e2 : D l β ∉ Metric.ball c r := fun e => lt_irrefl β (hb β h2 e).2
  have e3 : D m α' ∉ Metric.ball c r := fun e => lt_irrefl α' (hb₂ α' h3 e).1
  have e4 : D m β' ∉ Metric.ball c r := fun e => lt_irrefl β' (hb₂ β' h4 e).2
  have hsum := sum_sign_planeDet_eq_of_ends_eq (D := D) (D' := D') (S := {w}) (S' := {w'})
    hαβ hαβ' hc hd (mem_sphere_of_notMem_ball (hc α h1) e1)
    (mem_sphere_of_notMem_ball (hc β h2) e2) (mem_sphere_of_notMem_ball (hd α' h3) e3)
    (mem_sphere_of_notMem_ball (hd β' h4) e4) (injOn_of_arcSelfMeet_eq_empty hs)
    (by rw [Finset.coe_singleton]; exact hm)
    (by
      intro v hv
      rw [Finset.mem_singleton] at hv
      subst hv
      exact ⟨hb v.1 hwm.1 hw, hb₂ v.2 hwm.2.1 (hwm.2.2 ▸ hw)⟩)
    hc' hd' (injOn_of_arcSelfMeet_eq_empty hs')
    (by rw [Finset.coe_singleton]; exact hm')
    (by
      intro v hv
      rw [Finset.mem_singleton] at hv
      subst hv
      exact ⟨hb' v.1 hwm'.1 hw', hb₂' v.2 hwm'.2.1 (hwm'.2.2 ▸ hw')⟩)
    (heq l α e1) (heq l β e2) (heq m α' e3) (heq m β' e4)
  rwa [Finset.sum_singleton, Finset.sum_singleton] at hsum

namespace SlidesTriangle

variable {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {i j k : Fin n}
  {a b a' b' a'' b'' : ℝ} {x y z x' y' z' : ℝ × ℝ}

/-- In the first diagram of a third move, the only parameters of the three arcs that are mapped
into the open disc are their inner parameters. -/
private theorem mem_Ioo_of_mem_ball
    (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') :
    (∀ u ∈ Icc a b, D i u ∈ Metric.ball c r → u ∈ Ioo a b) ∧
      (∀ u ∈ Icc a' b', D j u ∈ Metric.ball c r → u ∈ Ioo a' b') ∧
      ∀ u ∈ Icc a'' b'', D k u ∈ Metric.ball c r → u ∈ Ioo a'' b'' := by
  have hT := h.2.1
  have hij := fun {u v : ℝ} => not_sameParam_of_arcMeet_eq_singleton (u := u) (v := v)
    hT.2.2.2.2.1 h.not_sameParam_top_middle
  have hik := fun {u v : ℝ} => not_sameParam_of_arcMeet_eq_singleton (u := u) (v := v)
    hT.2.2.2.2.2.1 h.not_sameParam_top_bottom
  have hjk := fun {u v : ℝ} => not_sameParam_of_arcMeet_eq_singleton (u := u) (v := v)
    hT.2.2.2.2.2.2.1 h.not_sameParam_middle_bottom
  have l1 : b < a + 2 * Real.pi := lt_add_two_pi_of_arcSelfMeet_eq_empty hT.2.1
  have l2 : b' < a' + 2 * Real.pi := lt_add_two_pi_of_arcSelfMeet_eq_empty hT.2.2.1
  have l3 : b'' < a'' + 2 * Real.pi := lt_add_two_pi_of_arcSelfMeet_eq_empty hT.2.2.2.1
  refine ⟨fun u hu hball => ?_, fun u hu hball => ?_, fun u hu hball => ?_⟩
  · rcases (hT.1.2 i u).1 hball with e | ⟨e, m, hm⟩ | ⟨e, m, hm⟩
    · exact (inArc_iff_of_mem_Icc l1 hu).1 e
    · exact absurd ⟨e, -m, by push_cast; ring⟩ (hij hu (Ioo_subset_Icc_self hm))
    · exact absurd ⟨e, -m, by push_cast; ring⟩ (hik hu (Ioo_subset_Icc_self hm))
  · rcases (hT.1.2 j u).1 hball with ⟨e, m, hm⟩ | e | ⟨e, m, hm⟩
    · exact absurd ⟨e.symm, m, by ring⟩ (hij (Ioo_subset_Icc_self hm) hu)
    · exact (inArc_iff_of_mem_Icc l2 hu).1 e
    · exact absurd ⟨e, -m, by push_cast; ring⟩ (hjk hu (Ioo_subset_Icc_self hm))
  · rcases (hT.1.2 k u).1 hball with ⟨e, m, hm⟩ | ⟨e, m, hm⟩ | e
    · exact absurd ⟨e.symm, m, by ring⟩ (hik (Ioo_subset_Icc_self hm) hu)
    · exact absurd ⟨e.symm, m, by ring⟩ (hjk (Ioo_subset_Icc_self hm) hu)
    · exact (inArc_iff_of_mem_Icc l3 hu).1 e

/-- The determinants of the tangent vectors at the three crossings of a third move have the same
signs before and after the move. -/
private theorem sign_planeDet_eq
    (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') :
    Real.sign (planeDet (deriv (D' j) x'.2) (deriv (D' i) x'.1)) =
        Real.sign (planeDet (deriv (D j) x.2) (deriv (D i) x.1)) ∧
      Real.sign (planeDet (deriv (D' k) y'.2) (deriv (D' i) y'.1)) =
        Real.sign (planeDet (deriv (D k) y.2) (deriv (D i) y.1)) ∧
      Real.sign (planeDet (deriv (D' k) z'.2) (deriv (D' j) z'.1)) =
        Real.sign (planeDet (deriv (D k) z.2) (deriv (D j) z.1)) := by
  have hT := h.2.1
  have hT' := h.2.2.1
  obtain ⟨hI₁, hI₂, hI₃⟩ := h.mem_Ioo_of_mem_ball
  obtain ⟨hI₁', hI₂', hI₃'⟩ := h.reverse.mem_Ioo_of_mem_ball
  have hc₁ : ∀ u ∈ Icc a b, D i u ∈ Metric.closedBall c r := fun u hu =>
    (hT.1.1 i u).2 (Or.inl (onArc_of_mem hu))
  have hc₂ : ∀ u ∈ Icc a' b', D j u ∈ Metric.closedBall c r := fun u hu =>
    (hT.1.1 j u).2 (Or.inr (Or.inl (onArc_of_mem hu)))
  have hc₃ : ∀ u ∈ Icc a'' b'', D k u ∈ Metric.closedBall c r := fun u hu =>
    (hT.1.1 k u).2 (Or.inr (Or.inr (onArc_of_mem hu)))
  have hc₁' : ∀ u ∈ Icc a b, D' i u ∈ Metric.closedBall c r := fun u hu =>
    (hT'.1.1 i u).2 (Or.inl (onArc_of_mem hu))
  have hc₂' : ∀ u ∈ Icc a' b', D' j u ∈ Metric.closedBall c r := fun u hu =>
    (hT'.1.1 j u).2 (Or.inr (Or.inl (onArc_of_mem hu)))
  have hc₃' : ∀ u ∈ Icc a'' b'', D' k u ∈ Metric.closedBall c r := fun u hu =>
    (hT'.1.1 k u).2 (Or.inr (Or.inr (onArc_of_mem hu)))
  have heq : ∀ o u, D o u ∉ Metric.ball c r → D' o u = D o u := fun o u hnb =>
    (h.changedInDisc.1 o u fun hO => hnb ((hT.1.2 o u).2 hO)).1
  -- the signs of the determinants at the three crossings
  have hx := sign_eq_of_arcMeet_eq_singleton hc₁ hc₁' hc₂ hc₂' hI₁ hI₂ hI₁' hI₂' heq hT.2.2.1
    hT'.2.2.1 hT.2.2.2.2.1 hT'.2.2.2.2.1 h.apply_top_middle_mem_ball
    h.reverse.apply_top_middle_mem_ball
  have hy := sign_eq_of_arcMeet_eq_singleton hc₁ hc₁' hc₃ hc₃' hI₁ hI₃ hI₁' hI₃' heq hT.2.2.2.1
    hT'.2.2.2.1 hT.2.2.2.2.2.1 hT'.2.2.2.2.2.1 h.apply_top_bottom_mem_ball
    h.reverse.apply_top_bottom_mem_ball
  have hz := sign_eq_of_arcMeet_eq_singleton hc₂ hc₂' hc₃ hc₃' hI₂ hI₃ hI₂' hI₃' heq hT.2.2.2.1
    hT'.2.2.2.1 hT.2.2.2.2.2.2.1 hT'.2.2.2.2.2.2.1 h.apply_middle_bottom_mem_ball
    h.reverse.apply_middle_bottom_mem_ball
  exact ⟨hx, hy, hz⟩

/-- **The three crossings of a third move keep their senses**: at the crossing of the top and the
middle arc, at the crossing of the top and the bottom arc and at the crossing of the middle and
the bottom arc, the lower arc passes the upper arc from the same side before and after the
move. -/
theorem planeDet_pos_iff (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') :
    (0 < planeDet (deriv (D i) x.1) (deriv (D j) x.2) ↔
        0 < planeDet (deriv (D' i) x'.1) (deriv (D' j) x'.2)) ∧
      (0 < planeDet (deriv (D i) y.1) (deriv (D k) y.2) ↔
        0 < planeDet (deriv (D' i) y'.1) (deriv (D' k) y'.2)) ∧
      (0 < planeDet (deriv (D j) z.1) (deriv (D k) z.2) ↔
        0 < planeDet (deriv (D' j) z'.1) (deriv (D' k) z'.2)) := by
  obtain ⟨hx, hy, hz⟩ := h.sign_planeDet_eq
  exact ⟨planeDet_pos_iff_of_sign_eq hx, planeDet_pos_iff_of_sign_eq hy,
    planeDet_pos_iff_of_sign_eq hz⟩

/-- **The three crossings of a third move keep their signs**: the crossing of the top and the
middle arc, the crossing of the top and the bottom arc and the crossing of the middle and the
bottom arc have the same local writhe before and after the move. -/
theorem localWrithe_eq (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') :
    D'.localWrithe (D' i x'.1) = D.localWrithe (D i x.1) ∧
      D'.localWrithe (D' i y'.1) = D.localWrithe (D i y.1) ∧
      D'.localWrithe (D' j z'.1) = D.localWrithe (D j z.1) := by
  have hT := h.2.1
  have hT' := h.2.2.1
  obtain ⟨hx, hy, hz⟩ := h.sign_planeDet_eq
  refine ⟨?_, ?_, ?_⟩
  · have h1 := D.localWrithe_eq_neg_sign hT.mem_top_middle.2.2 h.not_sameParam_top_middle
      hT.2.2.2.2.2.2.2.1
    have h2 := D'.localWrithe_eq_neg_sign hT'.mem_top_middle.2.2
      h.reverse.not_sameParam_top_middle hT'.2.2.2.2.2.2.2.1
    have h3 : (D'.localWrithe (D' i x'.1) : ℝ) = D.localWrithe (D i x.1) := by rw [h1, h2, hx]
    exact_mod_cast h3
  · have h1 := D.localWrithe_eq_neg_sign hT.mem_top_bottom.2.2 h.not_sameParam_top_bottom
      hT.2.2.2.2.2.2.2.2.1
    have h2 := D'.localWrithe_eq_neg_sign hT'.mem_top_bottom.2.2
      h.reverse.not_sameParam_top_bottom hT'.2.2.2.2.2.2.2.2.1
    have h3 : (D'.localWrithe (D' i y'.1) : ℝ) = D.localWrithe (D i y.1) := by rw [h1, h2, hy]
    exact_mod_cast h3
  · have h1 := D.localWrithe_eq_neg_sign hT.mem_middle_bottom.2.2 h.not_sameParam_middle_bottom
      hT.2.2.2.2.2.2.2.2.2
    have h2 := D'.localWrithe_eq_neg_sign hT'.mem_middle_bottom.2.2
      h.reverse.not_sameParam_middle_bottom hT'.2.2.2.2.2.2.2.2.2
    have h3 : (D'.localWrithe (D' j z'.1) : ℝ) = D.localWrithe (D j z.1) := by rw [h1, h2, hz]
    exact_mod_cast h3

/-- The writhe of the first diagram of a third move: the sum of the local writhes of the crossings
outside the closed disc and of the three crossings of the triangle. -/
theorem writhe_eq_add (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') :
    D.writhe = (∑ᶠ p ∈ D.crossings \ Metric.closedBall c r, D.localWrithe p) +
      (D.localWrithe (D i x.1) + D.localWrithe (D i y.1) + D.localWrithe (D j z.1)) := by
  have h1 : D i x.1 ∉ ({D i y.1, D j z.1} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rintro (e | e)
    · exact h.apply_top_ne e
    · exact h.apply_middle_ne e
  unfold writhe
  rw [← finsum_mem_inter_add_sdiff (Metric.closedBall c r) D.finite_crossings,
    h.crossings_inter_closedBall, finsum_mem_insert _ h1 (toFinite _),
    finsum_mem_pair h.apply_bottom_ne]
  ring

/-- **Moving a strand across a crossing keeps the writhe.** -/
theorem writhe_eq (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') :
    D'.writhe = D.writhe := by
  obtain ⟨e1, e2, e3⟩ := h.localWrithe_eq
  rw [h.writhe_eq_add, h.reverse.writhe_eq_add, e1, e2, e3, h.crossings_diff_closedBall]
  congr 1
  exact finsum_mem_congr rfl fun p hp => h.changedInDisc.localWrithe_eq hp.2

end SlidesTriangle

/-- **A third Reidemeister move keeps the writhe.** -/
theorem IsOmega3.writhe_eq {D D' : PlaneDiagram n} (h : D.IsOmega3 D') : D'.writhe = D.writhe := by
  obtain ⟨c, r, i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', h⟩ := h
  exact h.writhe_eq

/-! ### Framed Reidemeister equivalence -/

/-- **The writhe is an invariant of framed Reidemeister equivalence**: diagrams related by
isotopies of the plane, framed first moves and second and third Reidemeister moves have the same
writhe. -/
theorem FramedReidemeisterEquivalent.writhe_eq {D D' : PlaneDiagram n}
    (h : D.FramedReidemeisterEquivalent D') : D'.writhe = D.writhe := by
  induction h with
  | rel E E' hstep =>
    rcases hstep with hiso | hF | h2 | h3
    · exact hiso.writhe_eq
    · rcases hF with ⟨c, r, i, a, b, p, q, hF⟩ | ⟨c, r, i, a, b, p, q, hF⟩
      · exact hF.writhe_eq
      · exact hF.writhe_eq.symm
    · exact h2.writhe_eq
    · exact h3.writhe_eq
  | refl E => rfl
  | symm E E' _ ih => exact ih.symm
  | trans E E' E'' _ _ ih₁ ih₂ => exact ih₂.trans ih₁

end PlaneDiagram

end Diagram
