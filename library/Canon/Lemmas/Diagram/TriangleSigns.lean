/-
The corners of the triangle of a third Reidemeister move on plane diagrams turn the same way.
-/
import Canon.Lemmas.Diagram.BigonSigns

/-!
# The corners of the triangle of a third move

In the disc of a third Reidemeister move on plane diagrams (`Diagram.PlaneDiagram.SlidesTriangle`)
the three arcs cross pairwise and bound a triangle.  Going around the triangle, one turns the same
way at its three corners.  The definition of the move only says that the arcs meet pairwise in
exactly one point; that the three corners turn the same way is a fact about the plane, which
relates the orders of the crossings along the three arcs to the senses of the three crossings.

It is proved on the code of the diagram, through the potential of the flow that runs once around
the triangle (`Diagram.PD.IsMarking.exists_flowPotential`): the potential vanishes on the arcs
that leave the disc, so along each side the two neighbouring sides lie on the same side of it.
The Jordan curve theorem is not used.

## Main results

* `Diagram.PD.IsMarking.corner_of_triangle`: three arcs of the code of a plane diagram that form
  a closed curve in a disc, which the strands leave beyond the corners, turn the same way at the
  three corners.
* `Diagram.PD.IsMarking.exists_side`: an arc of a plane diagram between two crossings in a disc
  is an arc of the code.
* `Diagram.PD.IsMarking.eq_rot_iff`: which of two darts at a crossing follows the other, in terms
  of the sense of the crossing.
* `Diagram.PD.IsMarking.exists_triangle`: three arcs of a plane diagram that form a triangle in a
  disc bound a face with three sides of the code.
* `Diagram.PlaneDiagram.SlidesTriangle.exists_corners`: the triangle of a third move is a face
  with three sides of every code placed on the diagram.
* `Diagram.PlaneDiagram.SlidesTriangle.turns`: the three corners of the triangle of a third move
  turn the same way, in terms of the orders of the crossings along the arcs and of the senses of
  the crossings.
-/

open Set

namespace Diagram

namespace PD

variable {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ}

/-- Let `g` be a function on the darts of a code that takes the same value at the two darts of
every corner of a face and jumps by one across the arc from the dart `U`.  Let `W` be a dart next
to `U` at its crossing and `U'` a dart next to the other end of the arc, and let `g` vanish at
the darts of the arcs that continue the strands of `W` and of `U'` beyond these crossings.  Then
`W` follows `U` counterclockwise exactly if the end of the arc follows `U'` counterclockwise:
the two neighbours lie on the same side of the arc. -/
theorem side_of_potential (P : PD) {U W U' : P.Dart} {g : P.Dart → ℤ}
    (hK : ∀ e, g (P.rot e) = g (P.edge e)) (hJ : g (P.edge U) - g U = 1)
    (hW : W = P.rot U ∨ U = P.rot W) (hU' : P.edge U = P.rot U' ∨ U' = P.rot (P.edge U))
    (h1 : g (P.opp W) = 0) (h2 : g (P.edge (P.opp W)) = 0)
    (h3 : g (P.opp U') = 0) (h4 : g (P.edge (P.opp U')) = 0) :
    W = P.rot U ↔ P.edge U = P.rot U' := by
  have key3 : ∀ i : ZMod 4, i + 1 + 2 + 1 = i := by decide
  have key2 : ∀ i : ZMod 4, i + 1 + 1 = i + 2 := by decide
  have hrot3 : ∀ d : P.Dart, P.rot (P.opp (P.rot d)) = d := fun d => Prod.ext rfl (key3 d.2)
  have hrot2 : ∀ d : P.Dart, P.rot (P.rot d) = P.opp d := fun d => Prod.ext rfl (key2 d.2)
  -- the four possible positions give values of `g` at the two ends of the arc
  have hA : W = P.rot U → g U = 0 := by
    intro e
    have e1 := hK (P.opp W)
    rw [e, hrot3, ← e, h2] at e1
    exact e1
  have hB : U = P.rot W → g (P.edge U) = 0 := by
    intro e
    have e1 := hK U
    conv_lhs at e1 => rw [e]
    rw [hrot2, h1] at e1
    exact e1.symm
  have hC : U' = P.rot (P.edge U) → g (P.edge U) = 0 := by
    intro e
    have e1 := hK (P.opp U')
    rw [e, hrot3, ← e, h4] at e1
    exact e1
  have hD : P.edge U = P.rot U' → g U = 0 := by
    intro e
    have e1 := hK (P.edge U)
    conv_lhs at e1 => rw [e]
    rw [hrot2, h3, P.edge_edge] at e1
    exact e1.symm
  constructor
  · intro e
    rcases hU' with e' | e'
    · exact e'
    · have := hA e
      have := hC e'
      omega
  · intro e
    rcases hW with e' | e'
    · exact e'
    · have := hB e'
      have := hD e
      omega

/-- **The corners of a face with three sides lie on the same side of it.**  Let three arcs of the
code of a plane diagram, from the darts `U₁`, `U₂` and `U₃`, join three different crossings in a
circle, so that they form a closed curve, and let them lie in a closed disc which the strands
leave beyond these crossings.  Then the closed curve turns the same way at its three corners: at
each of them the arriving arc follows the departing one counterclockwise, or at each of them
clockwise. -/
theorem IsMarking.corner_of_triangle (h : P.IsMarking o D comp par) {U₁ U₂ U₃ : P.Dart}
    (h₁ : P.edge U₃ = P.rot U₁ ∨ U₁ = P.rot (P.edge U₃))
    (h₂ : P.edge U₁ = P.rot U₂ ∨ U₂ = P.rot (P.edge U₁))
    (h₃ : P.edge U₂ = P.rot U₃ ∨ U₃ = P.rot (P.edge U₂))
    (h12 : U₁.1 ≠ U₂.1) (h23 : U₂.1 ≠ U₃.1) (h13 : U₁.1 ≠ U₃.1)
    {c : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hsupp : ∀ d, (d = U₁ ∨ d = P.edge U₁ ∨ d = U₂ ∨ d = P.edge U₂ ∨ d = U₃ ∨ d = P.edge U₃) →
      o.out d = true → ∀ u, par d ≤ u → (∀ θ ∈ Ioo (par d) u, D (comp d) θ ∉ D.crossings) →
        D (comp d) u ∈ Metric.closedBall c R)
    (hexit : ∀ e, (e = P.opp (P.edge U₃) ∨ e = P.opp U₂ ∨ e = P.opp (P.edge U₁) ∨ e = P.opp U₃) →
      ∃ θ, 0 < θ ∧ (∀ θ' ∈ Ioc 0 θ, D (comp e) (par e + o.sgn e * θ') ∉ D.crossings) ∧
        D (comp e) (par e + o.sgn e * θ) ∉ Metric.closedBall c R) :
    (P.edge U₃ = P.rot U₁ ↔ P.edge U₁ = P.rot U₂) ∧
      (P.edge U₁ = P.rot U₂ ↔ P.edge U₂ = P.rot U₃) := by
  classical
  -- the flow that runs once around the three arcs
  set z : P.Dart → ℤ := fun d => (if d = U₁ then 1 else 0) - (if d = P.edge U₁ then 1 else 0) +
    ((if d = U₂ then 1 else 0) - (if d = P.edge U₂ then 1 else 0)) +
    ((if d = U₃ then 1 else 0) - (if d = P.edge U₃ then 1 else 0)) with hzdef
  have hedge : ∀ x d : P.Dart, P.edge d = x ↔ d = P.edge x := fun x d =>
    ⟨fun e => by rw [← e, P.edge_edge], fun e => by rw [e, P.edge_edge]⟩
  have hz : ∀ d, z (P.edge d) = -z d := by
    intro d
    simp only [hzdef, hedge, P.edge_edge]
    ring
  -- the crossings of the six darts
  have hc1 : (P.edge U₃).1 = U₁.1 := by
    rcases h₁ with e | e
    · rw [e]
      rfl
    · rw [e]
      rfl
  have hc2 : (P.edge U₁).1 = U₂.1 := by
    rcases h₂ with e | e
    · rw [e]
      rfl
    · rw [e]
      rfl
  have hc3 : (P.edge U₂).1 = U₃.1 := by
    rcases h₃ with e | e
    · rw [e]
      rfl
    · rw [e]
      rfl
  have hc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0 := by
    intro c
    simp only [hzdef, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_ite_dart_eq, hc1, hc2,
      hc3]
    ring
  -- two darts next to each other at a crossing are different
  have hrotne : ∀ d e : P.Dart, (e = P.rot d ∨ d = P.rot e) → d ≠ e := by
    intro d e hde hd
    have key : ∀ i : ZMod 4, i ≠ i + 1 := by decide
    rcases hde with e' | e'
    · exact key d.2 (congrArg Prod.snd (hd.trans e'))
    · exact key e.2 (congrArg Prod.snd (hd.symm.trans e'))
  have hfst : ∀ {d e : P.Dart}, d.1 ≠ e.1 → d ≠ e := fun hne e => hne (congrArg Prod.fst e)
  have hzU₁ : z U₁ = 1 := by
    have e1 : U₁ ≠ P.edge U₁ := fun e => P.edge_ne U₁ e.symm
    have e2 : U₁ ≠ U₂ := hfst h12
    have e3 : U₁ ≠ P.edge U₂ := hfst (by rw [hc3]; exact h13)
    have e4 : U₁ ≠ U₃ := hfst h13
    have e5 : U₁ ≠ P.edge U₃ := hrotne _ _ h₁
    simp only [hzdef, if_neg e1, if_neg e2, if_neg e3, if_neg e4, if_neg e5]
    simp
  have hzU₂ : z U₂ = 1 := by
    have e1 : U₂ ≠ U₁ := hfst (Ne.symm h12)
    have e2 : U₂ ≠ P.edge U₁ := hrotne _ _ h₂
    have e3 : U₂ ≠ P.edge U₂ := fun e => P.edge_ne U₂ e.symm
    have e4 : U₂ ≠ U₃ := hfst h23
    have e5 : U₂ ≠ P.edge U₃ := hfst (by rw [hc1]; exact Ne.symm h12)
    simp only [hzdef, if_neg e1, if_neg e2, if_neg e3, if_neg e4, if_neg e5]
    simp
  have hsupp' : ∀ d, o.out d = true → z d ≠ 0 → ∀ u, par d ≤ u →
      (∀ θ ∈ Ioo (par d) u, D (comp d) θ ∉ D.crossings) →
        D (comp d) u ∈ Metric.closedBall c R := by
    intro d hd hzd
    refine hsupp d ?_ hd
    by_contra hcon
    simp only [not_or] at hcon
    refine hzd ?_
    simp only [hzdef, if_neg hcon.1, if_neg hcon.2.1, if_neg hcon.2.2.1, if_neg hcon.2.2.2.1,
      if_neg hcon.2.2.2.2.1, if_neg hcon.2.2.2.2.2]
    simp
  obtain ⟨g, hJ, hK, h0⟩ := h.exists_flowPotential z hz hc c R hsupp'
  have hzero : ∀ e, (e = P.opp (P.edge U₃) ∨ e = P.opp U₂ ∨ e = P.opp (P.edge U₁) ∨
      e = P.opp U₃) → g e = 0 ∧ g (P.edge e) = 0 := by
    intro e he
    obtain ⟨θ, hθ, hfree, hout⟩ := hexit e he
    exact h0 _ θ hθ hfree hout
  refine ⟨P.side_of_potential hK (by rw [hJ U₁, hzU₁]) h₁ h₂
    (hzero _ (Or.inl rfl)).1 (hzero _ (Or.inl rfl)).2 (hzero _ (Or.inr (Or.inl rfl))).1
    (hzero _ (Or.inr (Or.inl rfl))).2, ?_⟩
  exact P.side_of_potential hK (by rw [hJ U₂, hzU₂]) h₂ h₃
    (hzero _ (Or.inr (Or.inr (Or.inl rfl)))).1 (hzero _ (Or.inr (Or.inr (Or.inl rfl)))).2
    (hzero _ (Or.inr (Or.inr (Or.inr rfl)))).1 (hzero _ (Or.inr (Or.inr (Or.inr rfl)))).2

/-- **An arc between two crossings in a disc is an arc of the code.**  Let the arc of the curve
`l` of a plane diagram from the parameter `s` to the larger parameter `t` join two crossings
without meeting a crossing in between, let it lie in a closed disc, and let the curve leave the
disc beyond the two crossings before it meets another crossing.  Then the code has an outgoing
dart `U` at `s` whose arc ends at `t`; the arc from `U` stays in the disc, and the arcs that
continue the strand beyond the two crossings leave the disc. -/
theorem IsMarking.exists_side_of_lt (hm : P.IsMarking o D comp par) {l : Fin k} {s t : ℝ}
    {c : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hst : s < t) (hs : D l s ∈ D.crossings)
    (ht : D l t ∈ D.crossings) (hball : ∀ u ∈ Icc s t, D l u ∈ Metric.closedBall c R)
    (hfree : ∀ u ∈ Ioo s t, D l u ∉ D.crossings)
    (hβ : ∃ u, t < u ∧ D l u ∉ Metric.closedBall c R ∧ ∀ v ∈ Ioc t u, D l v ∉ D.crossings)
    (hα : ∃ u, u < s ∧ D l u ∉ Metric.closedBall c R ∧ ∀ v ∈ Ico u s, D l v ∉ D.crossings) :
    ∃ U : P.Dart, SameParam (comp U) l (par U) s ∧ o.out U = true ∧
      SameParam (comp (P.edge U)) l (par (P.edge U)) t ∧
      (∀ d, (d = U ∨ d = P.edge U) → o.out d = true → ∀ u, par d ≤ u →
        (∀ θ ∈ Ioo (par d) u, D (comp d) θ ∉ D.crossings) →
          D (comp d) u ∈ Metric.closedBall c R) ∧
      ∀ e, (e = P.opp U ∨ e = P.opp (P.edge U)) → ∃ θ, 0 < θ ∧
        (∀ θ' ∈ Ioc 0 θ, D (comp e) (par e + o.sgn e * θ') ∉ D.crossings) ∧
          D (comp e) (par e + o.sgn e * θ) ∉ Metric.closedBall c R := by
  obtain ⟨U, hU, hUo⟩ := hm.exists_dart hs true
  obtain ⟨V, hV, hVo⟩ := hm.exists_dart ht false
  have hUV : P.edge U = V := hm.edge_eq_of_forall_notMem hUo hU hV hVo hst hfree
  rw [← hUV] at hV hVo
  refine ⟨U, hU, hUo, hV, ?_, ?_⟩
  · rintro d (rfl | rfl) hd u hu hfree'
    · have hle : u ≤ par d + (t - s) := by
        by_contra hcon
        rw [not_le] at hcon
        refine hfree' (par d + (t - s)) ⟨lt_add_of_pos_right _ (sub_pos.2 hst), hcon⟩ ?_
        have hs' : SameParam (comp d) l (par d + (t - s)) t := by
          obtain ⟨e, m, hm'⟩ := hU
          exact ⟨e, m, by linarith⟩
        rw [D.apply_eq_of_sameParam hs']
        exact ht
      have hs' : SameParam (comp d) l u (u - (par d - s)) := by
        obtain ⟨e, m, hm'⟩ := hU
        exact ⟨e, m, by linarith⟩
      rw [D.apply_eq_of_sameParam hs']
      exact hball _ ⟨le_sub_comm.1 (sub_le_sub hu le_rfl), by linarith⟩
    · rw [hVo] at hd
      exact absurd hd (by simp)
  · rintro e (rfl | rfl)
    · -- backwards from `s`
      obtain ⟨u, hus, hout, hfree'⟩ := hα
      have hes : SameParam (comp (P.opp U)) l (par (P.opp U)) s := by
        rw [hm.comp_opp, hm.par_opp]
        exact hU
      have heo : ¬ o.out (P.opp U) = true := by
        rw [o.out_opp, hUo]
        simp
      have hsame : ∀ θ : ℝ, SameParam (comp (P.opp U)) l
          (par (P.opp U) + o.sgn (P.opp U) * θ) (s - θ) := by
        intro θ
        obtain ⟨e', m, hm'⟩ := hes
        exact ⟨e', m, by rw [o.sgn_of_not_out heo]; linarith⟩
      refine ⟨s - u, sub_pos.2 hus, fun θ' hθ' => ?_, ?_⟩
      · rw [D.apply_eq_of_sameParam (hsame θ')]
        exact hfree' _ ⟨le_sub_comm.1 hθ'.2, sub_lt_self _ hθ'.1⟩
      · rw [D.apply_eq_of_sameParam (hsame (s - u))]
        rwa [sub_sub_cancel]
    · -- forwards from `t`
      obtain ⟨u, htu, hout, hfree'⟩ := hβ
      have hes : SameParam (comp (P.opp (P.edge U))) l (par (P.opp (P.edge U))) t := by
        rw [hm.comp_opp, hm.par_opp]
        exact hV
      have heo : o.out (P.opp (P.edge U)) = true := by
        rw [o.out_opp, hVo]
        rfl
      have hsame : ∀ θ : ℝ, SameParam (comp (P.opp (P.edge U))) l
          (par (P.opp (P.edge U)) + o.sgn (P.opp (P.edge U)) * θ) (t + θ) := by
        intro θ
        obtain ⟨e', m, hm'⟩ := hes
        exact ⟨e', m, by rw [o.sgn_of_out heo]; linarith⟩
      refine ⟨u - t, sub_pos.2 htu, fun θ' hθ' => ?_, ?_⟩
      · rw [D.apply_eq_of_sameParam (hsame θ')]
        exact hfree' _ ⟨lt_add_of_pos_right _ hθ'.1, le_sub_iff_add_le'.1 hθ'.2⟩
      · rw [D.apply_eq_of_sameParam (hsame (u - t))]
        rwa [add_sub_cancel]

/-- **An arc between two crossings in a disc is an arc of the code**, in either direction.  Let
the arc of the curve `l` of a plane diagram between two different parameters `s` and `t` join two
crossings without meeting a crossing in between, let it lie in a closed disc, and let the curve
leave the disc beyond the two crossings, on either side, before it meets another crossing.  Then
the code has a dart `U` at `s` whose arc ends at `t`, outgoing exactly if `s < t`; the arc stays
in the disc, and the arcs that continue the strand beyond the two crossings leave the disc. -/
theorem IsMarking.exists_side (hm : P.IsMarking o D comp par) {l : Fin k} {s t : ℝ}
    {c : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hst : s ≠ t) (hs : D l s ∈ D.crossings)
    (ht : D l t ∈ D.crossings) (hball : ∀ u ∈ uIcc s t, D l u ∈ Metric.closedBall c R)
    (hfree : ∀ u ∈ Ioo (min s t) (max s t), D l u ∉ D.crossings)
    (hβ : ∃ u, max s t < u ∧ D l u ∉ Metric.closedBall c R ∧
      ∀ v ∈ Ioc (max s t) u, D l v ∉ D.crossings)
    (hα : ∃ u, u < min s t ∧ D l u ∉ Metric.closedBall c R ∧
      ∀ v ∈ Ico u (min s t), D l v ∉ D.crossings) :
    ∃ U : P.Dart, SameParam (comp U) l (par U) s ∧ o.out U = decide (s < t) ∧
      SameParam (comp (P.edge U)) l (par (P.edge U)) t ∧
      (∀ d, (d = U ∨ d = P.edge U) → o.out d = true → ∀ u, par d ≤ u →
        (∀ θ ∈ Ioo (par d) u, D (comp d) θ ∉ D.crossings) →
          D (comp d) u ∈ Metric.closedBall c R) ∧
      ∀ e, (e = P.opp U ∨ e = P.opp (P.edge U)) → ∃ θ, 0 < θ ∧
        (∀ θ' ∈ Ioc 0 θ, D (comp e) (par e + o.sgn e * θ') ∉ D.crossings) ∧
          D (comp e) (par e + o.sgn e * θ) ∉ Metric.closedBall c R := by
  rcases lt_or_gt_of_ne hst with h | h
  · rw [uIcc_of_le h.le] at hball
    rw [min_eq_left h.le] at hfree hα
    rw [max_eq_right h.le] at hfree hβ
    obtain ⟨U, hU, hUo, hV, hsupp, hexit⟩ := hm.exists_side_of_lt h hs ht hball hfree hβ hα
    exact ⟨U, hU, by rw [hUo]; exact (decide_eq_true h).symm, hV, hsupp, hexit⟩
  · rw [uIcc_of_ge h.le] at hball
    rw [min_eq_right h.le] at hfree hα
    rw [max_eq_left h.le] at hfree hβ
    obtain ⟨U, hU, hUo, hV, hsupp, hexit⟩ := hm.exists_side_of_lt h ht hs hball hfree hβ hα
    refine ⟨P.edge U, hV, ?_, ?_, fun d hd => hsupp d ?_, fun e he => hexit e ?_⟩
    · rw [o.out_edge, hUo]
      exact (decide_eq_false (not_lt.2 h.le)).symm
    · rw [P.edge_edge]
      exact hU
    · rw [P.edge_edge] at hd
      exact hd.symm
    · rw [P.edge_edge] at he
      exact he.symm

/-- **Which of two darts at a crossing follows the other.**  Let the darts `d` and `e` of the code
of a plane diagram sit at the two different parameter points `(l, s)` and `(m, t)` of a crossing.
They follow each other counterclockwise, in one order or the other, and `e` follows `d` exactly
if the two darts point the same way along their curves when the tangent of the curve `m` points
to the left of the tangent of the curve `l`, and opposite ways otherwise. -/
theorem IsMarking.eq_rot_iff (hm : P.IsMarking o D comp par) {d e : P.Dart} {l m : Fin k}
    {s t : ℝ} (hd : SameParam (comp d) l (par d) s) (he : SameParam (comp e) m (par e) t)
    (hpt : D l s = D m t) (hne : ¬ SameParam l m s t) :
    (e = P.rot d ∨ d = P.rot e) ∧
      (e = P.rot d ↔ (o.out d = o.out e ↔ 0 < planeDet (deriv (D l) s) (deriv (D m) t))) := by
  have hpt' : D (comp d) (par d) = D (comp e) (par e) := by
    rw [D.apply_eq_of_sameParam hd, D.apply_eq_of_sameParam he]
    exact hpt
  have hne' : ¬ SameParam (comp d) (comp e) (par d) (par e) := fun hs =>
    hne ((hd.symm.trans hs).trans he)
  have hdet := D.planeDet_deriv_ne_zero hpt hne
  have hdd := D.deriv_eq_of_sameParam hd
  have hde := D.deriv_eq_of_sameParam he
  have hor := hm.eq_rot_or_eq_rot hpt' hne'
  refine ⟨hor, fun e1 => ?_, fun hiff => ?_⟩
  · have h1 := hm.out_eq_rot_iff d
    rw [← e1, hdd, hde] at h1
    exact h1
  · rcases hor with e1 | e1
    · exact e1
    · exfalso
      have h1 := hm.out_eq_rot_iff e
      rw [← e1, hdd, hde, planeDet_swap] at h1
      by_cases hpos : 0 < planeDet (deriv (D l) s) (deriv (D m) t)
      · have := h1.1 (hiff.2 hpos).symm
        linarith
      · have hneg : planeDet (deriv (D l) s) (deriv (D m) t) < 0 :=
          lt_of_le_of_ne (not_lt.1 hpos) hdet
        exact hpos (hiff.1 (h1.2 (neg_pos.2 hneg)).symm)

/-- **Three arcs that form a triangle in a disc bound a face of the code.**  In a plane diagram
`D` with a code placed on it, let three arcs, of the curves `i`, `j` and `l`, join three different
crossings in a circle: the first between the crossings with parameters `x` and `y`, the third
between those with parameters `y` and `z`, the second between those with parameters `x` and `z`.
Let the arcs meet no crossing in between and lie in a closed disc, and let each of the three
curves leave the disc beyond its two crossings, on either side, before it meets another crossing.
Then the three arcs are arcs of the code, from darts `U₁` (at `x`, towards `y`), `U₂` (at `y`,
towards `z`) and `W` (at `x`, towards `z`), and they bound a face with three sides: at each of
the three corners the two sides follow each other counterclockwise in the same sense. -/
theorem IsMarking.exists_triangle (hm : P.IsMarking o D comp par)
    {c : EuclideanSpace ℝ (Fin 2)} {R : ℝ} {i j l : Fin k} {x y z : ℝ × ℝ}
    (hx : D i x.1 = D j x.2) (hy : D i y.1 = D l y.2) (hz : D j z.1 = D l z.2)
    (hnx : ¬ SameParam i j x.1 x.2) (hny : ¬ SameParam i l y.1 y.2)
    (hnz : ¬ SameParam j l z.1 z.2) (hxy : D i x.1 ≠ D i y.1) (hxz : D j x.2 ≠ D j z.1)
    (hyz : D l y.2 ≠ D l z.2)
    (htop : ∀ u ∈ uIcc x.1 y.1, D i u ∈ Metric.closedBall c R)
    (htopfree : ∀ u ∈ Ioo (min x.1 y.1) (max x.1 y.1), D i u ∉ D.crossings)
    (htopβ : ∃ u, max x.1 y.1 < u ∧ D i u ∉ Metric.closedBall c R ∧
      ∀ v ∈ Ioc (max x.1 y.1) u, D i v ∉ D.crossings)
    (htopα : ∃ u, u < min x.1 y.1 ∧ D i u ∉ Metric.closedBall c R ∧
      ∀ v ∈ Ico u (min x.1 y.1), D i v ∉ D.crossings)
    (hmid : ∀ u ∈ uIcc x.2 z.1, D j u ∈ Metric.closedBall c R)
    (hmidfree : ∀ u ∈ Ioo (min x.2 z.1) (max x.2 z.1), D j u ∉ D.crossings)
    (hmidβ : ∃ u, max x.2 z.1 < u ∧ D j u ∉ Metric.closedBall c R ∧
      ∀ v ∈ Ioc (max x.2 z.1) u, D j v ∉ D.crossings)
    (hmidα : ∃ u, u < min x.2 z.1 ∧ D j u ∉ Metric.closedBall c R ∧
      ∀ v ∈ Ico u (min x.2 z.1), D j v ∉ D.crossings)
    (hbot : ∀ u ∈ uIcc y.2 z.2, D l u ∈ Metric.closedBall c R)
    (hbotfree : ∀ u ∈ Ioo (min y.2 z.2) (max y.2 z.2), D l u ∉ D.crossings)
    (hbotβ : ∃ u, max y.2 z.2 < u ∧ D l u ∉ Metric.closedBall c R ∧
      ∀ v ∈ Ioc (max y.2 z.2) u, D l v ∉ D.crossings)
    (hbotα : ∃ u, u < min y.2 z.2 ∧ D l u ∉ Metric.closedBall c R ∧
      ∀ v ∈ Ico u (min y.2 z.2), D l v ∉ D.crossings) :
    ∃ U₁ U₂ W : P.Dart,
      (SameParam (comp U₁) i (par U₁) x.1 ∧ o.out U₁ = decide (x.1 < y.1) ∧
        SameParam (comp (P.edge U₁)) i (par (P.edge U₁)) y.1) ∧
      (SameParam (comp U₂) l (par U₂) y.2 ∧ o.out U₂ = decide (y.2 < z.2) ∧
        SameParam (comp (P.edge U₂)) l (par (P.edge U₂)) z.2) ∧
      (SameParam (comp W) j (par W) x.2 ∧ o.out W = decide (x.2 < z.1) ∧
        SameParam (comp (P.edge W)) j (par (P.edge W)) z.1) ∧
      ((W = P.rot U₁ ∧ P.edge U₁ = P.rot U₂ ∧ P.edge U₂ = P.rot (P.edge W)) ∨
        (U₁ = P.rot W ∧ U₂ = P.rot (P.edge U₁) ∧ P.edge W = P.rot (P.edge U₂))) := by
  have hXi : D i x.1 ∈ D.crossings := D.mem_crossings hx hnx
  have hXj : D j x.2 ∈ D.crossings := hx ▸ hXi
  have hYi : D i y.1 ∈ D.crossings := D.mem_crossings hy hny
  have hYl : D l y.2 ∈ D.crossings := hy ▸ hYi
  have hZj : D j z.1 ∈ D.crossings := D.mem_crossings hz hnz
  have hZl : D l z.2 ∈ D.crossings := hz ▸ hZj
  have hne1 : x.1 ≠ y.1 := fun e => hxy (by rw [e])
  have hne2 : x.2 ≠ z.1 := fun e => hxz (by rw [e])
  have hne3 : y.2 ≠ z.2 := fun e => hyz (by rw [e])
  -- the three sides as arcs of the code
  obtain ⟨U₁, hU₁, hU₁o, hV₁, hsupp₁, hexit₁⟩ :=
    hm.exists_side hne1 hXi hYi htop htopfree htopβ htopα
  obtain ⟨U₂, hU₂, hU₂o, hV₂, hsupp₂, hexit₂⟩ :=
    hm.exists_side hne3 hYl hZl hbot hbotfree hbotβ hbotα
  obtain ⟨W, hW, hWo, hU₃, hsupp₃, hexit₃⟩ :=
    hm.exists_side hne2 hXj hZj hmid hmidfree hmidβ hmidα
  have hE : P.edge (P.edge W) = W := P.edge_edge W
  -- the three corners
  have hX := (hm.eq_rot_iff hU₁ hW hx hnx).1
  have hY := (hm.eq_rot_iff hU₂ hV₁ hy.symm fun hs => hny hs.symm).1
  have hZ := (hm.eq_rot_iff hU₃ hV₂ hz hnz).1
  -- the three crossings are different
  have hcr : ∀ {d e : P.Dart} {p q : Fin k} {s t : ℝ}, SameParam (comp d) p (par d) s →
      SameParam (comp e) q (par e) t → D p s ≠ D q t → d.1 ≠ e.1 := by
    intro d e p q s t hd he hne e1
    refine hne ?_
    have h1 : D (comp d) (par d) = D (comp e) (par e) := by
      rw [hm.apply_dart_eq d, hm.apply_dart_eq e, e1]
    rwa [D.apply_eq_of_sameParam hd, D.apply_eq_of_sameParam he] at h1
  have h12 : U₁.1 ≠ U₂.1 := hcr hU₁ hU₂ (hy ▸ hxy)
  have h23 : U₂.1 ≠ (P.edge W).1 := hcr hU₂ hU₃ fun e => hyz (e.trans hz)
  have h13 : U₁.1 ≠ (P.edge W).1 := hcr hU₁ hU₃ (hx ▸ hxz)
  have hcorner := hm.corner_of_triangle (U₁ := U₁) (U₂ := U₂) (U₃ := P.edge W) (c := c) (R := R)
    (by rw [hE]; exact hX) hY hZ h12 h23 h13
    (by
      rintro d (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact hsupp₁ _ (Or.inl rfl)
      · exact hsupp₁ _ (Or.inr rfl)
      · exact hsupp₂ _ (Or.inl rfl)
      · exact hsupp₂ _ (Or.inr rfl)
      · exact hsupp₃ _ (Or.inr rfl)
      · exact hsupp₃ _ (Or.inl hE))
    (by
      rintro e (rfl | rfl | rfl | rfl)
      · exact hexit₃ _ (Or.inl (by rw [hE]))
      · exact hexit₂ _ (Or.inl rfl)
      · exact hexit₁ _ (Or.inr rfl)
      · exact hexit₃ _ (Or.inr rfl))
  rw [hE] at hcorner
  refine ⟨U₁, U₂, W, ⟨hU₁, hU₁o, hV₁⟩, ⟨hU₂, hU₂o, hV₂⟩, ⟨hW, hWo, hU₃⟩, ?_⟩
  by_cases hA : W = P.rot U₁
  · exact Or.inl ⟨hA, hcorner.1.1 hA, hcorner.2.1 (hcorner.1.1 hA)⟩
  · exact Or.inr ⟨hX.resolve_left hA, hY.resolve_left fun e => hA (hcorner.1.2 e),
      hZ.resolve_left fun e => hA (hcorner.1.2 (hcorner.2.2 e))⟩

end PD

namespace PlaneDiagram

variable {n : ℕ}

/-- **A curve leaves a disc beyond the end of its arc in the disc.**  Let the closed disc contain
of the curve `l` only the arc `[α, β]`, shorter than the circle, and points with parameters in a
closed set `C` that misses `β`, and let the curve meet no crossing on the arc after the parameter
`m`.  Then the curve reaches a point outside the disc after `β` without meeting a crossing after
`m`. -/
theorem exists_gt_notMem_closedBall {D : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {l : Fin n} {α β m : ℝ} {C : Set ℝ} (hαβ : β < α + 2 * Real.pi) (hC : IsClosed C)
    (hβ : β ∉ C)
    (hball : ∀ u, D l u ∈ Metric.closedBall c r →
      (∃ q : ℤ, u + q * (2 * Real.pi) ∈ Icc α β) ∨ u ∈ C)
    (hm : m < β) (hfree : ∀ v ∈ Ioc m β, D l v ∉ D.crossings) :
    ∃ u, m < u ∧ D l u ∉ Metric.closedBall c r ∧ ∀ v ∈ Ioc m u, D l v ∉ D.crossings := by
  have hG : IsClosed ({v | D l v ∈ D.crossings} ∪ C) :=
    (D.finite_crossings.isClosed.preimage (D.contDiff l).continuous).union hC
  have hβG : β ∉ {v | D l v ∈ D.crossings} ∪ C := by
    rintro (h1 | h1)
    · exact hfree β ⟨hm, le_rfl⟩ h1
    · exact hβ h1
  obtain ⟨u, hβu, hfree', hoff⟩ := exists_gt_forall_notMem hαβ hG hβG
  refine ⟨u, hm.trans hβu, fun hb => ?_, fun v hv hcr => ?_⟩
  · rcases hball u hb with h1 | h1
    · exact hoff h1
    · exact hfree' u ⟨hβu, le_rfl⟩ (Or.inr h1)
  · rcases le_or_gt v β with hvβ | hvβ
    · exact hfree v ⟨hv.1, hvβ⟩ hcr
    · exact hfree' v ⟨hvβ, hv.2⟩ (Or.inl hcr)

/-- **A curve leaves a disc before the beginning of its arc in the disc.**  Let the closed disc
contain of the curve `l` only the arc `[α, β]`, shorter than the circle, and points with
parameters in a closed set `C` that misses `α`, and let the curve meet no crossing on the arc
before the parameter `m`.  Then the curve comes from a point outside the disc before `α` without
meeting a crossing before `m`. -/
theorem exists_lt_notMem_closedBall {D : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {l : Fin n} {α β m : ℝ} {C : Set ℝ} (hαβ : β < α + 2 * Real.pi) (hC : IsClosed C)
    (hα : α ∉ C)
    (hball : ∀ u, D l u ∈ Metric.closedBall c r →
      (∃ q : ℤ, u + q * (2 * Real.pi) ∈ Icc α β) ∨ u ∈ C)
    (hm : α < m) (hfree : ∀ v ∈ Ico α m, D l v ∉ D.crossings) :
    ∃ u, u < m ∧ D l u ∉ Metric.closedBall c r ∧ ∀ v ∈ Ico u m, D l v ∉ D.crossings := by
  have hG : IsClosed ({v | D l v ∈ D.crossings} ∪ C) :=
    (D.finite_crossings.isClosed.preimage (D.contDiff l).continuous).union hC
  have hαG : α ∉ {v | D l v ∈ D.crossings} ∪ C := by
    rintro (h1 | h1)
    · exact hfree α ⟨le_rfl, hm⟩ h1
    · exact hα h1
  obtain ⟨u, huα, hfree', hoff⟩ := exists_lt_forall_notMem hαβ hG hαG
  refine ⟨u, huα.trans hm, fun hb => ?_, fun v hv hcr => ?_⟩
  · rcases hball u hb with h1 | h1
    · exact hoff h1
    · exact hfree' u ⟨le_rfl, huα⟩ (Or.inr h1)
  · rcases lt_or_ge v α with hvα | hvα
    · exact hfree' v ⟨hv.1, hvα⟩ (Or.inl hcr)
    · exact hfree v ⟨hvα, hv.2⟩ hcr

namespace SlidesTriangle

variable {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {i j k : Fin n}
  {a b a' b' a'' b'' : ℝ} {x y z x' y' z' : ℝ × ℝ}

/-- In the first diagram of a third move no point of the circles lies on two of the three arcs:
a parameter of the top arc is not a point of the middle or of the bottom arc, and so on. -/
theorem not_onArc (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') :
    (∀ u ∈ Icc a b, ¬ OnArc j a' b' i u ∧ ¬ OnArc k a'' b'' i u) ∧
      (∀ u ∈ Icc a' b', ¬ OnArc i a b j u ∧ ¬ OnArc k a'' b'' j u) ∧
      ∀ u ∈ Icc a'' b'', ¬ OnArc i a b k u ∧ ¬ OnArc j a' b' k u := by
  have ht := h.2.1
  have hsep : ∀ {l m : Fin n} {α β α' β' : ℝ} {w : ℝ × ℝ}, D.arcMeet l α β m α' β' = {w} →
      ¬ SameParam l m w.1 w.2 → (∀ u ∈ Icc α β, ¬ OnArc m α' β' l u) ∧
        ∀ v ∈ Icc α' β', ¬ OnArc l α β m v := by
    intro l m α β α' β' w hw hnw
    have key : ∀ u ∈ Icc α β, ∀ v ∈ Icc α' β', ¬ SameParam l m u v := by
      intro u hu v hv hs
      have hmem : (u, v) ∈ D.arcMeet l α β m α' β' := ⟨hu, hv, D.apply_eq_of_sameParam hs⟩
      rw [hw, mem_singleton_iff] at hmem
      rw [← hmem] at hnw
      exact hnw hs
    constructor
    · rintro u hu ⟨hlm, q, hq⟩
      exact key u hu _ hq ⟨hlm, -q, by push_cast; ring⟩
    · rintro v hv ⟨hml, q, hq⟩
      exact key _ hq v hv ⟨hml.symm, q, by ring⟩
  obtain ⟨hij, hji⟩ := hsep ht.2.2.2.2.1 h.not_sameParam_top_middle
  obtain ⟨hik, hki⟩ := hsep ht.2.2.2.2.2.1 h.not_sameParam_top_bottom
  obtain ⟨hjk, hkj⟩ := hsep ht.2.2.2.2.2.2.1 h.not_sameParam_middle_bottom
  exact ⟨fun u hu => ⟨hij u hu, hik u hu⟩, fun u hu => ⟨hji u hu, hjk u hu⟩,
    fun u hu => ⟨hki u hu, hkj u hu⟩⟩

/-- In the first diagram of a third move the three arcs pass the crossings of the triangle in
their interior. -/
theorem mem_Ioo (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') :
    (x.1 ∈ Ioo a b ∧ y.1 ∈ Ioo a b) ∧ (x.2 ∈ Ioo a' b' ∧ z.1 ∈ Ioo a' b') ∧
      y.2 ∈ Ioo a'' b'' ∧ z.2 ∈ Ioo a'' b'' := by
  have ht := h.2.1
  have hx := ht.mem_top_middle
  have hy := ht.mem_top_bottom
  have hz := ht.mem_middle_bottom
  have hab := h.top_lt_add_two_pi
  have hab' := h.middle_lt_add_two_pi
  have hab'' : b'' < a'' + 2 * Real.pi := lt_add_two_pi_of_arcSelfMeet_eq_empty ht.2.2.2.1
  obtain ⟨hi, hj, hk⟩ := h.not_onArc
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · rcases (ht.1.2 i x.1).1 h.apply_top_middle_mem_ball with h1 | h1 | h1
    · exact (inArc_iff_of_mem_Icc hab hx.1).1 h1
    · exact absurd h1.onArc (hi x.1 hx.1).1
    · exact absurd h1.onArc (hi x.1 hx.1).2
  · rcases (ht.1.2 i y.1).1 h.apply_top_bottom_mem_ball with h1 | h1 | h1
    · exact (inArc_iff_of_mem_Icc hab hy.1).1 h1
    · exact absurd h1.onArc (hi y.1 hy.1).1
    · exact absurd h1.onArc (hi y.1 hy.1).2
  · rcases (ht.1.2 j x.2).1 (hx.2.2 ▸ h.apply_top_middle_mem_ball) with h1 | h1 | h1
    · exact absurd h1.onArc (hj x.2 hx.2.1).1
    · exact (inArc_iff_of_mem_Icc hab' hx.2.1).1 h1
    · exact absurd h1.onArc (hj x.2 hx.2.1).2
  · rcases (ht.1.2 j z.1).1 h.apply_middle_bottom_mem_ball with h1 | h1 | h1
    · exact absurd h1.onArc (hj z.1 hz.1).1
    · exact (inArc_iff_of_mem_Icc hab' hz.1).1 h1
    · exact absurd h1.onArc (hj z.1 hz.1).2
  · rcases (ht.1.2 k y.2).1 (hy.2.2 ▸ h.apply_top_bottom_mem_ball) with h1 | h1 | h1
    · exact absurd h1.onArc (hk y.2 hy.2.1).1
    · exact absurd h1.onArc (hk y.2 hy.2.1).2
    · exact (inArc_iff_of_mem_Icc hab'' hy.2.1).1 h1
  · rcases (ht.1.2 k z.2).1 (hz.2.2 ▸ h.apply_middle_bottom_mem_ball) with h1 | h1 | h1
    · exact absurd h1.onArc (hk z.2 hz.2.1).1
    · exact absurd h1.onArc (hk z.2 hz.2.1).2
    · exact (inArc_iff_of_mem_Icc hab'' hz.2.1).1 h1

/-- On the top arc of a third move the first diagram has no crossing but the two crossings of
the triangle. -/
theorem notMem_crossings_top (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z')
    {u : ℝ} (hu : u ∈ Icc a b) (hux : u ≠ x.1) (huy : u ≠ y.1) : D i u ∉ D.crossings := by
  have ht := h.2.1
  intro hc
  have hball : D i u ∈ Metric.closedBall c r := (ht.1.1 i u).2 (Or.inl (onArc_of_mem hu))
  rcases ht.eq_of_mem_crossings hc hball with e | e | e
  · exact apply_ne_of_arcSelfMeet_eq_empty ht.2.1 hu ht.mem_top_middle.1 hux e
  · exact apply_ne_of_arcSelfMeet_eq_empty ht.2.1 hu ht.mem_top_bottom.1 huy e
  · have hmem : (u, z.1) ∈ D.arcMeet i a b j a' b' := ⟨hu, ht.mem_middle_bottom.1, e⟩
    rw [ht.2.2.2.2.1, mem_singleton_iff] at hmem
    exact hux (congrArg Prod.fst hmem)

/-- On the middle arc of a third move the first diagram has no crossing but the two crossings of
the triangle. -/
theorem notMem_crossings_middle
    (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') {u : ℝ}
    (hu : u ∈ Icc a' b') (hux : u ≠ x.2) (huz : u ≠ z.1) : D j u ∉ D.crossings := by
  have ht := h.2.1
  have hx := ht.mem_top_middle
  intro hc
  have hball : D j u ∈ Metric.closedBall c r :=
    (ht.1.1 j u).2 (Or.inr (Or.inl (onArc_of_mem hu)))
  rcases ht.eq_of_mem_crossings hc hball with e | e | e
  · rw [hx.2.2] at e
    exact apply_ne_of_arcSelfMeet_eq_empty ht.2.2.1 hu hx.2.1 hux e
  · have hmem : (y.1, u) ∈ D.arcMeet i a b j a' b' := ⟨ht.mem_top_bottom.1, hu, e.symm⟩
    rw [ht.2.2.2.2.1, mem_singleton_iff] at hmem
    exact hux (congrArg Prod.snd hmem)
  · exact apply_ne_of_arcSelfMeet_eq_empty ht.2.2.1 hu ht.mem_middle_bottom.1 huz e

/-- On the bottom arc of a third move the first diagram has no crossing but the two crossings of
the triangle. -/
theorem notMem_crossings_bottom
    (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') {u : ℝ}
    (hu : u ∈ Icc a'' b'') (huy : u ≠ y.2) (huz : u ≠ z.2) : D k u ∉ D.crossings := by
  have ht := h.2.1
  have hy := ht.mem_top_bottom
  have hz := ht.mem_middle_bottom
  intro hc
  have hball : D k u ∈ Metric.closedBall c r :=
    (ht.1.1 k u).2 (Or.inr (Or.inr (onArc_of_mem hu)))
  rcases ht.eq_of_mem_crossings hc hball with e | e | e
  · have hmem : (x.1, u) ∈ D.arcMeet i a b k a'' b'' := ⟨ht.mem_top_middle.1, hu, e.symm⟩
    rw [ht.2.2.2.2.2.1, mem_singleton_iff] at hmem
    exact huy (congrArg Prod.snd hmem)
  · rw [hy.2.2] at e
    exact apply_ne_of_arcSelfMeet_eq_empty ht.2.2.2.1 hu hy.2.1 huy e
  · rw [hz.2.2] at e
    exact apply_ne_of_arcSelfMeet_eq_empty ht.2.2.2.1 hu hz.2.1 huz e

/-- **The triangle of a third move is a face of the code.**  Let a code be placed on the first
diagram of a third move.  Then the three sides of the triangle are arcs of the code: the top side
from a dart `U₁` at the crossing `x` to the crossing `y`, the bottom side from a dart `U₂` at `y`
to the crossing `z`, and the middle side from a dart `W` at `x` to `z`, each dart outgoing exactly
if its crossing comes first along the arc.  They bound a face with three sides: at each of the
three corners the two sides follow each other counterclockwise in the same sense. -/
theorem exists_corners (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z')
    {P : PD} {o : P.Orientation} {comp : P.Dart → Fin n} {par : P.Dart → ℝ}
    (hm : P.IsMarking o D comp par) :
    ∃ U₁ U₂ W : P.Dart,
      (SameParam (comp U₁) i (par U₁) x.1 ∧ o.out U₁ = decide (x.1 < y.1) ∧
        SameParam (comp (P.edge U₁)) i (par (P.edge U₁)) y.1) ∧
      (SameParam (comp U₂) k (par U₂) y.2 ∧ o.out U₂ = decide (y.2 < z.2) ∧
        SameParam (comp (P.edge U₂)) k (par (P.edge U₂)) z.2) ∧
      (SameParam (comp W) j (par W) x.2 ∧ o.out W = decide (x.2 < z.1) ∧
        SameParam (comp (P.edge W)) j (par (P.edge W)) z.1) ∧
      ((W = P.rot U₁ ∧ P.edge U₁ = P.rot U₂ ∧ P.edge U₂ = P.rot (P.edge W)) ∨
        (U₁ = P.rot W ∧ U₂ = P.rot (P.edge U₁) ∧ P.edge W = P.rot (P.edge U₂))) := by
  have ht := h.2.1
  have hx := ht.mem_top_middle
  have hy := ht.mem_top_bottom
  have hz := ht.mem_middle_bottom
  have hab := h.top_lt_add_two_pi
  have hab' := h.middle_lt_add_two_pi
  have hab'' : b'' < a'' + 2 * Real.pi := lt_add_two_pi_of_arcSelfMeet_eq_empty ht.2.2.2.1
  obtain ⟨hi, hj, hk⟩ := h.not_onArc
  obtain ⟨⟨hx1, hy1⟩, ⟨hx2, hz1⟩, hy2, hz2⟩ := h.mem_Ioo
  -- a parameter strictly between two others is different from both
  have hmm : ∀ {s t u : ℝ}, u ∈ Ioo (min s t) (max s t) → u ≠ s ∧ u ≠ t := by
    intro s t u hu
    rcases le_total s t with hst | hst
    · rw [min_eq_left hst, max_eq_right hst] at hu
      exact ⟨hu.1.ne', hu.2.ne⟩
    · rw [min_eq_right hst, max_eq_left hst] at hu
      exact ⟨hu.2.ne, hu.1.ne'⟩
  -- the parts of the three curves in the disc
  have hCi : ∀ u, D i u ∈ Metric.closedBall c r → (∃ q : ℤ, u + q * (2 * Real.pi) ∈ Icc a b) ∨
      u ∈ {u | OnArc j a' b' i u} ∪ {u | OnArc k a'' b'' i u} := by
    intro u hu
    rcases (ht.1.1 i u).1 hu with h1 | h1 | h1
    · exact Or.inl h1.2
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)
  have hCj : ∀ u, D j u ∈ Metric.closedBall c r → (∃ q : ℤ, u + q * (2 * Real.pi) ∈ Icc a' b') ∨
      u ∈ {u | OnArc i a b j u} ∪ {u | OnArc k a'' b'' j u} := by
    intro u hu
    rcases (ht.1.1 j u).1 hu with h1 | h1 | h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h1.2
    · exact Or.inr (Or.inr h1)
  have hCk : ∀ u, D k u ∈ Metric.closedBall c r →
      (∃ q : ℤ, u + q * (2 * Real.pi) ∈ Icc a'' b'') ∨
      u ∈ {u | OnArc i a b k u} ∪ {u | OnArc j a' b' k u} := by
    intro u hu
    rcases (ht.1.1 k u).1 hu with h1 | h1 | h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)
    · exact Or.inl h1.2
  have hcl : ∀ (p : Fin n) (α β : ℝ) (l : Fin n), IsClosed {u : ℝ | OnArc p α β l u} := by
    intro p α β l
    by_cases hl : l = p
    · simpa [OnArc, hl] using isClosed_setOf_exists_add_mem_Icc α β
    · simp [OnArc, hl]
  have hGi := (hcl j a' b' i).union (hcl k a'' b'' i)
  have hGj := (hcl i a b j).union (hcl k a'' b'' j)
  have hGk := (hcl i a b k).union (hcl j a' b' k)
  have hable : a ≤ b := hx.1.1.trans hx.1.2
  have hable' : a' ≤ b' := hx.2.1.1.trans hx.2.1.2
  have hable'' : a'' ≤ b'' := hy.2.1.1.trans hy.2.1.2
  refine hm.exists_triangle (c := c) (R := r) hx.2.2 hy.2.2 hz.2.2 h.not_sameParam_top_middle
    h.not_sameParam_top_bottom h.not_sameParam_middle_bottom h.apply_top_ne
    (hx.2.2 ▸ h.apply_middle_ne) (fun e => h.apply_bottom_ne (hy.2.2.trans (e.trans hz.2.2.symm)))
    (fun u hu => ?_) (fun u hu => ?_) ?_ ?_ (fun u hu => ?_) (fun u hu => ?_) ?_ ?_
    (fun u hu => ?_) (fun u hu => ?_) ?_ ?_
  · exact (ht.1.1 i u).2 (Or.inl (onArc_of_mem (uIcc_subset_Icc hx.1 hy.1 hu)))
  · exact h.notMem_crossings_top
      ⟨(le_min hx.1.1 hy.1.1).trans hu.1.le, hu.2.le.trans (max_le hx.1.2 hy.1.2)⟩
      (hmm hu).1 (hmm hu).2
  · refine exists_gt_notMem_closedBall hab hGi ?_ hCi (max_lt hx1.2 hy1.2) fun v hv => ?_
    · rintro (h1 | h1)
      · exact (hi b (right_mem_Icc.2 hable)).1 h1
      · exact (hi b (right_mem_Icc.2 hable)).2 h1
    · exact h.notMem_crossings_top ⟨hx1.1.le.trans ((le_max_left _ _).trans hv.1.le), hv.2⟩
        (fun e => by have := le_max_left x.1 y.1; exact hv.1.not_ge (e.trans_le this))
        (fun e => by have := le_max_right x.1 y.1; linarith [hv.1])
  · refine exists_lt_notMem_closedBall hab hGi ?_ hCi (lt_min hx1.1 hy1.1) fun v hv => ?_
    · rintro (h1 | h1)
      · exact (hi a (left_mem_Icc.2 hable)).1 h1
      · exact (hi a (left_mem_Icc.2 hable)).2 h1
    · exact h.notMem_crossings_top ⟨hv.1, (hv.2.le.trans (min_le_left _ _)).trans hx1.2.le⟩
        (fun e => by have := min_le_left x.1 y.1; exact hv.2.not_ge (this.trans_eq e.symm))
        (fun e => by have := min_le_right x.1 y.1; exact hv.2.not_ge (this.trans_eq e.symm))
  · exact (ht.1.1 j u).2 (Or.inr (Or.inl (onArc_of_mem (uIcc_subset_Icc hx.2.1 hz.1 hu))))
  · exact h.notMem_crossings_middle
      ⟨(le_min hx.2.1.1 hz.1.1).trans hu.1.le, hu.2.le.trans (max_le hx.2.1.2 hz.1.2)⟩
      (hmm hu).1 (hmm hu).2
  · refine exists_gt_notMem_closedBall hab' hGj ?_ hCj (max_lt hx2.2 hz1.2) fun v hv => ?_
    · rintro (h1 | h1)
      · exact (hj b' (right_mem_Icc.2 hable')).1 h1
      · exact (hj b' (right_mem_Icc.2 hable')).2 h1
    · exact h.notMem_crossings_middle
        ⟨hx2.1.le.trans ((le_max_left _ _).trans hv.1.le), hv.2⟩
        (fun e => by have := le_max_left x.2 z.1; exact hv.1.not_ge (e.trans_le this))
        (fun e => by have := le_max_right x.2 z.1; exact hv.1.not_ge (e.trans_le this))
  · refine exists_lt_notMem_closedBall hab' hGj ?_ hCj (lt_min hx2.1 hz1.1) fun v hv => ?_
    · rintro (h1 | h1)
      · exact (hj a' (left_mem_Icc.2 hable')).1 h1
      · exact (hj a' (left_mem_Icc.2 hable')).2 h1
    · exact h.notMem_crossings_middle
        ⟨hv.1, (hv.2.le.trans (min_le_left _ _)).trans hx2.2.le⟩
        (fun e => by have := min_le_left x.2 z.1; exact hv.2.not_ge (this.trans_eq e.symm))
        (fun e => by have := min_le_right x.2 z.1; exact hv.2.not_ge (this.trans_eq e.symm))
  · exact (ht.1.1 k u).2 (Or.inr (Or.inr (onArc_of_mem (uIcc_subset_Icc hy.2.1 hz.2.1 hu))))
  · exact h.notMem_crossings_bottom
      ⟨(le_min hy.2.1.1 hz.2.1.1).trans hu.1.le, hu.2.le.trans (max_le hy.2.1.2 hz.2.1.2)⟩
      (hmm hu).1 (hmm hu).2
  · refine exists_gt_notMem_closedBall hab'' hGk ?_ hCk (max_lt hy2.2 hz2.2) fun v hv => ?_
    · rintro (h1 | h1)
      · exact (hk b'' (right_mem_Icc.2 hable'')).1 h1
      · exact (hk b'' (right_mem_Icc.2 hable'')).2 h1
    · exact h.notMem_crossings_bottom
        ⟨hy2.1.le.trans ((le_max_left _ _).trans hv.1.le), hv.2⟩
        (fun e => by have := le_max_left y.2 z.2; exact hv.1.not_ge (e.trans_le this))
        (fun e => by have := le_max_right y.2 z.2; exact hv.1.not_ge (e.trans_le this))
  · refine exists_lt_notMem_closedBall hab'' hGk ?_ hCk (lt_min hy2.1 hz2.1) fun v hv => ?_
    · rintro (h1 | h1)
      · exact (hk a'' (left_mem_Icc.2 hable'')).1 h1
      · exact (hk a'' (left_mem_Icc.2 hable'')).2 h1
    · exact h.notMem_crossings_bottom
        ⟨hv.1, (hv.2.le.trans (min_le_left _ _)).trans hy2.2.le⟩
        (fun e => by have := min_le_left y.2 z.2; linarith [hv.2])
        (fun e => by have := min_le_right y.2 z.2; exact hv.2.not_ge (this.trans_eq e.symm))

/-- **The three corners of the triangle of a third move turn the same way.**  Go around the
triangle of the first diagram of a third move: along the top arc from its crossing with the
middle arc to its crossing with the bottom arc, along the bottom arc to the third crossing and
along the middle arc back.  This closed curve turns the same way at its three corners.  In terms
of the orders of the crossings along the three arcs and of the senses of the crossings: the
statement `(x.1 < y.1 ↔ x.2 < z.1) ↔ 0 < planeDet ..` at the crossing of the top and the middle
arc, and the two corresponding statements at the other two crossings, hold together or fail
together. -/
theorem turns (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') :
    (((x.1 < y.1 ↔ x.2 < z.1) ↔ 0 < planeDet (deriv (D i) x.1) (deriv (D j) x.2)) ↔
        ((x.1 < y.1 ↔ y.2 < z.2) ↔ 0 < planeDet (deriv (D i) y.1) (deriv (D k) y.2))) ∧
      (((x.1 < y.1 ↔ y.2 < z.2) ↔ 0 < planeDet (deriv (D i) y.1) (deriv (D k) y.2)) ↔
        ((x.2 < z.1 ↔ y.2 < z.2) ↔ 0 < planeDet (deriv (D j) z.1) (deriv (D k) z.2))) := by
  obtain ⟨P, o, comp, par, hm⟩ := PD.exists_presents D
  obtain ⟨U₁, U₂, W, ⟨hU₁, hU₁o, hV₁⟩, ⟨hU₂, hU₂o, hV₂⟩, ⟨hW, hWo, hU₃⟩, hcases⟩ :=
    h.exists_corners hm
  have hx := h.2.1.mem_top_middle.2.2
  have hy := h.2.1.mem_top_bottom.2.2
  have hz := h.2.1.mem_middle_bottom.2.2
  have hny := h.not_sameParam_top_bottom
  have hX' := (hm.eq_rot_iff hU₁ hW hx h.not_sameParam_top_middle).2
  have hY' := (hm.eq_rot_iff hU₂ hV₁ hy.symm fun hs => hny hs.symm).2
  have hZ' := (hm.eq_rot_iff hU₃ hV₂ hz h.not_sameParam_middle_bottom).2
  -- the corners in terms of the orders and the senses
  have hA : W = P.rot U₁ ↔
      ((x.1 < y.1 ↔ x.2 < z.1) ↔ 0 < planeDet (deriv (D i) x.1) (deriv (D j) x.2)) := by
    rw [hX', hU₁o, hWo, decide_eq_decide]
  have hdy := D.planeDet_deriv_ne_zero hy hny
  have hB : P.edge U₁ = P.rot U₂ ↔
      ((x.1 < y.1 ↔ y.2 < z.2) ↔ 0 < planeDet (deriv (D i) y.1) (deriv (D k) y.2)) := by
    rw [hY', hU₂o, o.out_edge, hU₁o, planeDet_swap, ← decide_not, decide_eq_decide]
    have hsw : 0 < -planeDet (deriv (D i) y.1) (deriv (D k) y.2) ↔
        ¬ 0 < planeDet (deriv (D i) y.1) (deriv (D k) y.2) := by
      constructor
      · intro h1 h2
        exact h1.not_ge (neg_nonpos.2 h2.le)
      · intro h1
        have := lt_of_le_of_ne (not_lt.1 h1) hdy
        linarith
    rw [hsw]
    have taut : ∀ p q r : Prop, ((q ↔ ¬ p) ↔ ¬ r) ↔ ((p ↔ q) ↔ r) := by
      intro p q r
      by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp [hp, hq, hr]
    exact taut _ _ _
  have hC : P.edge U₂ = P.rot (P.edge W) ↔
      ((x.2 < z.1 ↔ y.2 < z.2) ↔ 0 < planeDet (deriv (D j) z.1) (deriv (D k) z.2)) := by
    rw [hZ', o.out_edge, o.out_edge, hWo, hU₂o, ← decide_not, ← decide_not, decide_eq_decide]
    have taut : ∀ p q r : Prop, ((¬ p ↔ ¬ q) ↔ r) ↔ ((p ↔ q) ↔ r) := by
      intro p q r
      by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp [hp, hq, hr]
    exact taut _ _ _
  -- two darts do not follow each other counterclockwise both ways
  have hasymm : ∀ {d e : P.Dart}, d = P.rot e → e ≠ P.rot d := by
    intro d e h1 h2
    have key : ∀ q : ZMod 4, q ≠ q + 1 + 1 := by decide
    exact key d.2 (congrArg Prod.snd (h1.trans (congrArg P.rot h2)))
  rcases hcases with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
  · exact ⟨hA.symm.trans ((iff_of_true e1 e2).trans hB),
      hB.symm.trans ((iff_of_true e2 e3).trans hC)⟩
  · exact ⟨hA.symm.trans ((iff_of_false (hasymm e1) (hasymm e2)).trans hB),
      hB.symm.trans ((iff_of_false (hasymm e2) (hasymm e3)).trans hC)⟩

end SlidesTriangle

end PlaneDiagram

end Diagram
