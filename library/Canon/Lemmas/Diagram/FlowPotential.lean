/-
Potentials of flows on the code of a plane diagram, and the two crossings of two arcs that cross
twice in a disc.
-/
import Canon.Lemmas.Diagram.PresentsErase
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.Diagram.Raw.FlowDisc

/-!
# Flow potentials on the code of a plane diagram

A flow on the darts of a code drawn in the plane is the coboundary of a function on the faces: the
winding sum of the flow about the points of the faces.  When the arcs that carry the flow lie in a
closed disc, the winding sum vanishes outside the disc, so the potential vanishes on every arc
that leaves the disc.  Applied to the flow that runs once around two arcs which join two crossings
inside a disc, this shows that the two arcs bound a face with two sides, and hence that they cross
with opposite signs at their two crossings.  The Jordan curve theorem is not used.

## Main results

* `Diagram.PD.IsMarking.exists_flowPotential`: a flow on the code of a plane diagram has an
  integer potential, which vanishes at the darts of the arcs that leave a disc containing the
  flow.
* `Diagram.PD.IsMarking.corner_of_sides`: two arcs of the code that join two crossings inside a
  disc, which the second strand leaves beyond both crossings, follow each other in the same sense
  at both crossings.
* `Diagram.PlaneDiagram.planeDet_pos_iff_neg_of_bigon`: two arcs of a plane diagram that cross
  twice in a disc, in this way, cross in opposite senses at the two crossings.
-/

open Set ComplexCurve Filter

open scoped Topology

namespace Diagram

namespace PD

variable {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ}

/-- **A flow on the code of a plane diagram has a potential on the faces, which vanishes away
from the flow.**  Let `z` be a flow on the darts of a code placed on a plane diagram, and suppose
that the arcs that carry the flow lie in a closed disc.  Then there is an integer function `g` on
the darts which jumps by `z d` across the arc of `d`, takes the same value at the two darts of a
corner of a face, and vanishes at both darts of every arc that leaves the disc. -/
theorem IsMarking.exists_flowPotential (h : P.IsMarking o D comp par) (z : P.Dart → ℤ)
    (hz : ∀ d, z (P.edge d) = -z d) (hc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0)
    (c : EuclideanSpace ℝ (Fin 2)) (R : ℝ)
    (hsupp : ∀ d, o.out d = true → z d ≠ 0 → ∀ u, par d ≤ u →
      (∀ θ ∈ Ioo (par d) u, D (comp d) θ ∉ D.crossings) → D (comp d) u ∈ Metric.closedBall c R) :
    ∃ g : P.Dart → ℤ, (∀ d, g (P.edge d) - g d = z d) ∧ (∀ e, g (P.rot e) = g (P.edge e)) ∧
      ∀ d θ, 0 < θ → (∀ θ' ∈ Ioc 0 θ, D (comp d) (par d + o.sgn d * θ') ∉ D.crossings) →
        D (comp d) (par d + o.sgn d * θ) ∉ Metric.closedBall c R → g d = 0 ∧ g (P.edge d) = 0 :=
  h.toRaw.exists_flowPotential z hz hc c R hsupp

/-- Let `g` be a function on the darts of a code that takes the same value at the two darts of
every corner of a face and jumps by one across the arc from the dart `U`.  Let the arc from the
dart `S` run back from the crossing where the first arc ends to the crossing of `U`, and let `g`
vanish at the darts of the arcs that continue the second strand beyond the two crossings.  Then
the second arc follows the first one counterclockwise at both crossings, or clockwise at both. -/
theorem corner_of_potential (P : PD) {U S : P.Dart} {g : P.Dart → ℤ}
    (hK : ∀ e, g (P.rot e) = g (P.edge e)) (hJ : g (P.edge U) - g U = 1)
    (hX : P.edge S = P.rot U ∨ U = P.rot (P.edge S))
    (hY : P.edge U = P.rot S ∨ S = P.rot (P.edge U))
    (h1 : g (P.opp (P.edge S)) = 0) (h2 : g (P.edge (P.opp (P.edge S))) = 0)
    (h3 : g (P.opp S) = 0) (h4 : g (P.edge (P.opp S)) = 0) :
    (P.edge S = P.rot U ∧ P.edge U = P.rot S) ∨ (U = P.rot (P.edge S) ∧ S = P.rot (P.edge U)) := by
  have key3 : ∀ i : ZMod 4, i + 1 + 2 + 1 = i := by decide
  have key2 : ∀ i : ZMod 4, i + 1 + 1 = i + 2 := by decide
  have hrot3 : ∀ d : P.Dart, P.rot (P.opp (P.rot d)) = d := fun d => Prod.ext rfl (key3 d.2)
  have hrot2 : ∀ d : P.Dart, P.rot (P.rot d) = P.opp d := fun d => Prod.ext rfl (key2 d.2)
  rcases hX with hX | hX <;> rcases hY with hY | hY
  · exact Or.inl ⟨hX, hY⟩
  · -- `g U = 0` and `g (edge U) = 0`
    exfalso
    have e1 : P.rot (P.opp (P.edge S)) = U := by rw [hX, hrot3]
    have e2 : P.rot (P.opp S) = P.edge U := by
      conv_lhs => rw [hY]
      rw [hrot3]
    have e3 := hK (P.opp (P.edge S))
    have e4 := hK (P.opp S)
    rw [e1, h2] at e3
    rw [e2, h4] at e4
    omega
  · exfalso
    have e1 : P.rot U = P.opp (P.edge S) := by
      conv_lhs => rw [hX]
      rw [hrot2]
    have e2 : P.rot (P.edge U) = P.opp S := by
      conv_lhs => rw [hY]
      rw [hrot2]
    have e3 := hK U
    have e4 := hK (P.edge U)
    rw [e1, h1] at e3
    rw [e2, h3, P.edge_edge] at e4
    omega
  · exact Or.inr ⟨hX, hY⟩

/-- At a crossing, the darts equal to a given one are counted once. -/
theorem sum_ite_dart_eq (P : PD) (x : P.Dart) (c : P.Crossing) :
    ∑ i : ZMod 4, (if (c, i) = x then (1 : ℤ) else 0) = if c = x.1 then 1 else 0 := by
  obtain ⟨c', j⟩ := x
  by_cases hcc : c = c'
  · subst hcc
    simp [Prod.ext_iff]
  · simp [Prod.ext_iff, hcc]

/-- **The two corners of a side of a face lie on the same side of it.**  Let two arcs of the code
of a plane diagram, from the dart `U` and from the dart `S`, join two different crossings in
opposite directions, so that they form a closed curve, and let them lie in a closed disc which the
arcs that continue the second strand beyond the two crossings leave.  Then at both crossings the
second arc follows the first one counterclockwise, or at both crossings clockwise: the two arcs
bound a face with two sides. -/
theorem IsMarking.corner_of_sides (h : P.IsMarking o D comp par) {U S : P.Dart}
    (hX : P.edge S = P.rot U ∨ U = P.rot (P.edge S))
    (hY : P.edge U = P.rot S ∨ S = P.rot (P.edge U)) (hne : U.1 ≠ S.1)
    {c : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    (hsupp : ∀ d, (d = U ∨ d = P.edge U ∨ d = S ∨ d = P.edge S) → o.out d = true → ∀ u,
      par d ≤ u → (∀ θ ∈ Ioo (par d) u, D (comp d) θ ∉ D.crossings) →
        D (comp d) u ∈ Metric.closedBall c R)
    (hexit : ∀ e, (e = P.opp S ∨ e = P.opp (P.edge S)) → ∃ θ, 0 < θ ∧
      (∀ θ' ∈ Ioc 0 θ, D (comp e) (par e + o.sgn e * θ') ∉ D.crossings) ∧
        D (comp e) (par e + o.sgn e * θ) ∉ Metric.closedBall c R) :
    (P.edge S = P.rot U ∧ P.edge U = P.rot S) ∨ (U = P.rot (P.edge S) ∧ S = P.rot (P.edge U)) := by
  classical
  -- the flow that runs once around the two arcs
  set z : P.Dart → ℤ := fun d => (if d = U then 1 else 0) - (if d = P.edge U then 1 else 0) +
    (if d = S then 1 else 0) - (if d = P.edge S then 1 else 0) with hzdef
  have hedge : ∀ x d : P.Dart, P.edge d = x ↔ d = P.edge x := fun x d =>
    ⟨fun e => by rw [← e, P.edge_edge], fun e => by rw [e, P.edge_edge]⟩
  have hz : ∀ d, z (P.edge d) = -z d := by
    intro d
    simp only [hzdef, hedge, P.edge_edge]
    ring
  -- the crossings of the four darts
  have hrot1 : ∀ d : P.Dart, (P.rot d).1 = d.1 := fun d => rfl
  have hSU : (P.edge S).1 = U.1 := by
    rcases hX with e | e
    · rw [e]
      rfl
    · rw [e]
      rfl
  have hUS : (P.edge U).1 = S.1 := by
    rcases hY with e | e
    · rw [e]
      rfl
    · rw [e]
      rfl
  have hc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0 := by
    intro c
    simp only [hzdef, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_ite_dart_eq, hSU, hUS]
    ring
  have hUne : U ≠ P.edge S := by
    intro e
    rcases hX with e' | e'
    · have h2 : U.2 = U.2 + 1 := by
        have := congrArg Prod.snd (e.trans e')
        exact this
      have key : ∀ i : ZMod 4, i ≠ i + 1 := by decide
      exact key _ h2
    · have h2 : (P.edge S).2 + 1 = (P.edge S).2 := by
        have := congrArg Prod.snd (e'.symm.trans e)
        exact this
      have key : ∀ i : ZMod 4, i + 1 ≠ i := by decide
      exact key _ h2
  have hzU : z U = 1 := by
    have h1 : U ≠ P.edge U := fun e => P.edge_ne U e.symm
    have h2 : U ≠ S := fun e => hne (congrArg Prod.fst e)
    simp only [hzdef, if_neg h1, if_neg h2, if_neg hUne]
    simp
  have hsupp' : ∀ d, o.out d = true → z d ≠ 0 → ∀ u, par d ≤ u →
      (∀ θ ∈ Ioo (par d) u, D (comp d) θ ∉ D.crossings) →
        D (comp d) u ∈ Metric.closedBall c R := by
    intro d hd hzd
    refine hsupp d ?_ hd
    by_contra hcon
    simp only [not_or] at hcon
    refine hzd ?_
    simp only [hzdef, if_neg hcon.1, if_neg hcon.2.1, if_neg hcon.2.2.1, if_neg hcon.2.2.2]
    simp
  obtain ⟨g, hJ, hK, h0⟩ := h.exists_flowPotential z hz hc c R hsupp'
  obtain ⟨θ₁, hθ₁, hfree₁, hout₁⟩ := hexit (P.opp S) (Or.inl rfl)
  obtain ⟨θ₂, hθ₂, hfree₂, hout₂⟩ := hexit (P.opp (P.edge S)) (Or.inr rfl)
  obtain ⟨h3, h4⟩ := h0 _ θ₁ hθ₁ hfree₁ hout₁
  obtain ⟨h1, h2⟩ := h0 _ θ₂ hθ₂ hfree₂ hout₂
  exact P.corner_of_potential hK (by rw [hJ U, hzU]) hX hY h1 h2 h3 h4

end PD

namespace PlaneDiagram

variable {k : ℕ}

/-- **Two arcs that cross twice in a disc cross with opposite signs.**  In a plane diagram `D`
let the arc of the curve `i` from `p.1` to `q.1` and the arc of the curve `j` between `p.2` and
`q.2` join two different crossings without meeting a crossing in between, let both arcs lie in a
closed disc, and let the curve `j` leave the disc beyond the two crossings, on either side, before
it meets another crossing.  Then the tangent of `j` points to the left of the tangent of `i` at
one of the two crossings and to the right at the other. -/
theorem planeDet_pos_iff_neg_of_bigon {D : PlaneDiagram k} {c : EuclideanSpace ℝ (Fin 2)} {R : ℝ}
    {i j : Fin k} {p q : ℝ × ℝ} (hp : D i p.1 = D j p.2) (hq : D i q.1 = D j q.2)
    (hnp : ¬ SameParam i j p.1 p.2) (hnq : ¬ SameParam i j q.1 q.2) (hpq : D i p.1 ≠ D i q.1)
    (hlt : p.1 < q.1) (hup : ∀ u ∈ Icc p.1 q.1, D i u ∈ Metric.closedBall c R)
    (hupfree : ∀ u ∈ Ioo p.1 q.1, D i u ∉ D.crossings)
    (hlow : ∀ u ∈ uIcc p.2 q.2, D j u ∈ Metric.closedBall c R)
    (hlowfree : ∀ u ∈ Ioo (min p.2 q.2) (max p.2 q.2), D j u ∉ D.crossings)
    (hβ : ∃ u, max p.2 q.2 < u ∧ D j u ∉ Metric.closedBall c R ∧
      ∀ v ∈ Ioc (max p.2 q.2) u, D j v ∉ D.crossings)
    (hα : ∃ u, u < min p.2 q.2 ∧ D j u ∉ Metric.closedBall c R ∧
      ∀ v ∈ Ico u (min p.2 q.2), D j v ∉ D.crossings) :
    0 < planeDet (deriv (D i) p.1) (deriv (D j) p.2) ↔
      planeDet (deriv (D i) q.1) (deriv (D j) q.2) < 0 := by
  obtain ⟨P, o, comp, par, hm⟩ := PD.exists_presents D
  have hXp : D i p.1 ∈ D.crossings := D.mem_crossings hp hnp
  have hXq : D i q.1 ∈ D.crossings := D.mem_crossings hq hnq
  have hXp' : D j p.2 ∈ D.crossings := hp ▸ hXp
  have hXq' : D j q.2 ∈ D.crossings := hq ▸ hXq
  have hne2 : p.2 ≠ q.2 := fun e => hpq (by rw [hp, hq, e])
  have hdp := D.planeDet_deriv_ne_zero hp hnp
  have hdq := D.planeDet_deriv_ne_zero hq hnq
  -- the darts of the two arcs
  obtain ⟨U, hU, hUo⟩ := hm.exists_dart hXp true
  obtain ⟨V, hV, hVo⟩ := hm.exists_dart hXq false
  obtain ⟨Sp, hSp, hSpo⟩ := hm.exists_dart hXp' (decide (p.2 < q.2))
  obtain ⟨S, hS, hSo⟩ := hm.exists_dart hXq' (!decide (p.2 < q.2))
  have hUV : P.edge U = V := hm.edge_eq_of_forall_notMem hUo hU hV hVo hlt hupfree
  have hSSp : P.edge S = Sp := by
    rcases lt_or_gt_of_ne hne2 with h2 | h2
    · have hfree : ∀ t ∈ Ioo p.2 q.2, D j t ∉ D.crossings := by
        intro t ht
        exact hlowfree t (by rwa [min_eq_left h2.le, max_eq_right h2.le])
      have e := hm.edge_eq_of_forall_notMem (by rw [hSpo]; simpa using h2) hSp hS
        (by rw [hSo]; simpa using h2) h2 hfree
      rw [← e, P.edge_edge]
    · have hfree : ∀ t ∈ Ioo q.2 p.2, D j t ∉ D.crossings := by
        intro t ht
        exact hlowfree t (by rwa [min_eq_right h2.le, max_eq_left h2.le])
      exact hm.edge_eq_of_forall_notMem (by rw [hSo]; simpa using h2.le) hS hSp
        (by rw [hSpo]; simpa using h2.le) h2 hfree
  -- the corners
  have hptU : D (comp U) (par U) = D (comp Sp) (par Sp) := by
    rw [D.apply_eq_of_sameParam hU, D.apply_eq_of_sameParam hSp]
    exact hp
  have hnU : ¬ SameParam (comp U) (comp Sp) (par U) (par Sp) := fun hs =>
    hnp ((hU.symm.trans hs).trans hSp)
  have hptS : D (comp S) (par S) = D (comp V) (par V) := by
    rw [D.apply_eq_of_sameParam hS, D.apply_eq_of_sameParam hV]
    exact hq.symm
  have hnS : ¬ SameParam (comp S) (comp V) (par S) (par V) := fun hs =>
    hnq ((hV.symm.trans hs.symm).trans hS)
  have hX : P.edge S = P.rot U ∨ U = P.rot (P.edge S) := by
    rw [hSSp]
    exact hm.eq_rot_or_eq_rot hptU hnU
  have hY : P.edge U = P.rot S ∨ S = P.rot (P.edge U) := by
    rw [hUV]
    exact hm.eq_rot_or_eq_rot hptS hnS
  have hne : U.1 ≠ S.1 := by
    intro e
    refine hpq ?_
    have h1 : D (comp U) (par U) = D (comp S) (par S) := by
      rw [hm.apply_dart_eq U, hm.apply_dart_eq S, e]
    rw [D.apply_eq_of_sameParam hU, D.apply_eq_of_sameParam hS] at h1
    rw [h1, hq]
  -- an arc between two crossings in the disc
  have key : ∀ (d : P.Dart) (l : Fin k) (s t : ℝ), SameParam (comp d) l (par d) s → s < t →
      D l t ∈ D.crossings → (∀ u ∈ Icc s t, D l u ∈ Metric.closedBall c R) → ∀ u, par d ≤ u →
      (∀ θ ∈ Ioo (par d) u, D (comp d) θ ∉ D.crossings) →
        D (comp d) u ∈ Metric.closedBall c R := by
    intro d l s t hd hst hcr hball u hu hfree
    have hle : u ≤ par d + (t - s) := by
      by_contra hcon
      rw [not_le] at hcon
      refine hfree (par d + (t - s)) ⟨by linarith, hcon⟩ ?_
      have hs' : SameParam (comp d) l (par d + (t - s)) t := by
        obtain ⟨e, m, hm'⟩ := hd
        exact ⟨e, m, by linarith⟩
      rw [D.apply_eq_of_sameParam hs']
      exact hcr
    have hs' : SameParam (comp d) l u (u - (par d - s)) := by
      obtain ⟨e, m, hm'⟩ := hd
      exact ⟨e, m, by linarith⟩
    rw [D.apply_eq_of_sameParam hs']
    exact hball _ ⟨by linarith, by linarith⟩
  have hsupp : ∀ d, (d = U ∨ d = P.edge U ∨ d = S ∨ d = P.edge S) → o.out d = true → ∀ u,
      par d ≤ u → (∀ θ ∈ Ioo (par d) u, D (comp d) θ ∉ D.crossings) →
        D (comp d) u ∈ Metric.closedBall c R := by
    rintro d (rfl | rfl | rfl | rfl) hd
    · exact key _ i p.1 q.1 hU hlt hXq hup
    · rw [hUV, hVo] at hd
      exact absurd hd (by simp)
    · rw [hSo] at hd
      have h2 : q.2 < p.2 := lt_of_le_of_ne (by simpa using hd) (Ne.symm hne2)
      refine key _ j q.2 p.2 hS h2 hXp' fun u hu => hlow u ?_
      rw [uIcc_of_ge h2.le]
      exact hu
    · rw [hSSp, hSpo] at hd
      have h2 : p.2 < q.2 := by simpa using hd
      rw [hSSp]
      refine key _ j p.2 q.2 hSp h2 hXq' fun u hu => hlow u ?_
      rw [uIcc_of_le h2.le]
      exact hu
  -- the arcs that leave the disc
  have fwd : ∀ (e : P.Dart) (s : ℝ), SameParam (comp e) j (par e) s → o.out e = true →
      (∃ u, s < u ∧ D j u ∉ Metric.closedBall c R ∧ ∀ v ∈ Ioc s u, D j v ∉ D.crossings) →
      ∃ θ, 0 < θ ∧ (∀ θ' ∈ Ioc 0 θ, D (comp e) (par e + o.sgn e * θ') ∉ D.crossings) ∧
        D (comp e) (par e + o.sgn e * θ) ∉ Metric.closedBall c R := by
    rintro e s hes heo ⟨u, hsu, hout, hfree⟩
    have hsame : ∀ θ : ℝ, SameParam (comp e) j (par e + o.sgn e * θ) (s + θ) := by
      intro θ
      obtain ⟨e', m, hm'⟩ := hes
      exact ⟨e', m, by rw [o.sgn_of_out heo]; linarith⟩
    refine ⟨u - s, by linarith, fun θ' hθ' => ?_, ?_⟩
    · rw [D.apply_eq_of_sameParam (hsame θ')]
      exact hfree _ ⟨by linarith [hθ'.1], by linarith [hθ'.2]⟩
    · rw [D.apply_eq_of_sameParam (hsame (u - s))]
      rwa [add_sub_cancel]
  have bwd : ∀ (e : P.Dart) (s : ℝ), SameParam (comp e) j (par e) s → o.out e = false →
      (∃ u, u < s ∧ D j u ∉ Metric.closedBall c R ∧ ∀ v ∈ Ico u s, D j v ∉ D.crossings) →
      ∃ θ, 0 < θ ∧ (∀ θ' ∈ Ioc 0 θ, D (comp e) (par e + o.sgn e * θ') ∉ D.crossings) ∧
        D (comp e) (par e + o.sgn e * θ) ∉ Metric.closedBall c R := by
    rintro e s hes heo ⟨u, hsu, hout, hfree⟩
    have hsame : ∀ θ : ℝ, SameParam (comp e) j (par e + o.sgn e * θ) (s - θ) := by
      intro θ
      obtain ⟨e', m, hm'⟩ := hes
      exact ⟨e', m, by rw [o.sgn_of_not_out (by simp [heo])]; linarith⟩
    refine ⟨s - u, by linarith, fun θ' hθ' => ?_, ?_⟩
    · rw [D.apply_eq_of_sameParam (hsame θ')]
      exact hfree _ ⟨by linarith [hθ'.2], by linarith [hθ'.1]⟩
    · rw [D.apply_eq_of_sameParam (hsame (s - u))]
      rwa [sub_sub_cancel]
  have hoppS : SameParam (comp (P.opp S)) j (par (P.opp S)) q.2 := by
    rw [hm.comp_opp, hm.par_opp]
    exact hS
  have hoppSp : SameParam (comp (P.opp Sp)) j (par (P.opp Sp)) p.2 := by
    rw [hm.comp_opp, hm.par_opp]
    exact hSp
  have hexit : ∀ e, (e = P.opp S ∨ e = P.opp (P.edge S)) → ∃ θ, 0 < θ ∧
      (∀ θ' ∈ Ioc 0 θ, D (comp e) (par e + o.sgn e * θ') ∉ D.crossings) ∧
        D (comp e) (par e + o.sgn e * θ) ∉ Metric.closedBall c R := by
    rcases lt_or_gt_of_ne hne2 with h2 | h2
    · rw [max_eq_right h2.le] at hβ
      rw [min_eq_left h2.le] at hα
      rintro e (rfl | rfl)
      · exact fwd _ q.2 hoppS (by rw [o.out_opp, hSo]; simpa using h2) hβ
      · rw [hSSp]
        exact bwd _ p.2 hoppSp (by rw [o.out_opp, hSpo]; simpa using h2) hα
    · rw [max_eq_left h2.le] at hβ
      rw [min_eq_right h2.le] at hα
      rintro e (rfl | rfl)
      · exact bwd _ q.2 hoppS (by rw [o.out_opp, hSo]; simpa using h2.le) hα
      · rw [hSSp]
        exact fwd _ p.2 hoppSp (by rw [o.out_opp, hSpo]; simpa using h2.le) hβ
  -- the two corners lie on the same side
  have hcorner := hm.corner_of_sides hX hY hne hsupp hexit
  rw [hSSp, hUV] at hcorner
  have hdU := D.deriv_eq_of_sameParam hU
  have hdV := D.deriv_eq_of_sameParam hV
  have hdS := D.deriv_eq_of_sameParam hS
  have hdSp := D.deriv_eq_of_sameParam hSp
  rcases hcorner with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have h1 := hm.out_eq_rot_iff U
    rw [← e1, hUo, hSpo, hdU, hdSp] at h1
    have h2 := hm.out_eq_rot_iff S
    rw [← e2, hSo, hVo, hdS, hdV, planeDet_swap] at h2
    constructor
    · intro hpos
      have hb : decide (p.2 < q.2) = true := (h1.2 hpos).symm
      have := h2.1 (by rw [hb]; rfl)
      linarith
    · intro hneg
      have hb : (!decide (p.2 < q.2)) = false := h2.2 (by linarith)
      exact h1.1 (by
        cases hd : decide (p.2 < q.2)
        · rw [hd] at hb
          exact absurd hb (by simp)
        · rfl)
  · have h1 := hm.out_eq_rot_iff Sp
    rw [← e1, hUo, hSpo, hdU, hdSp, planeDet_swap] at h1
    have h2 := hm.out_eq_rot_iff V
    rw [← e2, hSo, hVo, hdS, hdV] at h2
    constructor
    · intro hpos
      have hb : ¬ decide (p.2 < q.2) = true := fun hb => by
        have := h1.1 hb
        linarith
      have hnot : ¬ 0 < planeDet (deriv (D i) q.1) (deriv (D j) q.2) := fun hq' => by
        have := h2.2 hq'
        cases hd : decide (p.2 < q.2)
        · rw [hd] at this
          exact absurd this (by simp)
        · exact hb hd
      exact lt_of_le_of_ne (not_lt.1 hnot) hdq
    · intro hneg
      have hb : ¬ decide (p.2 < q.2) = true := fun hb => by
        have := h2.1 (by rw [hb]; rfl)
        linarith
      have hnot : ¬ planeDet (deriv (D i) p.1) (deriv (D j) p.2) < 0 := fun hp' => by
        exact hb (h1.2 (by linarith))
      exact lt_of_le_of_ne (not_lt.1 hnot) (Ne.symm hdp)

end PlaneDiagram

end Diagram
