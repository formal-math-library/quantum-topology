/-
The marked diagram of a plane diagram.
-/
import Canon.Lemmas.Diagram.MarkedWitness
import Canon.Lemmas.Diagram.MoveCrossings

/-!
# The marked diagram of a plane diagram

A plane diagram becomes a marked diagram in the plane when at every crossing one of the two
corners is marked that are swept when turning counterclockwise from the upper branch to the lower
one.  This file defines the marked diagram of a plane diagram and reads its marks: at a crossing
the half-branches which bound the marked corner tell which branch is the overcrossing.

* `Diagram.MarkedDiagram.ofPlane`: the marked diagram of a plane diagram.
* `Diagram.MarkedDiagram.planeDet_aheadSign_ofPlane_pos_iff`: turning counterclockwise from the
  half-branch of one branch which bounds the marked corner to that of the other through less
  than a half-turn happens exactly if the first branch is the overcrossing.
* `Diagram.MarkedDiagram.deriv_discChart_ofPlane`: the velocity of a curve in the affine chart of
  a round disc.
* `Diagram.MarkedDiagram.ofPlane_isAhead_iff_of_changedInDisc`: plane diagrams which differ only
  inside a round disc give marked diagrams with the same marks outside the disc.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace Diagram

namespace MarkedDiagram

variable {n : ℕ}

/-! ### The marked diagram of a plane diagram -/

/-- The marked diagram of the plane diagram `P`: the same curves, and at every crossing the
marked corner is bounded by the half-branch ahead of the crossing on the upper branch, and on
the lower branch by the half-branch which points to the left of the direction of the upper
branch.  So the marked corner is swept when turning counterclockwise from the upper branch to
the lower one. -/
def ofPlane (P : PlaneDiagram n) :
    MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) n :=
  ofCurves P.toFun P.contDiff' P.periodic' P.deriv_ne_zero' P.transversal' P.no_triple'
    (fun k u => P.IsOver k u ∨ ∃ i s, P i s = P k u ∧ ¬ SameParam i k s u ∧
      0 < planeDet (deriv (P i) s) (deriv (P k) u))
    (fun k u => by
      have hs : SameParam k k (u + 2 * Real.pi) u := ⟨rfl, 1, by push_cast; ring⟩
      rw [P.isOver_periodic, P.apply_eq_of_sameParam hs, P.deriv_eq_of_sameParam hs]
      refine or_congr_right (exists_congr fun i => exists_congr fun s =>
        and_congr_right fun _ => and_congr_left fun _ => not_congr ?_)
      exact ⟨fun h => h.trans hs, fun h => h.trans hs.symm⟩)
    (fun k u h => by
      rcases h with h | ⟨i, s, h, hne, -⟩
      · exact P.isOver_crossing h
      · exact ⟨i, s, h.symm, fun hs => hne hs.symm⟩)

/-- The curves of the marked diagram of a plane diagram are the curves of the plane diagram. -/
theorem ofPlane_apply (P : PlaneDiagram n) (i : Fin n) (t : ℝ) : ofPlane P i t = P i t := rfl

/-- The marks of the marked diagram of a plane diagram. -/
theorem ofPlane_isAhead_iff (P : PlaneDiagram n) (k : Fin n) (u : ℝ) :
    (ofPlane P).IsAhead k u ↔ P.IsOver k u ∨ ∃ i s, P i s = P k u ∧ ¬ SameParam i k s u ∧
      0 < planeDet (deriv (P i) s) (deriv (P k) u) := Iff.rfl

/-- On the upper branch of a crossing the half-branch ahead bounds the marked corner. -/
theorem ofPlane_isAhead_of_isOver {P : PlaneDiagram n} {k : Fin n} {u : ℝ} (h : P.IsOver k u) :
    (ofPlane P).IsAhead k u := Or.inl h

/-- On the lower branch of a crossing the half-branch ahead bounds the marked corner exactly if
the lower branch points to the left of the upper branch. -/
theorem ofPlane_isAhead_iff_of_not_isOver {P : PlaneDiagram n} {i k : Fin n} {s u : ℝ}
    (h : P i s = P k u) (hne : ¬ SameParam i k s u) (hk : ¬ P.IsOver k u) :
    (ofPlane P).IsAhead k u ↔ 0 < planeDet (deriv (P i) s) (deriv (P k) u) := by
  constructor
  · rintro (h' | ⟨i', s', h', hne', hpos⟩)
    · exact absurd h' hk
    · rcases P.sameParam_or_sameParam h (h'.trans h.symm) hne with h1 | h1
      · rwa [P.deriv_eq_of_sameParam h1] at hpos
      · exact absurd h1 hne'
  · exact fun hpos => Or.inr ⟨i, s, h, hne, hpos⟩

/-- At a crossing of a plane diagram, the half-branches which bound the marked corner: turning
counterclockwise from that of the branch `(i, s)` to that of the branch `(j, t)` through less
than a half-turn happens exactly if `(i, s)` is the overcrossing. -/
theorem planeDet_aheadSign_ofPlane_pos_iff {P : PlaneDiagram n} {i j : Fin n} {s t : ℝ}
    (h : P i s = P j t) (hne : ¬ SameParam i j s t) :
    0 < planeDet ((ofPlane P).aheadSign i s • deriv (P i) s)
      ((ofPlane P).aheadSign j t • deriv (P j) t) ↔ P.IsOver i s := by
  have hd := P.planeDet_deriv_ne_zero h hne
  have hne' : ¬ SameParam j i t s := fun hs => hne hs.symm
  have hx := P.isOver_xor h hne
  rw [planeDet_smul_smul]
  by_cases ho : P.IsOver i s
  · have hu : ¬ P.IsOver j t := hx.1 ho
    have h1 : (ofPlane P).aheadSign i s = 1 := if_pos (ofPlane_isAhead_of_isOver ho)
    have h2 := ofPlane_isAhead_iff_of_not_isOver h hne hu
    rw [h1, one_mul]
    refine iff_of_true ?_ ho
    by_cases hpos : 0 < planeDet (deriv (P i) s) (deriv (P j) t)
    · have h3 : (ofPlane P).aheadSign j t = 1 := if_pos (h2.2 hpos)
      rw [h3, one_mul]
      exact hpos
    · have h3 : (ofPlane P).aheadSign j t = -1 := if_neg fun hh => hpos (h2.1 hh)
      rw [h3]
      have := lt_of_le_of_ne (not_lt.1 hpos) hd
      linarith
  · have hu : P.IsOver j t := not_not.1 fun hh => ho (hx.2 hh)
    have h1 : (ofPlane P).aheadSign j t = 1 := if_pos (ofPlane_isAhead_of_isOver hu)
    have h2 := ofPlane_isAhead_iff_of_not_isOver h.symm hne' ho
    rw [planeDet_swap (deriv (P i) s)] at h2
    rw [h1, mul_one]
    refine iff_of_false ?_ ho
    by_cases hpos : 0 < -planeDet (deriv (P i) s) (deriv (P j) t)
    · have h3 : (ofPlane P).aheadSign i s = 1 := if_pos (h2.2 hpos)
      rw [h3, one_mul]
      linarith
    · have h3 : (ofPlane P).aheadSign i s = -1 := if_neg fun hh => hpos (h2.1 hh)
      rw [h3]
      have := lt_of_le_of_ne (not_lt.1 hpos) (neg_ne_zero.2 hd)
      linarith

/-! ### Round discs of the plane -/

/-- In the affine chart of a round disc, the velocity of a curve of a plane diagram is its
velocity divided by the radius. -/
theorem deriv_discChart_ofPlane (P : PlaneDiagram n) (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (hr : r ≠ 0) (i : Fin n) (s : ℝ) :
    deriv (fun u => discChart c r hr (ofPlane P i u)) s = r⁻¹ • deriv (P i) s := by
  have hd : DifferentiableAt ℝ (P i) s := (P.contDiff i).differentiable (by simp) s
  have h1 : HasDerivAt (fun u => r⁻¹ • (P i u - c)) (r⁻¹ • deriv (P i) s) s :=
    (hd.hasDerivAt.sub_const c).const_smul r⁻¹
  exact h1.deriv

/-! ### Diagrams that differ inside a round disc -/

section Changed

variable {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}

/-- If two plane diagrams differ only inside a round disc, and no crossing of the first lies on
the boundary circle, then the marks of their marked diagrams agree outside the open arcs. -/
theorem ofPlane_isAhead_iff_of_changedInDisc {C O : Fin n → ℝ → Prop}
    (h : PlaneDiagram.ChangedInDisc D D' c r C O)
    (hreg : ∀ p ∈ D.crossings, p ∈ Metric.closedBall c r → p ∈ Metric.ball c r) {k : Fin n}
    {u : ℝ} (hO : ¬ O k u) : (ofPlane D').IsAhead k u ↔ (ofPlane D).IsAhead k u := by
  have hk := h.1 k u hO
  have hball : D k u ∉ Metric.ball c r := fun hb => hO ((h.2.1.2 k u).1 hb)
  have key : ∀ i s, D i s = D k u → ¬ SameParam i k s u →
      D' i s = D i s ∧ deriv (D' i) s = deriv (D i) s ∧ deriv (D' k) u = deriv (D k) u := by
    intro i s e hne
    have hcr : D k u ∈ D.crossings := e ▸ D.mem_crossings e hne
    have hcl : D k u ∉ Metric.closedBall c r := fun hc => hball (hreg _ hcr hc)
    have hCk : ¬ C k u := fun hC => hcl ((h.2.1.1 k u).2 hC)
    have hCi : ¬ C i s := fun hC => hcl (e ▸ (h.2.1.1 i s).2 hC)
    have hOi : ¬ O i s := fun hO' => hCi (h.2.1.closed_of_open hO')
    exact ⟨(h.1 i s hOi).1, h.deriv_eq hCi, h.deriv_eq hCk⟩
  rw [ofPlane_isAhead_iff, ofPlane_isAhead_iff, hk.2, hk.1]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨i, s, e, hne, hpos⟩
    have hOi : ¬ O i s := fun hO' => hball (e ▸ (h.2.2.2 i s).2 hO')
    have e' : D i s = D k u := (h.1 i s hOi).1.symm.trans e
    obtain ⟨-, h2, h3⟩ := key i s e' hne
    exact ⟨i, s, e', hne, by rwa [h2, h3] at hpos⟩
  · rintro ⟨i, s, e, hne, hpos⟩
    obtain ⟨h1, h2, h3⟩ := key i s e hne
    exact ⟨i, s, h1.trans e, hne, by rwa [← h2, ← h3] at hpos⟩

end Changed

end MarkedDiagram

end Diagram
