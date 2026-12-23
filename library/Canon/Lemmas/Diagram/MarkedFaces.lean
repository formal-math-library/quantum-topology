/-
Stretches of arcs that border one region of the plane.
-/
import Canon.Lemmas.Diagram.MarkedReach
import Canon.Lemmas.Diagram.Raw.Bridge

/-!
# Stretches that border one region

Let two stretches of arcs of a marked code end at points that are no crossings, and let a
connected set off the curves contain the points just to the right of both ends.  Then every flow
has a face potential with the same value at the two darts.  A dart whose face boundary is not the
whole of the common value is told apart by the flow of that boundary, so the darts border one
face when their crossings lie in one piece.

## Main results

* `Diagram.PD.IsMarking.exists_potential_of_region`: the face potential of a flow.
* `Diagram.PD.sameCycle_of_forall_potential`: darts of one piece that no flow tells apart lie on
  one face.
-/

open Set Filter ComplexCurve

open scoped Topology

namespace Diagram

namespace PD

variable {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ}

/-- **A flow has a face potential that is constant on the stretches around a region.** -/
theorem IsMarking.exists_potential_of_region (h : P.IsMarking o D comp par) (z : P.Dart → ℤ)
    (hz : ∀ d, z (P.edge d) = -z d) (hc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0) :
    ∃ g : P.Dart → ℚ, (∀ d, g (P.rot (P.edge d)) = g d) ∧
      (∀ d, (z d : ℚ) = g d - g (P.edge d)) ∧
      ∀ {e e' : P.Dart} {i i' : Fin k} {a s a' s' : ℝ} {u u' : EuclideanSpace ℝ (Fin 2)}
        {S : Set (EuclideanSpace ℝ (Fin 2))}, P.Reaches o D comp par e i a s →
        P.Reaches o D comp par e' i' a' s' → D i s ∉ D.crossings → D i' s' ∉ D.crossings →
        planeDet (o.sgn e • deriv (D i) s) u < 0 →
        planeDet (o.sgn e' • deriv (D i') s') u' < 0 → IsPreconnected S →
        (∀ j t, D j t ∉ S) → (∀ᶠ ε : ℝ in 𝓝[>] 0, D i s + ε • u ∈ S) →
        (∀ᶠ ε : ℝ in 𝓝[>] 0, D i' s' + ε • u' ∈ S) → g e = g e' := by
  obtain ⟨A, hcurve, hvel, hcomp, hpar⟩ := h.toRaw.exists_complexDrawing
  obtain ⟨g, hg1, hg2, r, hrg, hr⟩ := A.exists_facePotential z hz hc
  refine ⟨g, hg1, hg2, ?_⟩
  have side : ∀ (e : P.Dart) (i : Fin k) (a s : ℝ) (u : EuclideanSpace ℝ (Fin 2)),
      P.Reaches o D comp par e i a s → D i s ∉ D.crossings →
      planeDet (o.sgn e • deriv (D i) s) u < 0 →
      A.HasSideValue z (planeToComplex (D i s)) (planeToComplex u) (r e) := by
    intro e i a s u he hs hu
    obtain ⟨hp, hne, ho, hfree⟩ := he
    obtain ⟨θ, hθ⟩ : ∃ θ, θ = |s - a| := ⟨_, rfl⟩
    have hsθ : o.sgn e * θ = s - a := by
      unfold Orientation.sgn
      cases hoe : o.out e
      · rw [hoe] at ho
        have : s ≤ a := le_of_not_gt fun hh => Bool.false_ne_true (ho.2 hh)
        rw [hθ, abs_of_nonpos (by linarith)]
        simp
      · rw [hθ, abs_of_pos (sub_pos.2 (ho.1 hoe))]
        simp
    have hsp : ∀ x : ℝ, SameParam (comp e) i (par e + x) (a + x) := fun x => hp.add_right x
    have hend : D i (a + o.sgn e * A.len e) ∈ D.crossings := by
      rw [← D.apply_eq_of_sameParam (hsp _)]
      unfold RawPD.ComplexDrawing.len Orientation.sgn
      cases hoe : o.out e
      · have hoe' : o.toRaw.out (P.edge e) = true := by
          show o.out (P.edge e) = true
          rw [o.out_edge, hoe]; rfl
        have hsame := A.sameParam_edge (P.edge e) hoe'
        rw [hcomp, hpar] at hsame
        have hsame' : SameParam (comp e) (comp (P.edge e)) (par e)
            (par (P.edge e) + A.step (P.edge e)) := by
          have := hsame
          rwa [show P.toRaw.edge (P.edge e) = e from P.edge_edge e] at this
        have := hsame'.add_right (-A.step (P.edge e))
        rw [add_neg_cancel_right] at this
        have hout : o.toRaw.out e = false := hoe
        rw [if_neg (ne_true_of_eq_false hout), if_neg Bool.false_ne_true]
        rw [show (-1 : ℝ) * A.step (P.toRaw.edge e) = -A.step (P.edge e) from neg_one_mul _,
          D.apply_eq_of_sameParam this]
        exact h.mem_crossings _
      · have hsame := A.sameParam_edge e hoe
        rw [hcomp, hpar] at hsame
        have hout : o.toRaw.out e = true := hoe
        rw [if_pos hout, if_pos rfl, one_mul, ← D.apply_eq_of_sameParam hsame]
        exact h.mem_crossings _
    have hlen : θ ∈ Ioo 0 (A.len e) := by
      refine ⟨hθ ▸ abs_pos.2 (sub_ne_zero.2 hne.symm), lt_of_not_ge fun hle => ?_⟩
      rcases hle.lt_or_eq with hlt | heq
      · refine hfree _ ?_ hend
        have hpos := A.len_pos e
        simp only [uIoo, mem_Ioo, min_lt_iff, lt_max_iff]
        unfold Orientation.sgn at hsθ ⊢
        cases hoe : o.out e <;> simp only [hoe, Bool.false_eq_true, if_false, if_true] at hsθ ⊢
        · exact ⟨Or.inr (by linarith), Or.inl (by linarith)⟩
        · exact ⟨Or.inl (by linarith), Or.inr (by linarith)⟩
      · rw [heq, hsθ, add_sub_cancel] at hend
        exact hs hend
    have hcur : A.curve (A.comp e) (A.par e + o.sgn e * θ) = planeToComplex (D i s) := by
      rw [hcurve, hcomp, hpar, hsθ, D.apply_eq_of_sameParam (hsp _), add_sub_cancel]
    have := hr e θ hlen (planeToComplex u) ?_
    · rw [← hcur]
      exact this
    · show cross ((o.sgn e : ℂ) * A.velocity (A.comp e) (A.par e + o.sgn e * θ)) _ < 0
      rw [hvel, hcomp, hpar, hsθ, D.deriv_eq_of_sameParam (hsp _), add_sub_cancel,
        ← Complex.real_smul, ← map_smul, cross_planeToComplex]
      exact hu
  intro e e' i i' a s a' s' u u' S he he' hs hs' hu hu' hS hoff hεS hεS'
  have h₁ := side e i a s u he hs hu
  have h₂ := side e' i' a' s' u' he' hs' hu'
  obtain ⟨ε, ⟨-, hε⟩, hεmem⟩ := (h₁.and hεS).exists
  obtain ⟨ε', ⟨-, hε'⟩, hεmem'⟩ := (h₂.and hεS').exists
  have hsub : planeToComplex '' S ⊆ A.supportᶜ := by
    rintro _ ⟨y, hy, rfl⟩ ⟨j, t, hjt⟩
    rw [hcurve] at hjt
    exact hoff j t (planeToComplex_injective hjt ▸ hy)
  have heq := A.windingSum_eq_of_isPreconnected z hz hc
    (hS.image _ planeToComplex.continuous.continuousOn) hsub
    ⟨_, hεmem, rfl⟩ ⟨_, hεmem', rfl⟩
  simp only [map_add, map_smul, Complex.real_smul] at heq
  refine hrg e e' ?_
  rw [← hε, ← hε', heq]

/-- A function on the darts that is constant along arcs and along the turns about crossings takes
one value at the darts of a piece. -/
theorem apply_eq_of_reflTransGen {α : Type*} {f : P.Dart → α} (he : ∀ d, f (P.edge d) = f d)
    (hr : ∀ d, f (P.rot d) = f d) {d e : P.Dart}
    (h : Relation.ReflTransGen (fun c c' => ∃ i, (P.edge (c, i)).1 = c') d.1 e.1) :
    f d = f e := by
  have hc : ∀ c (i : ZMod 4), f (c, i) = f (c, 0) := by
    intro c i
    have h1 : f (c, 1) = f (c, 0) := hr (c, 0)
    have h2 : f (c, 2) = f (c, 1) := hr (c, 1)
    have h3 : f (c, 3) = f (c, 2) := hr (c, 2)
    obtain rfl | rfl | rfl | rfl :=
      (by decide : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i
    exacts [rfl, h1, h2.trans h1, h3.trans (h2.trans h1)]
  have key : ∀ {x y : P.Crossing},
      Relation.ReflTransGen (fun c c' => ∃ i, (P.edge (c, i)).1 = c') x y →
        f (x, 0) = f (y, 0) := by
    intro x y hxy
    induction hxy with
    | refl => rfl
    | tail _ hstep ih =>
      obtain ⟨i, rfl⟩ := hstep
      rw [ih, ← hc _ i, ← he, ← hc _ (P.edge _).2]
  exact (hc d.1 d.2).trans ((key h).trans (hc e.1 e.2).symm)

/-- **Darts of one piece that no flow tells apart lie on one face.** -/
theorem sameCycle_of_forall_potential {d e : P.Dart}
    (hpot : ∀ z : P.Dart → ℤ, (∀ d, z (P.edge d) = -z d) →
      (∀ c, ∑ i : ZMod 4, z (c, i) = 0) → ∃ g : P.Dart → ℚ, (∀ d, g (P.rot (P.edge d)) = g d) ∧
        (∀ d, (z d : ℚ) = g d - g (P.edge d)) ∧ g d = g e)
    (hpiece : Relation.ReflTransGen (fun c c' => ∃ i, (P.edge (c, i)).1 = c') d.1 e.1) :
    (P.rotPerm * P.edgePerm).SameCycle d e := by
  classical
  set q := P.rotPerm * P.edgePerm with hq
  set χ : P.Dart → ℤ := fun x => if q.SameCycle d x then 1 else 0 with hχ
  have hχq : ∀ x, χ (P.rot (P.edge x)) = χ x := fun x => by
    simp only [hχ, show P.rot (P.edge x) = q x from rfl, Equiv.Perm.sameCycle_apply_right]
  obtain ⟨g, hg1, hg2, hg3⟩ := hpot (fun x => χ x - χ (P.edge x))
    (fun x => by rw [P.edge_edge]; ring) (fun c => by
      rw [Finset.sum_sub_distrib, sub_eq_zero]
      calc ∑ i : ZMod 4, χ (c, i) = ∑ i : ZMod 4, χ (c, i + 1) :=
            (Equiv.sum_comp (Equiv.addRight (1 : ZMod 4)) fun i => χ (c, i)).symm
        _ = ∑ i : ZMod 4, χ (P.edge (c, i)) := Finset.sum_congr rfl fun i _ => by
            rw [← hχq (P.edge (c, i)), P.edge_edge]; rfl)
  have hf := apply_eq_of_reflTransGen (f := fun x => (χ x : ℚ) - g x) (fun x => by
      have := hg2 x
      push_cast at this
      linarith) (fun x => by
      have h1 := hχq (P.edge x)
      have h2 := hg1 (P.edge x)
      have h3 := hg2 x
      rw [P.edge_edge] at h1 h2
      push_cast at h3
      rw [h1, h2]
      linarith) hpiece
  have hde : χ d = χ e := by
    have : (χ d : ℚ) = χ e := by simp only [hg3] at hf; linarith
    exact_mod_cast this
  by_contra hne
  simp [hχ, hne, Equiv.Perm.SameCycle.refl] at hde

end PD

end Diagram
