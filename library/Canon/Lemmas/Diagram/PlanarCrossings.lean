/-
Crossings of two families of strands of a planar oriented diagram.
-/
import Canon.Lemmas.Diagram.Checkerboard
import Canon.Lemmas.CombinatorialMap.Intersection

/-!
# Two families of strands of a planar diagram pass over each other equally often

Let `D` be an oriented diagram code and let `A` and `B` be two sets of darts, each a union of
components of the link (closed under passing along arcs and across crossings).  If the code is
planar, the signs of the crossings at which a strand of `A` passes over a strand of `B` add up to
the same number as the signs of the crossings at which a strand of `B` passes over a strand of
`A`: this is `Diagram.PD.IsPlanar.sum_sign_comm`.  For two different components this is the
symmetry of the linking number read off a diagram.

The proof reads the difference of the two sums as the intersection number of the two families of
closed curves, which vanishes on the sphere
(`CombinatorialMapB.card_cross_leftward_eq_rightward`).
-/

open CombinatorialMapB

namespace Diagram

namespace PD

/-- Euler's formula for a planar code, in terms of the orbits of the rotation, of the arcs and of
the two together. -/
theorem IsPlanar.numOrbits_add {D : PD} (h : D.IsPlanar) :
    numOrbits ({D.rotPerm} : Set (Equiv.Perm D.Dart)) +
        numOrbits ({D.rotPerm * D.edgePerm} : Set (Equiv.Perm D.Dart)) =
      numOrbits ({D.edgePerm} : Set (Equiv.Perm D.Dart)) +
        2 * numOrbits ({D.rotPerm, D.edgePerm} : Set (Equiv.Perm D.Dart)) := by
  rw [numOrbits_rotPerm, numOrbits_edgePerm, numOrbits_rotPerm_edgePerm, ← numCycles_eq_numOrbits]
  have h' : D.numFaces = D.numCrossings + 2 * D.numPieces := h
  unfold numFaces at h'
  omega

/-- On a planar oriented code, let `A` and `B` be unions of components.  The crossings at which
the two outgoing darts are a dart of `B` followed counterclockwise by a dart of `A` are as many
as those at which they are a dart of `A` followed by a dart of `B`. -/
theorem IsPlanar.card_out_rot_comm {D : PD} (h : D.IsPlanar) (o : D.Orientation)
    (A B : D.Dart → Prop) [DecidablePred A] [DecidablePred B]
    (hA_edge : ∀ d, A (D.edge d) ↔ A d) (hA_opp : ∀ d, A (D.opp d) ↔ A d)
    (hB_edge : ∀ d, B (D.edge d) ↔ B d) (hB_opp : ∀ d, B (D.opp d) ↔ B d) :
    (Finset.univ.filter fun d : D.Dart =>
        B d ∧ o.out d = true ∧ A (D.rot d) ∧ o.out (D.rot d) = true).card =
      (Finset.univ.filter fun d : D.Dart =>
        A d ∧ o.out d = true ∧ B (D.rot d) ∧ o.out (D.rot d) = true).card := by
  have key := card_cross_leftward_eq_rightward D.rotPerm D.edgePerm D.edge_edge D.edge_ne
    h.numOrbits_add o.out o.out_edge (fun d => (congrArg o.out (D.rot_rot d)).trans (o.out_opp d))
    A B hA_edge (fun d => (iff_of_eq (congrArg A (D.rot_rot d))).trans (hA_opp d))
    hB_edge (fun d => (iff_of_eq (congrArg B (D.rot_rot d))).trans (hB_opp d))
  have hback : ∀ d : D.Dart, D.opp (D.rot d) = D.rotPerm.symm d := by
    intro d
    have h4 : ∀ i : ZMod 4, i + 1 + 2 = i - 1 := by decide
    exact Prod.ext rfl (h4 d.2)
  refine key.trans ?_
  refine Finset.card_nbij' (fun d => D.rotPerm.symm d) (fun e => D.rot e) ?_ ?_ ?_ ?_
  · intro d hd
    rw [Finset.mem_coe, Finset.mem_filter] at hd ⊢
    obtain ⟨-, hB, ho, hA, ho'⟩ := hd
    have hrot : D.rot (D.rotPerm.symm d) = d := D.rotPerm.apply_symm_apply d
    refine ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
    · change A (D.rotPerm.symm d)
      rw [← hback]
      exact (hA_opp _).2 hA
    · change o.out (D.rotPerm.symm d) = true
      rw [← hback, o.out_opp]
      exact (congrArg (!·) ho').trans rfl
    · change B (D.rot (D.rotPerm.symm d))
      rw [hrot]
      exact hB
    · change o.out (D.rot (D.rotPerm.symm d)) = true
      rw [hrot]
      exact ho
  · intro e he
    rw [Finset.mem_coe, Finset.mem_filter] at he ⊢
    obtain ⟨-, hA, ho, hB, ho'⟩ := he
    refine ⟨Finset.mem_univ _, hB, ho', ?_, ?_⟩
    · change A (D.rot (D.rot e))
      rw [D.rot_rot]
      exact (hA_opp e).2 hA
    · change o.out (D.rot (D.rot e)) = false
      rw [D.rot_rot, o.out_opp]
      exact (congrArg (!·) ho).trans rfl
  · intro d _
    exact D.rotPerm.apply_symm_apply d
  · intro e _
    exact D.rotPerm.symm_apply_apply e

variable (D : PD)

/-- The dart of the crossing `c` along which a strand leaves `c` and whose counterclockwise
neighbour is the other dart along which a strand leaves `c`. -/
def firstOut (o : D.Orientation) (c : D.Crossing) : D.Dart :=
  (c, if o.out (c, 0) then (if o.out (c, 1) then 0 else 3) else (if o.out (c, 1) then 1 else 2))

/-- A strand leaves a crossing along its first outgoing dart. -/
theorem out_firstOut (o : D.Orientation) (c : D.Crossing) : o.out (D.firstOut o c) = true := by
  have key : ∀ f : ZMod 4 → Bool, (∀ j, f (j + 2) = !f j) →
      f (if f 0 then (if f 1 then 0 else 3) else (if f 1 then 1 else 2)) = true := by decide
  exact key (fun j => o.out (c, j)) (fun j => o.out_opp (c, j))

/-- A strand leaves a crossing along the counterclockwise neighbour of its first outgoing dart. -/
theorem out_rot_firstOut (o : D.Orientation) (c : D.Crossing) :
    o.out (D.rot (D.firstOut o c)) = true := by
  have key : ∀ f : ZMod 4 → Bool, (∀ j, f (j + 2) = !f j) →
      f ((if f 0 then (if f 1 then 0 else 3) else (if f 1 then 1 else 2)) + 1) = true := by decide
  exact key (fun j => o.out (c, j)) (fun j => o.out_opp (c, j))

/-- An outgoing dart whose counterclockwise neighbour is outgoing is the first outgoing dart of
its crossing. -/
theorem firstOut_eq (o : D.Orientation) {d : D.Dart} (h1 : o.out d = true)
    (h2 : o.out (D.rot d) = true) : D.firstOut o d.1 = d := by
  have key : ∀ f : ZMod 4 → Bool, (∀ j, f (j + 2) = !f j) → ∀ i, f i = true → f (i + 1) = true →
      (if f 0 then (if f 1 then 0 else 3) else (if f 1 then 1 else 2)) = i := by decide
  obtain ⟨c, i⟩ := d
  exact Prod.ext rfl (key (fun j => o.out (c, j)) (fun j => o.out_opp (c, j)) i h1 h2)

/-- A sum over the crossings of an oriented code is a sum over the outgoing darts whose
counterclockwise neighbour is outgoing: there is exactly one at every crossing. -/
theorem sum_eq_sum_out_rot {M : Type*} [AddCommMonoid M] (o : D.Orientation)
    (g : D.Crossing → M) :
    ∑ c, g c =
      ∑ d ∈ Finset.univ.filter fun d : D.Dart => o.out d = true ∧ o.out (D.rot d) = true,
        g d.1 := by
  refine Finset.sum_nbij' (fun c => D.firstOut o c) (fun d => d.1) ?_ ?_ ?_ ?_ ?_
  · intro c _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨D.out_firstOut o c, D.out_rot_firstOut o c⟩
  · intro d _
    exact Finset.mem_univ _
  · intro c _
    rfl
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    exact D.firstOut_eq o hd.1 hd.2
  · intro c _
    rfl

/-- At a crossing whose outgoing darts are `d` and its counterclockwise neighbour, the local
writhe is `1` if `d` lies on the overcrossing strand and `-1` otherwise. -/
theorem sign_eq_of_out (o : D.Orientation) {d : D.Dart} (h1 : o.out d = true)
    (h2 : o.out (D.rot d) = true) : D.sign o d.1 = if D.isOver d then 1 else -1 := by
  have key : ∀ f : ZMod 4 → Bool, (∀ j, f (j + 2) = !f j) → ∀ (b : Bool) (i : ZMod 4),
      f i = true → f (i + 1) = true →
        ((f 0 == f 1) != b) = (decide (i = 1 ∨ i = 3) == b) := by decide
  obtain ⟨c, i⟩ := d
  have h := key (fun j => o.out (c, j)) (fun j => o.out_opp (c, j)) (D.oddOver c) i h1 h2
  unfold sign
  rw [D.isOver_eq]
  exact congrArg (fun t : Bool => if t then (1 : ℤ) else -1) h

/-- A set of darts closed under passing across crossings contains a dart of the overcrossing
strand of a crossing exactly when it contains the dart chosen on that strand. -/
theorem mem_over_iff {A : D.Dart → Prop} (hA_opp : ∀ d, A (D.opp d) ↔ A d) {d : D.Dart}
    (h : D.isOver d = true) : A (d.1, if D.oddOver d.1 then 1 else 0) ↔ A d := by
  have key : ∀ (b : Bool) (i : ZMod 4), (decide (i = 1 ∨ i = 3) == b) = true →
      i = (if b then 1 else 0) ∨ i = (if b then 1 else 0) + 2 := by decide
  obtain ⟨c, i⟩ := d
  rw [D.isOver_eq] at h
  rcases key (D.oddOver c) i h with h' | h'
  · exact iff_of_eq (congrArg A (Prod.ext rfl h'.symm))
  · exact (hA_opp (c, if D.oddOver c then 1 else 0)).symm.trans
      (iff_of_eq (congrArg A (Prod.ext rfl h'.symm)))

/-- A set of darts closed under passing across crossings contains a dart of the undercrossing
strand of a crossing exactly when it contains the dart chosen on that strand. -/
theorem mem_under_iff {A : D.Dart → Prop} (hA_opp : ∀ d, A (D.opp d) ↔ A d) {d : D.Dart}
    (h : D.isOver d = false) : A (d.1, if D.oddOver d.1 then 0 else 1) ↔ A d := by
  have key : ∀ (b : Bool) (i : ZMod 4), (decide (i = 1 ∨ i = 3) == b) = false →
      i = (if b then 0 else 1) ∨ i = (if b then 0 else 1) + 2 := by decide
  obtain ⟨c, i⟩ := d
  rw [D.isOver_eq] at h
  rcases key (D.oddOver c) i h with h' | h'
  · exact iff_of_eq (congrArg A (Prod.ext rfl h'.symm))
  · exact (hA_opp (c, if D.oddOver c then 0 else 1)).symm.trans
      (iff_of_eq (congrArg A (Prod.ext rfl h'.symm)))

variable {D}

/-- **Two families of components of a planar diagram pass over each other equally often.** On a
planar oriented code let `A` and `B` be unions of components.  The local writhes of the crossings
at which a strand of `A` passes over a strand of `B` have the same sum as those of the crossings
at which a strand of `B` passes over a strand of `A`. -/
theorem IsPlanar.sum_sign_comm (h : D.IsPlanar) (o : D.Orientation)
    (A B : D.Dart → Prop) [DecidablePred A] [DecidablePred B]
    (hA_edge : ∀ d, A (D.edge d) ↔ A d) (hA_opp : ∀ d, A (D.opp d) ↔ A d)
    (hB_edge : ∀ d, B (D.edge d) ↔ B d) (hB_opp : ∀ d, B (D.opp d) ↔ B d) :
    ∑ c ∈ Finset.univ.filter (fun c : D.Crossing =>
        A (c, if D.oddOver c then 1 else 0) ∧ B (c, if D.oddOver c then 0 else 1)), D.sign o c =
      ∑ c ∈ Finset.univ.filter (fun c : D.Crossing =>
        B (c, if D.oddOver c then 1 else 0) ∧ A (c, if D.oddOver c then 0 else 1)),
          D.sign o c := by
  rw [Finset.sum_filter, Finset.sum_filter, D.sum_eq_sum_out_rot o, D.sum_eq_sum_out_rot o,
    ← sub_eq_zero, ← Finset.sum_sub_distrib]
  have hpoint : ∀ d ∈ Finset.univ.filter fun d : D.Dart =>
      o.out d = true ∧ o.out (D.rot d) = true,
      ((if A (d.1, if D.oddOver d.1 then 1 else 0) ∧ B (d.1, if D.oddOver d.1 then 0 else 1)
          then D.sign o d.1 else 0) -
        (if B (d.1, if D.oddOver d.1 then 1 else 0) ∧ A (d.1, if D.oddOver d.1 then 0 else 1)
          then D.sign o d.1 else 0)) =
      (if A d ∧ B (D.rot d) then (1 : ℤ) else 0) - (if B d ∧ A (D.rot d) then (1 : ℤ) else 0) := by
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    rw [D.sign_eq_of_out o hd.1 hd.2]
    have hrot : D.isOver (D.rot d) = !D.isOver d := D.isOver_rot d.1 d.2
    cases hov : D.isOver d
    · have hr : D.isOver (D.rot d) = true := by rw [hrot, hov]; rfl
      have e1 : A (d.1, if D.oddOver d.1 then 1 else 0) ↔ A (D.rot d) := D.mem_over_iff hA_opp hr
      have e2 : B (d.1, if D.oddOver d.1 then 0 else 1) ↔ B d := D.mem_under_iff hB_opp hov
      have e3 : B (d.1, if D.oddOver d.1 then 1 else 0) ↔ B (D.rot d) := D.mem_over_iff hB_opp hr
      have e4 : A (d.1, if D.oddOver d.1 then 0 else 1) ↔ A d := D.mem_under_iff hA_opp hov
      simp only [e1, e2, e3, e4]
      by_cases ha : A d <;> by_cases hb : B d <;> by_cases ha' : A (D.rot d) <;>
        by_cases hb' : B (D.rot d) <;> simp [ha, hb, ha', hb']
    · have hr : D.isOver (D.rot d) = false := by rw [hrot, hov]; rfl
      have e1 : A (d.1, if D.oddOver d.1 then 1 else 0) ↔ A d := D.mem_over_iff hA_opp hov
      have e2 : B (d.1, if D.oddOver d.1 then 0 else 1) ↔ B (D.rot d) := D.mem_under_iff hB_opp hr
      have e3 : B (d.1, if D.oddOver d.1 then 1 else 0) ↔ B d := D.mem_over_iff hB_opp hov
      have e4 : A (d.1, if D.oddOver d.1 then 0 else 1) ↔ A (D.rot d) := D.mem_under_iff hA_opp hr
      simp only [e1, e2, e3, e4]
      by_cases ha : A d <;> by_cases hb : B d <;> by_cases ha' : A (D.rot d) <;>
        by_cases hb' : B (D.rot d) <;> simp [ha, hb, ha', hb']
  rw [Finset.sum_congr rfl hpoint, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole,
    Finset.filter_filter, Finset.filter_filter, sub_eq_zero]
  have hcard := h.card_out_rot_comm o A B hA_edge hA_opp hB_edge hB_opp
  have e1 : (Finset.univ.filter fun d : D.Dart =>
      (o.out d = true ∧ o.out (D.rot d) = true) ∧ A d ∧ B (D.rot d)) =
      Finset.univ.filter fun d : D.Dart =>
        A d ∧ o.out d = true ∧ B (D.rot d) ∧ o.out (D.rot d) = true := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have e2 : (Finset.univ.filter fun d : D.Dart =>
      (o.out d = true ∧ o.out (D.rot d) = true) ∧ B d ∧ A (D.rot d)) =
      Finset.univ.filter fun d : D.Dart =>
        B d ∧ o.out d = true ∧ A (D.rot d) ∧ o.out (D.rot d) = true := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  rw [e1, e2, hcard]

end PD

end Diagram
