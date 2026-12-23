/-
Plane diagrams under mirror image, relabelling, reversal of components and shift of parameters.
-/
import Canon.Lemmas.Diagram.PlaneCrossings

/-!
# Symmetries of plane diagrams

How the crossings, their number, their signs and the writhe of a `Diagram.PlaneDiagram` behave
under the mirror image, the relabelling of the components and the reversal of their directions.

* mirror image: same crossings, opposite signs, opposite writhe
  (`Diagram.PlaneDiagram.localWrithe_mirror`, `Diagram.PlaneDiagram.writhe_mirror`), and it is an
  involution (`Diagram.PlaneDiagram.mirror_mirror`);
* relabelling: nothing changes (`Diagram.PlaneDiagram.writhe_reindex`);
* reversal of some components: same crossings, and the sign of a crossing changes exactly when one
  of its two branches is reversed and the other is not
  (`Diagram.PlaneDiagram.localWrithe_reorient`); in particular the writhe is unchanged by the
  reversal of all components (`Diagram.PlaneDiagram.writhe_reverse`) and the writhe of a knot
  diagram does not depend on its direction (`Diagram.PlaneDiagram.writhe_reorient_of_knot`);
* shift of the parameters: `Diagram.PlaneDiagram.shift c` is the diagram whose `i`-th component is
  `t ↦ D i (t + c i)`, with the overcrossings carried along; the picture in the plane and its
  crossings are the same (`Diagram.PlaneDiagram.crossings_shift`).
-/

open Set

namespace Diagram

namespace PlaneDiagram

variable {n : ℕ}

/-! ### Mirror image -/

/-- The mirror image has the same curves. -/
theorem mirror_apply (D : PlaneDiagram n) (i : Fin n) (t : ℝ) : D.mirror i t = D i t := rfl

/-- The overcrossings of the mirror image are the undercrossings of the diagram. -/
theorem mirror_over_iff (D : PlaneDiagram n) (i : Fin n) (s : ℝ) :
    D.mirror.IsOver i s ↔ (∃ j t, D i s = D j t ∧ ¬ SameParam i j s t) ∧ ¬ D.IsOver i s := Iff.rfl

/-- The mirror image has the same crossings. -/
theorem crossings_mirror (D : PlaneDiagram n) : D.mirror.crossings = D.crossings := rfl

/-- The mirror image has the same number of crossings. -/
theorem crossingNumber_mirror (D : PlaneDiagram n) : D.mirror.crossingNumber = D.crossingNumber :=
  rfl

/-- Taking the mirror image twice gives back the diagram. -/
theorem mirror_mirror (D : PlaneDiagram n) : D.mirror.mirror = D := by
  refine ext (fun _ _ => rfl) fun i s => ?_
  constructor
  · rintro ⟨hc, h⟩
    by_contra ho
    exact h ⟨hc, ho⟩
  · intro ho
    exact ⟨D.isOver_crossing ho, fun h => h.2 ho⟩

/-- The mirror image changes the sign of every crossing. -/
theorem localWrithe_mirror (D : PlaneDiagram n) (p : EuclideanSpace ℝ (Fin 2)) :
    D.mirror.localWrithe p = -D.localWrithe p := by
  by_cases hp : p ∈ D.crossings
  · obtain ⟨i, j, s, t, rfl, h2, hne, ho, hu⟩ := D.exists_over_of_mem_crossings hp
    have h : D i s = D j t := h2.symm
    have hne' : ¬ SameParam j i t s := fun h' => hne h'.symm
    have hom : D.mirror.IsOver j t := ⟨⟨i, s, h2, hne'⟩, hu⟩
    have h3 : D.mirror.localWrithe (D.mirror j t) = _ :=
      D.mirror.localWrithe_of_over (i := j) (j := i) (s := t) (t := s) h2 hne' hom
    have h4 : D.mirror j t = D i s := h2
    rw [h4] at h3
    rw [h3, D.localWrithe_of_over h hne ho]
    have hd := D.planeDet_deriv_ne_zero h hne
    have hsw : planeDet (deriv (D.mirror j) t) (deriv (D.mirror i) s) =
        -planeDet (deriv (D i) s) (deriv (D j) t) := planeDet_swap _ _
    rw [hsw]
    rcases lt_or_gt_of_ne hd with hlt | hgt
    · rw [if_pos (by linarith), if_neg (by linarith)]
      rfl
    · rw [if_neg (by linarith), if_pos hgt]
  · rw [D.localWrithe_eq_zero hp, D.mirror.localWrithe_eq_zero hp, neg_zero]

/-- The mirror image has the opposite writhe. -/
theorem writhe_mirror (D : PlaneDiagram n) : D.mirror.writhe = -D.writhe := by
  unfold writhe
  rw [crossings_mirror, ← finsum_mem_neg_distrib _ D.finite_crossings]
  exact finsum_mem_congr rfl fun p _ => D.localWrithe_mirror p

/-! ### Relabelling of the components -/

/-- Relabelling the components does not change the crossings. -/
theorem crossings_reindex (D : PlaneDiagram n) (σ : Equiv.Perm (Fin n)) :
    (D.reindex σ).crossings = D.crossings := by
  ext p
  constructor
  · rintro ⟨i, j, s, t, h1, h2, hne⟩
    exact ⟨σ i, σ j, s, t, h1, h2, fun h => hne ⟨σ.injective h.1, h.2⟩⟩
  · rintro ⟨i, j, s, t, h1, h2, hne⟩
    refine ⟨σ.symm i, σ.symm j, s, t, ?_, ?_, fun h => hne ⟨σ.symm.injective h.1, h.2⟩⟩
    · show D (σ (σ.symm i)) s = p
      rw [Equiv.apply_symm_apply]
      exact h1
    · show D (σ (σ.symm j)) t = p
      rw [Equiv.apply_symm_apply]
      exact h2

/-- Relabelling the components does not change the number of crossings. -/
theorem crossingNumber_reindex (D : PlaneDiagram n) (σ : Equiv.Perm (Fin n)) :
    (D.reindex σ).crossingNumber = D.crossingNumber := by
  unfold crossingNumber
  rw [crossings_reindex]

/-- Relabelling the components does not change the sign of a crossing. -/
theorem localWrithe_reindex (D : PlaneDiagram n) (σ : Equiv.Perm (Fin n))
    (p : EuclideanSpace ℝ (Fin 2)) : (D.reindex σ).localWrithe p = D.localWrithe p := by
  by_cases hp : p ∈ D.crossings
  · obtain ⟨i, j, s, t, rfl, h2, hne, ho, hu⟩ := D.exists_over_of_mem_crossings hp
    have h : D i s = D j t := h2.symm
    have e1 : ∀ k u, (D.reindex σ) (σ.symm k) u = D k u := fun k u => by
      show D (σ (σ.symm k)) u = D k u
      rw [Equiv.apply_symm_apply]
    have e2 : ∀ k, (D.reindex σ) (σ.symm k) = D k := fun k => funext (e1 k)
    have hne' : ¬ SameParam (σ.symm i) (σ.symm j) s t :=
      fun h' => hne ⟨σ.symm.injective h'.1, h'.2⟩
    have ho' : (D.reindex σ).IsOver (σ.symm i) s := by
      show D.IsOver (σ (σ.symm i)) s
      rw [Equiv.apply_symm_apply]
      exact ho
    have h3 := (D.reindex σ).localWrithe_of_over (i := σ.symm i) (j := σ.symm j) (s := s)
      (t := t) ((e1 i s).trans (h.trans (e1 j t).symm)) hne' ho'
    rw [e1, e2, e2] at h3
    rw [h3, D.localWrithe_of_over h hne ho]
  · rw [D.localWrithe_eq_zero hp, (D.reindex σ).localWrithe_eq_zero (by rwa [crossings_reindex])]

/-- Relabelling the components does not change the writhe. -/
theorem writhe_reindex (D : PlaneDiagram n) (σ : Equiv.Perm (Fin n)) :
    (D.reindex σ).writhe = D.writhe := by
  unfold writhe
  rw [crossings_reindex]
  exact finsum_mem_congr rfl fun p _ => D.localWrithe_reindex σ p

/-- Relabelling with the identity permutation does not change a diagram. -/
theorem reindex_one (D : PlaneDiagram n) : D.reindex 1 = D :=
  ext (fun _ _ => rfl) fun _ _ => Iff.rfl

/-- Relabelling twice is relabelling with the product of the permutations. -/
theorem reindex_reindex (D : PlaneDiagram n) (σ τ : Equiv.Perm (Fin n)) :
    (D.reindex σ).reindex τ = D.reindex (σ * τ) :=
  ext (fun _ _ => rfl) fun _ _ => Iff.rfl

/-! ### Reversal of the direction of components -/

/-- Reversing the parameter twice gives back the parameter. -/
theorem flipParam_flipParam (b : Bool) (t : ℝ) : flipParam b (flipParam b t) = t := by
  cases b <;> simp [flipParam]

/-- The curves of a diagram with some components reversed. -/
theorem reorient_apply (D : PlaneDiagram n) (ε : Fin n → Bool) (i : Fin n) (t : ℝ) :
    D.reorient ε i t = D i (flipParam (ε i) t) := rfl

/-- The overcrossings of a diagram with some components reversed. -/
theorem reorient_over_iff (D : PlaneDiagram n) (ε : Fin n → Bool) (i : Fin n) (t : ℝ) :
    (D.reorient ε).IsOver i t ↔ D.IsOver i (flipParam (ε i) t) := Iff.rfl

/-- Reversing the same components twice gives back the diagram. -/
theorem reorient_reorient (D : PlaneDiagram n) (ε : Fin n → Bool) :
    (D.reorient ε).reorient ε = D := by
  refine ext (fun i t => ?_) fun i t => ?_
  · show D i (flipParam (ε i) (flipParam (ε i) t)) = D i t
    rw [flipParam_flipParam]
  · show D.IsOver i (flipParam (ε i) (flipParam (ε i) t)) ↔ D.IsOver i t
    rw [flipParam_flipParam]

/-- Reversing a diagram twice gives back the diagram. -/
theorem reverse_reverse (D : PlaneDiagram n) : D.reverse.reverse = D :=
  D.reorient_reorient _

/-- Reversing no component does not change a diagram. -/
theorem reorient_false (D : PlaneDiagram n) : D.reorient (fun _ => false) = D :=
  ext (fun _ _ => rfl) fun _ _ => Iff.rfl

/-- Reversing the parameter twice, by `b` and by `c`, reverses it when exactly one of `b` and `c`
is true. -/
theorem flipParam_flipParam_xor (b c : Bool) (t : ℝ) :
    flipParam b (flipParam c t) = flipParam (xor c b) t := by
  cases b <;> cases c <;> simp [flipParam]

/-- Reversing components twice reverses those components that are reversed exactly once. -/
theorem reorient_reorient_xor (D : PlaneDiagram n) (ε δ : Fin n → Bool) :
    (D.reorient δ).reorient ε = D.reorient fun i => xor (ε i) (δ i) := by
  refine ext (fun i t => ?_) fun i t => ?_
  · show D i (flipParam (δ i) (flipParam (ε i) t)) = D i (flipParam (xor (ε i) (δ i)) t)
    rw [flipParam_flipParam_xor]
  · show D.IsOver i (flipParam (δ i) (flipParam (ε i) t)) ↔
      D.IsOver i (flipParam (xor (ε i) (δ i)) t)
    rw [flipParam_flipParam_xor]

/-- Reversing the direction of some components does not change the crossings. -/
theorem crossings_reorient (D : PlaneDiagram n) (ε : Fin n → Bool) :
    (D.reorient ε).crossings = D.crossings := by
  ext p
  constructor
  · rintro ⟨i, j, s, t, h1, h2, hne⟩
    exact ⟨i, j, flipParam (ε i) s, flipParam (ε j) t, h1, h2,
      fun h => hne ((sameParam_flipParam ε).1 h)⟩
  · rintro ⟨i, j, s, t, h1, h2, hne⟩
    refine ⟨i, j, flipParam (ε i) s, flipParam (ε j) t, ?_, ?_, fun h => hne ?_⟩
    · rw [reorient_apply, flipParam_flipParam]
      exact h1
    · rw [reorient_apply, flipParam_flipParam]
      exact h2
    · exact (sameParam_flipParam ε).1 h

/-- Reversing the direction of some components does not change the number of crossings. -/
theorem crossingNumber_reorient (D : PlaneDiagram n) (ε : Fin n → Bool) :
    (D.reorient ε).crossingNumber = D.crossingNumber := by
  unfold crossingNumber
  rw [crossings_reorient]

/-- The determinant of two plane vectors is bilinear. -/
theorem planeDet_smul_smul (a b : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    planeDet (a • u) (b • v) = a * b * planeDet u v := by
  simp only [planeDet, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Reversing the direction of some components multiplies the sign of a crossing by `-1` when
exactly one of its two branches is reversed, and does not change it otherwise. -/
theorem localWrithe_reorient (D : PlaneDiagram n) (ε : Fin n → Bool) {i j : Fin n} {s t : ℝ}
    (h : D i s = D j t) (hne : ¬ SameParam i j s t) :
    (D.reorient ε).localWrithe (D i s) =
      (if ε i = ε j then 1 else -1) * D.localWrithe (D i s) := by
  wlog ho : D.IsOver i s generalizing i j s t
  · have ho' : D.IsOver j t := not_not.1 fun hu => ho ((D.isOver_xor h hne).2 hu)
    have := this h.symm (fun h' => hne h'.symm) ho'
    rw [h, this]
    congr 1
    by_cases hε : ε i = ε j
    · rw [if_pos hε, if_pos hε.symm]
    · rw [if_neg hε, if_neg fun h' => hε h'.symm]
  set D' := D.reorient ε with hD'
  have e1 : D' i (flipParam (ε i) s) = D i s := by
    rw [hD', reorient_apply, flipParam_flipParam]
  have e2 : D' j (flipParam (ε j) t) = D j t := by
    rw [hD', reorient_apply, flipParam_flipParam]
  have hne' : ¬ SameParam i j (flipParam (ε i) s) (flipParam (ε j) t) :=
    fun h' => hne ((sameParam_flipParam ε).1 h')
  have ho' : D'.IsOver i (flipParam (ε i) s) := by
    rw [hD', reorient_over_iff, flipParam_flipParam]
    exact ho
  have h3 := D'.localWrithe_of_over (e1.trans (h.trans e2.symm)) hne' ho'
  rw [e1] at h3
  have d1 : deriv (D' i) (flipParam (ε i) s) = (bif ε i then (-1 : ℝ) else 1) • deriv (D i) s := by
    have := deriv_comp_flipParam (D i) (ε i) (flipParam (ε i) s)
    rw [flipParam_flipParam] at this
    exact this
  have d2 : deriv (D' j) (flipParam (ε j) t) = (bif ε j then (-1 : ℝ) else 1) • deriv (D j) t := by
    have := deriv_comp_flipParam (D j) (ε j) (flipParam (ε j) t)
    rw [flipParam_flipParam] at this
    exact this
  rw [d1, d2, planeDet_smul_smul] at h3
  rw [h3, D.localWrithe_of_over h hne ho]
  have hd := D.planeDet_deriv_ne_zero h hne
  rcases lt_or_gt_of_ne hd with hlt | hgt
  · cases hi : ε i <;> cases hj : ε j <;> simp [hlt, not_lt.2 hlt.le]
  · cases hi : ε i <;> cases hj : ε j <;> simp [hgt, not_lt.2 hgt.le]

/-- Reversing the direction of some components does not change the sign of a crossing of a
component with itself. -/
theorem localWrithe_reorient_self (D : PlaneDiagram n) (ε : Fin n → Bool) {i : Fin n} {s t : ℝ}
    (h : D i s = D i t) (hne : ¬ SameParam i i s t) :
    (D.reorient ε).localWrithe (D i s) = D.localWrithe (D i s) := by
  rw [D.localWrithe_reorient ε h hne, if_pos rfl, one_mul]

/-- Reversing the direction of all components does not change the sign of a crossing. -/
theorem localWrithe_reverse (D : PlaneDiagram n) (p : EuclideanSpace ℝ (Fin 2)) :
    D.reverse.localWrithe p = D.localWrithe p := by
  by_cases hp : p ∈ D.crossings
  · obtain ⟨i, j, s, t, rfl, h2, hne, -, -⟩ := D.exists_over_of_mem_crossings hp
    have := D.localWrithe_reorient (fun _ => true) h2.symm hne
    rw [if_pos rfl, one_mul] at this
    exact this
  · rw [D.localWrithe_eq_zero hp]
    exact (D.reorient _).localWrithe_eq_zero (by rwa [crossings_reorient])

/-- Reversing the direction of all components does not change the writhe. -/
theorem writhe_reverse (D : PlaneDiagram n) : D.reverse.writhe = D.writhe := by
  unfold writhe
  have : D.reverse.crossings = D.crossings := D.crossings_reorient _
  rw [this]
  exact finsum_mem_congr rfl fun p _ => D.localWrithe_reverse p

/-- The writhe of a knot diagram does not depend on the direction of the knot. -/
theorem writhe_reorient_of_knot (D : PlaneDiagram 1) (ε : Fin 1 → Bool) :
    (D.reorient ε).writhe = D.writhe := by
  unfold writhe
  rw [crossings_reorient]
  refine finsum_mem_congr rfl fun p hp => ?_
  obtain ⟨i, j, s, t, rfl, h2, hne, -, -⟩ := D.exists_over_of_mem_crossings hp
  obtain rfl : i = j := Subsingleton.elim i j
  exact D.localWrithe_reorient_self ε h2.symm hne

/-! ### Shift of the parameters -/

/-- Shifting both parameters by amounts depending on the circle does not change the relation of
being the same point of the circles. -/
theorem sameParam_add_iff (c : Fin n → ℝ) {i j : Fin n} {s t : ℝ} :
    SameParam i j (s + c i) (t + c j) ↔ SameParam i j s t := by
  constructor
  · rintro ⟨rfl, k, hk⟩
    exact ⟨rfl, k, by linarith⟩
  · rintro ⟨rfl, k, hk⟩
    exact ⟨rfl, k, by linarith⟩

/-- The diagram `D` with the parameter of the `i`-th circle shifted by `c i`: the same curves and
the same overcrossings, run from new starting points. -/
def shift (D : PlaneDiagram n) (c : Fin n → ℝ) : PlaneDiagram n where
  toFun i t := D i (t + c i)
  contDiff' i := (D.contDiff i).comp (contDiff_id.add contDiff_const)
  periodic' i t := by
    show D i (t + 2 * Real.pi + c i) = D i (t + c i)
    rw [add_right_comm]
    exact D.periodic i (t + c i)
  deriv_ne_zero' i t := by
    rw [deriv_comp_add_const]
    exact D.deriv_ne_zero i _
  transversal' i j s t h hne := by
    rw [deriv_comp_add_const, deriv_comp_add_const]
    exact D.transversal h fun h' => hne ((sameParam_add_iff c).1 h')
  no_triple' i j k s t u h h' := by
    rcases D.no_triple h h' with h1 | h1 | h1
    · exact Or.inl ((sameParam_add_iff c).1 h1)
    · exact Or.inr (Or.inl ((sameParam_add_iff c).1 h1))
    · exact Or.inr (Or.inr ((sameParam_add_iff c).1 h1))
  IsOver i t := D.IsOver i (t + c i)
  isOver_periodic' i t := by
    rw [add_right_comm]
    exact D.isOver_periodic i (t + c i)
  isOver_crossing' i s h := by
    obtain ⟨j, t, h1, h2⟩ := D.isOver_crossing h
    refine ⟨j, t - c j, ?_, fun h3 => h2 ?_⟩
    · rw [sub_add_cancel]
      exact h1
    · have h4 := (sameParam_add_iff c).2 h3
      rwa [sub_add_cancel] at h4
  isOver_xor' i j s t h hne :=
    D.isOver_xor h fun h' => hne ((sameParam_add_iff c).1 h')

/-- The curves of the shifted diagram. -/
theorem shift_apply (D : PlaneDiagram n) (c : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    D.shift c i t = D i (t + c i) := rfl

/-- The overcrossings of the shifted diagram. -/
theorem shift_isOver_iff (D : PlaneDiagram n) (c : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    (D.shift c).IsOver i t ↔ D.IsOver i (t + c i) := Iff.rfl

/-- Shifting by zero does nothing. -/
theorem shift_zero (D : PlaneDiagram n) : D.shift 0 = D :=
  ext (fun i t => by simp [shift_apply]) fun i t => by simp [shift_isOver_iff]

/-- Two successive shifts add up. -/
theorem shift_shift (D : PlaneDiagram n) (c c' : Fin n → ℝ) :
    (D.shift c).shift c' = D.shift (c + c') :=
  ext (fun i t => by simp only [shift_apply, Pi.add_apply]; rw [add_assoc, add_comm (c' i)])
    fun i t => by simp only [shift_isOver_iff, Pi.add_apply]; rw [add_assoc, add_comm (c' i)]

/-- A shifted diagram has the same crossings. -/
theorem crossings_shift (D : PlaneDiagram n) (c : Fin n → ℝ) :
    (D.shift c).crossings = D.crossings := by
  ext p
  constructor
  · rintro ⟨i, j, s, t, h1, h2, hne⟩
    exact ⟨i, j, s + c i, t + c j, h1, h2, fun h => hne ((sameParam_add_iff c).1 h)⟩
  · rintro ⟨i, j, s, t, h1, h2, hne⟩
    refine ⟨i, j, s - c i, t - c j, ?_, ?_, fun h => hne ?_⟩
    · rw [shift_apply, sub_add_cancel]
      exact h1
    · rw [shift_apply, sub_add_cancel]
      exact h2
    · have h4 := (sameParam_add_iff c).2 h
      rwa [sub_add_cancel, sub_add_cancel] at h4

end PlaneDiagram

end Diagram
