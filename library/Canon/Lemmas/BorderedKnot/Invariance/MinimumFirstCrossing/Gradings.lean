/-
The gradings of a crossing and the leftmost minimum away from it.
-/
import Canon.Lemmas.BorderedKnot.BoxAdapted
import Canon.Lemmas.BorderedKnot.CrossingBimodule
import Canon.Lemmas.BorderedKnot.Duality.Graded
import Canon.Lemmas.BorderedKnot.Invariance.MinimumFirstCrossing.States
import Canon.Lemmas.BorderedKnot.Invariance.MinimumFirstZigzag

/-!
# Gradings of a crossing and the leftmost minimum away from it

Both products are type DA bimodules.  Both carry the refined grading of the crossing, read at the
points of the two lines that the crossing joins, and their operations have degree minus one for
it along the same arcs.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.passGrading`, `BorderedKnot.passArcs`: the grading and the arcs.

## Main results

* `BorderedKnot.hasDegree_minimumBelowCrossing`, `BorderedKnot.hasDegree_crossingBelowMinimum`:
  the operations have degree minus one.
-/

namespace BorderedKnot

open SliceState SliceAlgebra DAOperations MinimumQuotient Duality

attribute [local instance] Classical.propDecidable

variable {m k d : ℕ} {S : Finset ℕ}

/-- The refined grading of a corner of a crossing above the leftmost minimum, at the points of
the outer two lines. -/
def passGrading (S : Finset ℕ) (d : ℕ) (q : Corner) (p : ℕ ⊕ ℕ) : ℚ :=
  crossingGrading (S.image (Equiv.swap (d + 2) (d + 2 + 1))) (d + 2) q (Sum.map (· + 2) id p)

/-- The arcs of a crossing above the leftmost minimum. -/
def passArcs (d : ℕ) : ℕ ⊕ ℕ → ℕ ⊕ ℕ :=
  throughArcs (minimumArcs 1) (crossingArcs (d + 2))

/-- The arcs at the points below. -/
theorem passArcs_inl {u : ℕ} (hu : 1 ≤ u) :
    passArcs d (Sum.inl u) = Sum.inr (Equiv.swap (d + 2) (d + 2 + 1) (u + 2)) := by
  have e : shiftUp 1 u = u + 2 := by unfold shiftUp; split_ifs <;> omega
  simp [passArcs, throughArcs, pullPoint, pushPoint, minimumArcs, crossingArcs, e]

/-- The arc between the two ends of the minimum. -/
theorem passArcs_ends (hd : 1 ≤ d) :
    passArcs d (Sum.inr 1) = Sum.inr 2 ∧ passArcs d (Sum.inr 2) = Sum.inr 1 := by
  have e1 : Equiv.swap (d + 2) (d + 2 + 1) 1 = 1 :=
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have e2 : Equiv.swap (d + 2) (d + 2 + 1) 2 = 2 :=
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  simp [passArcs, throughArcs, pullPoint, pushPoint, minimumArcs, crossingArcs, e1, e2]

/-- The arcs at the other points above. -/
theorem passArcs_inr {s : ℕ} (hd : 1 ≤ d) (hs : 3 ≤ s) :
    passArcs d (Sum.inr s) = Sum.inl (Equiv.swap (d + 2) (d + 2 + 1) s - 2) := by
  have : 3 ≤ Equiv.swap (d + 2) (d + 2 + 1) s := by
    rw [Equiv.swap_apply_def]; split_ifs <;> omega
  simp [passArcs, throughArcs, pullPoint, pushPoint, minimumArcs, crossingArcs,
    show Equiv.swap (d + 2) (d + 2 + 1) s ≠ 1 by omega,
    show Equiv.swap (d + 2) (d + 2 + 1) s ≠ 2 by omega,
    show Equiv.swap (d + 2) (d + 2 + 1) s ≠ 0 by omega]

/-- The arcs form an oriented matching. -/
theorem passArcs_isOrientedMatching (hd : 1 ≤ d) (hdm : d + 3 ≤ m)
    (h12 : 1 ∈ S ↔ 2 ∉ S) :
    IsOrientedMatching (m - 2) ((minimumPoints 1 S).image (Equiv.swap d (d + 1))) m S
      (passArcs d) := by
  rw [← minimumPoints_one_image_swap hd S]
  refine isOrientedMatching_through (minimum_one_isOrientedMatching (by omega) ?_)
    (crossing_isOrientedMatching (by omega) (by omega))
    ⟨fun t _ => ⟨_, rfl⟩, fun t _ => ⟨_, rfl⟩⟩
  have h : ∀ t, t ≤ 2 → (t ∈ S.image (Equiv.swap (d + 2) (d + 2 + 1)) ↔ t ∈ S) := fun t ht => by
    conv_lhs => rw [← Equiv.swap_apply_of_ne_of_ne (a := d + 2) (b := d + 2 + 1) (x := t)
      (by omega) (by omega)]
    exact (Equiv.injective _).mem_finset_image
  rw [h 1 (by omega), h (1 + 1) le_rfl]
  exact h12

/-- The grading is constant on the arcs. -/
theorem passGrading_arc (hd : 1 ≤ d) (q : Corner) {p : ℕ ⊕ ℕ}
    (hp : p ∈ boundaryPoints (m - 2) m) :
    passGrading S d q (passArcs d p) = passGrading S d q p := by
  have hfix : ∀ t, t ≤ 2 → Equiv.swap (d + 2) (d + 2 + 1) t = t := fun t ht =>
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  rcases p with u | s
  · have hu := (Finset.mem_Icc.1 (Finset.inl_mem_disjSum.1 hp)).1
    rw [passArcs_inl hu]
    simp [passGrading, crossingGrading, Equiv.swap_apply_self]
  · have hs := Finset.mem_Icc.1 (Finset.inr_mem_disjSum.1 hp)
    rcases (show s = 1 ∨ s = 2 ∨ 3 ≤ s by omega) with rfl | rfl | h
    · rw [(passArcs_ends hd).1]
      simp [passGrading, crossingGrading, hfix 1 (by omega), hfix 2 le_rfl, show d ≠ 0 by omega]
    · rw [(passArcs_ends hd).2]
      simp [passGrading, crossingGrading, hfix 1 (by omega), hfix 2 le_rfl, show d ≠ 0 by omega]
    · rw [passArcs_inr hd h]
      have : 2 ≤ Equiv.swap (d + 2) (d + 2 + 1) s := by
        rw [Equiv.swap_apply_def]; split_ifs <;> omega
      simp [passGrading, crossingGrading, Nat.sub_add_cancel this]

/-- Below the minimum the corner reads the same upward points. -/
theorem mem_crossed_iff (hd : 1 ≤ d) {t : ℕ} (ht : 1 ≤ t) :
    t + 2 ∈ S.image (Equiv.swap (d + 2) (d + 2 + 1)) ↔
      t ∈ (minimumPoints 1 S).image (Equiv.swap d (d + 1)) := by
  rw [← minimumPoints_one_image_swap hd S, mem_minimumPoints_one ht]

/-- The gradings of a corner are those of the corner below the minimum. -/
theorem corner_passGradings (hd : 1 ≤ d) (q : Corner) :
    q.maslov ((minimumPoints 1 S).image (Equiv.swap d (d + 1))) d =
        q.maslov (S.image (Equiv.swap (d + 2) (d + 2 + 1))) (d + 2) ∧
      q.alexander ((minimumPoints 1 S).image (Equiv.swap d (d + 1))) d =
        q.alexander (S.image (Equiv.swap (d + 2) (d + 2 + 1))) (d + 2) := by
  have h1 := mem_crossed_iff (S := S) hd hd
  have h2 := mem_crossed_iff (S := S) hd (show 1 ≤ d + 1 by omega)
  simp only [Corner.maslov, Corner.alexander, Corner.betweenOutgoing, Corner.positiveSign,
    show d + 2 + 1 = d + 1 + 2 by omega] at h1 h2 ⊢
  simp [h1, h2]

/-- The Alexander grading of a corner is the sum of the grading over the arcs. -/
theorem alexander_eq_sum_passGrading (hd : 1 ≤ d) (hdm : d + 3 ≤ m) (q : Corner) :
    q.alexander (S.image (Equiv.swap (d + 2) (d + 2 + 1))) (d + 2) =
      (∑ p ∈ boundaryPoints (m - 2) m, passGrading S d q p) / 2 := by
  rw [alexander_eq_sum_crossingGrading (m := m) (by omega) (by omega)]
  congr 1
  simp only [boundaryPoints, Finset.sum_disjSum]
  congr 1
  · rw [show ∑ u ∈ Finset.Icc 1 (m - 2), passGrading S d q (Sum.inl u) =
      ∑ t ∈ (Finset.Icc 1 (m - 2)).image (· + 2),
        crossingGrading (S.image (Equiv.swap (d + 2) (d + 2 + 1))) (d + 2) q (Sum.inl t) from
        (Finset.sum_image (g := (· + 2)) (f := fun t => crossingGrading
          (S.image (Equiv.swap (d + 2) (d + 2 + 1))) (d + 2) q (Sum.inl t))
          fun a _ b _ e => by simpa using e).symm]
    refine (Finset.sum_subset (fun t ht => ?_) fun t ht hn => ?_).symm
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ht
      have := Finset.mem_Icc.1 hu
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    · have := Finset.mem_Icc.1 ht
      have : t ≤ 2 := by
        by_contra h
        exact hn (Finset.mem_image.2 ⟨t - 2, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩)
      simp [crossingGrading, show t ≠ d + 2 by omega, show t ≠ d + 2 + 1 by omega]

/-- The two legs of the minimum above the crossing are those below it. -/
theorem legs_crossed (hd : 1 ≤ d) (h12 : 1 ∈ S ↔ 2 ∉ S) :
    1 ∈ S.image (Equiv.swap (d + 2) (d + 2 + 1)) ↔
      1 + 1 ∉ S.image (Equiv.swap (d + 2) (d + 2 + 1)) := by
  have h : ∀ t, t ≤ 2 → (t ∈ S.image (Equiv.swap (d + 2) (d + 2 + 1)) ↔ t ∈ S) := fun t ht => by
    conv_lhs => rw [← Equiv.swap_apply_of_ne_of_ne (a := d + 2) (b := d + 2 + 1) (x := t)
      (by omega) (by omega)]
    exact (Equiv.injective _).mem_finset_image
  rw [h 1 (by omega), h (1 + 1) le_rfl]
  exact h12

/-- The product with the crossing above is a type DA bimodule. -/
theorem minimumBelowCrossing_isDABimodule (hd : 1 ≤ d) (hdm : d + 3 ≤ m)
    (hS : S ⊆ Finset.Icc 1 m) (h12 : 1 ∈ S ↔ 2 ∉ S) :
    (minimumBelowCrossing m k S d).IsDABimodule := by
  have hT : S.image (Equiv.swap (d + 2) (d + 2 + 1)) ⊆ Finset.Icc 1 m := fun t ht => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ht
    have := Finset.mem_Icc.1 (hS ha)
    rw [Finset.mem_Icc, Equiv.swap_apply_def]
    split_ifs <;> omega
  have hM := minimum_one_isDABimodule (k := k) hT (by omega) (legs_crossed hd h12)
  rw [minimumPoints_one_image_swap hd S] at hM
  exact (settled_of_through positiveCrossing_isDABimodule
    (positiveCrossing_isGradedBy (by omega) (by omega))
    ⟨fun t _ => ⟨_, rfl⟩, fun t _ => ⟨_, rfl⟩⟩).isDABimodule_box hM positiveCrossing_isDABimodule

/-- The product with the crossing below is a type DA bimodule. -/
theorem crossingBelowMinimum_isDABimodule (hdm : d + 3 ≤ m) (hS : S ⊆ Finset.Icc 1 m)
    (h12 : 1 ∈ S ↔ 2 ∉ S) : (crossingBelowMinimum m k S d).IsDABimodule :=
  (settled_of_length 2 fun X as Y h => CrossingLocal.op_long X Y as h).isDABimodule_box
    positiveCrossing_isDABimodule (minimum_one_isDABimodule hS (by omega) h12)

/-- Balance at the points below gives balance on every arc when the two ends of the minimum have
equal weights. -/
theorem passBalance (hd : 1 ≤ d) (hdm : d + 3 ≤ m) (h12 : 1 ∈ S ↔ 2 ∉ S) {x y : Corner}
    {f g : ℕ → ℕ} (hends : f 1 = f 2)
    (h : ∀ u ∈ Finset.Icc 1 (m - 2), passGrading S d x (Sum.inl u) +
        (if Equiv.swap (d + 2) (d + 2 + 1) (u + 2) ∈ S then -1 else 1) *
          ((f (Equiv.swap (d + 2) (d + 2 + 1) (u + 2)) : ℚ) / 2) =
      passGrading S d y (Sum.inl u) +
        (if u ∈ (minimumPoints 1 S).image (Equiv.swap d (d + 1)) then -1 else 1) *
          ((g u : ℚ) / 2))
    {p : ℕ ⊕ ℕ} (hp : p ∈ boundaryPoints (m - 2) m) :
    passGrading S d x p + arcWeight ((minimumPoints 1 S).image (Equiv.swap d (d + 1))) S
        (passArcs d) (Sum.elim 0 f) p =
      passGrading S d y p + arcWeight ((minimumPoints 1 S).image (Equiv.swap d (d + 1))) S
        (passArcs d) (Sum.elim g 0) p := by
  rcases p with u | s
  · have hu := Finset.inl_mem_disjSum.1 hp
    have := h u hu
    simp only [arcWeight, passArcs_inl (Finset.mem_Icc.1 hu).1, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, Nat.cast_zero, zero_div, mul_zero, zero_add, add_zero]
    linarith
  · have hs := Finset.mem_Icc.1 (Finset.inr_mem_disjSum.1 hp)
    have e := passGrading_arc (S := S) hd x hp
    have e' := passGrading_arc (S := S) hd y hp
    rcases (show s = 1 ∨ s = 2 ∨ 3 ≤ s by omega) with rfl | rfl | h3
    · simp only [arcWeight, (passArcs_ends hd).1, Sum.elim_inr, Pi.zero_apply,
        Nat.cast_zero, zero_div, mul_zero, add_zero, hends, passGrading,
        crossingGrading, Sum.map_inr, id]
      have h1 : Equiv.swap (d + 2) (d + 2 + 1) 1 = 1 :=
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
      by_cases hm : 1 ∈ S <;>
        simp [hm, h1] <;>
        simp_all
    · simp only [arcWeight, (passArcs_ends hd).2, Sum.elim_inr, Pi.zero_apply,
        Nat.cast_zero, zero_div, mul_zero, add_zero, hends, passGrading,
        crossingGrading, Sum.map_inr, id]
      have h1 : Equiv.swap (d + 2) (d + 2 + 1) 2 = 2 :=
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
      by_cases hm : 1 ∈ S <;>
        simp [hm, h1, show d ≠ 0 by omega] <;>
        simp_all
    · set u := Equiv.swap (d + 2) (d + 2 + 1) s - 2 with hu
      have hsu : 3 ≤ Equiv.swap (d + 2) (d + 2 + 1) s ∧ Equiv.swap (d + 2) (d + 2 + 1) s ≤ m := by
        rw [Equiv.swap_apply_def]; split_ifs <;> omega
      have hum : u ∈ Finset.Icc 1 (m - 2) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
      have hback : passArcs d (Sum.inl u) = Sum.inr s := by
        rw [passArcs_inl (by omega), hu, Nat.sub_add_cancel (by omega), Equiv.swap_apply_self]
      have hWs : passArcs d (Sum.inr s) = Sum.inl u := passArcs_inr hd h3
      have := h u hum
      rw [hWs] at e e'
      rw [hu, Nat.sub_add_cancel (by omega), Equiv.swap_apply_self, ← hu] at this
      simp only [arcWeight, hWs, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Nat.cast_zero,
        zero_div, mul_zero, zero_add, add_zero, ← e, ← e'] at this ⊢
      linarith

/-- The weights at the ends of the minimum and at the points it moves, along the steps of a
minimum. -/
theorem minimum_path_weights {T : Finset ℕ} (h12 : 1 ∈ T ↔ 1 + 1 ∉ T)
    (steps : List (firstMinimum m k (minimumPoints 1 T) T).Step) (h h' : MinGen m k)
    (hc : (firstMinimum m k (minimumPoints 1 T) T).pathCoeff h steps h' ≠ 0) :
    (∀ t, 1 ≤ t → inputWeight (steps.map fun s => s.1).flatten (t + 2) =
        inputWeight ((firstMinimum m k (minimumPoints 1 T) T).outputsOf steps) t) ∧
      inputWeight (steps.map fun s => s.1).flatten 1 =
        inputWeight (steps.map fun s => s.1).flatten 2 := by
  refine path_induction (Y := firstMinimum m k (minimumPoints 1 T) T)
    (fun _ u l _ => (∀ t, 1 ≤ t → inputWeight u (t + 2) = inputWeight l t) ∧
      inputWeight u 1 = inputWeight u 2)
    (fun _ => ⟨fun _ _ => rfl, rfl⟩)
    (fun g u b z v l _ hb hv => ?_) steps h h' (by convert hc)
  obtain ⟨-, -, hw, he, -⟩ := firstMinimum_term rfl h12 hb
  simp only [inputWeight_append, Pi.add_apply]
  refine ⟨fun t ht => ?_, by rw [he, hv.2]⟩
  rw [← hw t ht, hv.1 t ht]
  simp [inputWeight]

/-- The operations of the product with the crossing above have degree minus one. -/
theorem hasDegree_minimumBelowCrossing (hd : 1 ≤ d) (hdm : d + 3 ≤ m)
    (hS : S ⊆ Finset.Icc 1 m) (h12 : 1 ∈ S ↔ 2 ∉ S) (g : (minimumBelowCrossing m k S d).Gen)
    (as : List (PureElement m k S)) (h : (minimumBelowCrossing m k S d).Gen)
    (c : PureElement (m - 2) (k - 1) ((minimumPoints 1 S).image (Equiv.swap d (d + 1))))
    (hc : coeff ((minimumBelowCrossing m k S d).op g as h) c ≠ 0) :
    HasDegree (minimumBelowCrossing m k S d) (passArcs d)
      (fun x => passGrading S d x.1.2.corner) (-1) g (inputWeight as) (wordDegree as) h c := by
  have hB := minimumBelowCrossing_isDABimodule (k := k) hd hdm hS h12
  refine ⟨(hB.outgoing g as h c hc).1, (hB.outgoing g as h c hc).2, ?_, fun p hp => ?_⟩
  · have := hB.maslov_op g as h c hc
    simp only [wordDegree]
    linarith
  obtain ⟨steps, hfl, hpath, hX⟩ := exists_steps_of_box hc
  obtain ⟨-, -, hw, he, -⟩ := firstMinimum_term (minimumPoints_one_image_swap hd S).symm
    (legs_crossed hd h12) hX
  have hgr : ∀ (x : CrossingState m k (d + 2)) (us : List (PureElement m k S))
      (y : CrossingState m k (d + 2)) (b : PureElement m k _),
      coeff ((positiveCrossing m k S (d + 2)).op x us y) b ≠ 0 → _ :=
    fun x us y b hb => positiveCrossing_balance hb
  have hstrand : ∀ t ∈ Finset.Icc 1 m,
      crossingGrading (S.image (Equiv.swap (d + 2) (d + 2 + 1))) (d + 2) g.1.2.corner (Sum.inl t) +
        (if Equiv.swap (d + 2) (d + 2 + 1) t ∈ S then -1 else 1) *
          ((inputWeight as (Equiv.swap (d + 2) (d + 2 + 1) t) : ℚ) / 2) =
      crossingGrading (S.image (Equiv.swap (d + 2) (d + 2 + 1))) (d + 2) h.1.2.corner (Sum.inl t) +
        (if t ∈ S.image (Equiv.swap (d + 2) (d + 2 + 1)) then -1 else 1) *
          ((inputWeight ((positiveCrossing m k S (d + 2)).outputsOf steps) t : ℚ) / 2) := by
    intro t ht
    have := through_balance (W := crossingArcs (d + 2))
      (gr := fun x : CrossingState m k (d + 2) =>
        crossingGrading (S.image (Equiv.swap (d + 2) (d + 2 + 1))) (d + 2) x.corner)
      hgr ht (s := Equiv.swap (d + 2) (d + 2 + 1) t) rfl steps _ _ hpath
    rwa [hfl] at this
  refine passBalance hd hdm h12 ?_ (fun u hu => ?_) hp
  · have hlow : ∀ t, 1 ≤ t → t ≤ 2 →
        inputWeight ((positiveCrossing m k S (d + 2)).outputsOf steps) t = inputWeight as t :=
      fun t h1 h2 => by
      have hsw : Equiv.swap (d + 2) (d + 2 + 1) t = t :=
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
      have hmem : t ∈ S.image (Equiv.swap (d + 2) (d + 2 + 1)) ↔ t ∈ S := by
        conv_lhs => rw [← hsw]
        exact (Equiv.injective _).mem_finset_image
      have := hstrand t (Finset.mem_Icc.2 ⟨h1, by omega⟩)
      simp only [crossingGrading, Sum.elim_inl, show t ≠ d + 2 by omega,
        show t ≠ d + 2 + 1 by omega, if_false, hsw, hmem] at this
      have e : (inputWeight as t : ℚ) =
          (inputWeight ((positiveCrossing m k S (d + 2)).outputsOf steps) t : ℚ) := by
        split_ifs at this <;> linarith
      exact_mod_cast e.symm
    rw [← hlow 1 le_rfl (by omega), ← hlow 2 (by omega) le_rfl]
    exact he
  · have hu' := Finset.mem_Icc.1 hu
    have := hstrand (u + 2) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    rw [hw u hu'.1]
    simp only [passGrading, Sum.map_inl, ← mem_crossed_iff (S := S) hd hu'.1]
    exact this

/-- The operations of the product with the crossing below have degree minus one. -/
theorem hasDegree_crossingBelowMinimum (hd : 1 ≤ d) (hdm : d + 3 ≤ m)
    (hS : S ⊆ Finset.Icc 1 m) (h12 : 1 ∈ S ↔ 2 ∉ S) (g : (crossingBelowMinimum m k S d).Gen)
    (as : List (PureElement m k S)) (h : (crossingBelowMinimum m k S d).Gen)
    (c : PureElement (m - 2) (k - 1) ((minimumPoints 1 S).image (Equiv.swap d (d + 1))))
    (hc : coeff ((crossingBelowMinimum m k S d).op g as h) c ≠ 0) :
    HasDegree (crossingBelowMinimum m k S d) (passArcs d)
      (fun x => passGrading S d x.1.1.corner) (-1) g (inputWeight as) (wordDegree as) h c := by
  have hB := crossingBelowMinimum_isDABimodule (k := k) hdm hS h12
  refine ⟨(hB.outgoing g as h c hc).1, (hB.outgoing g as h c hc).2, ?_, fun p hp => ?_⟩
  · have := hB.maslov_op g as h c hc
    simp only [wordDegree]
    linarith
  obtain ⟨steps, hfl, hpath, hX⟩ := exists_steps_of_box hc
  obtain ⟨hw, he⟩ := minimum_path_weights h12 steps g.1.2 h.1.2 (by convert hpath)
  rw [hfl] at hw he
  refine passBalance hd hdm h12 he (fun u hu => ?_) hp
  have hu' := Finset.mem_Icc.1 hu
  have hshift : Equiv.swap (d + 2) (d + 2 + 1) (u + 2) = Equiv.swap d (d + 1) u + 2 := by
    simp only [Equiv.swap_apply_def]; split_ifs <;> omega
  have hpos : 1 ≤ Equiv.swap d (d + 1) u := by
    rw [Equiv.swap_apply_def]; split_ifs <;> omega
  have hb := positiveCrossing_balance hX (Sum.inl u) (Finset.inl_mem_disjSum.2 hu)
  simp only [crossingArcs, Sum.elim_inl, Sum.elim_inr, mul_zero, zero_add, add_zero,
    ← hw _ hpos, ← hshift, mem_minimumPoints_one hpos] at hb
  have hgrade : ∀ q : Corner,
      crossingGrading ((minimumPoints 1 S).image (Equiv.swap d (d + 1))) d q (Sum.inl u) =
        passGrading S d q (Sum.inl u) := fun q => by
    simp only [passGrading, crossingGrading, Sum.map_inl, Sum.elim_inl,
      ← mem_crossed_iff (S := S) hd hd, ← mem_crossed_iff (S := S) hd (show 1 ≤ d + 1 by omega),
      show d + 2 + 1 = d + 1 + 2 by omega, Nat.add_right_cancel_iff]
  rw [hgrade, hgrade] at hb
  exact hb

end BorderedKnot
