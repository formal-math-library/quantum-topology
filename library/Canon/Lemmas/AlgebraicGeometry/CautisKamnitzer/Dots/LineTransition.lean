/-
Change of coordinates between the two charts around the line of a cap.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.DeformedUniversal

/-!
# The two charts around a line of chains of length two

The chains of length two with `z L 2 = 0` form a projective line, covered by the stack charts of
the two words with distinct letters.  For a deformed chain framed by both the first coordinates are
inverse and the second change by a square and a term in the difference of the parameters.

## Main results

* `CautisKamnitzer.HasStepCoords.swap`, `CautisKamnitzer.isStackFramed_swap`
-/

noncomputable section

open Matrix

namespace CautisKamnitzer

open Submodule

variable {A : Type} [CommRing A] {N : ℕ} {a b : Fin 2} {w w' : ℕ → Fin 2}
  {p : ℕ → A} {L : ℕ → Submodule A (Fin 2 × Fin N → A)}

/-- The words with first letter `a` and second letter `b`. -/
def IsWordPair (w : ℕ → Fin 2) (a b : Fin 2) : Prop := w 0 = a ∧ w 1 = b ∧ a ≠ b

theorem IsWordPair.stack_zero (hw : IsWordPair w a b) (hn : 1 ≤ N) :
    stack w hn 0 = (a, ⟨0, hn⟩) := Prod.ext hw.1 (Fin.ext rfl)

theorem IsWordPair.stack_two (hw : IsWordPair w a b) (hn : 2 ≤ N) :
    stack w hn 0 = (a, ⟨0, by omega⟩) ∧ stack w hn 1 = (b, ⟨0, by omega⟩) := by
  refine ⟨Prod.ext hw.1 (Fin.ext rfl), Prod.ext hw.2.1 (Fin.ext ?_)⟩
  show height w 1 (w 1) = 0
  rw [height_succ, hw.1, hw.2.1, if_neg hw.2.2]
  rfl

/-- **The other chart.** If the first coordinate is a unit the chain is framed there too. -/
theorem isStackFramed_swap (hn : 2 ≤ N) (hw : IsWordPair w a b)
    (hw' : IsWordPair w' b a) (hf : IsStackFramed w hn L) {t : Fin 2 → A}
    (ht : HasStepCoords w hn L t) (h0 : IsUnit (t 0)) : IsStackFramed w' hn L := by
  intro k hk
  interval_cases k
  · obtain ⟨M, hM⟩ := hf 0 (by omega)
    rw [show stack w' (show 0 ≤ N by omega) = stack w (show 0 ≤ N by omega) from
      funext fun l => l.elim0]
    exact ⟨M, hM⟩
  · obtain ⟨M, hM⟩ := hf 1 (by omega)
    refine hM.isFramed_iff.2 ?_
    rw [det_fin_one, submatrix_apply, id_eq, hw'.stack_zero (by omega)]
    obtain ⟨v, hv, -, hv1, hvt⟩ := ht 0
    have h1 := congrFun (hM.mem_iff.1 hv) (b, ⟨0, by omega⟩)
    rw [mulVec, dotProduct, Fin.sum_univ_one, Function.comp_apply, hw.stack_zero (by omega)] at h1
    have e1 : v (a, ⟨0, by omega⟩) = 1 := by
      rw [← hv1]
      exact congrArg v (Prod.ext hw.1.symm (Fin.ext rfl))
    have e2 : v (b, ⟨0, by omega⟩) = t 0 := by
      rw [← hvt]
      refine congrArg v (Prod.ext ?_ (Fin.ext rfl))
      show b = 1 - w 0
      rw [hw.1]
      have := hw.2.2
      omega
    rw [e1, mul_one, e2] at h1
    rwa [h1]
  · obtain ⟨M, hM⟩ := hf 2 (by omega)
    refine hM.isFramed_iff.2 ?_
    have hone (r r' : Fin 2) : M (stack w hn r) r' = (1 : Matrix (Fin 2) (Fin 2) A) r r' :=
      congrFun (congrFun hM.1 r) r'
    rw [det_fin_two, submatrix_apply, submatrix_apply, submatrix_apply, submatrix_apply,
      id_eq, id_eq, (hw'.stack_two hn).1, (hw'.stack_two hn).2, ← (hw.stack_two hn).1,
      ← (hw.stack_two hn).2, hone, hone, hone, hone]
    simp

/-- **The change of coordinates.** -/
theorem HasStepCoords.swap (hn : 2 ≤ N) (hL : IsDeformedChain 2 p L) (hw : IsWordPair w a b)
    (hw' : IsWordPair w' b a) (hf : IsStackFramed w hn L) (hf' : IsStackFramed w' hn L)
    {t t' : Fin 2 → A} (ht : HasStepCoords w hn L t) (ht' : HasStepCoords w' hn L t') :
    t 0 * t' 0 = 1 ∧ t' 1 = -(t 0 * t 0 * t 1) + (p 0 - p 1) * t 0 := by
  have hab := hw.2.2
  have ha : 1 - a = b := by omega
  have hb : 1 - b = a := by omega
  let E (c : Fin 2) (j : ℕ) (hj : j < 2) : Fin 2 × Fin N := (c, ⟨j, lt_of_lt_of_le hj hn⟩)
  obtain ⟨u, hu, -, hu1, hut⟩ := ht 0
  obtain ⟨v, hv, hv0, hv1, hvt⟩ := ht 1
  obtain ⟨u', hu', -, hu1', hut'⟩ := ht' 0
  obtain ⟨v', hv', hv0', hv1', hvt'⟩ := ht' 1
  have top0 {w : ℕ → Fin 2} (c : Fin 2) :
      top (isStack_stack w (show 0 < N by omega)) c = E c 0 (by omega) := rfl
  have top1 {w : ℕ → Fin 2} {a b : Fin 2} (hw : IsWordPair w a b) :
      top (isStack_stack w (show 1 < N by omega)) b = E b 0 (by omega) ∧
        top (isStack_stack w (show 1 < N by omega)) a = E a 1 (by omega) := by
    constructor <;> refine Prod.ext rfl (Fin.ext ?_)
    · show height w 1 b = 0
      rw [height_succ, hw.1, if_neg hw.2.2]
      rfl
    · show height w 1 a = 1
      rw [height_succ, hw.1, if_pos rfl]
      rfl
  simp only [Fin.val_zero, hw.1, hw'.1, ha, hb] at hu1 hut hu1' hut'
  simp only [Fin.val_one, hw.2.1, hw'.2.1, ha, hb] at hv1 hvt hv1' hvt'
  rw [top0] at hu1 hut hu1' hut'
  rw [(top1 hw).1] at hv1
  rw [(top1 hw).2] at hvt
  rw [(top1 hw').1] at hv1'
  rw [(top1 hw').2] at hvt'
  have hva : v (E a 0 (by omega)) = 0 := by
    refine (congrArg v ?_).trans (congrFun hv0 ⟨0, Nat.one_pos⟩)
    exact (hw.stack_zero (by omega)).symm
  have hvb' : v' (E b 0 (by omega)) = 0 := by
    refine (congrArg v' ?_).trans (congrFun hv0' ⟨0, Nat.one_pos⟩)
    exact (hw'.stack_zero (by omega)).symm
  obtain ⟨M₁, hM₁⟩ := hf 1 (by omega)
  obtain ⟨M₁', hM₁'⟩ := hf' 1 (by omega)
  obtain ⟨M₂', hM₂'⟩ := hf' 2 le_rfl
  -- the vectors of the line
  have eu : u = t 0 • u' := by
    refine sub_eq_zero.1 (hM₁'.eq_zero_of_comp (sub_mem hu (smul_mem _ _ hu')) (funext fun l => ?_))
    rw [Subsingleton.elim l 0, Function.comp_apply, hw'.stack_zero (by omega)]
    show u (E b 0 (by omega)) - t 0 * u' (E b 0 (by omega)) = 0
    rw [hut, hu1', mul_one, sub_self]
  have h00 : t 0 * t' 0 = 1 := by
    have h1 := congrFun eu (E a 0 (by omega))
    rw [Pi.smul_apply, hu1, smul_eq_mul, hut'] at h1
    exact h1.symm
  refine ⟨h00, ?_⟩
  -- the entries in the row above
  have hzu : u (E b 1 (by omega)) = p 0 * t 0 := by
    have h1 := (hL.2 0 (by omega)).2 u hu
    rw [hL.1, Submodule.mem_bot] at h1
    have h2 := congrFun h1 (E b 0 (by omega))
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      shift_apply_of_lt u b ⟨0, by omega⟩ (show 0 + 1 < N by omega), Pi.zero_apply, sub_eq_zero]
      at h2
    rw [← hut]
    exact h2
  have hzv : v (E b 1 (by omega)) = t 1 * t 0 + p 1 := by
    have h1 := (hL.2 1 (by omega)).2 v hv
    have h2 : shift A N v - p 1 • v = t 1 • u := by
      refine sub_eq_zero.1 (hM₁.eq_zero_of_comp (sub_mem h1 (smul_mem _ _ hu)) (funext fun l => ?_))
      rw [Subsingleton.elim l 0, Function.comp_apply, hw.stack_zero (by omega), Pi.sub_apply,
        Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        shift_apply_of_lt v a ⟨0, by omega⟩ (show 0 + 1 < N by omega)]
      show v (E a 1 (by omega)) - p 1 * v (E a 0 (by omega)) - t 1 * u (E a 0 (by omega)) = 0
      rw [hvt, hva, hu1, mul_zero, sub_zero, mul_one, sub_self]
    have h3 := congrFun h2 (E b 0 (by omega))
    rw [Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      shift_apply_of_lt v b ⟨0, by omega⟩ (show 0 + 1 < N by omega), hv1, mul_one, hut,
      sub_eq_iff_eq_add] at h3
    exact h3
  have ev : v' = u - t 0 • v := by
    refine sub_eq_zero.1 (hM₂'.eq_zero_of_comp
      (sub_mem hv' (sub_mem ((hL.2 1 (by omega)).1 hu) (smul_mem _ _ hv))) (funext fun l => ?_))
    fin_cases l
    · show v' (stack w' _ 0) - (u (stack w' _ 0) - t 0 * v (stack w' _ 0)) = 0
      rw [(hw'.stack_two hn).1]
      show v' (E b 0 (by omega)) - (u (E b 0 (by omega)) - t 0 * v (E b 0 (by omega))) = 0
      rw [hvb', hut, hv1, mul_one, sub_self, sub_zero]
    · show v' (stack w' _ 1) - (u (stack w' _ 1) - t 0 * v (stack w' _ 1)) = 0
      rw [(hw'.stack_two hn).2]
      show v' (E a 0 (by omega)) - (u (E a 0 (by omega)) - t 0 * v (E a 0 (by omega))) = 0
      rw [hv1', hu1, hva, mul_zero, sub_zero, sub_self]
  rw [← hvt', ev, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hzu, hzv]
  ring

end CautisKamnitzer

end
