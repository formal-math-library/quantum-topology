import Canon.Bordism.OpenClosed.CycleCap
import Canon.Lemmas.OpenClosedTFT.AnnulusCycle
import Canon.Lemmas.OpenClosedTFT.DisjointCylinders

/-!
# Tests of the cycle caps

* The annulus with one, two or three intervals is `A(1)`, `A(2)`, `A(3)`; the three intervals
  listed in the order of the boundary orientation, instead of against it, are no `A(3)`.
* The intervals of an `A(q)` may be renumbered cyclically; the cylinder is no `A(q)`; the single
  interval of `A(1)` has its two ends joined by free boundary.
-/

noncomputable section

namespace OpenClosedBorderedSurface.CycleCapSanity

open Set Surface.CutExamples OpenClosedAnnulus OpenClosedTopologicalFieldTheory
open scoped Manifold ContDiff

/-- The annulus with `q ≤ 3` intervals, listed against the boundary orientation, is `A(q)`. -/
theorem isCycleCap_cycle :
    ∀ (q : ℕ) (hq : 0 < q) (hq3 : q ≤ 3),
      IsCycleCap q (cycle q hq hq3) (cycleInc q) (cycleOut q) := by
  intro q hq hq3
  refine ⟨hq, isEnumeration_cycle hq hq3, rfl, ⟨annulusHomeomorph⟩, fun i => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
  obtain ⟨a, ha, hrot, hi⟩ : ∃ (a : ℕ) (ha : a < n + 1),
      cycleInc (n + 1) (finRotate (n + 1) i) = cycleString (n + 1) ⟨a, ha⟩ ∧
        (cycleInc (n + 1) i : ℕ) = if a + 1 = n + 1 then 0 else 2 * (a + 1) := by
    refine ⟨n - i, by omega, Fin.ext ?_, ?_⟩
    · simp only [cycleInc, cycleString, coe_finRotate]
      rcases eq_or_ne i (Fin.last n) with rfl | h
      · simp
      · have : (i : ℕ) ≠ n := fun e => h (Fin.ext e)
        simp only [h, if_false]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
    · simp only [cycleInc, cycleString, sub_mod_eq i.isLt]
      split_ifs <;> omega
  have hlt : 2 * a + 1 < 2 * (n + 1) := by omega
  have hlt' : 2 * a + 1 + 1 ≤ 2 * (n + 1) := by omega
  have hp1 : (cycle (n + 1) hq hq3).piece (cycleInc (n + 1) (finRotate (n + 1) i)) = _ :=
    (congrArg (cyclePiece (n + 1)) hrot).trans
      (cyclePiece_of_lt (k := cycleString (n + 1) ⟨a, ha⟩)
        (show 2 * a < 2 * (n + 1) by omega))
  have hp2 : (cycle (n + 1) hq hq3).piece (cycleInc (n + 1) i) = _ :=
    cyclePiece_of_lt (k := cycleInc (n + 1) i) (by rw [hi]; split_ifs <;> omega)
  refine ⟨⟨2 * a + 1, Nat.lt_succ_of_lt hlt⟩, _, _, _, _, _, _, ?_, hp1, hp2, ?_, ?_⟩
  · exact if_pos (by simp)
  · rw [show (cycle (n + 1) hq hq3).piece ⟨2 * a + 1, Nat.lt_succ_of_lt hlt⟩ = _ from cyclePiece_of_lt hlt]
    exact left_mem_annulusEdge
      (cycleAngle_le hq3 (show 2 * a + 1 ≤ 2 * a + 1 + 1 by omega) hlt')
  · rw [show (cycle (n + 1) hq hq3).piece ⟨2 * a + 1, Nat.lt_succ_of_lt hlt⟩ = _ from cyclePiece_of_lt hlt, hi]
    split_ifs with h
    · rw [cycleAngle_zero hq, ← annulusPt_two_pi]
      show annulusPt _ ∈ annulusEdge (cycleAngle _ (2 * a + 1)) (cycleAngle _ (2 * a + 1 + 1))
      rw [show 2 * a + 1 + 1 = 2 * (n + 1) by omega, cycleAngle_last]
      exact right_mem_annulusEdge
        ((cycleAngle_le hq3 hlt.le le_rfl).trans (cycleAngle_last _).le)
    · show annulusPt _ ∈ annulusEdge (cycleAngle _ (2 * a + 1)) (cycleAngle _ (2 * a + 1 + 1))
      rw [show 2 * a + 1 + 1 = 2 * (a + 1) by omega]
      exact right_mem_annulusEdge (cycleAngle_le hq3 (by omega) (by omega))

/-- A cozipper exists. -/
theorem exists_isCycleCap_one :
    ∃ (S : OpenClosedBorderedSurface.{0} Unit) (inc : Fin 1 → Fin S.n) (out : Fin 1 → Fin S.n),
      IsCycleCap 1 S inc out :=
  ⟨_, _, _, isCycleCap_cycle 1 (by decide) (by decide)⟩

/-- Listed along the boundary orientation the three intervals do not make an `A(3)`: no free arc
leads from the end of the second to the start of the first. -/
theorem not_isCycleCap_cycleString :
    ¬ IsCycleCap 3 (cycle 3 (by decide) (by decide)) (cycleString 3) (cycleOut 3) := by
  rintro ⟨-, -, -, -, h⟩
  obtain ⟨k, I, I', x, y, x', y', hk, h1, h2, hy, hx'⟩ := h 0
  have hk1 : (k : ℕ) % 2 = 1 := by
    have hk' : cycleLabel 3 k = some () := hk
    simp only [cycleLabel] at hk'
    split_ifs at hk'
    assumption
  have hk6 : (k : ℕ) < 6 := by
    have : (k : ℕ) < 7 := k.isLt
    omega
  have hr : finRotate 3 (0 : Fin 3) = 1 := by decide
  rw [hr, show (cycle 3 (by decide) (by decide)).piece (cycleString 3 1) = _ from
    cyclePiece_of_lt (k := cycleString 3 1) (by decide)] at h1
  rw [show (cycle 3 (by decide) (by decide)).piece (cycleString 3 0) = _ from
    cyclePiece_of_lt (k := cycleString 3 0) (by decide)] at h2
  have ey : annulusPt (cycleAngle 3 ((cycleString 3 1 : Fin 7) + 1 : ℕ)) = y :=
    (Prod.ext_iff.1 (Sum.inr_injective (Prod.ext_iff.1 h1).2)).2
  have ex : annulusPt (cycleAngle 3 ((cycleString 3 0 : Fin 7) : ℕ)) = x' :=
    (Prod.ext_iff.1 (Sum.inr_injective (Prod.ext_iff.1 h2).2)).1
  rw [← ey, show (cycle 3 (by decide) (by decide)).piece k = _ from cyclePiece_of_lt hk6] at hy
  rw [← ex, show (cycle 3 (by decide) (by decide)).piece k = _ from cyclePiece_of_lt hk6] at hx'
  have hpi := Real.pi_gt_three
  obtain ⟨t, ht, et⟩ := hy
  obtain ⟨u, hu, eu⟩ := hx'
  simp [cycleAngle, cycleString, hk6] at ht hu et eu
  interval_cases hkv : (k : ℕ) <;> norm_num at ht hu hk1 <;>
    first
      | (rcases annulusPt_eq_cases (s := t) (t := 3) ⟨by linarith, by linarith⟩
          ⟨by norm_num, by linarith⟩ et with h | ⟨h, h'⟩ | ⟨h, h'⟩ <;> linarith)
      | (rcases annulusPt_eq_cases (s := u) (t := 0) ⟨by linarith, by linarith⟩
          ⟨by norm_num, by linarith⟩ eu with h | ⟨h, h'⟩ | ⟨h, h'⟩ <;> linarith)

/-- The intervals of an `A(q)` may be renumbered cyclically. -/
theorem isCycleCap_rotate {q : ℕ} {S : OpenClosedBorderedSurface.{0} Unit}
    {inc : Fin q → Fin S.n} {out : Fin 1 → Fin S.n} (h : IsCycleCap q S inc out) :
    IsCycleCap q S (inc ∘ finRotate q) out := by
  obtain ⟨hq, ⟨h1, h2, h3, h4, h5, h6⟩, hn, hW, hc⟩ := h
  refine ⟨hq, ⟨h1.comp (finRotate q).injective, h2, fun i => h3 _, h4, fun k s hk => ?_, h6⟩, hn,
    hW, fun i => hc (finRotate q i)⟩
  obtain ⟨i, rfl⟩ := h5 k s hk
  exact ⟨(finRotate q).symm i, congrArg inc ((finRotate q).apply_symm_apply i)⟩

/-- A cylinder has too few pieces to be an `A(q)`. -/
theorem not_isCycleCap_twoCircles (q : ℕ) (ε : Fin 2 → Bool) (l : Fin 2 → Option Unit)
    (inc : Fin q → Fin 2) (out : Fin 1 → Fin 2) :
    ¬ IsCycleCap q (twoCircles ε l) inc out := by
  rintro ⟨hq, -, hn, -⟩
  have : 2 = 2 * q + 1 := hn
  omega

/-- In `A(1)` free boundary joins the two ends of the one interval. -/
theorem exists_free_arc {S : OpenClosedBorderedSurface.{0} Unit} {inc out : Fin 1 → Fin S.n}
    (h : IsCycleCap 1 S inc out) :
    ∃ k, S.label k = some () ∧ (S.piece (inc 0)).ends ⊆ (S.piece k).carrier := by
  obtain ⟨-, -, -, -, hc⟩ := h
  obtain ⟨k, I, I', x, y, x', y', hk, h1, h2, hy, hx'⟩ := hc 0
  rw [show finRotate 1 0 = (0 : Fin 1) from Subsingleton.elim _ _, h2] at h1
  simp only [Prod.mk.injEq, Sum.inr.injEq] at h1
  refine ⟨k, hk, ?_⟩
  rw [h2]
  rintro z (rfl | rfl)
  · exact hx'
  · exact h1.2.2 ▸ hy

end OpenClosedBorderedSurface.CycleCapSanity

end
