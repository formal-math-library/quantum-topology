import Canon.FockGoncharov.CanonicalX.Proofs.Duality.StableChart.FlipSegment
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Tropical
import Mathlib.Data.Int.LeastGreatest

/-!
# Stable charts of a closed curve with one leg

In the chart of a point `a` of the `A`-space with one leg the shear is `M` at an edge `k`, `-M`
at the edge that follows `k` at one of its ends, and zero elsewhere (`OneLeg`). The only positive
flip gives a chart of the same kind. If along the positive words the pairing with an `X`-point
`v` does not grow, the segment criterion holds for `v` (`OneLeg.leftRightNonneg`).
-/

namespace ConjectureProofs.FGDuality.StableChart

open FockGoncharov FockGoncharov.TrivalentRibbonGraph Function IXFlip

variable {E : Type*} {Γ : TrivalentRibbonGraph E}

/-- The shear at a loop is zero. -/
theorem shear_eq_zero_of_isLoop {k : E} (h : Γ.IsLoop k) (a : E → ℤ) : shear Γ a k = 0 := by
  rcases h with h | h
  · have h2 : Γ.rot (Γ.rot (k, true)) = (k, false) := by rw [← h, Γ.rot_rot_rot]
    simp only [shear, h, h2]
    ring
  · have h2 : Γ.rot (Γ.rot (k, false)) = (k, true) := by rw [← h, Γ.rot_rot_rot]
    simp only [shear, h, h2]
    ring

variable [DecidableEq E]

/-- The shear of `a` is `M` at the edge of the end `u`, `-M` at the edge of the end after the
other end of that edge, and zero at the other edges. -/
structure OneLeg (Γ : TrivalentRibbonGraph E) (a : E → ℤ) (u : E × Bool) (M : ℤ) : Prop where
  not_isLoop : ¬ Γ.IsLoop u.1
  pos : 0 < M
  shear_eq : ∀ e, shear Γ a e =
    (if e = u.1 then M else 0) - if e = (Γ.rot (otherEnd u)).1 then M else 0

/-- The pairing of `a` and `v` is the largest along the positive words. -/
def IsPairingMax [Fintype E] (Γ : TrivalentRibbonGraph E) (a v : E → ℤ) : Prop :=
  ∀ w, PosWord Γ a w → pairing (tropAChart Γ a w) (tropXChart Γ v w) ≤ pairing a v

variable {a v : E → ℤ} {u : E × Bool} {M : ℤ}

/-- The shear at the edge of the leg is `M`. -/
theorem OneLeg.shear_self (h : OneLeg Γ a u M) : shear Γ a u.1 = M := by
  obtain ⟨-, -, -, hr, -⟩ := IXFlip.ends_ne Γ u.1 rfl h.not_isLoop
  rw [h.shear_eq, if_pos rfl, if_neg (Ne.symm hr), sub_zero]

/-- The only edge with a positive shear is the edge of the leg. -/
theorem OneLeg.eq_of_shear_pos (h : OneLeg Γ a u M) {e : E} (he : 0 < shear Γ a e) :
    e = u.1 := by
  by_contra hne
  rw [h.shear_eq, if_neg hne] at he
  have := h.pos
  split_ifs at he <;> omega

/-- **A flip at the positive edge keeps one leg.** -/
theorem OneLeg.flip [Fintype E] (h : OneLeg Γ a u M) :
    OneLeg (Γ.flip u.1) (tropAFlip Γ u.1 a) (otherEnd (Γ.rot u)) M := by
  obtain ⟨-, kp, -, kr, -⟩ := IXFlip.ends_ne Γ u.1 rfl h.not_isLoop
  obtain ⟨-, -, -, f6⟩ := flip_vertices Γ u.1 rfl h.not_isLoop
  have hsh : ∀ e, shear (Γ.flip u.1) (tropAFlip Γ u.1 a) e =
      (if e = (Γ.rot u).1 then M else 0) - if e = u.1 then M else 0 := by
    intro e
    rw [shear_tropAFlip]
    by_cases he : e = u.1
    · subst he
      rw [tropXFlip_self Γ u.1 h.not_isLoop, h.shear_self, if_pos rfl, if_neg (Ne.symm kp)]
      ring
    · have hM := h.pos
      have hb : ∀ {b : Bool}, u.2 = b → ((u.1, b) : E × Bool) = u := by
        rintro b rfl
        rfl
      rw [tropXFlip_apply Γ u.1 h.not_isLoop _ e he, h.shear_self, max_eq_right hM.le,
        max_eq_left (show -M ≤ 0 by omega), h.shear_eq, if_neg he]
      rcases hbu : u.2
      · have hu := hb hbu
        have hv : ((u.1, true) : E × Bool) = otherEnd u := by
          rw [show otherEnd u = (u.1, !u.2) from rfl, hbu, Bool.not_false]
        simp only [hu, hv, eq_comm (a := e)]
        split_ifs <;> omega
      · have hu := hb hbu
        have hv : ((u.1, false) : E × Bool) = otherEnd u := by
          rw [show otherEnd u = (u.1, !u.2) from rfl, hbu, Bool.not_true]
        simp only [hu, hv, eq_comm (a := e)]
        split_ifs <;> omega
  refine ⟨fun hl => ?_, h.pos, fun e => ?_⟩
  · have h0 := shear_eq_zero_of_isLoop hl (tropAFlip Γ u.1 a)
    rw [hsh, show (otherEnd (Γ.rot u)).1 = (Γ.rot u).1 from rfl, if_pos rfl, if_neg kp] at h0
    exact h.pos.ne' (by omega)
  · rw [hsh, otherEnd_otherEnd_eq, f6]
    rfl

variable [Fintype E]

/-- The pairing stays the largest after a positive flip that keeps it. -/
theorem IsPairingMax.flip {k : E} (hv : IsPairingMax Γ a v) (hk : ¬ Γ.IsLoop k)
    (ha : 0 < shear Γ a k) :
    0 ≤ v k ∧ IsPairingMax (Γ.flip k) (tropAFlip Γ k a) (tropXFlip Γ k v) := by
  refine ⟨not_lt.1 fun hneg => ?_, fun w hw => ?_⟩
  · exact not_lt.2 (hv [k] ⟨hk, ha, trivial⟩) (pairing_lt_flip Γ k hk a v ha hneg)
  · exact (hv (k :: w) ⟨hk, ha, hw⟩).trans (pairing_le_flip_of_shear_nonneg Γ k hk a v ha.le)

/-- The segment criterion for segments with at most `N` pieces off the edge after the leg. -/
theorem OneLeg.segmentSum_nonneg (N : ℕ) : ∀ {Γ : TrivalentRibbonGraph E} {a v : E → ℤ}
    {u : E × Bool} {M : ℤ}, OneLeg Γ a u M → IsPairingMax Γ a v →
    ∀ {s : (E × Bool) × ℤ} {n : ℕ}, s.2 < shear Γ a s.1.1 →
      0 ≤ ((leafNext Γ (shear Γ a))^[n] s).2 →
      segmentSum Γ (shear Γ a) (fun e => if e = (Γ.rot (otherEnd u)).1 then 0 else 1) s n ≤ N →
      0 ≤ segmentSum Γ (shear Γ a) v s n := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro Γ a v u M h hv s n hs hn hN
    obtain ⟨hvk, hv'⟩ := hv.flip h.not_isLoop (h.shear_self.symm ▸ h.pos)
    by_cases h0 : n ≠ 0 ∨ s.1.1 ≠ u.1
    · have hk : 0 < shear Γ a u.1 := h.shear_self.symm ▸ h.pos
      obtain ⟨t, m, ht, hm, hle, hcount⟩ :=
        exists_segment_flip h.not_isLoop hk hvk hs hn h0
      rw [← shear_tropAFlip] at ht hm hle hcount
      refine le_trans ?_ hle
      -- pieces off the new edge after the leg are pieces off the leg
      have h1 := hcount (fun e => if e = u.1 then 0 else 1) (if_pos rfl)
      have hpos := segmentSum_self_pos Γ hs hn
      have hlin : segmentSum Γ (shear Γ a) (shear Γ a) s n =
          M * (segmentSum Γ (shear Γ a) (fun e => if e = (Γ.rot (otherEnd u)).1 then 0 else 1) s n -
            segmentSum Γ (shear Γ a) (fun e => if e = u.1 then 0 else 1) s n) := by
        simp only [segmentSum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        generalize ((leafNext Γ (shear Γ a))^[i] s).1.1 = e
        rw [h.shear_eq]
        split_ifs <;> ring
      have hlt : segmentSum Γ (shear Γ a) (fun e => if e = u.1 then 0 else 1) s n <
          segmentSum Γ (shear Γ a) (fun e => if e = (Γ.rot (otherEnd u)).1 then 0 else 1) s n := by
        rw [hlin] at hpos
        exact sub_pos.1 (pos_of_mul_pos_right hpos h.pos.le)
      have hge : 0 ≤ segmentSum Γ (shear Γ a) (fun e => if e = u.1 then 0 else 1) s n :=
        Finset.sum_nonneg fun i _ => by dsimp only; split_ifs <;> omega
      refine ih (N - 1) (by omega) h.flip hv' ht hm ?_
      obtain ⟨-, -, -, f6⟩ := flip_vertices Γ u.1 rfl h.not_isLoop
      simp only [otherEnd_otherEnd_eq, f6]
      rw [show (otherEnd u).1 = u.1 from rfl, h1]
      omega
    · simp only [not_or, not_not] at h0
      rw [h0.1, segmentSum_zero, h0.2]
      exact hvk

/-- **One leg and a largest pairing give the segment criterion.** -/
theorem OneLeg.leftRightNonneg (h : OneLeg Γ a u M) (hv : IsPairingMax Γ a v) :
    LeftRightNonneg Γ (shear Γ a) v := fun _ hs _ hn =>
  OneLeg.segmentSum_nonneg _ h hv hs hn (Int.self_le_toNat _)

end ConjectureProofs.FGDuality.StableChart
