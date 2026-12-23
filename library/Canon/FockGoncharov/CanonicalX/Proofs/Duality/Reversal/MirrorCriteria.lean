import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Reversal.Mirror
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Tropical

/-!
# The segment criteria on the mirror image

Passing to the mirror image changes the sign of the shear and of the coordinates of the
`X`-points, keeps those of the `A`-points and exchanges the two segment criteria. So every
statement about stable charts for one criterion gives one for the other.

## Main statements

* `tropXChart_mirror`, `tropAChart_mirror`, `shear_mirror`.
* `rightLeftNonpos_iff_mirror`.
-/

namespace ConjectureProofs.FGDuality.Reversal

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

variable {E : Type*} (Γ : TrivalentRibbonGraph E)

/-- The shear changes its sign on the mirror image. -/
theorem shear_mirror (a : E → ℤ) : shear (mirror Γ) a = -shear Γ a := by
  funext e
  simp only [shear, rot_mirror, Γ.rot_rot_rot, Pi.neg_apply]
  ring

variable [DecidableEq E]

/-- The tropical flip of `X`-coordinates on the mirror image. -/
theorem tropXFlip_mirror (k : E) (x : E → ℤ) :
    tropXFlip (mirror Γ) k (-x) = -tropXFlip Γ k x := by
  funext e
  by_cases h : Γ.IsLoop k
  · simp [tropXFlip, isLoop_mirror, h]
  by_cases he : e = k
  · simp [tropXFlip, isLoop_mirror, h, he]
  simp only [tropXFlip, isLoop_mirror, rot_mirror, Γ.rot_rot_rot, if_neg h, Pi.neg_apply, neg_neg,
    if_neg he]
  ring

/-- The tropical flip of `A`-coordinates on the mirror image. -/
theorem tropAFlip_mirror (k : E) (a : E → ℤ) : tropAFlip (mirror Γ) k a = tropAFlip Γ k a := by
  simp only [tropAFlip, isLoop_mirror, rot_mirror, Γ.rot_rot_rot, max_comm]

/-- The tropical `X`-coordinates in the charts of the mirror image. -/
theorem tropXChart_mirror (x : E → ℤ) (w : List E) :
    tropXChart (mirror Γ) (-x) w = -tropXChart Γ x w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w k ih =>
    rw [tropXChart_append, tropXChart_append, ih]
    show tropXFlip (flips (mirror Γ) w) k _ = -tropXFlip (flips Γ w) k _
    rw [← (sameUpToEnds_flips_mirror Γ w).tropXFlip_eq k, tropXFlip_mirror]

/-- The tropical `A`-coordinates in the charts of the mirror image. -/
theorem tropAChart_mirror (a : E → ℤ) (w : List E) :
    tropAChart (mirror Γ) a w = tropAChart Γ a w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w k ih =>
    rw [tropAChart_append, tropAChart_append, ih]
    show tropAFlip (flips (mirror Γ) w) k _ = tropAFlip (flips Γ w) k _
    rw [← (sameUpToEnds_flips_mirror Γ w).tropAFlip_eq k, tropAFlip_mirror]

variable [Fintype E]

/-- The leaves of the opposite point on the mirror image. -/
theorem leafNext_mirror (x : E → ℤ) (s : (E × Bool) × ℤ) :
    leafNext (mirror Γ) (-x) (s.1, -1 - s.2) =
      ((leafNext Γ x s).1, -1 - (leafNext Γ x s).2) := by
  obtain ⟨hl, hr⟩ := left_mirror Γ
  obtain ⟨d, j⟩ := s
  simp only [leafNext, XTropicalPoint.next, XTropicalPoint.ofCoord, hl, hr, Pi.neg_apply]
  split_ifs <;> simp only [Prod.mk.injEq, true_and] <;> omega

/-- **The criterion for right-left segments is the criterion for left-right segments of the
opposite vectors on the mirror image.** -/
theorem rightLeftNonpos_iff_mirror (x v : E → ℤ) :
    RightLeftNonpos Γ x v ↔ LeftRightNonneg (mirror Γ) (-x) (-v) := by
  have hit : ∀ (n : ℕ) (s : (E × Bool) × ℤ), (leafNext (mirror Γ) (-x))^[n] (s.1, -1 - s.2) =
      (((leafNext Γ x)^[n] s).1, -1 - ((leafNext Γ x)^[n] s).2) := by
    intro n
    induction n with
    | zero => exact fun s => rfl
    | succ n ih =>
      intro s
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, leafNext_mirror]
  have hsum : ∀ (n : ℕ) (s : (E × Bool) × ℤ),
      segmentSum (mirror Γ) (-x) (-v) (s.1, -1 - s.2) n = -segmentSum Γ x v s n := fun n s => by
    simp only [segmentSum, hit, Pi.neg_apply, Finset.sum_neg_distrib]
  constructor
  · intro h s hs n hn
    obtain ⟨d, j⟩ := s
    obtain ⟨i, rfl⟩ : ∃ i, j = -1 - i := ⟨-1 - j, by omega⟩
    have := hit n (d, i)
    simp only at this hs
    rw [this] at hn
    rw [hsum n (d, i)]
    simp only [Pi.neg_apply] at hs
    exact neg_nonneg.2 (h (d, i) (by simp only; omega) n (by simp only at hn ⊢; omega))
  · intro h s hs n hn
    have h1 := h (s.1, -1 - s.2) (by simp only [Pi.neg_apply]; omega) n
      (by rw [hit]; simp only; omega)
    rw [hsum] at h1
    omega

end ConjectureProofs.FGDuality.Reversal
