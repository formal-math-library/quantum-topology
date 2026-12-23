/-
The time reversal of a fold is a cofold.
-/
import Canon.Lemmas.BordismPresentation.Model.Fold.Basic
import Canon.Lemmas.BordismPresentation.Model.TimeReverse

/-!
# Time reversal of folds and cofolds

Let `r` be a homeomorphism from a bordism `S : M → N` to a bordism `S' : N → M` which exchanges
the two ends.  The time reversal of a fold of `S` and `S'` matched by `r` is a cofold of `S'` and
`S` matched by the inverse of `r`, presented by the same map read through `r`, and conversely.
No reparametrisation is needed, as the flip of the segment carries the quarters of a fold to
those of a cofold.

## Main results

* `BordismPresentation.Fold.IsFoldMap.timeReverse`: folds become cofolds.
* `BordismPresentation.Fold.IsCofoldMap.timeReverse`: cofolds become folds.
-/

open scoped Manifold ContDiff
open Set Function BordismB BordismB.TwoBordism
open Manifold (halfLineMk)

noncomputable section

namespace BordismPresentation.Fold

/-- The flip of the segment carries the first quarter run backwards to the first quarter. -/
theorem downArm_segmentFlip (u : Icc (0 : ℝ) 1) : downArm (segmentFlip u) = lowArm u :=
  Subtype.ext (by simp [downArm, lowArm])

/-- The flip of the segment carries the last quarter to the last quarter run backwards. -/
theorem upArm_segmentFlip (u : Icc (0 : ℝ) 1) : upArm (segmentFlip u) = highArm u :=
  Subtype.ext (by simp [upArm, highArm]; ring)

/-- The flip of the segment carries the first quarter to the first quarter run backwards. -/
theorem lowArm_segmentFlip (u : Icc (0 : ℝ) 1) : lowArm (segmentFlip u) = downArm u :=
  Subtype.ext (by simp [downArm, lowArm])

/-- The flip of the segment carries the last quarter run backwards to the last quarter. -/
theorem highArm_segmentFlip (u : Icc (0 : ℝ) 1) : highArm (segmentFlip u) = upArm u :=
  Subtype.ext (by simp [upArm, highArm]; ring)

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S : BordismB M N} {S' : BordismB N M}

/-- A homeomorphism of bordisms which exchanges the ends, inverted, exchanges them too. -/
theorem symm_apply_ends (r : S.carrier ≃ₜ S'.carrier)
    (hin : ∀ x, r (S.inCollar (halfLineMk 0, x)) = S'.outCollar (halfLineMk 0, x))
    (hout : ∀ y, r (S.outCollar (halfLineMk 0, y)) = S'.inCollar (halfLineMk 0, y)) :
    (∀ x, r.symm (S'.outCollar (halfLineMk 0, x)) = S.inCollar (halfLineMk 0, x)) ∧
      ∀ y, r.symm (S'.inCollar (halfLineMk 0, y)) = S.outCollar (halfLineMk 0, y) :=
  ⟨fun x => by rw [← hin, r.symm_apply_apply], fun y => by rw [← hout, r.symm_apply_apply]⟩

variable (r : S.carrier ≃ₜ S'.carrier)
  (hin : ∀ x, r (S.inCollar (halfLineMk 0, x)) = S'.outCollar (halfLineMk 0, x))
  (hout : ∀ y, r (S.outCollar (halfLineMk 0, y)) = S'.inCollar (halfLineMk 0, y))

include hin hout

/-- The time reversal of a fold of `S` and `S'` is a cofold of `S'` and `S`. -/
theorem IsFoldMap.timeReverse {W : TwoBordism (BordismB.cylinder M) (glue S S')}
    {q : Icc (0 : ℝ) 1 × S.carrier → W.carrier} (h : IsFoldMap r W q) :
    IsCofoldMap r.symm (BordismPresentation.timeReverse W) (q ∘ Prod.map id r.symm) := by
  obtain ⟨hin', hout'⟩ := symm_apply_ends r hin hout
  refine ⟨h.continuous.comp (continuous_id.prodMap r.symm.continuous),
    h.surjective.comp (surjective_id.prodMap r.symm.surjective), fun a b => ?_,
    fun p => h.target_left (r.symm p), fun p => ?_, fun u y => ?_, fun u y => ?_, fun u y => ?_⟩
  · refine (h.eq_iff (a.1, r.symm a.2) (b.1, r.symm b.2)).trans ?_
    refine or_congr ⟨fun e => ?_, fun e => by rw [e]⟩ ⟨?_, ?_⟩
    · exact Prod.ext (congrArg Prod.fst e :) (r.symm.injective (congrArg Prod.snd e :))
    · rintro ⟨y, ha, hb⟩
      exact ⟨y, by rw [← hout, ← ha]; exact (r.apply_symm_apply _).symm,
        by rw [← hout, ← hb]; exact (r.apply_symm_apply _).symm⟩
    · rintro ⟨y, ha, hb⟩
      exact ⟨y, (congrArg r.symm ha).trans (hout' y), (congrArg r.symm hb).trans (hout' y)⟩
  · exact (h.target_right (r.symm p)).trans (by rw [r.apply_symm_apply]; rfl)
  · show q (lowArm u, r.symm _) = _
    rw [hin', ← downArm_segmentFlip, h.inSide]
    rfl
  · show q (bottomArm u, r.symm _) = _
    rw [hin', h.source]
    rfl
  · show q (highArm u, r.symm _) = _
    rw [hin', ← upArm_segmentFlip, h.outSide]
    rfl

/-- The time reversal of a cofold of `S'` and `S` is a fold of `S'` and `S`. -/
theorem IsCofoldMap.timeReverse {W : TwoBordism (glue S' S) (BordismB.cylinder N)}
    {q : Icc (0 : ℝ) 1 × S.carrier → W.carrier} (h : IsCofoldMap r W q) :
    IsFoldMap r.symm (BordismPresentation.timeReverse W) (q ∘ Prod.map id r.symm) := by
  obtain ⟨hin', hout'⟩ := symm_apply_ends r hin hout
  refine ⟨h.continuous.comp (continuous_id.prodMap r.symm.continuous),
    h.surjective.comp (surjective_id.prodMap r.symm.surjective), fun a b => ?_, fun p => ?_,
    fun p => h.source_right (r.symm p), fun u y => ?_, fun u y => ?_, fun u y => ?_⟩
  · refine (h.eq_iff (a.1, r.symm a.2) (b.1, r.symm b.2)).trans ?_
    refine or_congr ⟨fun e => ?_, fun e => by rw [e]⟩ ⟨?_, ?_⟩
    · exact Prod.ext (congrArg Prod.fst e :) (r.symm.injective (congrArg Prod.snd e :))
    · rintro ⟨x, ha, hb⟩
      exact ⟨x, by rw [← hin, ← ha]; exact (r.apply_symm_apply _).symm,
        by rw [← hin, ← hb]; exact (r.apply_symm_apply _).symm⟩
    · rintro ⟨x, ha, hb⟩
      exact ⟨x, (congrArg r.symm ha).trans (hin' x), (congrArg r.symm hb).trans (hin' x)⟩
  · exact (h.source_left (r.symm p)).trans (by rw [r.apply_symm_apply]; rfl)
  · show q (downArm u, r.symm _) = _
    rw [hout', ← lowArm_segmentFlip, h.inSide]
    rfl
  · show q (bottomArm u, r.symm _) = _
    rw [hout', h.target]
    rfl
  · show q (upArm u, r.symm _) = _
    rw [hout', ← highArm_segmentFlip, h.outSide]
    rfl

end BordismPresentation.Fold
