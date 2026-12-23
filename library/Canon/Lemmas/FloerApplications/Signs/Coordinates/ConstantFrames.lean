/-
Signs of normal forms read in two frames that are constant along the edges.
-/
import Canon.Lemmas.FloerApplications.Signs.Coordinates.InsertionChange
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.Flip

/-!
# Changes that are constant along the edges

Two frames at a crossing that differ by a real matrix are joined by a change which does not depend
on time.  It carries the constant normal form, where every system of signs is one, to the constant
normal form.  As insertions keep the sign of a change, two normalised systems of signs agree through
every change with the same constant values on the edges.

## Main definitions

* `FarFloer.Signs.turnedChange`: the change at a crossing.

## Main results

* `FarFloer.Signs.hasChangeSign_one_of_const`: two normalised systems agree through a change with
  constant values on the edges.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open scoped ContDiff

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {a a' : Fin d → ℝ} {C : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The change between the rotations with the speeds `a` and `a'`, where the frames differ
by `C`. -/
def turnedChange (a a' : Fin d → ℝ) (C : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (s : ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  TR.endRotation (-a) s * C * TR.endRotation a' s

/-- It is smooth. -/
theorem contDiff_turnedChange (a a' : Fin d → ℝ) (C : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    ContDiff ℝ ∞ (turnedChange a a' C) :=
  ((TR.contDiff_endRotation _).mul contDiff_const).mul (TR.contDiff_endRotation _)

/-- Shifted angles turn the change. -/
theorem turnedChange_shiftEnd (k : ℤ) (s : ℝ) :
    turnedChange (shiftEnd k a) (shiftEnd k a') C s =
      zeroRotation d k s * turnedChange a a' C s * zeroRotation d (-k) s := by
  have h1 : -shiftEnd k a = shiftEnd (-k) (0 : Fin d → ℝ) + -a := by
    funext i
    simp only [shiftEnd, Pi.neg_apply, Pi.add_apply, Pi.zero_apply]
    split_ifs <;> push_cast <;> ring
  have h2 : shiftEnd k a' = a' + shiftEnd (- -k) (0 : Fin d → ℝ) := by
    funext i
    simp only [shiftEnd, Pi.add_apply, Pi.zero_apply]
    split_ifs <;> push_cast <;> ring
  rw [turnedChange, h1, h2, endRotation_add, endRotation_add, turnedChange]
  simp only [mul_assoc]

/-- The change is real on the edges where it is so at the times zero and one. -/
theorem isRealChange_turnedChange (hC : IsUnit C) (hI : Commute C (Gauge.mulI d))
    (hr : ∀ s : ℝ, s = 0 ∨ s = 1 → ∀ v ∈ realVectors d, turnedChange a a' C s v ∈ realVectors d) :
    IsRealChange (fun p : ℝ × ℝ => turnedChange a a' C p.1) (turnedChange a a' C)
      (turnedChange a a' C) := by
  have hs := contDiff_turnedChange a a' C
  have hu : ∀ s, IsUnit (turnedChange a a' C s) := fun s =>
    ((isUnit_endRotation _ s).mul hC).mul (isUnit_endRotation _ s)
  exact ⟨(hs.comp contDiff_fst).contDiffOn, fun p _ => hu p.1, fun p _ =>
    ((commute_endRotation _ _).mul_left hI).mul_left (commute_endRotation _ _),
    fun p _ he => hr p.1 he, EndLimit.of_fst hs.contDiffOn _, EndLimit.of_fst hs.contDiffOn _,
    fun s _ => hu s, fun s _ => hu s⟩

/-- The change carries the one constant normal form to the other. -/
theorem intertwines_turnedChange (hI : Commute C (Gauge.mulI d)) :
    Intertwines (fun _ => diagI a') (fun _ => diagI a)
      fun p : ℝ × ℝ => turnedChange a a' C p.1 := by
  refine ⟨((contDiff_turnedChange a a' C).comp contDiff_fst).contDiffOn, fun p _ =>
    ((commute_endRotation _ _).mul_left hI).mul_left (commute_endRotation _ _), fun p hp => ?_⟩
  have hd : HasDerivAt (turnedChange a a' C)
      (turnedChange a a' C p.1 * diagI a' - diagI a * turnedChange a a' C p.1) p.1 := by
    refine (((TR.hasDerivAt_endRotation (-a) p.1).mul_const C).mul
      (TR.hasDerivAt_endRotation a' p.1)).congr_deriv ?_
    have e : (TR.endRotation (-a) p.1).comp (CR.diagTerm (fun k _ => (-a) k) (0, 0)) =
        -(diagI a * TR.endRotation (-a) p.1) := by
      ext v k
      simp [diagI, mul_assoc, mul_left_comm]
    rw [e]
    ext v k
    simp [turnedChange, diagI, sub_eq_neg_add]
  have h := (hd.hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))).hasFDerivWithinAt
    (s := strip)
  have h' := h.fderivWithin (uniqueDiffOn_strip p hp)
  rw [dbarField, show fderivWithin ℝ (fun p : ℝ × ℝ => turnedChange a a' C p.1) strip p = _ from h']
  simp

variable {sgn sgn' : (Fin d → ℝ) → (Fin d → ℝ) →
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ} (hs : IsSignSystem sgn)
  (hs' : IsSignSystem sgn') (ha : IsGeneric a) (ha' : IsGeneric a') (hC : IsUnit C)
  (hI : Commute C (Gauge.mulI d))
  (hr : ∀ s : ℝ, s = 0 ∨ s = 1 → ∀ v ∈ realVectors d, turnedChange a a' C s v ∈ realVectors d)
include hs hs' ha ha' hC hI hr

/-- Two systems of signs agree through the change at a crossing. -/
theorem hasChangeSign_turnedChange :
    HasChangeSign a a a' a' (fun p : ℝ × ℝ => turnedChange a a' C p.1) (sgn a a)
      (sgn' a' a') 1 := by
  refine (isRealChange_turnedChange hC hI hr).hasChangeSign_of_eq ha ha (isPotential_diagI a) ha'
    ha' (isPotential_diagI a') (intertwines_turnedChange hI) (hs.isModelSign a a ha ha)
    (hs'.isModelSign a' a' ha' ha') (isModelFraming_noBorder ha) ?_
  rw [show changeBorder _ _ (noBorder d) = noBorder d from eq_noBorder rfl rfl,
    sign_noBorder_eq_one hs ha, sign_noBorder_eq_one hs' ha', one_mul]

/-- **Constant frames.**  Two normalised systems of signs agree through every change that has on
the edges and at the ends the values of the change at a crossing, the right end being turned. -/
theorem hasChangeSign_one_of_const [NeZero d] (hn : IsNormalised sgn) (hn' : IsNormalised sgn')
    {k : ℤ} {E S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hE : IsRealChange E (turnedChange a a' C) (turnedChange (shiftEnd k a) (shiftEnd k a') C))
    (he : ∀ q ∈ strip, q.1 = 0 ∨ q.1 = 1 → E q = turnedChange a a' C q.1)
    (hS : IsPotential a (shiftEnd k a) S) (hS' : IsPotential a' (shiftEnd k a') S')
    (hi : Intertwines S' S E) :
    HasChangeSign a (shiftEnd k a) a' (shiftEnd k a') E (sgn a (shiftEnd k a))
      (sgn' a' (shiftEnd k a')) 1 := by
  obtain ⟨Φ, hΦ, -⟩ := hE.exists_potentials hS hS' hi
  have h₀ := isRealChange_turnedChange hC hI hr
  have hb := hasChangeSign_turnedChange hs hs' ha ha' hC hI hr
  have hz0 : ∀ X : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), diagI a + (0 : ℝ) • X = diagI a := fun X => by
    module
  have hz' : ∀ (m n : ℤ) (s : ℝ), m + n = 0 → zeroRotation d m s * zeroRotation d n s = 1 :=
    fun m n s h => by rw [zeroRotation_mul, h, zeroRotation_zero]
  rcases le_total 0 k with hk | hk
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    have h := isInsertion_zeroFactor n a 0
    simp only [zero_mul, neg_zero, shiftEnd_zero, Int.cast_zero, hz0] at h
    refine (hasChangeSign_iff_of_isInsertion hs hn hs' hn' ha ha ha' ha' h h₀ hE (fun s _ => ?_)
      (fun q hq hqe => (he q hq hqe).symm) (isPotential_diagI a') (hΦ _ h.potential').1
      (intertwines_turnedChange hI) (hΦ _ h.potential').2 1).1 hb
    rw [turnedChange_shiftEnd, mul_assoc, hz' _ _ s (neg_add_cancel _), mul_one]
  · obtain ⟨n, hn0⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hk)
    obtain rfl : k = -(n : ℤ) := by omega
    have h := isInsertion_zeroFactor n a 1
    simp only [one_mul, sub_self, Int.cast_zero, hz0] at h
    have e : ∀ c : Fin d → ℝ, shiftEnd (n : ℤ) (shiftEnd (-(n : ℤ)) c) = c := fun c => by
      rw [shiftEnd_shiftEnd, add_neg_cancel, shiftEnd_zero]
    refine (hasChangeSign_iff_of_isInsertion hs hn hs' hn' ha (isGeneric_shiftEnd _ ha) ha'
      (isGeneric_shiftEnd _ ha') h hE h₀ (fun s _ => ?_) he (hΦ _ h.potential).1
      (S₁' := fun _ => diagI a') (by rw [e]; exact isPotential_diagI a') (hΦ _ h.potential).2
      (intertwines_turnedChange hI) 1).2 ?_
    · rw [turnedChange_shiftEnd, ← mul_assoc, ← mul_assoc, hz' _ _ s (add_neg_cancel _), one_mul,
        neg_neg]
    · rw [e, e]
      exact hb

end FarFloer.Signs

end
