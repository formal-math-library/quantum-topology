import Canon.CobordismGeneral.Sites.Proofs.Shear.Move
import Canon.CobordismProgram.Wall.Proofs.Collar.Germ
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Functions of the slot which ignore the collar

A shear of the lower times by functions of the slot keeps a standard collar when near the slots
with first position zero the functions take at a slot the value at the slot moved onto the wall.
Such functions do not move along the collar to first order, and every function gives one which
agrees with it along the wall, supported near the slots lying over its support.

## Main definitions

* `CobordismProgram.Collar.wallSlot`: the move of a slot onto the wall.
* `CobordismProgram.Collar.IsCollarInvariant H`: near the wall `H` is read on the moved slot.

## Main results

* `CobordismProgram.Collar.IsCollarInvariant.fderiv_collar`: no change along the collar.
* `CobordismProgram.Collar.exists_isCollarInvariant`: invariant functions from any.
-/

open Set Filter Canon Canon.Bordism
open CobordismGeneral.Shear (Slot slot spare spare_castAdd)
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Collar

variable {n N : ℕ}

/-- The coordinate of the slot which reads the first position. -/
abbrev wallIdx (n N : ℕ) : Fin (N + 1 + n) := Fin.castAdd n (0 : Fin (N + 1))

/-- The move of a slot onto the wall: the first position becomes zero and the last time falls by
its square. -/
def wallSlot (y : Slot n (N + 1)) : Slot n (N + 1) :=
  (Function.update y.1 (wallIdx n N) 0, y.2 - y.1 (wallIdx n N) ^ 2)

/-- On the wall the move is the identity. -/
theorem wallSlot_of_eq_zero {y : Slot n (N + 1)} (h : y.1 (wallIdx n N) = 0) : wallSlot y = y := by
  refine Prod.ext ?_ (by simp [wallSlot, h])
  rw [wallSlot, ← h, Function.update_eq_self]

/-- A moved slot is on the wall. -/
@[simp]
theorem wallSlot_apply_wallIdx (y : Slot n (N + 1)) : (wallSlot y).1 (wallIdx n N) = 0 := by
  simp [wallSlot]

/-- The move is smooth. -/
theorem contDiff_wallSlot : ContDiff ℝ ∞ (wallSlot (n := n) (N := N)) := by
  refine (contDiff_pi.2 fun i ↦ ?_).prodMk (contDiff_snd.sub
    (((contDiff_apply ℝ ℝ (wallIdx n N)).comp contDiff_fst).pow 2))
  rcases eq_or_ne i (wallIdx n N) with rfl | hi
  · simpa using contDiff_const
  · simpa [hi, Function.comp_def] using
      (contDiff_apply ℝ ℝ i).comp (contDiff_fst (F := ℝ))

/-- Near the slots on the wall a function is read on the moved slot. -/
def IsCollarInvariant (H : Slot n (N + 1) → Fin n → ℝ) : Prop :=
  ∀ y, y.1 (wallIdx n N) = 0 → ∀ᶠ y' in 𝓝 y, H y' = H (wallSlot y')

/-- **An invariant function does not change along the collar.** -/
theorem IsCollarInvariant.fderiv_collar {H : Slot n (N + 1) → Fin n → ℝ}
    (h : IsCollarInvariant H) (hH : ContDiff ℝ ∞ H) {y : Slot n (N + 1)}
    (hy : y.1 (wallIdx n N) = 0) : fderiv ℝ H y (Pi.single (wallIdx n N) 1, 0) = 0 := by
  set v : Slot n (N + 1) := (Pi.single (wallIdx n N) 1, 0)
  have hline : HasDerivAt (fun t : ℝ ↦ y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have hdiff : ∀ z, HasFDerivAt H (fderiv ℝ H z) z := fun z ↦
    (hH.differentiable (by simp) z).hasFDerivAt
  have h₁ : HasDerivAt (fun t : ℝ ↦ H (y + t • v)) (fderiv ℝ H y v) 0 := by
    refine (hdiff y).comp_hasDerivAt_of_eq (0 : ℝ) hline ?_
    simp
  have hmove : ∀ t : ℝ, wallSlot (y + t • v) = (y.1, y.2 - t ^ 2) := fun t ↦ by
    refine Prod.ext (funext fun i ↦ ?_) (by simp [wallSlot, v, hy])
    rcases eq_or_ne i (wallIdx n N) with rfl | hi <;> simp [wallSlot, v, *]
  have h₂ : HasDerivAt (fun t : ℝ ↦ H (y.1, y.2 - t ^ 2)) 0 0 := by
    have hs : HasDerivAt (fun t : ℝ ↦ ((y.1, y.2 - t ^ 2) : Slot n (N + 1))) (0, 0) 0 :=
      (hasDerivAt_const (0 : ℝ) y.1).prodMk
        (((hasDerivAt_pow 2 (0 : ℝ)).const_sub y.2).congr_deriv (by simp))
    have := (hdiff y).comp_hasDerivAt_of_eq (0 : ℝ) hs (by simp)
    simpa [Prod.mk_zero_zero, Function.comp_def] using this
  have hev : (fun t : ℝ ↦ H (y + t • v)) =ᶠ[𝓝 0] fun t ↦ H (y.1, y.2 - t ^ 2) := by
    have ht : Tendsto (fun t : ℝ ↦ y + t • v) (𝓝 0) (𝓝 y) := by
      simpa using hline.continuousAt.tendsto
    filter_upwards [ht.eventually (h y hy)] with t ht
    rw [ht, hmove]
  exact h₁.unique (h₂.congr_of_eventuallyEq hev)

/-- The projection of a slot vector along the collar. -/
def wallSlotPart (n N : ℕ) : Slot n (N + 1) →L[ℝ] Slot n (N + 1) :=
  ContinuousLinearMap.id ℝ _ -
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1 + n) ↦ ℝ) (wallIdx n N)).comp
      (ContinuousLinearMap.fst ℝ _ ℝ)).smulRight ((Pi.single (wallIdx n N) 1, 0) : Slot n (N + 1))

/-- **An invariant function which agrees on the wall with a given one**, supported near the slots
over its support and no larger. -/
theorem exists_isCollarInvariant {h₀ : Slot n (N + 1) → Fin n → ℝ} (hh : ContDiff ℝ ∞ h₀)
    (hhs : HasCompactSupport h₀) {r : ℝ} (hr : 0 < r) :
    ∃ h : Slot n (N + 1) → Fin n → ℝ, (ContDiff ℝ ∞ h ∧ HasCompactSupport h) ∧
      IsCollarInvariant h ∧
      (∀ y ∈ tsupport h, |y.1 (wallIdx n N)| ≤ r ∧ wallSlot y ∈ tsupport h₀) ∧
      (∀ y j, |h y j| ≤ |h₀ (wallSlot y) j|) ∧
      ∀ y, y.1 (wallIdx n N) = 0 → fderiv ℝ h y = (fderiv ℝ h₀ y).comp (wallSlotPart n N) := by
  let χ : ContDiffBump (0 : ℝ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let h : Slot n (N + 1) → Fin n → ℝ := fun y ↦ χ (y.1 (wallIdx n N)) • h₀ (wallSlot y)
  let K : Set (Slot n (N + 1)) := {y | |y.1 (wallIdx n N)| ≤ r ∧ wallSlot y ∈ tsupport h₀}
  have hKclosed : IsClosed K :=
    (isClosed_le (f := fun y : Slot n (N + 1) ↦ |y.1 (wallIdx n N)|)
      ((continuous_apply (wallIdx n N)).comp continuous_fst).abs continuous_const).inter
      ((isClosed_tsupport h₀).preimage contDiff_wallSlot.continuous)
  have hsupp : Function.support h ⊆ K := fun y hy ↦ by
    obtain ⟨h₁, h₂⟩ := smul_ne_zero_iff.1 (Function.mem_support.1 hy)
    refine ⟨le_of_lt ?_, subset_tsupport _ h₂⟩
    have := χ.support_eq ▸ Function.mem_support.2 h₁
    simpa using this
  have hK : IsCompact K := by
    let g : Slot n (N + 1) × ℝ → Slot n (N + 1) :=
      fun w ↦ (Function.update w.1.1 (wallIdx n N) w.2, w.1.2 + w.2 ^ 2)
    refine ((hhs.prod (isCompact_Icc (a := -r) (b := r))).image
      (f := g) ((continuous_fst.fst.update _ continuous_snd).prodMk
        (continuous_fst.snd.add (continuous_snd.pow 2)))).of_isClosed_subset hKclosed
        fun y hy ↦ ⟨(wallSlot y, y.1 (wallIdx n N)), ⟨hy.2, abs_le.1 hy.1⟩, ?_⟩
    refine Prod.ext ?_ (by simp [g, wallSlot])
    simp [g, wallSlot]
  have hinv : IsCollarInvariant h := fun y hy ↦ by
    have hev : ∀ᶠ y' in 𝓝 y, χ (y'.1 (wallIdx n N)) = 1 := by
      have hc : Tendsto (fun y' : Slot n (N + 1) ↦ y'.1 (wallIdx n N)) (𝓝 y) (𝓝 0) :=
        Continuous.tendsto' (by fun_prop) y 0 hy
      exact hc.eventually χ.eventuallyEq_one
    filter_upwards [hev] with y' hy'
    simp [h, hy', χ.eventuallyEq_one.eq_of_nhds,
      wallSlot_of_eq_zero (wallSlot_apply_wallIdx y')]
  refine ⟨h, ⟨(χ.contDiff.comp ((contDiff_apply ℝ ℝ _).comp contDiff_fst)).smul
      (hh.comp contDiff_wallSlot),
    hK.of_isClosed_subset (isClosed_tsupport h) (closure_minimal hsupp hKclosed)⟩, hinv,
    fun y hy ↦ closure_minimal hsupp hKclosed hy, fun y j ↦ ?_, fun y hy ↦ ?_⟩
  · simp only [h, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg χ.nonneg]
    exact mul_le_of_le_one_left (abs_nonneg _) χ.le_one
  · have hev : h =ᶠ[𝓝 y] h₀ ∘ wallSlot := by
      have hc : Tendsto (fun y' : Slot n (N + 1) ↦ y'.1 (wallIdx n N)) (𝓝 y) (𝓝 0) :=
        Continuous.tendsto' (by fun_prop) y 0 hy
      filter_upwards [hc.eventually χ.eventuallyEq_one] with y' hy'
      simp [h, hy']
    have hw : HasFDerivAt (wallSlot (n := n) (N := N)) (wallSlotPart n N) y := by
      have h₁ : HasFDerivAt (fun y' : Slot n (N + 1) ↦ y'.1 (wallIdx n N))
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1 + n) ↦ ℝ)
            (wallIdx n N)).comp (ContinuousLinearMap.fst ℝ _ ℝ)) y :=
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1 + n) ↦ ℝ)
          (wallIdx n N)).comp (ContinuousLinearMap.fst ℝ _ ℝ)).hasFDerivAt :)
      have e : wallSlot (n := n) (N := N) = fun y' ↦ y' -
          (y'.1 (wallIdx n N) • ((Pi.single (wallIdx n N) 1, 0) : Slot n (N + 1)) +
            (y'.1 (wallIdx n N) * y'.1 (wallIdx n N)) • ((0, 1) : Slot n (N + 1))) := by
        funext y'
        refine Prod.ext (funext fun i ↦ ?_) (by simp [wallSlot, sq])
        rcases eq_or_ne i (wallIdx n N) with rfl | hi <;> simp [wallSlot, *]
      rw [e]
      refine ((hasFDerivAt_id y).sub ((h₁.smul_const _).add
        ((h₁.mul h₁).smul_const _))).congr_fderiv ?_
      simp [wallSlotPart, hy]
    rw [hev.fderiv_eq]
    exact (HasFDerivAt.comp y (by
      rw [wallSlot_of_eq_zero hy]
      exact (hh.differentiable (by simp) y).hasFDerivAt) hw).fderiv

end CobordismProgram.Collar
