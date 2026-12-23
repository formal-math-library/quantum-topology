import Canon.CobordismLow.Structured.Proofs.Generic.MoveFamily
import Canon.CobordismProgram.Fold.Proofs.Position
import Canon.CobordismProgram.Strata.Proofs.WallShear.Positive
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Flattening along the wall and raising by a square

The first position is changed by a path from the identity to a map which is `0` near the wall and
has a positive rate elsewhere, and the last time is raised by a multiple of a function which is
the square of the first position near the wall and vanishes farther away.  On the wall nothing
moves; near it the multiple is what the square of the changed position lacks to be the square of
the position, so a standard collar stays one all along the path and appears at its end.

## Main definitions

* `CobordismProgram.Folded.flatten r y`, `raiseProfile δ y`, `raiseAmount r`: the functions.
* `CobordismProgram.Folded.raiseMove n N δ r`: the rise of the last time, as a move.

## Main results

* `CobordismProgram.Folded.isPositionChange_flatten`: the change of position fits every family
  transverse to the wall.
* `CobordismProgram.Folded.flatten_sq_add_raise`: near the wall the two add up to the square.
-/

open Set Filter Canon Canon.Bordism
open CobordismLow.Generic (Move)
open scoped Topology ContDiff unitInterval

noncomputable section

namespace CobordismProgram.Folded

/-! ### The functions -/

/-- The first position at the time `r` of the path. -/
def flatten (r y : ℝ) : ℝ :=
  y * (1 - r * (1 - Real.smoothTransition (y ^ 2 - 4)))

/-- The square of the position near the wall, zero from twice as far on. -/
def raiseProfile (δ y : ℝ) : ℝ :=
  y ^ 2 * Real.smoothTransition ((4 * δ ^ 2 - y ^ 2) / (3 * δ ^ 2))

/-- The multiple of the profile at the time `r` of the path. -/
def raiseAmount (r : ℝ) : ℝ :=
  1 - (1 - r) ^ 2

/-- The flattening is smooth in the coordinate and the parameter. -/
theorem contDiff_flatten : ContDiff ℝ ∞ fun z : ℝ × ℝ ↦ flatten z.2 z.1 := by
  unfold flatten
  exact contDiff_fst.mul (contDiff_const.sub (contDiff_snd.mul (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_fst.pow 2).sub contDiff_const)))))

/-- The profile of the rise is smooth. -/
theorem contDiff_raiseProfile (δ : ℝ) : ContDiff ℝ ∞ (raiseProfile δ) :=
  (contDiff_id.pow 2).mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.pow 2)).div_const _))

/-- At the parameter zero nothing is flattened. -/
@[simp]
theorem flatten_zero (y : ℝ) : flatten 0 y = y := by
  simp [flatten]

/-- The wall is fixed by the flattening. -/
@[simp]
theorem flatten_apply_zero (r : ℝ) : flatten r 0 = 0 := by
  simp [flatten]

/-- Nothing rises at the parameter zero. -/
@[simp]
theorem raiseAmount_zero : raiseAmount 0 = 0 := by
  simp [raiseAmount]

/-- Near the wall the change is linear. -/
theorem flatten_of_abs_le {r y : ℝ} (h : |y| ≤ 2) : flatten r y = (1 - r) * y := by
  have h4 : y ^ 2 - 4 ≤ 0 := by nlinarith [sq_abs y, abs_nonneg y]
  simp [flatten, Real.smoothTransition.zero_of_nonpos h4, mul_comm]

/-- Far from the wall nothing changes. -/
theorem flatten_of_three_le {r y : ℝ} (h : 3 ≤ |y|) : flatten r y = y := by
  have h4 : 1 ≤ y ^ 2 - 4 := by nlinarith [sq_abs y]
  simp [flatten, Real.smoothTransition.one_of_one_le h4]

/-- The change moves towards the wall. -/
theorem abs_flatten_le (r : I) (y : ℝ) : |flatten r y| ≤ |y| := by
  have h₁ := r.2.1
  have h₂ := r.2.2
  have h₃ := Real.smoothTransition.nonneg (y ^ 2 - 4)
  have h₄ := Real.smoothTransition.le_one (y ^ 2 - 4)
  rw [flatten, abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg y) (abs_le.2 ⟨?_, ?_⟩) <;> nlinarith

/-- The rate of the change. -/
theorem hasDerivAt_flatten (r y : ℝ) :
    HasDerivAt (flatten r) ((1 - r * (1 - Real.smoothTransition (y ^ 2 - 4))) +
      y * (r * (deriv Real.smoothTransition (y ^ 2 - 4) * (2 * y)))) y := by
  have hσ : HasDerivAt (fun z ↦ Real.smoothTransition (z ^ 2 - 4))
      (deriv Real.smoothTransition (y ^ 2 - 4) * (2 * y)) y :=
    (Real.smoothTransition.contDiff.differentiable (n := ∞) (by simp) _).hasDerivAt.comp y
      (by simpa using ((hasDerivAt_id y).pow 2).sub_const (4 : ℝ))
  have h := (hasDerivAt_id' y).mul (((hσ.const_sub 1).const_mul r).const_sub 1)
  exact h.congr_deriv (by ring)

/-- The rate is at least what is left of the identity. -/
theorem le_deriv_flatten (r : I) (y : ℝ) :
    (1 - r) + r * Real.smoothTransition (y ^ 2 - 4) ≤ deriv (flatten r) y := by
  rw [(hasDerivAt_flatten r y).deriv]
  have h : 0 ≤ y ^ 2 * ((r : ℝ) * deriv Real.smoothTransition (y ^ 2 - 4)) :=
    mul_nonneg (sq_nonneg y) (mul_nonneg r.2.1 Real.smoothTransition.monotone.deriv_nonneg)
  nlinarith

/-- Where the rate vanishes the changed position is on the wall. -/
theorem flatten_eq_zero_of_deriv_eq_zero (r : I) {y : ℝ} (h : deriv (flatten r) y = 0) :
    flatten r y = 0 := by
  have hle := h ▸ le_deriv_flatten r y
  have h₁ : 0 ≤ 1 - (r : ℝ) := sub_nonneg.2 r.2.2
  have h₂ : 0 ≤ (r : ℝ) * Real.smoothTransition (y ^ 2 - 4) :=
    mul_nonneg r.2.1 (Real.smoothTransition.nonneg _)
  have hr : (r : ℝ) = 1 := by linarith
  have hσ : Real.smoothTransition (y ^ 2 - 4) = 0 := by rw [hr] at h₂ hle; linarith
  simp [flatten, hr, hσ]

/-- The rate of the identity. -/
@[simp]
theorem deriv_flatten_zero (y : ℝ) : deriv (flatten 0) y = 1 := by
  rw [(hasDerivAt_flatten 0 y).deriv]
  ring

/-- The rate at the wall. -/
theorem deriv_flatten_of_abs_lt (r : ℝ) {y : ℝ} (h : |y| < 2) :
    deriv (flatten r) y = 1 - r := by
  have hev : flatten r =ᶠ[𝓝 y] fun z ↦ (1 - r) * z :=
    eventually_of_mem ((isOpen_lt continuous_abs continuous_const).mem_nhds h)
      fun z hz ↦ flatten_of_abs_le (le_of_lt hz)
  simp [hev.deriv_eq]

/-- The profile of the rise is nonnegative. -/
theorem raiseProfile_nonneg (δ y : ℝ) : 0 ≤ raiseProfile δ y :=
  mul_nonneg (sq_nonneg y) (Real.smoothTransition.nonneg _)

variable {δ y : ℝ}

/-- The profile is the square near the wall. -/
theorem raiseProfile_of_abs_le (hδ : 0 < δ) (h : |y| ≤ δ) : raiseProfile δ y = y ^ 2 := by
  have h₁ : 1 ≤ (4 * δ ^ 2 - y ^ 2) / (3 * δ ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_abs y, abs_nonneg y]
  simp [raiseProfile, Real.smoothTransition.one_of_one_le h₁]

/-- The profile vanishes from twice as far on. -/
theorem raiseProfile_of_le_abs (hδ : 0 < δ) (h : 2 * δ ≤ |y|) : raiseProfile δ y = 0 := by
  have h₁ : (4 * δ ^ 2 - y ^ 2) / (3 * δ ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_abs y]) (by positivity)
  simp [raiseProfile, Real.smoothTransition.zero_of_nonpos h₁]

/-- The profile is small. -/
theorem raiseProfile_le (hδ : 0 < δ) (y : ℝ) : raiseProfile δ y ≤ 4 * δ ^ 2 := by
  rcases le_total (2 * δ) |y| with h | h
  · rw [raiseProfile_of_le_abs hδ h]
    positivity
  · refine (mul_le_of_le_one_right (sq_nonneg y) (Real.smoothTransition.le_one _)).trans ?_
    nlinarith [sq_abs y, abs_nonneg y]

/-- The derivative vanishes from twice as far on. -/
theorem deriv_raiseProfile_of_le_abs (hδ : 0 < δ) (h : 2 * δ ≤ |y|) :
    deriv (raiseProfile δ) y = 0 :=
  IsLocalMin.deriv_eq_zero (Eventually.of_forall fun z ↦
    (raiseProfile_of_le_abs hδ h).le.trans (raiseProfile_nonneg δ z))

/-- The amount of the rise is between zero and one. -/
theorem raiseAmount_mem (r : I) : raiseAmount r ∈ Icc (0 : ℝ) 1 := by
  have h₁ := r.2.1
  have h₂ := r.2.2
  constructor <;> unfold raiseAmount <;> nlinarith

/-- **Near the wall the changed square and the rise add up to the square.** -/
theorem flatten_sq_add_raise (r : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h : |y| ≤ δ) :
    flatten r y ^ 2 + raiseAmount r * raiseProfile δ y = y ^ 2 := by
  rw [flatten_of_abs_le (by linarith), raiseProfile_of_abs_le hδ h, raiseAmount]
  ring

/-! ### The change of position -/

variable {n m : ℕ} {k : Fin (n + 1) → ℕ} {a : SimplexCategory}

/-- The change of the first position along a path of times. -/
def flatChange {l : ℕ} (r : C(TopologicalSimplex l, I)) (z : ℝ × TopologicalSimplex l) : ℝ :=
  flatten (r z.2) z.1

/-- The rate of the flattening is its derivative. -/
theorem positionRate_flatChange {l : ℕ} (r : C(TopologicalSimplex l, I)) (p : Point (n + 1) l) :
    Fold.positionRate (flatChange r) p = deriv (flatten (r p.2)) (p.1.1 0) :=
  rfl

/-- **The change fits every family transverse to the wall.** -/
theorem isPositionChange_flatten (τ : BordismFamily (n + 1) m k a.len)
    (hτ : Strata.IsWallTransverse τ) (r : C(TopologicalSimplex a.len, I)) :
    Fold.IsPositionChange (flatChange r) τ.intervals τ.total where
  smooth := IsSmoothAlongFibres.of_contDiff_param (g := fun z : ℝ × ℝ ↦ flatten z.2 z.1)
    contDiff_flatten (continuous_subtype_val.comp r.continuous) univ
  bounded R := ⟨max R 3, fun y s h ↦ by
    rcases le_or_gt 3 |y| with h3 | h3
    · exact le_max_of_le_left (by rwa [show flatChange r (y, s) = y from flatten_of_three_le h3]
        at h)
    · exact le_max_of_le_right h3.le⟩
  transverse p hp hc := hτ.exists_ne _ hp (by
    rw [positionRate_flatChange] at hc
    simp [Fold.positionPoint, flatChange, flatten_eq_zero_of_deriv_eq_zero _ hc])
  submersive p hp hc i j hij := hτ.exists_ne_of_mem _ hp (by
    rw [positionRate_flatChange] at hc
    simp [Fold.positionPoint, flatChange, flatten_eq_zero_of_deriv_eq_zero _ hc]) i j hij

/-! ### The rise -/

variable (n) (N : ℕ) (δ : ℝ) {P : Type} [TopologicalSpace P] (r : C(P, I))

/-- The first coordinate of the position. -/
def firstCoord : ((Fin (N + 1) → ℝ) × (Fin (n + 1) → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ _ _)

/-- The direction of the last time. -/
def lastTime : ℝ →L[ℝ] (Fin (N + 1) → ℝ) × (Fin (n + 1) → ℝ) :=
  (ContinuousLinearMap.inr ℝ (Fin (N + 1) → ℝ) (Fin (n + 1) → ℝ)).comp
    (ContinuousLinearMap.single ℝ (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n))

/-- The vector of the last time in coordinates. -/
theorem lastTime_apply (c : ℝ) : lastTime n N c = (0, Pi.single (Fin.last n) c) := by
  simp [lastTime]

/-- The last time leaves the first position. -/
theorem firstCoord_lastTime (c : ℝ) : firstCoord n N (lastTime n N c) = 0 := by
  simp [firstCoord, lastTime_apply]

/-- The change of the rise. -/
def raiseChange (q : ((Fin (N + 1) → ℝ) × (Fin (n + 1) → ℝ)) × P) :
    (Fin (N + 1) → ℝ) × (Fin (n + 1) → ℝ) :=
  lastTime n N (raiseAmount (r q.2) * raiseProfile δ (firstCoord n N q.1))

/-- Its derivative. -/
theorem hasFDerivAt_raiseChange (q : ((Fin (N + 1) → ℝ) × (Fin (n + 1) → ℝ)) × P) :
    HasFDerivAt (fun e ↦ raiseChange n N δ r (e, q.2))
      ((lastTime n N).comp ((raiseAmount (r q.2) *
        deriv (raiseProfile δ) (firstCoord n N q.1)) • firstCoord n N)) q.1 := by
  refine (lastTime n N).hasFDerivAt.comp q.1 ?_
  rw [mul_smul]
  exact ((((contDiff_raiseProfile δ).differentiable (n := ∞) (by simp) _).hasDerivAt
    ).comp_hasFDerivAt q.1 (firstCoord n N).hasFDerivAt).const_mul (raiseAmount (r q.2))

/-- The rise of the last time, as a move. -/
def raiseMove (hδ : 0 < δ) : Move (n + 1) (N + 1) P where
  change := raiseChange n N δ r
  isSmoothAlongFibres := IsSmoothAlongFibres.of_contDiff_param
    (g := fun z : ((Fin (N + 1) → ℝ) × (Fin (n + 1) → ℝ)) × ℝ ↦
      lastTime n N (z.2 * raiseProfile δ (firstCoord n N z.1)))
    ((lastTime n N).contDiff.comp (contDiff_snd.mul
      ((contDiff_raiseProfile δ).comp ((firstCoord n N).contDiff.comp contDiff_fst))))
    (φ := fun p ↦ raiseAmount (r p)) (by unfold raiseAmount; fun_prop) univ
  injective s x x' h := by
    have hx : firstCoord n N x = firstCoord n N x' := by
      simpa [raiseChange, firstCoord_lastTime] using congrArg (firstCoord n N) h
    simpa [raiseChange, hx] using h
  injective_fibreDeriv q v v' h := by
    simp only [fibreDeriv, (hasFDerivAt_raiseChange n N δ r q).fderiv] at h
    have hv : firstCoord n N v = firstCoord n N v' := by
      simpa [firstCoord_lastTime] using congrArg (firstCoord n N) h
    simpa [hv] using h
  bounded := by
    refine ⟨‖lastTime n N‖ * (4 * δ ^ 2), fun q ↦ ((lastTime n N).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))⟩
    have h := raiseAmount_mem (r q.2)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h.1 (raiseProfile_nonneg _ _))]
    exact (mul_le_of_le_one_left (raiseProfile_nonneg _ _) h.2).trans (raiseProfile_le hδ _)

/-- Times are included with vanishing positions. -/
theorem inclLinear_zero_left {N : ℕ} (t : Fin n → ℝ) :
    inclLinear n N ((0 : Fin N → ℝ), t) = ((0 : ℕ → ℝ), t) := by
  refine Prod.ext (funext fun j ↦ ?_) rfl
  by_cases h : j < N <;> simp [inclLinear, h]

variable {n N δ} (hδ : 0 < δ)

/-- A raised point. -/
theorem apply_raiseMove (p : Ambient (n + 1) × P) : (raiseMove n N δ r hδ).apply p =
    ((p.1.1, p.1.2 + Pi.single (Fin.last n) (raiseAmount (r p.2) * raiseProfile δ (p.1.1 0))),
      p.2) := by
  simp only [Move.apply, raiseMove, raiseChange, lastTime_apply, inclLinear_zero_left]
  simp [firstCoord, projLinear, Prod.ext_iff]

/-- A raised vector. -/
theorem tangentMap_raiseMove (p : Ambient (n + 1) × P) (v : Ambient (n + 1)) :
    (raiseMove n N δ r hδ).tangentMap p v =
      (v.1, v.2 + Pi.single (Fin.last n)
        (raiseAmount (r p.2) * deriv (raiseProfile δ) (p.1.1 0) * v.1 0)) := by
  have hd := (hasFDerivAt_raiseChange n N δ r (projLinear (n + 1) (N + 1) p.1, p.2)).fderiv
  change v + inclLinear (n + 1) (N + 1) (fderiv ℝ (fun e ↦ raiseChange n N δ r (e, p.2))
    (projLinear (n + 1) (N + 1) p.1) (projLinear (n + 1) (N + 1) v)) = _
  rw [show fderiv ℝ (fun e ↦ raiseChange n N δ r (e, p.2)) (projLinear (n + 1) (N + 1) p.1) = _
    from hd]
  simp only [ContinuousLinearMap.comp_apply, lastTime_apply, inclLinear_zero_left]
  simp [firstCoord, projLinear, Prod.ext_iff]

end CobordismProgram.Folded
