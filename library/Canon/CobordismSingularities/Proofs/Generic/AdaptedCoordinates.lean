import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Coordinates adapted to exact collars

In length `k` the position `k - i` is the radial coordinate of the level `i` and the positions
from `k` on are the body.  The stratum of level `i` lives in the radials of higher levels and in
the body positions `k + q` with `2 ^ i ∣ q + 1`.  Multiplying every position by switches in the
radials gives new coordinates which, inside the collar of a level, only see the point of the
stratum and the radial, and nothing of the radial within a narrower width.  Outside these
plateaus their derivative is injective, so polynomials in them move every stratum to general
position and still commute with all the collars.

## Main definitions

* `CobordismSingularities.Generic.InLevel k i p`: the positions of the stratum of level `i`.
* `CobordismSingularities.Generic.adapted k d e`: the adapted coordinates for the widths `d`, `e`.

## Main results

* `CobordismSingularities.Generic.adapted_eq_of_collar`: what the coordinates see in a collar.
* `CobordismSingularities.Generic.eq_zero_of_hasDerivAt_adapted`: injective derivatives there.
* `CobordismSingularities.Generic.contDiffWithinAt_adapted`: joint smoothness.
-/

open Set Filter Finset
open scoped ContDiff Topology

noncomputable section

namespace CobordismSingularities.Generic

/-- The positions of the stratum of level `i` in length `k`. -/
def InLevel (k i p : ℕ) : Prop := (p < k ∧ i < k - p) ∨ (k ≤ p ∧ 2 ^ i ∣ p - k + 1)

/-- Being a position of a level is decidable. -/
instance (k i p : ℕ) : Decidable (InLevel k i p) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- A switch: zero up to `d` and positive beyond. -/
def switch (d r : ℝ) : ℝ := Real.smoothTransition (r / d - 1)

/-- The weight of the level `i` at the position `p`: the radial of the level is switched on after
the narrow width `d i`, the positions outside the stratum after the width `e i`. -/
def weight (k : ℕ) (d e : ℕ → ℝ) (x : ℕ → ℝ) (p i : ℕ) : ℝ :=
  if p = k - i then switch (d i) (x (k - i))
  else if InLevel k i p then 1 else switch (e i) (x (k - i))

/-- The coordinates adapted to the collars of all levels. -/
def adapted (k : ℕ) (d e : ℕ → ℝ) (x : ℕ → ℝ) (p : ℕ) : ℝ :=
  x p * ∏ i ∈ Finset.Icc 1 k, weight k d e x p i

/-- The factors of a position other than its own switch. -/
def coweight (k : ℕ) (d e : ℕ → ℝ) (x : ℕ → ℝ) (p : ℕ) : ℝ :=
  ∏ i ∈ (Finset.Icc 1 k).erase (k - p), weight k d e x p i

/-- A position with its own switch, which only radials have. -/
def ownValue (k : ℕ) (d : ℕ → ℝ) (p : ℕ) (r : ℝ) : ℝ :=
  if p < k then r * switch (d (k - p)) r else r

variable {k : ℕ} {d e : ℕ → ℝ} {x x' : ℕ → ℝ} {p i : ℕ}

/-- A higher level has fewer positions. -/
theorem InLevel.mono {i j : ℕ} (h : InLevel k i p) (hji : j ≤ i) : InLevel k j p := by
  rcases h with ⟨hp, hlt⟩ | ⟨hp, hdvd⟩
  · exact Or.inl ⟨hp, lt_of_le_of_lt hji hlt⟩
  · exact Or.inr ⟨hp, (pow_dvd_pow 2 hji).trans hdvd⟩

/-- The radials of higher levels are positions of a stratum. -/
theorem inLevel_radial {j : ℕ} (hij : i < j) (hj : j ≤ k) : InLevel k i (k - j) :=
  Or.inl ⟨by omega, by omega⟩

/-- The switch is zero up to the width. -/
theorem switch_of_le {a r : ℝ} (ha : 0 < a) (h : r ≤ a) : switch a r = 0 :=
  Real.smoothTransition.zero_iff_nonpos.2 (sub_nonpos.2 ((div_le_one ha).2 h))

/-- The switch is positive beyond the width. -/
theorem switch_pos {a r : ℝ} (ha : 0 < a) (h : a < r) : 0 < switch a r :=
  Real.smoothTransition.pos_of_pos (sub_pos.2 ((one_lt_div ha).2 h))

/-- Where the switch is positive the argument is beyond the width. -/
theorem lt_of_switch_pos {a r : ℝ} (ha : 0 < a) (h : 0 < switch a r) : a < r :=
  not_le.1 fun hle ↦ h.ne' (switch_of_le ha hle)

/-- The switch is monotone. -/
theorem monotone_switch {a : ℝ} (ha : 0 < a) : Monotone (switch a) := fun _ _ h ↦
  Real.smoothTransition.monotone (sub_le_sub_right (div_le_div_of_nonneg_right h ha.le) 1)

/-- Two points of a collar of level `i` which agree at the positions of its stratum and have the
same switched radial have the same adapted coordinates. -/
theorem adapted_eq_of_collar (hi : i ∈ Finset.Icc 1 k) (he : 0 < e i)
    (heq : ∀ p, InLevel k i p → x p = x' p) (hr : x (k - i) ≤ e i) (hr' : x' (k - i) ≤ e i)
    (hrad : x (k - i) * switch (d i) (x (k - i)) = x' (k - i) * switch (d i) (x' (k - i))) :
    adapted k d e x = adapted k d e x' := by
  obtain ⟨hi₁, hik⟩ := Finset.mem_Icc.1 hi
  funext p
  by_cases hp : p = k - i
  · subst hp
    unfold adapted
    rw [← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase _ _ hi]
    simp only [weight, if_true]
    rw [← mul_assoc, ← mul_assoc, hrad]
    refine congrArg _ (Finset.prod_congr rfl fun l hl ↦ ?_)
    obtain ⟨hli, hl⟩ := Finset.mem_erase.1 hl
    obtain ⟨hl₁, hlk⟩ := Finset.mem_Icc.1 hl
    simp only [if_neg (show k - i ≠ k - l by omega)]
    split
    · rfl
    · next hnot =>
      rcases lt_or_gt_of_ne hli with hlt | hgt
      · exact absurd (inLevel_radial hlt hik) hnot
      · rw [heq _ (inLevel_radial hgt hlk)]
  by_cases hin : InLevel k i p
  · unfold adapted
    rw [heq p hin]
    refine congrArg _ (Finset.prod_congr rfl fun l hl ↦ ?_)
    obtain ⟨hl₁, hlk⟩ := Finset.mem_Icc.1 hl
    unfold weight
    rcases le_or_gt l i with hle | hgt
    · have hne : p ≠ k - l := by
        rintro rfl
        rcases hin with ⟨-, h⟩ | ⟨h, -⟩ <;> omega
      simp [hne, hin.mono hle]
    · rw [heq _ (inLevel_radial hgt hlk)]
  · have hz : ∀ y : ℕ → ℝ, y (k - i) ≤ e i → adapted k d e y p = 0 := fun y hy ↦ by
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero hi ?_)
      simp [weight, hp, hin, switch_of_le he hy]
    rw [hz x hr, hz x' hr']

/-- Inside the narrow width the switched radial vanishes, so nothing of the radial is seen. -/
theorem adapted_eq_of_plateau (hi : i ∈ Finset.Icc 1 k) (hd : 0 < d i) (hde : d i ≤ e i)
    (heq : ∀ p, InLevel k i p → x p = x' p) (hr : x (k - i) ≤ d i) (hr' : x' (k - i) ≤ d i) :
    adapted k d e x = adapted k d e x' :=
  adapted_eq_of_collar hi (hd.trans_le hde) heq (hr.trans hde) (hr'.trans hde)
    (by rw [switch_of_le hd hr, switch_of_le hd hr', mul_zero, mul_zero])

/-- The coordinate at `p` when all radials before `p` are those of `x`. -/
theorem adapted_eq_coweight_mul (h : ∀ q, q < p → q < k → x' q = x q) :
    adapted k d e x' p = coweight k d e x p * ownValue k d p (x' p) := by
  have hc : coweight k d e x' p = coweight k d e x p := by
    refine Finset.prod_congr rfl fun l hl ↦ ?_
    obtain ⟨hlp, hl⟩ := Finset.mem_erase.1 hl
    obtain ⟨hl₁, hlk⟩ := Finset.mem_Icc.1 hl
    unfold weight
    rcases lt_or_ge (k - l) p with hlt | hge
    · rw [h _ hlt (by omega)]
    · have hin : InLevel k l p := Or.inl ⟨by omega, by omega⟩
      simp [show p ≠ k - l by omega, hin]
  rw [← hc]
  unfold adapted ownValue coweight
  by_cases hp : p < k
  · have hmem : k - p ∈ Finset.Icc 1 k := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    rw [if_pos hp, ← Finset.mul_prod_erase _ _ hmem, weight,
      show k - (k - p) = p by omega, if_pos rfl]
    ring
  · rw [if_neg hp, show k - p = 0 by omega,
      Finset.erase_eq_of_notMem (by simp)]
    ring

/-- All weights at a position positive: the factors other than the own switch are. -/
theorem coweight_pos (h : ∀ i ∈ Finset.Icc 1 k, 0 < weight k d e x p i) :
    0 < coweight k d e x p :=
  Finset.prod_pos fun l hl ↦ h l (Finset.mem_of_mem_erase hl)

/-- The own switch of a radial with positive weights is on. -/
theorem lt_of_weight_pos (hd : ∀ i ∈ Finset.Icc 1 k, 0 < d i) (hp : p < k)
    (h : ∀ i ∈ Finset.Icc 1 k, 0 < weight k d e x p i) : d (k - p) < x p := by
  have hmem : k - p ∈ Finset.Icc 1 k := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  have hw := h _ hmem
  rw [weight, show k - (k - p) = p by omega, if_pos rfl] at hw
  exact lt_of_switch_pos (hd _ hmem) hw

/-- The points supported in `S` with all weights there positive: those off the plateaus. -/
def offPlateau (k : ℕ) (d e : ℕ → ℝ) (S : Set ℕ) : Set (ℕ → ℝ) :=
  {x | (∀ p, p ∉ S → x p = 0) ∧ ∀ p ∈ S, ∀ i ∈ Finset.Icc 1 k, 0 < weight k d e x p i}

/-- The switch varies smoothly with the radial and with the width. -/
theorem contDiffWithinAt_switch {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a r : E → ℝ}
    {s : Set E} {z : E} (ha : ContDiffWithinAt ℝ ∞ a s z) (hr : ContDiffWithinAt ℝ ∞ r s z)
    (h : a z ≠ 0) : ContDiffWithinAt ℝ ∞ (fun y ↦ switch (a y) (r y)) s z :=
  Real.smoothTransition.contDiff.contDiffAt.comp_contDiffWithinAt z
    (((hr.div ha h)).sub contDiffWithinAt_const)

/-- The switch is smooth in the radial. -/
theorem differentiable_switch (a : ℝ) : Differentiable ℝ (switch a) := by
  unfold switch
  exact (Real.smoothTransition.contDiff.differentiable (by norm_num :
    (∞ : WithTop ℕ∞) ≠ 0)).comp (by fun_prop)

/-- The derivative of the value of a position is positive where its weights are. -/
theorem deriv_ownValue_pos (hd : ∀ i ∈ Finset.Icc 1 k, 0 < d i)
    (h : ∀ i ∈ Finset.Icc 1 k, 0 < weight k d e x p i) :
    0 < deriv (ownValue k d p) (x p) := by
  by_cases hp : p < k
  · have hmem : k - p ∈ Finset.Icc 1 k := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have hlt := lt_of_weight_pos hd hp h
    have e : ownValue k d p = fun r ↦ r * switch (d (k - p)) r := funext fun r ↦ if_pos hp
    have hder := (hasDerivAt_id' (x p)).fun_mul
      (differentiable_switch (d (k - p)) (x p)).hasDerivAt
    rw [e, hder.deriv, one_mul]
    exact add_pos_of_pos_of_nonneg (switch_pos (hd _ hmem) hlt)
      (mul_nonneg ((hd _ hmem).trans hlt).le (monotone_switch (hd _ hmem)).deriv_nonneg)
  · rw [show ownValue k d p = id from funext fun r ↦ if_neg hp, deriv_id]
    exact one_pos

/-- Off the plateaus a direction in the positions of `S` along which the derivatives of all the
adapted coordinates vanish is zero. -/
theorem eq_zero_of_hasDerivAt_adapted (hd : ∀ i ∈ Finset.Icc 1 k, 0 < d i) {S : Set ℕ}
    (hx : x ∈ offPlateau k d e S) {v : ℕ → ℝ} (hv : ∀ p, p ∉ S → v p = 0)
    (h : ∀ p, HasDerivAt (fun t : ℝ ↦ adapted k d e (fun q ↦ x q + t * v q) p) 0 0) :
    v = 0 := by
  funext p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    by_cases hp : p ∈ S
    · have e₁ : (fun t : ℝ ↦ adapted k d e (fun q ↦ x q + t * v q) p) =
          fun t ↦ coweight k d e x p * ownValue k d p (x p + t * v p) :=
        funext fun t ↦ adapted_eq_coweight_mul fun q hq _ ↦ by
          rw [ih q hq, Pi.zero_apply, mul_zero, add_zero]
      have hown : Differentiable ℝ (ownValue k d p) := by
        unfold ownValue
        split
        · exact differentiable_id.fun_mul (differentiable_switch _)
        · exact differentiable_id
      have hlin : HasDerivAt (fun t : ℝ ↦ x p + t * v p) (v p) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v p)).const_add (x p)
      have hd' := ((hown (x p + 0 * v p)).hasDerivAt.comp 0 hlin).const_mul (coweight k d e x p)
      have h0 := h p
      rw [e₁] at h0
      have huniq := h0.unique hd'
      simp only [zero_mul, add_zero] at huniq
      rcases mul_eq_zero.1 huniq.symm with hc | hder
      · exact absurd hc (coweight_pos (hx.2 p hp)).ne'
      · exact (mul_eq_zero.1 hder).resolve_left (deriv_ownValue_pos hd (hx.2 p hp)).ne'
    · exact hv p hp

/-- The adapted coordinates vary smoothly with the point and the widths, where these are not
zero. -/
theorem contDiffWithinAt_adapted {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D W : E → ℕ → ℝ} {X : E → ℕ → ℝ} {s : Set E} {z : E}
    (hD : ∀ i ∈ Finset.Icc 1 k, ContDiffWithinAt ℝ ∞ (fun y ↦ D y i) s z ∧ D z i ≠ 0)
    (hW : ∀ i ∈ Finset.Icc 1 k, ContDiffWithinAt ℝ ∞ (fun y ↦ W y i) s z ∧ W z i ≠ 0)
    (hX : ∀ q, ContDiffWithinAt ℝ ∞ (fun y ↦ X y q) s z) (p : ℕ) :
    ContDiffWithinAt ℝ ∞ (fun y ↦ adapted k (D y) (W y) (X y) p) s z := by
  refine (hX p).mul (contDiffWithinAt_prod fun i hi ↦ ?_)
  unfold weight
  by_cases hp : p = k - i
  · simp only [hp, if_true]
    exact contDiffWithinAt_switch (hD i hi).1 (hX _) (hD i hi).2
  · by_cases hin : InLevel k i p
    · simp only [hp, hin, if_true, if_false]
      exact contDiffWithinAt_const
    · simp only [hp, hin, if_false]
      exact contDiffWithinAt_switch (hW i hi).1 (hX _) (hW i hi).2

end CobordismSingularities.Generic
