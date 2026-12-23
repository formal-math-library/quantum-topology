import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Frames lifted along a fold

A fold replaces the coordinate `h` of a vector space by a new one, multiplying it by a number `c`
and keeping the other coordinates; `v₀` is the vector of the coordinate.  A tuple `e` of vectors,
the last of which crosses the hyperplane `h = 0`, is lifted along the fold to a tuple that stays
finite and independent as `c` tends to `0` over that hyperplane: with `S = ∑ (h eᵢ)²` and
`ξ = ∑ h eᵢ • eᵢ` the lift of `eᵢ` is `eᵢ + ((1 - c) / (S + c) * h eᵢ) • ((1 + S) • v₀ - ξ)`
for `0 ≤ c`, and the reflection of this, with the last vector negated, for `c < 0`.

## Main definitions

* `CobordismProgram.Fold.liftVec`: the lifted tuple.

## Main results

* `CobordismProgram.Fold.foldVec_liftVec_mem`: it lifts linear combinations of the tuple.
* `CobordismProgram.Fold.linearIndependent_liftVec`: it is independent.
* `CobordismProgram.Fold.continuous_liftVec`: it is continuous.
-/

namespace CobordismProgram.Fold

variable {n : ℕ} {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  (h : V →ₗ[ℝ] ℝ) (v₀ : V)

/-- The sum of the squares of the coordinate `h` over a tuple. -/
def sqSum (e : Fin (n + 1) → V) : ℝ := ∑ j, h (e j) * h (e j)

/-- The combination of a tuple with its coordinates `h` as coefficients. -/
def grad (e : Fin (n + 1) → V) : V := ∑ j, h (e j) • e j

/-- The coefficient of the correction of a lifted vector. -/
noncomputable def coef (c : ℝ) (e : Fin (n + 1) → V) : ℝ := (1 - c) / (sqSum h e + c)

/-- The lift of a tuple along a fold of positive multiplier. -/
noncomputable def pushVec (c : ℝ) (e : Fin (n + 1) → V) (i : Fin (n + 1)) : V :=
  e i + (coef h c e * h (e i)) • ((1 + sqSum h e) • v₀ - grad h e)

/-- The map by whose values the lift of positive multiplier projects. -/
noncomputable def squeeze (c : ℝ) (e : Fin (n + 1) → V) : V →ₗ[ℝ] V :=
  LinearMap.id - (coef h c e) • h.smulRight (grad h e)

/-- The reflection in the coordinate `h`. -/
def flipVec (u : V) : V := u - (2 * h u) • v₀

/-- The fold with multiplier `c` on vectors: the coordinate `h` is multiplied by `c`. -/
def foldVec (c : ℝ) (u : V) : V := u + ((c - 1) * h u) • v₀

/-- The sign of a place of a reflected tuple: negative for the last one. -/
def placeSign (i : Fin (n + 1)) : ℝ := if i = Fin.last n then -1 else 1

/-- The lift of a tuple along a fold with any multiplier. -/
noncomputable def liftVec (c : ℝ) (e : Fin (n + 1) → V) (i : Fin (n + 1)) : V :=
  if 0 ≤ c then pushVec h v₀ c e i else placeSign i • flipVec h v₀ (pushVec h v₀ (-c) e i)

/-- A lift along a fold of multiplier one changes nothing. -/
theorem liftVec_one (e : Fin (n + 1) → V) (i : Fin (n + 1)) : liftVec h v₀ 1 e i = e i := by
  simp [liftVec, pushVec, coef]

/-- The lift commutes with linear maps that keep the coordinate and its vector. -/
theorem map_liftVec {g : W →ₗ[ℝ] ℝ} {w₀ : W} (L : V →ₗ[ℝ] W) (hL : ∀ u, g (L u) = h u)
    (h₀ : L v₀ = w₀) (c : ℝ) (e : Fin (n + 1) → V) (i : Fin (n + 1)) :
    L (liftVec h v₀ c e i) = liftVec g w₀ c (fun j => L (e j)) i := by
  have hp : ∀ a, L (pushVec h v₀ a e i) = pushVec g w₀ a (fun j => L (e j)) i := fun a => by
    simp [pushVec, coef, sqSum, grad, map_sum, hL, h₀]
  unfold liftVec
  split
  · exact hp c
  · simp [flipVec, ← hp, hL, h₀]

/-- The coordinate of the combination `grad` is the sum of the squares. -/
theorem apply_grad (e : Fin (n + 1) → V) : h (grad h e) = sqSum h e := by
  simp [grad, sqSum, map_sum]

/-- The sum of the squares is nonnegative. -/
theorem sqSum_nonneg (e : Fin (n + 1) → V) : 0 ≤ sqSum h e :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- The sum of the squares is positive when the last vector crosses. -/
theorem sqSum_pos {e : Fin (n + 1) → V} (hlast : h (e (Fin.last n)) ≠ 0) : 0 < sqSum h e :=
  (mul_self_pos.2 hlast).trans_le
    (Finset.single_le_sum (f := fun j => h (e j) * h (e j)) (fun _ _ => mul_self_nonneg _)
      (Finset.mem_univ _))

variable {h v₀}

/-- The coordinate of a lift of positive multiplier. -/
theorem apply_pushVec (hv₀ : h v₀ = 1) {c : ℝ} {e : Fin (n + 1) → V}
    (hpos : sqSum h e + c ≠ 0) (i : Fin (n + 1)) :
    h (pushVec h v₀ c e i) = (1 + sqSum h e) / (sqSum h e + c) * h (e i) := by
  simp only [pushVec, coef, map_add, map_smul, map_sub, hv₀, apply_grad, smul_eq_mul]
  field_simp
  ring

/-- A lift of positive multiplier projects to a combination of the tuple. -/
theorem foldVec_pushVec (hv₀ : h v₀ = 1) {c : ℝ} {e : Fin (n + 1) → V}
    (hpos : sqSum h e + c ≠ 0) (i : Fin (n + 1)) :
    foldVec h v₀ c (pushVec h v₀ c e i) = squeeze h c e (e i) := by
  have hk : coef h c e * h (e i) * (1 + sqSum h e) +
      (c - 1) * ((1 + sqSum h e) / (sqSum h e + c) * h (e i)) = 0 := by
    rw [coef]
    field_simp
    ring
  rw [foldVec, apply_pushVec hv₀ hpos, pushVec, squeeze]
  simp only [LinearMap.sub_apply, LinearMap.id_coe, id_eq, LinearMap.smul_apply,
    LinearMap.smulRight_apply, smul_sub, smul_smul]
  match_scalars <;> first | ring1 | linear_combination hk

/-- Reflection exchanges the folds of opposite multipliers. -/
theorem foldVec_flipVec (hv₀ : h v₀ = 1) (c : ℝ) (u : V) :
    foldVec h v₀ c (flipVec h v₀ u) = foldVec h v₀ (-c) u := by
  simp only [foldVec, flipVec, map_sub, map_smul, hv₀, smul_eq_mul]
  module

/-- The fold is homogeneous. -/
theorem foldVec_smul (c a : ℝ) (u : V) : foldVec h v₀ c (a • u) = a • foldVec h v₀ c u := by
  simp only [foldVec, map_smul, smul_eq_mul]
  module

/-- The projection of a lift: the squeezed vector, signed. -/
theorem foldVec_liftVec (hv₀ : h v₀ = 1) {c : ℝ} {e : Fin (n + 1) → V}
    (hpos : sqSum h e + |c| ≠ 0) (i : Fin (n + 1)) :
    foldVec h v₀ c (liftVec h v₀ c e i) =
      (if 0 ≤ c then 1 else placeSign i) • squeeze h |c| e (e i) := by
  unfold liftVec
  split
  next hc =>
    rw [abs_of_nonneg hc] at hpos ⊢
    rw [foldVec_pushVec hv₀ hpos, one_smul]
  next hc =>
    rw [abs_of_neg (not_le.1 hc)] at hpos ⊢
    rw [foldVec_smul, foldVec_flipVec hv₀, foldVec_pushVec hv₀ hpos]

/-- A squeezed vector of a subspace that contains the tuple lies in it. -/
theorem squeeze_mem {c : ℝ} {e : Fin (n + 1) → V} {T : Submodule ℝ V} (he : ∀ j, e j ∈ T)
    {u : V} (hu : u ∈ T) : squeeze h c e u ∈ T :=
  T.sub_mem hu (T.smul_mem _ (T.smul_mem _ (T.sum_mem fun j _ => T.smul_mem _ (he j))))

/-- The projection of a lift lies in every subspace that contains the tuple. -/
theorem foldVec_liftVec_mem (hv₀ : h v₀ = 1) {c : ℝ} {e : Fin (n + 1) → V}
    (hpos : sqSum h e + |c| ≠ 0) {T : Submodule ℝ V} (he : ∀ j, e j ∈ T) (i : Fin (n + 1)) :
    foldVec h v₀ c (liftVec h v₀ c e i) ∈ T :=
  foldVec_liftVec hv₀ hpos i ▸ T.smul_mem _ (squeeze_mem he (he i))

/-- Squeezing by a positive multiplier is injective. -/
theorem squeeze_injective {c : ℝ} (hc : 0 < c) (e : Fin (n + 1) → V) :
    Function.Injective (squeeze h c e) := by
  refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun u hu => ?_)
  have hS := sqSum_nonneg h e
  have hu' : u = (coef h c e * h u) • grad h e := by
    simpa [squeeze, sub_eq_zero, smul_smul] using hu
  have h1 : h u = coef h c e * h u * sqSum h e := by
    simpa [apply_grad] using congrArg h hu'
  have h2 : h u = 0 := by
    rw [coef] at h1
    field_simp at h1
    nlinarith [mul_pos hc (show (0 : ℝ) < 1 + sqSum h e by linarith)]
  simpa [h2] using hu'

/-- The lift at multiplier zero of a vector tangent to the hyperplane. -/
theorem liftVec_of_apply_eq_zero {c : ℝ} {e : Fin (n + 1) → V} {i : Fin (n + 1)}
    (hi : i ≠ Fin.last n) (h0 : h (e i) = 0) : liftVec h v₀ c e i = e i := by
  simp [liftVec, pushVec, placeSign, flipVec, h0, hi]

/-- The lift at multiplier zero of the crossing vector is a positive multiple of `v₀`. -/
theorem pushVec_zero_last {e : Fin (n + 1) → V} (h0 : ∀ j ≠ Fin.last n, h (e j) = 0)
    (hlast : h (e (Fin.last n)) ≠ 0) :
    pushVec h v₀ 0 e (Fin.last n) =
      ((1 + sqSum h e) / h (e (Fin.last n))) • v₀ := by
  have hg : grad h e = h (e (Fin.last n)) • e (Fin.last n) :=
    Finset.sum_eq_single _ (fun j _ hj => by simp [h0 j hj]) (by simp)
  have hS : sqSum h e = h (e (Fin.last n)) * h (e (Fin.last n)) :=
    Finset.sum_eq_single _ (fun j _ hj => by simp [h0 j hj]) (by simp)
  rw [pushVec, hg, coef, hS, sub_zero, add_zero]
  match_scalars
  · field_simp
    ring
  · field_simp

/-- The lifted tuple of an independent tuple is independent. -/
theorem linearIndependent_liftVec (hv₀ : h v₀ = 1) {c : ℝ} {e : Fin (n + 1) → V}
    (he : LinearIndependent ℝ e)
    (hc : c ≠ 0 ∨ ((∀ j ≠ Fin.last n, h (e j) = 0) ∧ h (e (Fin.last n)) ≠ 0)) :
    LinearIndependent ℝ (liftVec h v₀ c e) := by
  by_cases hc0 : c = 0
  · obtain ⟨h0, hlast⟩ := hc.resolve_left (not_not_intro hc0)
    subst hc0
    rw [Fintype.linearIndependent_iff]
    intro g hg
    set a : ℝ := (1 + sqSum h e) / h (e (Fin.last n))
    have ha : a ≠ 0 := div_ne_zero (by linarith [sqSum_nonneg h e]) hlast
    rw [Fin.sum_univ_castSucc] at hg
    have hl : ∀ j : Fin n, liftVec h v₀ 0 e j.castSucc = e j.castSucc := fun j =>
      liftVec_of_apply_eq_zero (Fin.castSucc_lt_last j).ne (h0 _ (Fin.castSucc_lt_last j).ne)
    have hlst : liftVec h v₀ 0 e (Fin.last n) = a • v₀ := by
      rw [liftVec, if_pos le_rfl, pushVec_zero_last h0 hlast]
    simp only [hl, hlst] at hg
    have h1 : g (Fin.last n) = 0 := by
      have := congrArg h hg
      simpa [map_sum, hv₀, h0 _ (Fin.castSucc_lt_last _).ne, ha] using this
    rw [h1, zero_smul, add_zero] at hg
    have h2 : ∑ i, (if i = Fin.last n then 0 else g i) • e i = 0 := by
      rw [Fin.sum_univ_castSucc]
      simpa [(Fin.castSucc_lt_last _).ne] using hg
    intro i
    by_cases hi : i = Fin.last n
    · exact hi ▸ h1
    · simpa [hi] using Fintype.linearIndependent_iff.1 he _ h2 i
  · have hpos : sqSum h e + |c| ≠ 0 :=
      (add_pos_of_nonneg_of_pos (sqSum_nonneg h e) (abs_pos.2 hc0)).ne'
    let L : V →ₗ[ℝ] V := LinearMap.id + (c - 1) • h.smulRight v₀
    refine LinearIndependent.of_comp L ?_
    have hL : ∀ u, L u = foldVec h v₀ c u := fun u => by simp [L, foldVec, smul_smul]
    have hsq : LinearIndependent ℝ fun i => squeeze h |c| e (e i) :=
      he.map' _ (LinearMap.ker_eq_bot.2 (squeeze_injective (abs_pos.2 hc0) e))
    have hu := hsq.units_smul fun i => Units.mk0 (if 0 ≤ c then (1 : ℝ) else placeSign i) (by
      unfold placeSign; split_ifs <;> norm_num)
    convert hu using 1
    funext i
    rw [Function.comp_apply, hL, foldVec_liftVec hv₀ hpos]
    rfl

section Continuity

variable [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] {X : Type*}
  [TopologicalSpace X] {c : X → ℝ} {e : X → Fin (n + 1) → V}

/-- The lift of a continuous tuple is continuous. -/
theorem continuous_liftVec (hv₀ : h v₀ = 1) (hh : Continuous h) (hc : Continuous c)
    (he : Continuous e)
    (hok : ∀ x, c x ≠ 0 ∨
      ((∀ j ≠ Fin.last n, h (e x j) = 0) ∧ h (e x (Fin.last n)) ≠ 0))
    (i : Fin (n + 1)) : Continuous fun x => liftVec h v₀ (c x) (e x) i := by
  have hei : ∀ j, Continuous fun x => h (e x j) := fun j =>
    hh.comp ((continuous_apply j).comp he)
  have hS : Continuous fun x => sqSum h (e x) :=
    continuous_finsetSum _ fun j _ => (hei j).mul (hei j)
  have hg : Continuous fun x => grad h (e x) :=
    continuous_finsetSum _ fun j _ => (hei j).smul ((continuous_apply j).comp he)
  have hpos : ∀ x, 0 < sqSum h (e x) + |c x| := fun x => by
    rcases hok x with hx | hx
    · exact add_pos_of_nonneg_of_pos (sqSum_nonneg h _) (abs_pos.2 hx)
    · exact add_pos_of_pos_of_nonneg (sqSum_pos h hx.2) (abs_nonneg _)
  have key : Continuous fun x => pushVec h v₀ |c x| (e x) i :=
    ((continuous_apply i).comp he).add ((((continuous_const.sub hc.abs).div
      (hS.add hc.abs) fun x => (hpos x).ne').mul (hei i)).smul
        (((continuous_const.add hS).smul continuous_const).sub hg))
  have key' : Continuous fun x =>
      placeSign i • flipVec h v₀ (pushVec h v₀ |c x| (e x) i) :=
    (key.sub ((continuous_const.mul (hh.comp key)).smul continuous_const)).const_smul _
  refine (Continuous.if_le key key' (continuous_const (y := (0 : ℝ))) hc ?_).congr fun x => ?_
  · intro x hx
    obtain ⟨h0, hlast⟩ := (hok x).resolve_left (not_not_intro hx.symm)
    rw [← hx, abs_zero]
    by_cases hi : i = Fin.last n
    · subst hi
      rw [pushVec_zero_last h0 hlast, placeSign, if_pos rfl, flipVec, map_smul]
      rw [hv₀]
      module
    · simp [pushVec, placeSign, flipVec, h0 i hi, hi]
  · unfold liftVec
    split
    next hx => simp only [abs_of_nonneg hx]
    next hx => simp only [abs_of_neg (not_le.1 hx)]

end Continuity

end CobordismProgram.Fold
