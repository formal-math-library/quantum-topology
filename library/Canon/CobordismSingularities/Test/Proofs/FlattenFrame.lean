import Canon.Lemmas.CobordismProgram.Fold.Algebra
import Mathlib.Algebra.Module.BigOperators

/-!
# Frames lifted along a flattening

A flattening replaces the coordinate `h` of a vector space by a new one, multiplying it by a rate
`c ≥ 0` that may vanish over the hyperplane `h = 0`, where the last vector of a tuple `e` crosses
positively.  With `y` the coordinate of the point below, `hₙ = h eₙ` and
`λ = max (1 - c) 0 * min 1 (2 hₙ⁺ / (hₙ⁺ + |y|))` the lift of `eᵢ` is
`eᵢ + qᵢ • ((1 - c) • v₀ - λ • eₙ)` for `qᵢ = h eᵢ / (c + λ hₙ)`.  It is the tuple at rate one and
keeps a last vector equal to the unit vector `v₀` of the coordinate within the collar; at rate
zero the lift of the last vector is `v₀`.

## Main definitions

* `CobordismSingularities.Test.flatVec`: the lifted tuple.
* `CobordismSingularities.Test.IsFlatOK`: where the lift is defined.

## Main results

* `CobordismSingularities.Test.foldVec_flatVec_mem`: it lifts combinations of the tuple.
* `CobordismSingularities.Test.linearIndependent_flatVec`: it is independent.
* `CobordismSingularities.Test.continuous_flatVec`: it is continuous.
-/

open CobordismProgram.Fold (foldVec)

noncomputable section

namespace CobordismSingularities.Test

variable {n : ℕ} {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  (h : V →ₗ[ℝ] ℝ) (v₀ : V)

/-- The share of the last vector in the correction: one where it crosses at least as fast as the
point below is far from the hyperplane, zero where it does not cross positively. -/
def collarShare (a y : ℝ) : ℝ := min 1 (2 * max a 0 / (max a 0 + |y|))

/-- The multiple of the last vector that the correction takes away. -/
def flatWeight (c y : ℝ) (e : Fin (n + 1) → V) : ℝ :=
  max (1 - c) 0 * collarShare (h (e (Fin.last n))) y

/-- The denominator of the correction. -/
def flatDenom (c y : ℝ) (e : Fin (n + 1) → V) : ℝ :=
  c + flatWeight h c y e * h (e (Fin.last n))

/-- The lift of a tuple along a flattening of rate `c` over a point at height `y`. -/
def flatVec (c y : ℝ) (e : Fin (n + 1) → V) (i : Fin (n + 1)) : V :=
  e i + (h (e i) / flatDenom h c y e) • ((1 - c) • v₀ - flatWeight h c y e • e (Fin.last n))

/-- The lift is defined at rate `c` over height `y`: the rate is not negative, over the hyperplane
the last vector crosses positively, and a rate zero occurs only over the hyperplane with the first
vectors tangent to it. -/
def IsFlatOK (c y : ℝ) (e : Fin (n + 1) → V) : Prop :=
  0 ≤ c ∧ (y = 0 → 0 < h (e (Fin.last n))) ∧
    (c = 0 → y = 0 ∧ ∀ j ≠ Fin.last n, h (e j) = 0)

/-- A lift of rate one changes nothing. -/
theorem flatVec_one (y : ℝ) (e : Fin (n + 1) → V) (i : Fin (n + 1)) :
    flatVec h v₀ 1 y e i = e i := by
  simp [flatVec, flatWeight]

/-- The lift commutes with linear maps that keep the coordinate and its vector. -/
theorem map_flatVec {g : W →ₗ[ℝ] ℝ} {w₀ : W} (L : V →ₗ[ℝ] W) (hL : ∀ u, g (L u) = h u)
    (h₀ : L v₀ = w₀) (c y : ℝ) (e : Fin (n + 1) → V) (i : Fin (n + 1)) :
    L (flatVec h v₀ c y e i) = flatVec g w₀ c y (fun j => L (e j)) i := by
  simp [flatVec, flatDenom, flatWeight, hL, h₀]

/-- The share is between zero and one. -/
theorem collarShare_nonneg (a y : ℝ) : 0 ≤ collarShare a y :=
  le_min zero_le_one (div_nonneg (mul_nonneg zero_le_two (le_max_right _ _))
    (add_nonneg (le_max_right _ _) (abs_nonneg _)))

/-- The share is one where the height is at most the crossing speed. -/
theorem collarShare_eq_one {a y : ℝ} (ha : 0 < a) (hy : |y| ≤ a) : collarShare a y = 1 := by
  refine min_eq_left ?_
  rw [max_eq_left ha.le, le_div_iff₀ (by linarith [abs_nonneg y])]
  linarith

/-- The share vanishes unless the crossing is positive. -/
theorem collarShare_eq_zero {a : ℝ} (ha : a ≤ 0) (y : ℝ) : collarShare a y = 0 := by
  simp [collarShare, max_eq_right ha]

/-- The weight times the crossing is not negative. -/
theorem flatWeight_mul_nonneg (c y : ℝ) (e : Fin (n + 1) → V) :
    0 ≤ flatWeight h c y e * h (e (Fin.last n)) := by
  rcases le_or_gt (h (e (Fin.last n))) 0 with ha | ha
  · simp [flatWeight, collarShare_eq_zero ha]
  · exact mul_nonneg (mul_nonneg (le_max_right _ _) (collarShare_nonneg _ _)) ha.le

variable {h v₀}

/-- At rate zero over the hyperplane the weight is one. -/
theorem flatWeight_zero {e : Fin (n + 1) → V} (ha : 0 < h (e (Fin.last n))) :
    flatWeight h 0 0 e = 1 := by
  rw [flatWeight, collarShare_eq_one ha (by simpa using ha.le)]
  simp

/-- The denominator is positive where the lift is defined. -/
theorem flatDenom_pos {c y : ℝ} {e : Fin (n + 1) → V} (hok : IsFlatOK h c y e) :
    0 < flatDenom h c y e := by
  rcases hok.1.eq_or_lt with hc | hc
  · obtain rfl := hc.symm
    obtain ⟨rfl, -⟩ := hok.2.2 rfl
    rw [flatDenom, flatWeight_zero (hok.2.1 rfl)]
    simpa using hok.2.1 rfl
  · exact add_pos_of_pos_of_nonneg hc (flatWeight_mul_nonneg h c y e)

/-- The coordinate of a lift. -/
theorem apply_flatVec (hv₀ : h v₀ = 1) {c y : ℝ} {e : Fin (n + 1) → V}
    (hok : IsFlatOK h c y e) (i : Fin (n + 1)) :
    h (flatVec h v₀ c y e i) = h (e i) / flatDenom h c y e := by
  have hd := (flatDenom_pos hok).ne'
  simp only [flatVec, map_add, map_smul, map_sub, hv₀, smul_eq_mul]
  field_simp
  rw [flatDenom]
  ring

/-- The projection of a lift. -/
theorem foldVec_flatVec (hv₀ : h v₀ = 1) {c y : ℝ} {e : Fin (n + 1) → V}
    (hok : IsFlatOK h c y e) (i : Fin (n + 1)) :
    foldVec h v₀ c (flatVec h v₀ c y e i) =
      e i - (h (e i) / flatDenom h c y e * flatWeight h c y e) • e (Fin.last n) := by
  rw [foldVec, apply_flatVec hv₀ hok, flatVec]
  module

/-- The projection of a lift lies in every subspace that contains the tuple. -/
theorem foldVec_flatVec_mem (hv₀ : h v₀ = 1) {c y : ℝ} {e : Fin (n + 1) → V}
    (hok : IsFlatOK h c y e) {T : Submodule ℝ V} (he : ∀ j, e j ∈ T) (i : Fin (n + 1)) :
    foldVec h v₀ c (flatVec h v₀ c y e i) ∈ T :=
  foldVec_flatVec hv₀ hok i ▸ T.sub_mem (he i) (T.smul_mem _ (he _))

/-- A vector tangent to the hyperplane is not changed. -/
theorem flatVec_of_apply_eq_zero {c y : ℝ} {e : Fin (n + 1) → V} {i : Fin (n + 1)}
    (h0 : h (e i) = 0) : flatVec h v₀ c y e i = e i := by
  simp [flatVec, h0]

/-- The lift at rate zero of the crossing vector is the unit vector of the coordinate. -/
theorem flatVec_zero_last {e : Fin (n + 1) → V} (ha : 0 < h (e (Fin.last n))) :
    flatVec h v₀ 0 0 e (Fin.last n) = v₀ := by
  rw [flatVec, flatDenom, flatWeight_zero ha, zero_add, one_mul, div_self ha.ne']
  module

/-- Where the last vector is the unit vector and the height and the rate are at most one, the
lift keeps it. -/
theorem flatVec_exact (hv₀ : h v₀ = 1) {c y : ℝ} {e : Fin (n + 1) → V} (hc : c ≤ 1)
    (hy : |y| ≤ 1) (he : e (Fin.last n) = v₀) :
    flatVec h v₀ c y e (Fin.last n) = v₀ := by
  have hw : flatWeight h c y e = 1 - c := by
    rw [flatWeight, he, hv₀, collarShare_eq_one one_pos hy, mul_one,
      max_eq_left (sub_nonneg.2 hc)]
  rw [flatVec, hw, he, sub_self, smul_zero, add_zero]

/-- The lift of a crossing vector crosses positively. -/
theorem apply_flatVec_last_pos (hv₀ : h v₀ = 1) {c y : ℝ} {e : Fin (n + 1) → V}
    (hok : IsFlatOK h c y e) (ha : 0 < h (e (Fin.last n))) :
    0 < h (flatVec h v₀ c y e (Fin.last n)) := by
  rw [apply_flatVec hv₀ hok]
  exact div_pos ha (flatDenom_pos hok)

/-- The lifted tuple of an independent tuple is independent. -/
theorem linearIndependent_flatVec (hv₀ : h v₀ = 1) {c y : ℝ} {e : Fin (n + 1) → V}
    (he : LinearIndependent ℝ e) (hok : IsFlatOK h c y e) :
    LinearIndependent ℝ (flatVec h v₀ c y e) := by
  have hd := flatDenom_pos hok
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rcases hok.1.eq_or_lt with hc | hc
  · obtain rfl := hc.symm
    obtain ⟨rfl, h0⟩ := hok.2.2 rfl
    have ha := hok.2.1 rfl
    have hl : ∀ j : Fin n, flatVec h v₀ 0 0 e j.castSucc = e j.castSucc := fun j =>
      flatVec_of_apply_eq_zero (h0 _ (Fin.castSucc_lt_last j).ne)
    rw [Fin.sum_univ_castSucc] at hg
    simp only [hl, flatVec_zero_last ha] at hg
    have h1 : g (Fin.last n) = 0 := by
      have := congrArg h hg
      simpa [map_sum, hv₀, h0 _ (Fin.castSucc_lt_last _).ne] using this
    rw [h1, zero_smul, add_zero] at hg
    have h2 : ∑ i, (if i = Fin.last n then 0 else g i) • e i = 0 := by
      rw [Fin.sum_univ_castSucc]
      simpa [(Fin.castSucc_lt_last _).ne] using hg
    intro i
    by_cases hi : i = Fin.last n
    · exact hi ▸ h1
    · simpa [hi] using Fintype.linearIndependent_iff.1 he _ h2 i
  · set L : V →ₗ[ℝ] V := LinearMap.id + (c - 1) • h.smulRight v₀
    have hL : ∀ u, L u = foldVec h v₀ c u := fun u => by simp [L, foldVec, smul_smul]
    set s : ℝ := ∑ j, g j * (h (e j) / flatDenom h c y e * flatWeight h c y e) with hs
    have hsum : ∑ i, (g i - if i = Fin.last n then s else 0) • e i = 0 := by
      have := congrArg L hg
      rw [map_sum, map_zero] at this
      simp only [map_smul] at this
      simp only [hL, foldVec_flatVec hv₀ hok, smul_sub,
        Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul] at this
      simpa [sub_smul, Finset.sum_sub_distrib, ite_smul, hs] using this
    have hgi := Fintype.linearIndependent_iff.1 he _ hsum
    have hne : ∀ j ≠ Fin.last n, g j = 0 := fun j hj => by simpa [hj] using hgi j
    have hsn : s = g (Fin.last n) *
        (h (e (Fin.last n)) / flatDenom h c y e * flatWeight h c y e) :=
      hs.trans (Finset.sum_eq_single _ (fun j _ hj => by simp [hne j hj]) (by simp))
    have hn : g (Fin.last n) = 0 := by
      have := hgi (Fin.last n)
      rw [if_pos rfl, hsn] at this
      field_simp at this
      rw [flatDenom] at this
      refine (mul_eq_zero.1 (show g (Fin.last n) * c = 0 from ?_)).resolve_right hc.ne'
      linear_combination this
    intro i
    by_cases hi : i = Fin.last n
    · exact hi ▸ hn
    · exact hne i hi

section Continuity

variable [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] {X : Type*}
  [TopologicalSpace X] {c y : X → ℝ} {e : X → Fin (n + 1) → V}

/-- The lift of a continuous tuple is continuous. -/
theorem continuous_flatVec (hh : Continuous h) (hc : Continuous c) (hy : Continuous y)
    (he : Continuous e) (hok : ∀ x, IsFlatOK h (c x) (y x) (e x)) (i : Fin (n + 1)) :
    Continuous fun x => flatVec h v₀ (c x) (y x) (e x) i := by
  have hei : ∀ j, Continuous fun x => h (e x j) := fun j =>
    hh.comp ((continuous_apply j).comp he)
  have hpos : ∀ x, 0 < max (h (e x (Fin.last n))) 0 + |y x| := fun x => by
    by_cases hx : y x = 0
    · rw [hx, abs_zero, add_zero]
      exact lt_max_of_lt_left ((hok x).2.1 hx)
    · exact add_pos_of_nonneg_of_pos (le_max_right _ _) (abs_pos.2 hx)
  have hm := (hei (Fin.last n)).max (continuous_const (y := (0 : ℝ)))
  have hw : Continuous fun x => flatWeight h (c x) (y x) (e x) :=
    ((continuous_const.sub hc).max continuous_const).mul (continuous_const.min
      ((continuous_const.mul hm).div (hm.add hy.abs) fun x => (hpos x).ne'))
  exact ((continuous_apply i).comp he).add
    (((hei i).div (hc.add (hw.mul (hei _))) fun x => (flatDenom_pos (hok x)).ne').smul
      (((continuous_const.sub hc).smul continuous_const).sub
        (hw.smul ((continuous_apply _).comp he))))

end Continuity

end CobordismSingularities.Test
