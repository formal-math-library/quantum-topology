/-
Coordinates on the line through two glued ends, and shifts of heights along it.
-/
import Canon.Lemmas.Analysis.MonotoneInterpolation

/-!
# The neck between two stages

An end profile is an increasing diffeomorphism of the line onto the positive numbers, the identity
from one on.  Two lines of heights are glued when the height `ρ t` of the first is the height
`-ρ (-t)` of the second; the result is one line, with the zero of the second at `3`.  Heights on a
single line are shifted onto it so that the zero of a point of weight one stays at `0` and that of
a point of weight zero goes to `3`.

## Main results

* `BordismPresentation.Signature.IsEndProfile`: the profiles.
* `BordismPresentation.Signature.IsEndProfile.exists_neck`: the glued line.
* `BordismPresentation.Signature.shiftHeight`: the shift, with its properties.
-/

open scoped ContDiff Topology
open Set Function Filter MonotoneInterpolation

noncomputable section

namespace BordismPresentation.Signature

/-- An increasing diffeomorphism of the line onto the positive numbers, the identity from one
on. -/
structure IsEndProfile (ρ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ ρ
  deriv_pos : ∀ t, 0 < deriv ρ t
  eq_self : ∀ t, 1 ≤ t → ρ t = t
  range_eq : range ρ = Ioi 0

namespace IsEndProfile

variable {ρ : ℝ → ℝ} (hρ : IsEndProfile ρ)

include hρ

/-- The profile is increasing. -/
theorem strictMono : StrictMono ρ := strictMono_of_deriv_pos hρ.deriv_pos

/-- The profile is positive. -/
theorem pos (t : ℝ) : 0 < ρ t := hρ.range_eq.subset (mem_range_self t)

/-- Up to one the profile is at most one. -/
theorem le_one {t : ℝ} (ht : t ≤ 1) : ρ t ≤ 1 :=
  (hρ.strictMono.monotone ht).trans_eq (hρ.eq_self 1 le_rfl)

/-- **The neck**: the heights of the two stages glued along their ends are coordinates on one
line, `u ↦ φ u` below `3` and `u ↦ φ' u` above `0`. -/
theorem exists_neck : ∃ (φ φ' : ℝ → ℝ) (U : ℝ → ℝ),
    (ContDiff ℝ ∞ U ∧ (∀ t, 0 < deriv U t) ∧ range U = Ioo 0 3) ∧
    (∀ t, φ (U t) = ρ t) ∧ (∀ t, φ' (U t) = -ρ (-t)) ∧
    (∀ u, u < ρ (-1) → φ u = u) ∧ (∀ u, 3 - ρ (-1) < u → φ' u = u - 3) := by
  have hf₁ : ContDiff ℝ ∞ fun t => 3 - ρ (-t) := contDiff_const.sub (hρ.contDiff.comp contDiff_neg)
  have hd₁ : ∀ t, 0 < deriv (fun t => 3 - ρ (-t)) t := fun t => by
    rw [deriv_const_sub, deriv_comp_neg, neg_neg]
    exact hρ.deriv_pos _
  obtain ⟨U, hU, hUd, hl, hr⟩ := exists_contDiff_deriv_pos_of_le (a := -1) (b := 1) (by norm_num)
    isOpen_univ isOpen_univ (subset_univ _) (subset_univ _) hρ.contDiff.contDiffOn hf₁.contDiffOn
    (fun t _ => hρ.deriv_pos t) (fun t _ => hd₁ t) fun t ht => by
      linarith [hρ.le_one ht.2, hρ.le_one (show -t ≤ 1 by linarith [ht.1])]
  have hm : StrictMono U := strictMono_of_deriv_pos hUd
  have hlow : ∀ t, 0 < U t := fun t => by
    rcases le_or_gt t (-1) with h | h
    · exact hl t h ▸ hρ.pos t
    · linarith [hm h, hl (-1) le_rfl, hρ.pos (-1)]
  have hhigh : ∀ t, U t < 3 := fun t => by
    rcases le_or_gt 1 t with h | h
    · linarith [hr t h, hρ.pos (-t)]
    · linarith [hm h, hr 1 le_rfl, hρ.pos (-1)]
  have hmem : ∀ u, 0 < u → u < ρ (-1) → u ∈ range U := fun u hu hu' => by
    obtain ⟨t, rfl⟩ := hρ.range_eq.symm.subset hu
    exact ⟨t, hl t (hρ.strictMono.lt_iff_lt.1 hu').le⟩
  have hmem' : ∀ u, 3 - ρ (-1) < u → u < 3 → u ∈ range U := fun u hu hu' => by
    obtain ⟨t, ht⟩ := hρ.range_eq.symm.subset (show 0 < 3 - u by linarith)
    have : t < -1 := hρ.strictMono.lt_iff_lt.1 (by linarith)
    exact ⟨-t, by rw [hr _ (by linarith), neg_neg, ht]; ring⟩
  have hrange : range U = Ioo 0 3 := by
    refine subset_antisymm (range_subset_iff.2 fun t => ⟨hlow t, hhigh t⟩) fun u hu => ?_
    rcases lt_or_ge u (ρ (-1)) with h | h
    · exact hmem u hu.1 h
    rcases lt_or_ge (3 - ρ (-1)) u with h' | h'
    · exact hmem' u h' hu.2
    exact mem_range_of_exists_le_of_exists_ge hU.continuous ⟨-1, by rw [hl _ le_rfl]; exact h⟩
      ⟨1, by rw [hr _ le_rfl]; exact h'⟩
  refine ⟨fun u => if u < ρ (-1) then u else ρ (invFun U u),
    fun u => if 3 - ρ (-1) < u then u - 3 else -ρ (-invFun U u), U, ⟨hU, hUd, hrange⟩,
    fun t => ?_, fun t => ?_, fun u hu => if_pos hu, fun u hu => if_pos hu⟩
  · simp only [leftInverse_invFun hm.injective t]
    split_ifs with h
    · exact hl t (not_lt.1 fun h' => by linarith [hm h', hl (-1) le_rfl])
    · rfl
  · simp only [leftInverse_invFun hm.injective t]
    split_ifs with h
    · have : 1 ≤ t := not_lt.1 fun h' => by linarith [hm h', hr 1 le_rfl]
      linarith [hr t this]
    · rfl

end IsEndProfile

/-- The height on the glued line of a point of weight `c` at height `v`: constant weight one keeps
heights up to `1`, weight zero adds `3` from `-4` on. -/
def shiftHeight (c v : ℝ) : ℝ := v + 3 * (c * switch 1 2 v + (1 - c) * switch (-5) (-4) v)

/-- The shift is smooth in the weight and the height. -/
theorem contDiff_shiftHeight : ContDiff ℝ ∞ fun p : ℝ × ℝ => shiftHeight p.1 p.2 := by
  unfold shiftHeight
  exact contDiff_snd.add (contDiff_const.mul ((contDiff_fst.mul
    ((contDiff_switch _ _).comp contDiff_snd)).add ((contDiff_const.sub contDiff_fst).mul
      ((contDiff_switch _ _).comp contDiff_snd))))

/-- Far down the shift is the identity. -/
theorem shiftHeight_of_le (c : ℝ) {v : ℝ} (hv : v ≤ -5) : shiftHeight c v = v := by
  simp [shiftHeight, switch_of_le (show (1 : ℝ) < 2 by norm_num) (show v ≤ 1 by linarith),
    switch_of_le (show (-5 : ℝ) < -4 by norm_num) hv]

/-- Far up the shift adds three. -/
theorem shiftHeight_of_ge (c : ℝ) {v : ℝ} (hv : 2 ≤ v) : shiftHeight c v = v + 3 := by
  simp [shiftHeight, switch_of_ge (show (1 : ℝ) < 2 by norm_num) hv,
    switch_of_ge (show (-5 : ℝ) < -4 by norm_num) (show -4 ≤ v by linarith)]

/-- With weight one heights up to one are kept. -/
theorem shiftHeight_one_of_le {v : ℝ} (hv : v ≤ 1) : shiftHeight 1 v = v := by
  simp [shiftHeight, switch_of_le (show (1 : ℝ) < 2 by norm_num) hv]

/-- With weight zero heights from `-4` on get three more. -/
theorem shiftHeight_zero_of_ge {v : ℝ} (hv : -4 ≤ v) : shiftHeight 0 v = v + 3 := by
  simp [shiftHeight, switch_of_ge (show (-5 : ℝ) < -4 by norm_num) hv]

variable {c : ℝ}

/-- For weights in the interval the shift has positive derivative in the height. -/
theorem deriv_shiftHeight_pos (hc : c ∈ Icc (0 : ℝ) 1) (v : ℝ) : 0 < deriv (shiftHeight c) v := by
  have h : ∀ a b : ℝ, HasDerivAt (switch a b) (deriv (switch a b) v) v := fun a b =>
    ((contDiff_switch a b).differentiable (by simp) v).hasDerivAt
  have hd : HasDerivAt (shiftHeight c)
      (1 + 3 * (c * deriv (switch 1 2) v + (1 - c) * deriv (switch (-5) (-4)) v)) v :=
    (hasDerivAt_id v).add ((((h 1 2).const_mul c).add ((h (-5) (-4)).const_mul (1 - c))).const_mul
      3)
  rw [hd.deriv]
  have := mul_nonneg hc.1 (deriv_switch_nonneg (show (1 : ℝ) < 2 by norm_num) v)
  have := mul_nonneg (sub_nonneg.2 hc.2)
    (deriv_switch_nonneg (show (-5 : ℝ) < -4 by norm_num) v)
  linarith

/-- For weights in the interval the shift is increasing. -/
theorem strictMono_shiftHeight (hc : c ∈ Icc (0 : ℝ) 1) : StrictMono (shiftHeight c) :=
  strictMono_of_deriv_pos (deriv_shiftHeight_pos hc)

/-- For weights in the interval the shift adds between zero and three. -/
theorem shiftHeight_mem_Icc (hc : c ∈ Icc (0 : ℝ) 1) (v : ℝ) :
    shiftHeight c v ∈ Icc v (v + 3) := by
  have := mul_nonneg hc.1 (switch_nonneg 1 2 v)
  have := mul_nonneg (sub_nonneg.2 hc.2) (switch_nonneg (-5) (-4) v)
  have := mul_le_of_le_one_right hc.1 (switch_le_one 1 2 v)
  have := mul_le_of_le_one_right (sub_nonneg.2 hc.2) (switch_le_one (-5) (-4) v)
  unfold shiftHeight
  constructor <;> linarith

/-- The shift is onto. -/
theorem surjective_shiftHeight (c : ℝ) : Surjective (shiftHeight c) := fun u => by
  have hcont : Continuous (shiftHeight c) :=
    (contDiff_shiftHeight.comp (contDiff_const.prodMk contDiff_id)).continuous
  refine mem_range_of_exists_le_of_exists_ge hcont ⟨min u (-5), ?_⟩ ⟨max u 2, ?_⟩
  · rw [shiftHeight_of_le c (min_le_right _ _)]
    exact min_le_left _ _
  · rw [shiftHeight_of_ge c (le_max_right _ _)]
    linarith [le_max_left u 2]

end BordismPresentation.Signature
