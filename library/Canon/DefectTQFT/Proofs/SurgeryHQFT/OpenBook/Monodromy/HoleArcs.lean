/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Model.Slit
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Monodromy.Punctured

/-!
# The halves of a hole cut at the ends of its slit

The ends of a slit cut the circle of its hole into an upper and a lower half.  Near a slot, off a
ray from it, the plane is star-shaped, so the halves may be compared there with the halves cut at
the bottom and the top: the upper half followed by the lower one backwards is the circle, based at
the bottom, moved along the quarter from the bottom to the left end.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.rayless`: the plane near a slot off a ray.
* `DefectTQFT.SurgeryHQFT.OpenBook.endPt`, `quarter`: the ends of a slit and the quarter.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.deg_halves`: the two halves against the circle.
-/

open Complex (I)
open Set

universe w'

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

open Model (slitDir)

variable {n : ℕ}

/-- The plane near a slot without the ray from it in the direction `v`. -/
def rayless (k : Fin n) (v : ℂ) : Set ℂ :=
  {z | ‖z - k.val‖ < 1 / 2 ∧ ∀ r : ℝ, 0 ≤ r → z - k.val ≠ r • v}

theorem rayless_subset_punctured (k : Fin n) (v : ℂ) : rayless k v ⊆ punctured n := by
  rintro z ⟨h, h₀⟩ j rfl
  rcases eq_or_ne j k with rfl | hj
  · exact h₀ 0 le_rfl (by simp)
  · linarith [one_le_norm_natCast_sub fun e : j.val = k.val => hj (Fin.ext e)]

theorem mem_rayless_iff {k : Fin n} {v o : ℂ} :
    (k.val : ℂ) + o ∈ rayless k v ↔ ‖o‖ < 1 / 2 ∧ ∀ r : ℝ, 0 ≤ r → o ≠ r • v := by
  simp [rayless]

/-- **Off a ray the plane near a slot is star-shaped**, about a point opposite to the ray. -/
theorem starConvex_rayless (k : Fin n) {v : ℂ} (hv : v ≠ 0) (hv' : ‖v‖ ≤ 2) :
    StarConvex ℝ ((k.val : ℂ) + (-(1 / 8) : ℝ) • v) (rayless k v) := by
  intro z hz a b ha hb hab
  set o := z - k.val
  have e : a • ((k.val : ℂ) + (-(1 / 8) : ℝ) • v) + b • z =
      k.val + (b • o + (-(a / 8)) • v) := by
    rw [show b = 1 - a by linarith]
    simp only [o]
    module
  rw [e, mem_rayless_iff]
  refine ⟨?_, fun r hr h => ?_⟩
  · refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hb,
      show ‖-(a / 8)‖ = a / 8 by rw [norm_neg, Real.norm_of_nonneg (by linarith)]]
    rcases hb.eq_or_lt with rfl | hb'
    · nlinarith
    · nlinarith [mul_lt_mul_of_pos_left hz.1 hb', norm_nonneg v]
  · rcases hb.eq_or_lt with rfl | hb'
    · have e' : ((-(a / 8)) - r) • v = 0 := by rw [sub_smul, ← h, zero_smul, zero_add, sub_self]
      rcases smul_eq_zero.1 e' with h' | h'
      · linarith
      · exact hv h'
    · refine hz.2 ((r + a / 8) / b) (div_nonneg (by linarith) hb) ?_
      refine smul_right_injective ℂ hb'.ne' ?_
      show b • o = b • ((r + a / 8) / b) • v
      rw [smul_smul, mul_div_cancel₀ _ hb'.ne', add_smul, ← h, add_assoc, ← add_smul,
        neg_add_cancel, zero_smul, add_zero]

/-- The place of the left (`false`) or right (`true`) end of a slit, from its centre. -/
def endOffset (b : Bool) : ℂ :=
  (if b then (1 / 20 : ℝ) else -(1 / 20)) • slitDir

theorem norm_endOffset (b : Bool) : ‖endOffset b‖ = 1 / 20 := by
  cases b <;> simp [endOffset, Model.norm_slitDir]

/-- An end of a slit. -/
def endPt (k : Fin n) (b : Bool) : punctured n :=
  ⟨k.val + endOffset b, arc_mem_punctured k (norm_endOffset b)⟩

/-- The quarter from the bottom of a hole to the left end of its slit. -/
def quarterPath (k : Fin n) : Path (overSlot k (-1 / 20) (by norm_num)) (endPt k false) :=
  straightBelow _ _ (by simp [overSlot]; norm_num) (by
    simp [endPt, endOffset, slitDir])

/-- A straight path near a slot in the plane off the rays avoided by its points. -/
theorem exists_path_rayless (k : Fin n) {a b : punctured n} (v v' : ℂ)
    (h : ∀ t : unitInterval, (1 - (t : ℝ) : ℂ) * a + (t : ℂ) * b ∈ rayless k v ∧
      (1 - (t : ℝ) : ℂ) * a + (t : ℂ) * b ∈ rayless k v') :
    ∃ p : Path a b, ∀ t, (p t : ℂ) ∈ rayless k v ∧ (p t : ℂ) ∈ rayless k v' :=
  ⟨straight a b fun t => rayless_subset_punctured k v (h t).1, h⟩

/-- **The halves cut at the ends of the slit against the circle.**  A path `u` between the ends
off the lower right ray and a path `l` off the upper ray enclose the hole. -/
theorem deg_halves {G : Type w'} [Group G] (ρ : PathDegree (punctured n) G) (k : Fin n)
    (u l : Path (endPt k false) (endPt k true))
    (hu : ∀ t, (u t : ℂ) ∈ rayless k (1 - I)) (hl : ∀ t, (l t : ℂ) ∈ rayless k I) :
    ρ.deg u * (ρ.deg l)⁻¹ =
      (ρ.deg (quarterPath k))⁻¹ * (ρ.deg (arcLeft k) * ρ.deg (arcRight k)) * ρ.deg (quarterPath k) := by
  have hconv : ∀ {a b : ℂ}, ‖a‖ = 1 / 20 → ‖b‖ = 1 / 20 → ∀ t : unitInterval,
      ‖(1 - (t : ℝ) : ℂ) * a + (t : ℂ) * b‖ < 1 / 2 := fun {a b} ha hb t => by
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Complex.norm_real, ha, hb, Real.norm_of_nonneg t.2.1,
      Real.norm_of_nonneg (by linarith [t.2.2])]
    linarith
  have hshift : ∀ (a b : ℂ) (t : unitInterval), (1 - (t : ℝ) : ℂ) * ((k.val : ℂ) + a) +
      (t : ℂ) * ((k.val : ℂ) + b) = k.val + ((1 - (t : ℝ) : ℂ) * a + (t : ℂ) * b) := fun a b t => by
    ring
  have hpt : ∀ y : ℝ, |y| = 1 / 20 → ‖(y : ℂ) * I‖ = 1 / 20 := fun y hy => by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, hy]
  have hA : ∀ t, (quarterPath k t : ℂ) ∈ rayless k (1 - I) ∧ (quarterPath k t : ℂ) ∈ rayless k I :=
    fun t => by
    rw [show (quarterPath k t : ℂ) = _ from straight_apply _ _ _ t,
      show ((overSlot k (-1 / 20) (by norm_num) : punctured n) : ℂ) = k.val + ((-1 / 20 : ℝ) : ℂ) * I
        from rfl, show (endPt k false : ℂ) = k.val + endOffset false from rfl, hshift]
    simp only [mem_rayless_iff, hconv (hpt (-1 / 20) (by norm_num)) (norm_endOffset false) t, true_and]
    constructor <;> intro r hr e <;> rw [Complex.ext_iff] at e <;>
      simp [endOffset, slitDir] at e <;> nlinarith [t.2.1, t.2.2]
  obtain ⟨Q, hQ⟩ := exists_path_rayless k (a := overSlot k (1 / 20) (by norm_num))
    (b := endPt k true) (1 - I) (-1) fun t => by
    rw [show ((overSlot k (1 / 20) (by norm_num) : punctured n) : ℂ) = k.val + ((1 / 20 : ℝ) : ℂ) * I
      from rfl, show (endPt k true : ℂ) = k.val + endOffset true from rfl, hshift]
    simp only [mem_rayless_iff, hconv (hpt (1 / 20) (by norm_num)) (norm_endOffset true) t, true_and]
    constructor <;> intro r hr e <;> rw [Complex.ext_iff] at e <;>
      simp [endOffset, slitDir] at e <;> nlinarith [t.2.1, t.2.2]
  obtain ⟨R, hR⟩ := exists_path_rayless k (a := overSlot k (-1 / 20) (by norm_num))
    (b := endPt k true) I (-1) fun t => by
    rw [show ((overSlot k (-1 / 20) (by norm_num) : punctured n) : ℂ) = k.val + ((-1 / 20 : ℝ) : ℂ) * I
      from rfl, show (endPt k true : ℂ) = k.val + endOffset true from rfl, hshift]
    simp only [mem_rayless_iff, hconv (hpt (-1 / 20) (by norm_num)) (norm_endOffset true) t, true_and]
    constructor <;> intro r hr e <;> rw [Complex.ext_iff] at e <;>
      simp [endOffset, slitDir] at e <;>
        first | (obtain ⟨rfl, e⟩ := e; simp at e; linarith) | nlinarith [t.2.1, t.2.2]
  have hlt : ∀ t : ℝ, ‖arcOffset t‖ < 1 / 2 := fun t => by rw [norm_arcOffset]; norm_num
  have hleft : ∀ t, (arcLeft k t : ℂ) ∈ rayless k (1 - I) := fun t => by
    show (k.val : ℂ) + arcOffset t ∈ _
    refine mem_rayless_iff.2 ⟨hlt _, fun r hr e => ?_⟩
    have := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le t.2.1)
      (mul_le_of_le_one_right Real.pi_pos.le t.2.2)
    have h₁ := congrArg Complex.re e
    have h₂ := norm_arcOffset (t : ℝ)
    rw [re_arcOffset] at h₁
    simp at h₁
    obtain rfl : r = 0 := by linarith
    rw [e] at h₂
    simp at h₂
  have hright : ∀ t, (arcRight k t : ℂ) ∈ rayless k (-1) := fun t => by
    show (k.val : ℂ) + arcOffset ((t : ℝ) + 1) ∈ _
    refine mem_rayless_iff.2 ⟨hlt _, fun r hr e => ?_⟩
    have := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le t.2.1)
      (mul_le_of_le_one_right Real.pi_pos.le t.2.2)
    have h₁ := congrArg Complex.re e
    have h₂ := norm_arcOffset ((t : ℝ) + 1)
    rw [re_arcOffset, mul_add, mul_one, Real.sin_add_pi] at h₁
    simp at h₁
    obtain rfl : r = 0 := by linarith
    rw [e] at h₂
    simp at h₂
  have hI : (1 : ℂ) - I ≠ 0 := fun h => by simpa using congrArg Complex.re h
  have htrans : ∀ {S : Set ℂ} {a b c : punctured n} (p : Path a b) (q : Path b c),
      (∀ t, (p t : ℂ) ∈ S) → (∀ t, (q t : ℂ) ∈ S) → ∀ t, (p.trans q t : ℂ) ∈ S := by
    intro S a b c p q hp hq t
    rw [Path.trans_apply]
    split_ifs <;> [exact hp _; exact hq _]
  have e₁ : ρ.deg u = ρ.deg ((quarterPath k).symm.trans ((arcLeft k).trans Q)) :=
    ρ.deg_eq_of_starConvex (starConvex_rayless k hI (by
        refine (norm_sub_le _ _).trans ?_; norm_num)) (rayless_subset_punctured _ _) _ _ rfl rfl hu
      (htrans _ _ (fun t => (hA _).1) (htrans _ _ hleft fun t => (hQ t).1))
  have e₂ : ρ.deg l = ρ.deg ((quarterPath k).symm.trans R) :=
    ρ.deg_eq_of_starConvex (starConvex_rayless k Complex.I_ne_zero (by norm_num))
      (rayless_subset_punctured _ _) _ _ rfl rfl hl
      (htrans _ _ (fun t => (hA _).2) fun t => (hR t).1)
  have e₃ : ρ.deg (arcRight k) = ρ.deg (Q.trans R.symm) :=
    ρ.deg_eq_of_starConvex (starConvex_rayless k (neg_ne_zero.2 one_ne_zero) (by norm_num))
      (rayless_subset_punctured _ _) _ _ rfl rfl hright
      (htrans _ _ (fun t => (hQ t).2) fun t => (hR _).2)
  rw [e₁, e₂, e₃]
  simp only [ρ.deg_trans, ρ.deg_symm]
  group

end DefectTQFT.SurgeryHQFT.OpenBook

end
