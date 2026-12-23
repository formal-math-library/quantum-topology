/-
Tests for `Canon.Export.TQFT.HoleLongitude`.
-/
import Canon.Export.TQFT.HoleLongitude
import Canon.Export.TQFT.StandardHandlebodies.Sanity
import Canon.Lemmas.Skein.Functoriality

/-!
# Tests for longitudes around holes

* Longitudes exist at every allowed height and width, are determined by them, wind once about
  their hole and not about the others, and the empty link is none.
* Added to the empty link a longitude gives itself; it adds points, and it is put above: the
  upper of two longitudes is added to the lower one, and not the other way round.
-/

noncomputable section

namespace Export

namespace HoleLongitudeSanity

open Set StandardHandlebodiesSanity
open scoped Manifold ContDiff

variable {genera : List ℕ} {k : Fin genera.length} {j : Fin (genera.get k)}

/-- Test helper: two centres of holes of one handlebody are at least three apart. -/
theorem three_le_norm_centre_sub {i : Fin (genera.get k)} (hi : i ≠ j) :
    (3 : ℝ) ≤ ‖3 * (((i : ℕ) : ℂ) + 1) - 3 * (((j : ℕ) : ℂ) + 1)‖ := by
  have h0 : ((i : ℕ) : ℤ) - (j : ℕ) ≠ 0 :=
    sub_ne_zero.2 (by exact_mod_cast Fin.val_ne_of_ne hi)
  have h1 : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - (j : ℕ)| := by
    have := (Int.cast_le (R := ℝ)).2 (Int.one_le_abs h0)
    push_cast at this
    exact this
  rw [show 3 * (((i : ℕ) : ℂ) + 1) - 3 * (((j : ℕ) : ℂ) + 1) =
    ((3 * (((i : ℕ) : ℝ) - (j : ℕ)) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  linarith

/-- Longitudes exist at every allowed height and width, and wind once about their hole. -/
theorem exists_isHoleLongitude (k : Fin genera.length) (j : Fin (genera.get k)) {h w : ℝ}
    (hw : 0 < w) (hlo : 2 * (k : ℕ) < h - 2 * w) (hhi : h + 2 * w < 2 * (k : ℕ) + 1) :
    ∃ C : Skein.FramedLink (𝓡 3) (standardHandlebodies genera),
      IsHoleLongitude C k j h w ∧ holeSign C k j = -1 ∧
        (∀ i : Fin (genera.get k), i ≠ j → holeSign C k i = 1) ∧
        (!₂[3 * (((j : ℕ) : ℝ) + 1) + 5 / 4, 0, h] : EuclideanSpace ℝ (Fin 3)) ∈
          Subtype.val '' (C : Set (standardHandlebodies genera)) := by
  set a : ℂ := 3 * (((j : ℕ) : ℂ) + 1) with ha
  have hin : ∀ (z : Circle) (t : ℝ), t ∈ Ioo (2 * (k : ℕ) : ℝ) (2 * (k : ℕ) + 1) →
      pointAt (a + ((5 / 4 : ℝ) : ℂ) * z) t ∈ standardHandlebodies genera := by
    intro z t ht
    refine ⟨k, by rwa [pointAt_two], ?_, fun i => ?_⟩
    · rw [spacePlaneCoord_pointAt]
      refine (norm_add_le _ _).trans_lt ?_
      have hj : ((j : ℕ) : ℝ) + 1 ≤ (genera.get k : ℕ) := by exact_mod_cast j.2
      rw [ha, norm_mul, norm_mul, Circle.norm_coe, Complex.norm_real,
        show ((j : ℕ) : ℂ) + 1 = (((j : ℕ) + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast,
        Nat.cast_succ, show ‖(3 : ℂ)‖ = 3 by norm_num, show ‖(5 / 4 : ℝ)‖ = 5 / 4 by norm_num]
      linarith
    · rw [spacePlaneCoord_pointAt]
      rcases eq_or_ne i j with rfl | hi
      · rw [ha, add_sub_cancel_left, norm_mul, Circle.norm_coe, Complex.norm_real]
        norm_num
      · have h1 := three_le_norm_centre_sub hi
        rw [← ha] at h1
        have h2 := norm_sub_norm_le (3 * (((i : ℕ) : ℂ) + 1) - a) (((5 / 4 : ℝ) : ℂ) * z)
        rw [norm_mul, Circle.norm_coe, Complex.norm_real] at h2
        rw [show a + ((5 / 4 : ℝ) : ℂ) * z - 3 * (((i : ℕ) : ℂ) + 1) =
          -(3 * (((i : ℕ) : ℂ) + 1) - a - ((5 / 4 : ℝ) : ℂ) * z) by ring, norm_neg]
        norm_num at h2 ⊢
        linarith
  have hmem : ∀ p, bandMap a h w p ∈ standardHandlebodies genera := fun p => by
    rw [bandMap_apply]
    refine hin _ _ ?_
    have hπ := Real.pi_pos
    have h1 := Real.neg_pi_div_two_lt_arctan p.2
    have h2 := Real.arctan_lt_pi_div_two p.2
    have e : 4 / Real.pi * (Real.pi / 2) = 2 := by field_simp; norm_num
    have h4 : (0 : ℝ) < 4 / Real.pi := by positivity
    have hu := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h2 h4) hw
    have hl := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h1 h4) hw
    rw [e] at hu
    rw [mul_neg, e] at hl
    constructor <;> nlinarith
  obtain ⟨b, hb, hcore, himg⟩ := exists_bandFamily a h w hw hmem
  set C : Skein.FramedLink (𝓡 3) (standardHandlebodies genera) :=
    ⟨Skein.bandSet b, 1, b, hb, rfl⟩
  have hh' : h ∈ Ioo (2 * (k : ℕ) : ℝ) (2 * (k : ℕ) + 1) := ⟨by linarith, by linarith⟩
  set c := roundCircle a (5 / 4) h fun z => hin z h hh' with hc
  have hC : C.HasCores fun _ : Fin 1 => c := ⟨b, hb, rfl, fun i s => by
    refine Subtype.ext ?_
    rw [Subsingleton.elim i 0, hcore s]
    simp [hc, roundCircle]⟩
  refine ⟨C, ⟨hw, by linarith, by linarith, himg⟩, ?_, fun i hi => ?_, ?_⟩
  · rw [holeSign_eq hC, Fin.sum_univ_one,
      (holeWinding_roundCircle k j a (5 / 4) h (by norm_num) hh' _).1 (by rw [← ha]; norm_num),
      zpow_one]
  · rw [holeSign_eq hC, Fin.sum_univ_one,
      (holeWinding_roundCircle k i a (5 / 4) h (by norm_num) hh' _).2
        (by linarith [three_le_norm_centre_sub hi]), zpow_zero]
  · change _ ∈ Subtype.val '' Skein.bandSet b
    rw [himg]
    refine ⟨⟨by simp; linarith, by simp; linarith⟩, ?_⟩
    rw [show (⟨(!₂[3 * (((j : ℕ) : ℝ) + 1) + 5 / 4, 0, h] : EuclideanSpace ℝ (Fin 3)) 0,
      (!₂[3 * (((j : ℕ) : ℝ) + 1) + 5 / 4, 0, h] : EuclideanSpace ℝ (Fin 3)) 1⟩ : ℂ) - a =
        ((5 / 4 : ℝ) : ℂ) by apply Complex.ext <;> simp [ha], Complex.norm_real]
    norm_num

/-- The height and the width determine the longitude. -/
theorem isHoleLongitude_unique {C C' : Skein.FramedLink (𝓡 3) (standardHandlebodies genera)}
    {h w : ℝ} (hC : IsHoleLongitude C k j h w) (hC' : IsHoleLongitude C' k j h w) : C = C' :=
  Skein.FramedLink.ext (Subtype.val_injective.image_injective (hC.2.2.2.trans hC'.2.2.2.symm))

/-- Test helper: a point of a longitude at a height between its ends. -/
theorem exists_mem_height {C : Skein.FramedLink (𝓡 3) (standardHandlebodies genera)} {h w t : ℝ}
    (hC : IsHoleLongitude C k j h w) (ht : t ∈ Icc (h - w) (h + w)) :
    ∃ x ∈ C, (x : EuclideanSpace ℝ (Fin 3)) 2 = t := by
  have : (!₂[3 * (((j : ℕ) : ℝ) + 1) + 5 / 4, 0, t] : EuclideanSpace ℝ (Fin 3)) ∈
      Subtype.val '' (C : Set (standardHandlebodies genera)) := by
    rw [hC.2.2.2]
    refine ⟨by simpa using ht, ?_⟩
    rw [show (⟨(!₂[3 * (((j : ℕ) : ℝ) + 1) + 5 / 4, 0, t] : EuclideanSpace ℝ (Fin 3)) 0,
      (!₂[3 * (((j : ℕ) : ℝ) + 1) + 5 / 4, 0, t] : EuclideanSpace ℝ (Fin 3)) 1⟩ : ℂ) -
        3 * ((j : ℕ) + 1) = ((5 / 4 : ℝ) : ℂ) by apply Complex.ext <;> simp,
      Complex.norm_real]
    norm_num
  obtain ⟨x, hx, he⟩ := this
  exact ⟨x, hx, by rw [he]; simp⟩

/-- The empty link is no longitude. -/
theorem not_isHoleLongitude_empty (h w : ℝ) :
    ¬ IsHoleLongitude (∅ : Skein.FramedLink (𝓡 3) (standardHandlebodies genera)) k j h w := by
  intro H
  obtain ⟨x, hx, -⟩ := exists_mem_height H (t := h) ⟨by linarith [H.1], by linarith [H.1]⟩
  simp [← SetLike.mem_coe] at hx

/-- Test helper: a longitude added above a link has points higher than the link. -/
theorem exists_higher {L W : Skein.FramedLink (𝓡 3) (standardHandlebodies genera)}
    (H : IsLongitudeAddition k j L W) :
    ∃ x ∈ W, x ∉ L ∧ (x : EuclideanSpace ℝ (Fin 3)) 2 ∈
      Ioo (2 * (k : ℕ) : ℝ) (2 * (k : ℕ) + 1) ∧
      ∀ y ∈ L, (y : EuclideanSpace ℝ (Fin 3)) 2 ∈ Ioo (2 * (k : ℕ) : ℝ) (2 * (k : ℕ) + 1) →
        (y : EuclideanSpace ℝ (Fin 3)) 2 < (x : EuclideanSpace ℝ (Fin 3)) 2 := by
  obtain ⟨C, h, w, hC, habove, hW⟩ := H
  obtain ⟨x, hx, hxt⟩ := exists_mem_height hC (t := h) ⟨by linarith [hC.1], by linarith [hC.1]⟩
  have hslab : (x : EuclideanSpace ℝ (Fin 3)) 2 ∈ Ioo (2 * (k : ℕ) : ℝ) (2 * (k : ℕ) + 1) := by
    rw [hxt]
    constructor <;> linarith [hC.1, hC.2.1, hC.2.2.1]
  refine ⟨x, ?_, fun hxL => ?_, hslab, fun y hy hys => ?_⟩
  · rw [← SetLike.mem_coe, hW]
    exact Or.inr hx
  · linarith [habove x hxL hslab, hC.1]
  · rw [hxt]
    linarith [habove y hy hys, hC.1]

/-- A longitude is what adding it to the empty link gives, so it can be added, with sign `-1` at
its hole. -/
theorem exists_isLongitudeAddition_empty (k : Fin genera.length) (j : Fin (genera.get k)) :
    ∃ W, IsLongitudeAddition k j ∅ W ∧ holeSign W k j = -1 := by
  obtain ⟨C, hC, hs, -, -⟩ := exists_isHoleLongitude k j (h := 2 * (k : ℕ) + 1 / 2) (w := 1 / 8)
    (by norm_num) (by linarith) (by linarith)
  refine ⟨C, ⟨C, _, _, hC, fun x hx => ?_, by simp⟩, hs⟩
  simp [← SetLike.mem_coe] at hx

/-- Adding a longitude changes every link. -/
theorem not_isLongitudeAddition_self (L : Skein.FramedLink (𝓡 3) (standardHandlebodies genera)) :
    ¬ IsLongitudeAddition k j L L := fun H => by
  obtain ⟨x, hx, hxL, -⟩ := exists_higher H
  exact hxL hx

/-- The upper of two longitudes is added to the lower one, not the lower to the upper one. -/
theorem exists_upper_not_lower (k : Fin genera.length) (j : Fin (genera.get k)) :
    ∃ L L' W : Skein.FramedLink (𝓡 3) (standardHandlebodies genera),
      (L : Set (standardHandlebodies genera)).Nonempty ∧
      (∃ h w, IsHoleLongitude L k j h w) ∧
      (∀ x ∈ L, (x : EuclideanSpace ℝ (Fin 3)) 2 ∈
        Ioo (2 * (k : ℕ) : ℝ) (2 * (k : ℕ) + 1 / 2)) ∧
      (∀ x ∈ L', (x : EuclideanSpace ℝ (Fin 3)) 2 ∈
        Ioo (2 * (k : ℕ) + 1 / 2 : ℝ) (2 * (k : ℕ) + 1)) ∧
      IsLongitudeAddition k j L W ∧ (W : Set (standardHandlebodies genera)) =
        (L : Set (standardHandlebodies genera)) ∪ (L' : Set (standardHandlebodies genera)) ∧
      ¬ IsLongitudeAddition k j L' W := by
  obtain ⟨C, hC, -, -, -⟩ := exists_isHoleLongitude k j (h := 2 * (k : ℕ) + 1 / 4) (w := 1 / 16)
    (by norm_num) (by linarith) (by linarith)
  obtain ⟨C', hC', -, -, -⟩ := exists_isHoleLongitude k j (h := 2 * (k : ℕ) + 3 / 4) (w := 1 / 16)
    (by norm_num) (by linarith) (by linarith)
  have hle : ∀ {D : Skein.FramedLink (𝓡 3) (standardHandlebodies genera)} {h w : ℝ},
      IsHoleLongitude D k j h w → ∀ x ∈ D,
        (x : EuclideanSpace ℝ (Fin 3)) 2 ∈ Icc (h - w) (h + w) := fun hD x hx =>
    ((Set.ext_iff.1 hD.2.2.2 x).1 ⟨x, hx, rfl⟩).1
  have hdis : Disjoint (C : Set (standardHandlebodies genera))
      (C' : Set (standardHandlebodies genera)) := by
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    linarith [(hle hC x hx).2, (hle hC' x hx').1]
  obtain ⟨z, hz, -⟩ := exists_mem_height hC (t := 2 * (k : ℕ) + 1 / 4)
    ⟨by linarith, by linarith⟩
  refine ⟨C, C', C.union C', ⟨z, hz⟩, ⟨_, _, hC⟩,
    fun x hx => ⟨by linarith [(hle hC x hx).1], by linarith [(hle hC x hx).2]⟩,
    fun x hx => ⟨by linarith [(hle hC' x hx).1], by linarith [(hle hC' x hx).2]⟩,
    ⟨C', _, _, hC', fun x hx _ => ?_, Skein.FramedLink.coe_union hdis⟩,
    Skein.FramedLink.coe_union hdis, fun H => ?_⟩
  · linarith [(hle hC x hx).2]
  · obtain ⟨x, hx, hxC', hslab, hup⟩ := exists_higher H
    rw [← SetLike.mem_coe, Skein.FramedLink.coe_union hdis] at hx
    rcases hx with hx | hx
    · obtain ⟨y, hy, hyt⟩ := exists_mem_height hC' (t := 2 * (k : ℕ) + 3 / 4)
        ⟨by linarith, by linarith⟩
      have := hup y hy (by rw [hyt]; constructor <;> linarith)
      linarith [(hle hC x hx).2]
    · exact hxC' hx

end HoleLongitudeSanity

end Export

end
