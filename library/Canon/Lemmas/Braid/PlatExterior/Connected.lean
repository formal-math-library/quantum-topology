/-
Connectedness of the exterior of a plat and of its parts between two levels.
-/
import Canon.Lemmas.Braid.PlatExterior.Manifold
import Mathlib.Analysis.Convex.PathConnected

/-!
# The exterior of a plat is path connected

A point of the exterior of the empty word moves along the imaginary direction, away from the real
axis, to one of the two walls of the box, and the walls are joined along a third one.  So the part
between two levels is path connected, and so is the exterior of every plat.

## Main results

* `Braid.PlatExterior.isPathConnected_straight`: the parts of the exterior of the empty word.
* `Braid.PlatExterior.isPathConnected_carrier_inter`: the parts of the exterior of a plat.
* `Braid.PlatExterior.isPathConnected_carrier`: the exterior of a plat.
-/

noncomputable section

open Set

namespace Braid

namespace PlatExterior

open Straighten

variable {m r : ℕ}

/-- Moving away from the real axis keeps a point in the exterior of the empty word. -/
theorem mem_straight_of_sq_le {q : ℂ × ℝ} (hq : q ∈ straight m r) {y : ℝ}
    (hy : y ∈ Icc (-3 : ℝ) 3) (hle : q.1.im ^ 2 ≤ y ^ 2) :
    ((⟨q.1.re, y⟩ : ℂ), q.2) ∈ straight m r := by
  obtain ⟨⟨hre, -⟩, hz, hk, hi⟩ := hq
  refine ⟨⟨hre, hy⟩, hz, fun k => ?_, fun i => ?_⟩
  · refine (hk k).trans ?_
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.natCast_re, Complex.sub_im, Complex.natCast_im, sub_zero]
    nlinarith
  · refine (hi i).trans ?_
    simp only [loopFun, loopRadius]
    linarith

/-- A point of the box on a wall of the imaginary direction lies in the exterior. -/
theorem mem_straight_of_abs_im {p : ℂ} {z : ℝ} (hp : p ∈ box (m + 2 * r))
    (hz : z ∈ Icc (-2 : ℝ) 2) (h : 1 ≤ |p.im|) : (p, z) ∈ straight m r := by
  refine ⟨hp, hz, fun k => le_trans ?_ (Complex.abs_im_le_norm _), fun i => ?_⟩
  · simp only [Complex.sub_im, Complex.natCast_im, sub_zero]
    linarith
  · have h' : 1 ≤ p.im ^ 2 := by nlinarith [sq_abs p.im]
    simp only [loopFun]
    nlinarith [sq_nonneg (loopRadius m i (p, z) - 1 / 2)]

/-- A point of the box at the real part `-1` lies in the exterior. -/
theorem mem_straight_of_re {p : ℂ} {z : ℝ} (hp : p ∈ box (m + 2 * r))
    (hz : z ∈ Icc (-2 : ℝ) 2) (h : p.re = -1) : (p, z) ∈ straight m r := by
  refine ⟨hp, hz, fun k => le_trans ?_ (Complex.abs_re_le_norm _), fun i => ?_⟩
  · simp only [Complex.sub_re, Complex.natCast_re, h]
    have : (0 : ℝ) ≤ k.val := Nat.cast_nonneg _
    rw [abs_of_nonpos (by linarith)]
    linarith
  · by_contra hc
    obtain ⟨h1, -⟩ := bounds_of_loopFun_nonpos (not_le.1 hc).le
    rw [abs_le, pairCentre] at h1
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have h0' : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    simp only [h] at h1
    linarith

/-- The part of the exterior of the empty word over a convex set of levels is path connected. -/
theorem isPathConnected_straight (hM : 1 ≤ m + 2 * r) {J : Set ℝ} (hJ : Convex ℝ J)
    (hne : J.Nonempty) (hsub : J ⊆ Icc (-2 : ℝ) 2) :
    IsPathConnected (straight m r ∩ {q | q.2 ∈ J}) := by
  obtain ⟨z₀, hz₀⟩ := hne
  set S := straight m r ∩ {q : ℂ × ℝ | q.2 ∈ J}
  have hM' : (1 : ℝ) ≤ ((m + 2 * r : ℕ) : ℝ) := by exact_mod_cast hM
  have hseg : ∀ a b : ℂ × ℝ, segment ℝ a b ⊆ S → JoinedIn S a b := fun a b h =>
    JoinedIn.of_segment_subset h
  have hcorner : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ z ∈ J, ((⟨-1, y⟩ : ℂ), z) ∈ S := fun y hy z hz =>
    ⟨mem_straight_of_re ⟨⟨le_rfl, by linarith⟩, hy⟩ (hsub hz) rfl, hz⟩
  -- a point joins to the corner
  refine ⟨((⟨-1, -3⟩ : ℂ), z₀), hcorner _ (by norm_num) _ hz₀, fun {q} hq => JoinedIn.symm ?_⟩
  obtain ⟨hq, hqJ⟩ := hq
  set s : ℝ := if 0 ≤ q.1.im then 3 else -3 with hs
  have hs3 : |s| = 3 := by rw [hs]; split_ifs <;> norm_num
  have hsI : s ∈ Icc (-3 : ℝ) 3 := abs_le.1 hs3.le
  have h1 : JoinedIn S q ((⟨q.1.re, s⟩ : ℂ), q.2) := by
    refine hseg _ _ ?_
    rintro x ⟨a, b, ha, hb, hab, rfl⟩
    have hre : (a • q + b • ((⟨q.1.re, s⟩ : ℂ), q.2)) =
        ((⟨q.1.re, a * q.1.im + b * s⟩ : ℂ), q.2) := by
      refine Prod.ext (Complex.ext ?_ ?_) ?_
      · simp [← add_mul, hab]
      · simp
      · simp [← add_mul, hab]
    rw [hre]
    have him := hq.1.2
    refine ⟨mem_straight_of_sq_le hq ⟨by nlinarith [him.1, hsI.1], by nlinarith [him.2, hsI.2]⟩ ?_,
      hqJ⟩
    rw [hs]
    -- the imaginary part only moves away from `0`
    split_ifs with h
    · refine pow_le_pow_left₀ h ?_ 2
      nlinarith [mul_nonneg hb (show 0 ≤ 3 - q.1.im by linarith [him.2])]
    · rw [← neg_sq q.1.im, ← neg_sq (a * q.1.im + b * -3)]
      refine pow_le_pow_left₀ (by linarith) ?_ 2
      nlinarith [mul_nonneg hb (show 0 ≤ q.1.im + 3 by linarith [him.1])]
  have h2 : JoinedIn S ((⟨q.1.re, s⟩ : ℂ), q.2) ((⟨-1, s⟩ : ℂ), z₀) := by
    refine hseg _ _ ?_
    rintro x ⟨a, b, ha, hb, hab, rfl⟩
    have hp : (a • (⟨q.1.re, s⟩ : ℂ) + b • (⟨-1, s⟩ : ℂ)) = ⟨a * q.1.re - b, s⟩ :=
      Complex.ext (by simp; ring) (by simp [← add_mul, hab])
    have hz : a * q.2 + b * z₀ ∈ J := hJ hqJ hz₀ ha hb hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, hp, smul_eq_mul]
    exact ⟨mem_straight_of_abs_im ⟨⟨by nlinarith [hq.1.1.1], by nlinarith [hq.1.1.2]⟩, hsI⟩
      (hsub hz) (by simp [hs3]), hz⟩
  refine h1.trans (h2.trans (hseg _ _ ?_))
  rintro x ⟨a, b, ha, hb, hab, rfl⟩
  have hp : (a • (⟨-1, s⟩ : ℂ) + b • (⟨-1, -3⟩ : ℂ)) = ⟨-1, a * s - b * 3⟩ :=
    Complex.ext (by simp; linarith) (by simp; ring)
  simp only [Prod.smul_mk, Prod.mk_add_mk, hp, ← add_smul, hab, one_smul]
  exact hcorner _ ⟨by nlinarith [hsI.1], by nlinarith [hsI.2]⟩ _ hz₀

/-- Between the levels `-1` and `1` the exterior of a plat is that of the empty word. -/
theorem mem_carrier_iff_straight (w : List (Fin (m + 2 * r - 1) × Bool)) {q : ℂ × ℝ}
    (hq : q.2 < 1) : q ∈ carrier m r w ↔ q ∈ straight m r := by
  simp only [carrier, mem_ofPred_eq]
  rcases le_or_gt q.2 0 with h | h
  · simp [h, not_lt.2 h]
  · have ha : |q.2| ≤ 1 := abs_le.2 ⟨by linarith, hq.le⟩
    simp only [h, not_le.2 h, IsEmpty.forall_iff, true_and, forall_const]
    rw [straight_iff_slice (q := ((twistHomeo w).symm q.1, q.2)) ha, straight_iff_slice ha,
      ← (twist_mem_slice_iff w).1 ((twistHomeo w).symm q.1), Homeomorph.apply_symm_apply]

/-- Above the level `-1` the exterior of a plat is the image of that of the empty word. -/
theorem mem_carrier_iff_symm (w : List (Fin (m + 2 * r - 1) × Bool)) {q : ℂ × ℝ}
    (hq : -1 < q.2) : q ∈ carrier m r w ↔ ((twistHomeo w).symm q.1, q.2) ∈ straight m r := by
  rcases lt_or_ge 0 q.2 with h | h
  · simp [carrier, h, not_le.2 h]
  · have ha : |q.2| ≤ 1 := abs_le.2 ⟨hq.le, by linarith⟩
    rw [mem_carrier_iff_straight w (by linarith), straight_iff_slice ha,
      straight_iff_slice (q := ((twistHomeo w).symm q.1, q.2)) ha,
      ← (twist_mem_slice_iff w).1 ((twistHomeo w).symm q.1), Homeomorph.apply_symm_apply]

/-- The part of the exterior of a plat over a convex set of levels that avoids `-1` or `1` is
path connected. -/
theorem isPathConnected_carrier_inter (hM : 1 ≤ m + 2 * r)
    (w : List (Fin (m + 2 * r - 1) × Bool)) {J : Set ℝ} (hJ : Convex ℝ J) (hne : J.Nonempty)
    (hsub : J ⊆ Icc (-2 : ℝ) 2) (h : J ⊆ Iio 1 ∨ J ⊆ Ioi (-1)) :
    IsPathConnected (carrier m r w ∩ {q | q.2 ∈ J}) := by
  rcases h with h | h
  · rw [show carrier m r w ∩ {q | q.2 ∈ J} = straight m r ∩ {q | q.2 ∈ J} by
      ext q
      exact and_congr_left fun hq => mem_carrier_iff_straight w (h hq)]
    exact isPathConnected_straight hM hJ hne hsub
  · let e : ℂ × ℝ ≃ₜ ℂ × ℝ := (twistHomeo w).prodCongr (Homeomorph.refl ℝ)
    rw [show carrier m r w ∩ {q | q.2 ∈ J} = e '' (straight m r ∩ {q | q.2 ∈ J}) by
      ext q
      rw [e.image_eq_preimage_symm]
      exact and_congr_left fun hq => mem_carrier_iff_symm w (h hq)]
    exact (isPathConnected_straight hM hJ hne hsub).image e.continuous

/-- The exterior of a plat is path connected. -/
theorem isPathConnected_carrier (hM : 1 ≤ m + 2 * r) (w : List (Fin (m + 2 * r - 1) × Bool)) :
    IsPathConnected (carrier m r w) := by
  have h : carrier m r w = carrier m r w ∩ {q | q.2 ∈ Icc (-2 : ℝ) 0} ∪
      carrier m r w ∩ {q | q.2 ∈ Icc (0 : ℝ) 2} := by
    ext q
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq, mem_Icc]
    refine ⟨fun hq => ?_, fun h => h.elim And.left And.left⟩
    rcases le_or_gt q.2 0 with h | h
    · exact Or.inl ⟨hq, (hq.1 h).2.1.1, h⟩
    · exact Or.inr ⟨hq, h.le, (hq.2 h).2.1.2⟩
  rw [h]
  obtain ⟨q, hq⟩ := (isPathConnected_carrier_inter hM w (convex_singleton (0 : ℝ)) ⟨0, rfl⟩
    (by simp) (Or.inl (by simp))).nonempty
  have hq0 : q.2 = 0 := hq.2
  refine (isPathConnected_carrier_inter hM w (convex_Icc _ _) ⟨0, by norm_num⟩
    (Icc_subset_Icc le_rfl (by norm_num)) (Or.inl fun z hz => by
      simpa using lt_of_le_of_lt hz.2 one_pos)).union
    (isPathConnected_carrier_inter hM w (convex_Icc _ _) ⟨0, by norm_num⟩
      (Icc_subset_Icc (by norm_num) le_rfl) (Or.inr fun z hz => by
        simpa using lt_of_lt_of_le (neg_one_lt_zero) hz.1)) ⟨q, ⟨hq.1, ?_⟩, hq.1, ?_⟩ <;>
    simp [hq0]

end PlatExterior

end Braid
