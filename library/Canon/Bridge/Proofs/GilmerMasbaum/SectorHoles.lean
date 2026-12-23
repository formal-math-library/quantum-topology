/-
The holes of the standard handlebody twisted into thin sectors.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.RimSectors
import Canon.Bridge.Proofs.GilmerMasbaum.SectorCoordinates
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PushOutside

/-!
# The holes in the sectors

The twist of space sends the standard handlebody of genus `g + n` to one whose hole number `g + i`
lies in the sector of the point `i`.  With the coordinates `u` of the sector and
`v = holeLevel c r` of the radius `r`, for the centre `c`, this hole is the unit disc.

## Main definitions

* `GilmerMasbaum.holeLevel c r`, `GilmerMasbaum.holeRadius c v`: the level and its inverse.

## Main results

* `GilmerMasbaum.exists_sectorTwist`: the twist and the handlebody it gives.
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff

namespace GilmerMasbaum

open Canon (planeCoord planeCoord_apply standardHandlebodyUnion
  mem_standardHandlebodyUnion_singleton)
open Canon.HandlebodyProfile (rimAngle)

/-- The level of the radius `r` beside the hole of centre `c`. -/
def holeLevel (c r : ℝ) : ℝ := (r ^ 2 - (c ^ 2 - 1)) / (2 * r)

/-- The radius of the level `v` beside the hole of centre `c`. -/
def holeRadius (c v : ℝ) : ℝ := v + √(v ^ 2 + (c ^ 2 - 1))

variable {c : ℝ} (hc : 1 < c)

include hc in
/-- The radii are positive. -/
theorem holeRadius_pos (v : ℝ) : 0 < holeRadius c v := by
  have h : |v| < √(v ^ 2 + (c ^ 2 - 1)) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg v) (by nlinarith)
  unfold holeRadius
  linarith [neg_abs_le v]

include hc in
/-- The level of the radius of a level. -/
theorem holeLevel_holeRadius (v : ℝ) : holeLevel c (holeRadius c v) = v := by
  rw [holeLevel, div_eq_iff (by linarith [holeRadius_pos hc v])]
  have := Real.sq_sqrt (show 0 ≤ v ^ 2 + (c ^ 2 - 1) by nlinarith)
  unfold holeRadius
  linear_combination this

include hc in
/-- The radius is smooth in the level. -/
theorem contDiff_holeRadius : ContDiff ℝ ∞ (holeRadius c) := by
  refine contDiff_iff_contDiffAt.2 fun v => ?_
  exact contDiffAt_id.add
    (((contDiffAt_id.pow 2).add contDiffAt_const).sqrt (show v ^ 2 + (c ^ 2 - 1) ≠ 0 by nlinarith))

include hc in
/-- The radius increases with the level. -/
theorem deriv_holeRadius_pos (v : ℝ) : 0 < deriv (holeRadius c) v := by
  have h0 : 0 < v ^ 2 + (c ^ 2 - 1) := by nlinarith
  have h : HasDerivAt (holeRadius c) (1 + 2 * v / (2 * √(v ^ 2 + (c ^ 2 - 1)))) v :=
    ((hasDerivAt_id v).add (((hasDerivAt_pow 2 v).add_const (c ^ 2 - 1)).sqrt h0.ne')).congr_deriv
      (by simp)
  rw [h.deriv]
  have hs : |v| < √(v ^ 2 + (c ^ 2 - 1)) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg v) (by nlinarith)
  have hp : 0 < √(v ^ 2 + (c ^ 2 - 1)) := Real.sqrt_pos.2 h0
  have : -1 < v / √(v ^ 2 + (c ^ 2 - 1)) := by
    rw [lt_div_iff₀ hp]
    linarith [neg_abs_le v]
  rw [mul_div_mul_left _ _ two_ne_zero]
  linarith

include hc in
/-- The radius of a level is a strictly increasing function. -/
theorem strictMono_holeRadius : StrictMono (holeRadius c) :=
  strictMono_of_deriv_pos (deriv_holeRadius_pos hc)

include hc in
/-- The radius of the level of a positive radius. -/
theorem holeRadius_holeLevel {r : ℝ} (hr : 0 < r) : holeRadius c (holeLevel c r) = r := by
  have h : √(holeLevel c r ^ 2 + (c ^ 2 - 1)) = (r ^ 2 + (c ^ 2 - 1)) / (2 * r) := by
    rw [Real.sqrt_eq_iff_eq_sq (by nlinarith) (div_nonneg (by nlinarith) (by linarith)),
      holeLevel]
    field_simp
    ring
  rw [holeRadius, h, holeLevel]
  field_simp
  ring

include hc in
/-- The level increases with the radius. -/
theorem holeLevel_le_iff {r x : ℝ} (hr : 0 < r) : holeLevel c r ≤ x ↔ r ≤ holeRadius c x := by
  conv_rhs => rw [← holeRadius_holeLevel hc hr]
  exact (strictMono_holeRadius hc).le_iff_le.symm

/-- The levels `-11 / 10` and `3 / 2` have radii close to those of the hole. -/
theorem holeRadius_bounds (hc : 3 ≤ c) :
    c - 11 / 10 ≤ holeRadius c (-(11 / 10)) ∧ holeRadius c (3 / 2) < c + 7 / 4 := by
  constructor
  · have : c ≤ √((-(11 / 10)) ^ 2 + (c ^ 2 - 1)) := Real.le_sqrt_of_sq_le (by norm_num; linarith)
    unfold holeRadius
    linarith
  · have : √((3 / 2) ^ 2 + (c ^ 2 - 1)) < c + 1 / 4 := by
      rw [Real.sqrt_lt' (by linarith)]
      nlinarith
    unfold holeRadius
    linarith

/-- The factor of the angles in the sectors of `n` points. -/
def sectorFactor (n : ℕ) : ℝ := 1 / (4 * ((n : ℝ) + 1))

/-- The factor is positive. -/
theorem sectorFactor_pos (n : ℕ) : 0 < sectorFactor n := by
  unfold sectorFactor; positivity

/-- **The twist of the handlebody.**  It keeps the radius and the height, is trivial inside the
radius `3 g + 3 / 2`, and carries the handlebody of genus `g + n` to one in which the hole number
`g + i` is the unit disc in the coordinates of the sector `i`. -/
theorem exists_sectorTwist (g n : ℕ) :
    ∃ T : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3),
      (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) T ∧
      (∀ v, ‖planeCoord (T v)‖ = ‖planeCoord v‖ ∧ T v 2 = v 2) ∧
      (∀ v ∈ standardHandlebodyUnion [g + n],
        ∀ i : Fin g, 1 ≤ ‖planeCoord (T v) - 3 * ((i : ℂ) + 1)‖) ∧
      (∀ w ∈ standardHandlebodyUnion [g + n], ‖planeCoord w‖ < 3 * (g : ℝ) + 19 / 10 →
        T.symm w ∈ standardHandlebodyUnion [g + n]) ∧
      (∀ i : Fin n, ∀ r u h : ℝ, 3 * (g : ℝ) + 3 / 2 ≤ r → r < 3 * ((g : ℝ) + n) + 2 → |u| ≤ 2 →
        h ∈ Ioo (0 : ℝ) 1 → 1 < u ^ 2 + holeLevel (holeMiddle (g + i)) r ^ 2 →
        T.symm (polarPoint r (sectorAngle g n (sectorFactor n) i u) h) ∈
          standardHandlebodyUnion [g + n]) ∧
      ∀ i : Fin n, ∀ r u h : ℝ, 0 < r → u ^ 2 + holeLevel (holeMiddle (g + i)) r ^ 2 ≤ 1 →
        T.symm (polarPoint r (sectorAngle g n (sectorFactor n) i u) h) ∉
          standardHandlebodyUnion [g + n] := by
  classical
  set k := sectorFactor n with hk_def
  have hk : 0 < k := sectorFactor_pos n
  have hk' : k ≤ 1 / (4 * ((n : ℝ) + 1)) := le_rfl
  set a : ℝ := 3 * (g : ℝ) + 3 / 2 with ha
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  set b₀ : ℝ := (1 - k) / (1 + k) with hb₀
  have hb₀' : |b₀| < 1 := by
    rw [hb₀, abs_div, div_lt_one (abs_pos.2 (by linarith)), abs_of_pos (a := 1 + k) (by linarith),
      abs_lt]
    constructor <;> linarith
  let b : ℝ → ℝ := fun r => b₀ * smoothTransition (4 * (r - a))
  let B : Fin n → ContDiffBump (0 : ℝ) := fun _ => ⟨1, 5 / 4, by norm_num, by norm_num⟩
  let α : ℝ → ℝ := fun r => ∑ i : Fin n, rimAngle n i 0 * B i (r - holeMiddle (g + i))
  have hB0 : ∀ i : Fin n, ∀ x : ℝ, 5 / 4 ≤ |x| → B i x = 0 := fun i x hx =>
    (B i).zero_of_le_dist (by simpa [Real.dist_0_eq_abs] using hx)
  have hB1 : ∀ i : Fin n, ∀ x : ℝ, |x| ≤ 1 → B i x = 1 := fun i x hx =>
    (B i).one_of_mem_closedBall (by simpa [Real.dist_0_eq_abs] using hx)
  have hmid : ∀ i : Fin n, 3 * (g : ℝ) + 3 ≤ holeMiddle (g + i) := fun i => by
    have := (Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ _)
    simp only [holeMiddle]; push_cast; linarith
  have hsep : ∀ i j : Fin n, i ≠ j → ∀ r, |r - holeMiddle (g + i)| ≤ 1 →
      5 / 4 ≤ |r - holeMiddle (g + j)| := fun i j hij r hr => by
    have h3 : (3 : ℝ) ≤ |holeMiddle (g + i) - holeMiddle (g + j)| := by
      have h : ((i : ℕ) : ℤ) - (j : ℕ) ≠ 0 := by
        have := Fin.val_ne_of_ne hij
        omega
      have h1 : (1 : ℝ) ≤ |((((i : ℕ) : ℤ) - (j : ℕ) : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs h
      push_cast at h1
      rw [show holeMiddle (g + i) - holeMiddle (g + j) = 3 * (((i : ℕ) : ℝ) - (j : ℕ)) by
        simp only [holeMiddle]; push_cast; ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      linarith
    have := abs_sub_le (holeMiddle (g + i)) r (holeMiddle (g + j))
    rw [abs_sub_comm (holeMiddle (g + i)) r] at this
    linarith
  have hα : ∀ i : Fin n, ∀ r, |r - holeMiddle (g + i)| ≤ 1 → α r = rimAngle n i 0 := fun i r hr => by
    show ∑ j, _ = _
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hB0 j _ (hsep i j hj.symm r hr), mul_zero])
      (by simp), hB1 i _ hr, mul_one]
  have hlt : ∀ t, |b t| < 1 := fun t => by
    rw [abs_mul, abs_of_nonneg (smoothTransition.nonneg _)]
    nlinarith [smoothTransition.nonneg (4 * (t - a)), smoothTransition.le_one (4 * (t - a)),
      abs_nonneg b₀]
  obtain ⟨T, hT, hTv⟩ := exists_twist (b := b) (α := α)
    (contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop)))
    (ContDiff.sum fun i _ => contDiff_const.mul ((B i).contDiff.comp
      (contDiff_id.sub contDiff_const)))
    hlt (δ := a) (by linarith)
    (fun t ht => by
      show _ * _ = _
      rw [smoothTransition.zero_of_nonpos (by linarith), mul_zero])
    fun t ht => Finset.sum_eq_zero fun i _ => by
      rw [hB0 i _ (by rw [abs_sub_comm]; exact le_trans (by linarith [hmid i]) (le_abs_self _)),
        mul_zero]
  have hid : ∀ v, ‖planeCoord v‖ ≤ a → T v = v := fun v hv => by
    obtain ⟨h1, -, h3⟩ := hTv v
    have hs : squeezeCircle 0 (planeCoord v) = planeCoord v := by
      rcases eq_or_ne (planeCoord v) 0 with e | hne
      · simp [squeezeCircle, e]
      · have : (‖planeCoord v‖ : ℂ) ≠ 0 := by simpa using hne
        simp [squeezeCircle, mul_div_cancel_left₀, this]
    have hb0 : b ‖planeCoord v‖ = 0 := by
      show _ * _ = _
      rw [smoothTransition.zero_of_nonpos (by linarith), mul_zero]
    have hα0 : α ‖planeCoord v‖ = 0 := Finset.sum_eq_zero fun i _ => by
      rw [hB0 i _ (by rw [abs_sub_comm]; exact le_trans (by linarith [hmid i]) (le_abs_self _)),
        mul_zero]
    rw [hb0, hα0, hs, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at h1
    rw [planeCoord_apply, planeCoord_apply] at h1
    ext m
    fin_cases m
    exacts [congrArg Complex.re h1, congrArg Complex.im h1, h3]
  have hrad : ∀ w, ‖planeCoord (T.symm w)‖ = ‖planeCoord w‖ ∧ T.symm w 2 = w 2 := fun w => by
    obtain ⟨-, h2, h3⟩ := hTv (T.symm w)
    rw [T.apply_symm_apply] at h2 h3
    exact ⟨h2.symm, h3.symm⟩
  have hcm : ∀ j : ℕ, ((holeMiddle j : ℝ) : ℂ) = Canon.holeCentre j := fun j => by
    simp [holeMiddle, Canon.holeCentre]
  have hfar : ∀ (j : ℕ) (z : ℂ), |‖z‖ - holeMiddle j| ≤ ‖z - Canon.holeCentre j‖ := fun j z => by
    refine le_trans (le_of_eq ?_) (abs_norm_sub_norm_le _ _)
    rw [← hcm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by
      linarith [three_le_holeMiddle j] : 0 < holeMiddle j)]
  have hlow : ∀ j, j < g → holeMiddle j ≤ 3 * g := fun j hj => by
    have : (j : ℝ) + 1 ≤ g := mod_cast hj
    simp only [holeMiddle]; linarith
  have hmap : ∀ (i : Fin n) (r u : ℝ) (v : EuclideanSpace ℝ (Fin 3)), 0 < r →
      |r - holeMiddle (g + i)| ≤ 1 → |u| ≤ 2 → planeCoord v = holePoint (holeMiddle (g + i)) r u →
      T v = polarPoint r (sectorAngle g n k i u) (v 2) := fun i r u v hr hrc hu hv => by
    have hc3 := three_le_holeMiddle (g + i)
    obtain ⟨h1, -, h3⟩ := hTv v
    have hb1 : b r = b₀ := by
      show _ * _ = _
      rw [smoothTransition.one_of_one_le (by linarith [hmid i, (abs_le.1 hrc).1]), mul_one]
    have e : planeCoord (T v) = planeCoord (polarPoint r (sectorAngle g n k i u) (v 2)) := by
      rw [h1, hv, norm_holePoint (by linarith) hr.le (by linarith), hb1, hα i r hrc, hb₀,
        squeezeCircle_holePoint hk (by linarith) hr (by linarith), planeCoord_polarPoint,
        mul_left_comm, ← Complex.exp_add, sectorAngle]
      push_cast
      ring_nf
    rw [planeCoord_apply, planeCoord_apply] at e
    ext m
    fin_cases m
    exacts [congrArg Complex.re e, congrArg Complex.im e, h3.trans (by simp [polarPoint])]
  have hkey : ∀ (i : Fin n) (v : EuclideanSpace ℝ (Fin 3)),
      ‖planeCoord v - Canon.holeCentre (g + i)‖ ≤ 1 → ∃ u, |u| ≤ 1 ∧ 0 < ‖planeCoord v‖ ∧
        T v = polarPoint ‖planeCoord v‖ (sectorAngle g n k i u) (v 2) ∧
        u ^ 2 + holeLevel (holeMiddle (g + i)) ‖planeCoord v‖ ^ 2 ≤ 1 := fun i v hv => by
    have hc3 := three_le_holeMiddle (g + i)
    have hr := (hfar (g + i) (planeCoord v)).trans hv
    rw [← hcm] at hv
    obtain ⟨hpos, u, hu, hp⟩ := exists_holePoint_eq (by linarith) hv
    refine ⟨u, hu, hpos, hmap i _ u v hpos hr (by linarith) hp.symm, ?_⟩
    exact (norm_holePoint_sub_le_iff (by linarith) hpos
      (by linarith : |u| ≤ holeMiddle (g + i))).1 (by rw [hp]; exact hv)
  refine ⟨T, hT, fun v => ⟨(hTv v).2.1, (hTv v).2.2⟩, fun v hv i => ?_, fun w hw hr => ?_,
    fun i r u h hr hr' hu hh hout => ?_, fun i r u h hr hin => ?_⟩
  · have e : (3 * ((i : ℂ) + 1)) = Canon.holeCentre i := rfl
    rw [e]
    rcases le_or_gt ‖planeCoord v‖ a with h | h
    · rw [hid v h]
      exact ((mem_standardHandlebodyUnion_singleton.1 hv).2.1 i (by omega)).le
    · have h' := hfar i (planeCoord (T v))
      rw [(hTv v).2.1] at h'
      linarith [le_abs_self (‖planeCoord v‖ - holeMiddle i), hlow i i.2]
  · obtain ⟨h1, h2, h3⟩ := mem_standardHandlebodyUnion_singleton.1 hw
    refine mem_standardHandlebodyUnion_singleton.2
      ⟨by rw [(hrad w).1]; exact h1, fun j hj => ?_, by rwa [(hrad w).2]⟩
    have h' := hfar j (planeCoord (T.symm w))
    rw [(hrad w).1] at h'
    rcases lt_or_ge j g with hjg | hjg
    · rcases le_or_gt ‖planeCoord w‖ a with hwa | hwa
      · conv_rhs => rw [← hid w hwa, T.symm_apply_apply]
        exact h2 j hj
      · linarith [le_abs_self (‖planeCoord w‖ - holeMiddle j), hlow j hjg]
    · have : (g : ℝ) ≤ j := mod_cast hjg
      have : holeMiddle j - ‖planeCoord w‖ ≤ |‖planeCoord w‖ - holeMiddle j| := by
        rw [abs_sub_comm]; exact le_abs_self _
      simp only [holeMiddle] at this h' ⊢
      linarith
  · set w := polarPoint r (sectorAngle g n k i u) h with hw
    have hr0 : 0 < r := by linarith
    have hnw : ‖planeCoord w‖ = r := norm_planeCoord_polarPoint hr0.le _ _
    refine mem_standardHandlebodyUnion_singleton.2
      ⟨by rw [(hrad w).1, hnw]; push_cast; linarith, fun j hj => ?_,
        by rw [(hrad w).2]; simpa [hw, polarPoint] using hh⟩
    by_contra hle
    push Not at hle
    rcases lt_or_ge j g with hjg | hjg
    · have h' := (hfar j (planeCoord (T.symm w))).trans hle
      rw [(hrad w).1, hnw] at h'
      linarith [(abs_le.1 h').2, hlow j hjg]
    · obtain ⟨i', rfl⟩ : ∃ i' : Fin n, j = g + i' := ⟨⟨j - g, by omega⟩, by simp; omega⟩
      obtain ⟨u', hu', hp', e, hin⟩ := hkey i' _ hle
      rw [T.apply_symm_apply] at e
      obtain ⟨er, eθ, -⟩ := eq_of_polarPoint_eq hr0 hp' (sectorAngle_mem hk' hk i hu)
        (sectorAngle_mem hk' hk i' (by linarith)) e
      obtain rfl : i = i' := eq_of_abs_sub_rimAngle_lt hk' (abs_sectorAngle_sub_le hk i hu)
        (eθ ▸ abs_sectorAngle_sub_le hk i' (by linarith))
      have hc2 := three_le_holeMiddle (g + i)
      obtain rfl : u = u' := (strictAntiOn_holeAngle hk).injOn
        (abs_lt.1 (by linarith : |u| < holeMiddle (g + i)))
        (abs_lt.1 (by linarith : |u'| < holeMiddle (g + i))) (add_left_cancel eθ)
      rw [← er] at hin
      linarith
  · set w := polarPoint r (sectorAngle g n k i u) h with hw
    intro hmem
    have hc3 := three_le_holeMiddle (g + i)
    have hu1 : |u| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
    have hball := (norm_holePoint_sub_le_iff (c := holeMiddle (g + i)) (r := r) (u := u)
      (by linarith) hr (by linarith)).2 hin
    let v : EuclideanSpace ℝ (Fin 3) :=
      !₂[(holePoint (holeMiddle (g + i)) r u).re, (holePoint (holeMiddle (g + i)) r u).im, h]
    have hv : planeCoord v = holePoint (holeMiddle (g + i)) r u := by
      rw [planeCoord_apply]; apply Complex.ext <;> simp [v]
    have hrc : |r - holeMiddle (g + i)| ≤ 1 := by
      have h' := hfar (g + i) (planeCoord v)
      rw [hv, norm_holePoint (by linarith) hr.le (by linarith), ← hcm] at h'
      exact h'.trans hball
    have e := hmap i r u v hr hrc (by linarith) hv
    rw [show v 2 = h by simp [v]] at e
    rw [hw, ← e, T.symm_apply_apply] at hmem
    have := (mem_standardHandlebodyUnion_singleton.1 hmem).2.1 (g + i) (by omega)
    rw [hv, ← hcm] at this
    linarith

end GilmerMasbaum

end
