/-
The disc with holes onto the quadrilateral with holes about the slits.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.PlaneReferenceDisc

/-!
# The disc with holes

The map of the quadrilateral onto the disc takes the circles of radius `1 / 3` about the slots to
the circles of the holes.  A radial contraction near each slot takes them to the circles that the
closing of the holes carries onto the slits.

## Main definitions

* `FieldTheoryResults.Orbifold.holeShrink`: the contraction.
* `FieldTheoryResults.Orbifold.discInverse`: the disc back onto the quadrilateral.

## Main results

* `FieldTheoryResults.Orbifold.bijOn_holeShrink`: it is bijective off the discs.
* `FieldTheoryResults.Orbifold.planeProfile_discMap`: the profile in the quadrilateral.
-/

open Set Filter Topology
open scoped ContDiff
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (slots)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {g N : ℕ}

/-- The inverse of a continuous injective map of a compact set is continuous on its image. -/
theorem continuousOn_invFunOn_of_isCompact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [Nonempty X] {f : X → Y} {s : Set X} (hs : IsCompact s) (hf : ContinuousOn f s)
    (hinj : InjOn f s) : ContinuousOn (Function.invFunOn f s) (f '' s) := by
  refine continuousOn_iff_isClosed.2 fun C hC => ⟨f '' (s ∩ C),
    ((hs.inter_right hC).image_of_continuousOn (hf.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, x, hx, rfl⟩
    rw [mem_preimage, hinj.leftInvOn_invFunOn hx] at hy
    exact ⟨⟨x, ⟨hx, hy⟩, rfl⟩, x, hx, rfl⟩
  · rintro ⟨⟨x, ⟨hx, hxC⟩, rfl⟩, hy⟩
    exact ⟨show _ ∈ C by rwa [hinj.leftInvOn_invFunOn hx], hy⟩

/-- The radial map that takes `1 / 3` to `1 / 20` and keeps the numbers from `207 / 500` on. -/
def shrunkRadius (r : ℝ) : ℝ :=
  r - 17 / 60 * (1 - Real.smoothTransition ((r - 1 / 3) * (25 / 2)))

theorem shrunkRadius_third : shrunkRadius (1 / 3) = 1 / 20 := by
  rw [shrunkRadius, sub_self, zero_mul, Real.smoothTransition.zero]
  norm_num

theorem shrunkRadius_of_le {r : ℝ} (h : 207 / 500 ≤ r) : shrunkRadius r = r := by
  rw [shrunkRadius, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The radial map grows at least as fast as the identity. -/
theorem monotone_shrunkRadius_sub : Monotone fun r => shrunkRadius r - r := fun a b h => by
  have := Real.smoothTransition.monotone (show (a - 1 / 3) * (25 / 2) ≤ (b - 1 / 3) * (25 / 2) by
    linarith)
  simp only [shrunkRadius]
  linarith

theorem strictMono_shrunkRadius : StrictMono shrunkRadius := fun a b h => by
  linarith [monotone_shrunkRadius_sub h.le]

theorem contDiff_shrunkRadius : ContDiff ℝ ∞ shrunkRadius :=
  contDiff_id.sub (contDiff_const.mul (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).mul contDiff_const))))

/-- **The contraction about the slots.** -/
def holeShrink (g : ℕ) (z : ℂ) : ℂ :=
  z + ∑ k : Fin g, (shrunkRadius ‖z - k.val‖ / ‖z - k.val‖ - 1) • (z - k.val)

/-- Two slots are apart. -/
theorem one_le_norm_sub_add {z : ℂ} {j k : Fin g} (hjk : j ≠ k) :
    1 ≤ ‖z - j.val‖ + ‖z - k.val‖ := by
  have h1 : (1 : ℝ) ≤ ‖(j.val : ℂ) - k.val‖ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    have h : ((j.val : ℤ) - k.val) ≠ 0 := fun e => hjk (Fin.ext (by omega))
    exact_mod_cast Int.one_le_abs h
  have := norm_sub_le_norm_sub_add_norm_sub (j.val : ℂ) z k.val
  rw [norm_sub_rev (j.val : ℂ) z] at this
  linarith

theorem holeShrink_near {z : ℂ} {k : Fin g} (hz : ‖z - k.val‖ ≤ 207 / 500) :
    holeShrink g z = k.val + (shrunkRadius ‖z - k.val‖ / ‖z - k.val‖) • (z - k.val) := by
  rw [holeShrink, Finset.sum_eq_single k (fun j _ hj => ?_) (by simp), sub_smul, one_smul]
  · abel
  · have := one_le_norm_sub_add (z := z) hj
    rw [shrunkRadius_of_le (by linarith), div_self (by linarith), sub_self, zero_smul]

theorem holeShrink_far {z : ℂ} (hz : ∀ k : Fin g, 207 / 500 ≤ ‖z - k.val‖) :
    holeShrink g z = z := by
  simp only [holeShrink, add_eq_left]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [shrunkRadius_of_le (hz k), div_self (by linarith [hz k]), sub_self, zero_smul]

/-- The distance to a slot after the contraction. -/
theorem norm_holeShrink_sub {z : ℂ} {k : Fin g} (h₀ : 1 / 3 ≤ ‖z - k.val‖)
    (hz : ‖z - k.val‖ ≤ 207 / 500) :
    ‖holeShrink g z - k.val‖ = shrunkRadius ‖z - k.val‖ ∧
      1 / 20 ≤ shrunkRadius ‖z - k.val‖ ∧ shrunkRadius ‖z - k.val‖ ≤ 207 / 500 := by
  have h₁ := strictMono_shrunkRadius.monotone h₀
  have h₂ := strictMono_shrunkRadius.monotone hz
  rw [shrunkRadius_third] at h₁
  rw [shrunkRadius_of_le le_rfl] at h₂
  refine ⟨?_, h₁, h₂⟩
  rw [holeShrink_near hz, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_div, abs_norm,
    div_mul_cancel₀ _ (by linarith), abs_of_nonneg (by linarith)]

/-- Near and far stay near and far. -/
theorem holeShrink_near_iff {z : ℂ} (hz : ∀ k : Fin g, 1 / 3 ≤ ‖z - k.val‖) (k : Fin g) :
    ‖holeShrink g z - k.val‖ ≤ 207 / 500 ↔ ‖z - k.val‖ ≤ 207 / 500 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hlt
    by_cases hn : ∃ j, ‖z - (j : Fin g).val‖ ≤ 207 / 500
    · obtain ⟨j, hj⟩ := hn
      obtain ⟨e, -, e'⟩ := norm_holeShrink_sub (hz j) hj
      have := one_le_norm_sub_add (z := holeShrink g z) (j := k) (k := j)
        (fun e => hlt (e ▸ hj))
      linarith
    · push Not at hn
      rw [holeShrink_far fun j => (hn j).le] at h
      exact hlt h
  · obtain ⟨e, -, e'⟩ := norm_holeShrink_sub (hz k) h
    exact e ▸ e'

/-- The contraction keeps the quadrilateral and its inside. -/
theorem holeShrink_mem_iff {z : ℂ} (hz : ∀ k : Fin g, 1 / 3 ≤ ‖z - k.val‖) :
    (holeShrink g z ∈ referenceQuad g ↔ z ∈ referenceQuad g) ∧
      (|quadAcross g (holeShrink g z)| + |quadUp g (holeShrink g z)| < 1 ↔
        |quadAcross g z| + |quadUp g z| < 1) := by
  by_cases hn : ∃ j, ‖z - (j : Fin g).val‖ ≤ 207 / 500
  · obtain ⟨j, hj⟩ := hn
    have h := (discMap_sub_slot (N := 0) j hj).1
    have h' := (discMap_sub_slot (N := 0) j ((holeShrink_near_iff hz j).2 hj)).1
    exact ⟨iff_of_true h'.le h.le, iff_of_true h' h⟩
  · push Not at hn
    rw [holeShrink_far fun j => (hn j).le]
    exact ⟨Iff.rfl, Iff.rfl⟩

/-- **The contraction is a bijection off the discs.** -/
theorem bijOn_holeShrink (g : ℕ) : BijOn (holeShrink g)
    {z | ∀ k : Fin g, 1 / 3 ≤ ‖z - k.val‖} {z | ∀ k : Fin g, 1 / 20 ≤ ‖z - k.val‖} := by
  refine ⟨fun z hz k => ?_, fun z hz z' hz' e => ?_, fun w hw => ?_⟩
  · rcases le_or_gt ‖z - k.val‖ (207 / 500) with h | h
    · obtain ⟨e, e', -⟩ := norm_holeShrink_sub (hz k) h
      exact e.symm ▸ e'
    · by_contra hlt
      exact absurd ((holeShrink_near_iff hz k).1 (by linarith)) h.not_ge
  · by_cases hn : ∃ j, ‖z - (j : Fin g).val‖ ≤ 207 / 500
    · obtain ⟨j, hj⟩ := hn
      have hj' := (holeShrink_near_iff hz' j).1 (e ▸ (holeShrink_near_iff hz j).2 hj)
      have en : ‖z - j.val‖ = ‖z' - j.val‖ := strictMono_shrunkRadius.injective <| by
        rw [← (norm_holeShrink_sub (hz j) hj).1, ← (norm_holeShrink_sub (hz' j) hj').1, e]
      rw [holeShrink_near hj, holeShrink_near hj', ← en, add_right_inj] at e
      have h0 : shrunkRadius ‖z - j.val‖ / ‖z - j.val‖ ≠ 0 :=
        div_ne_zero (by linarith [(norm_holeShrink_sub (hz j) hj).2.1]) (by linarith [hz j])
      exact sub_left_injective (smul_right_injective ℂ h0 e)
    · push Not at hn
      have hn' : ∀ j : Fin g, 207 / 500 ≤ ‖z' - j.val‖ := fun j => by
        by_contra hlt
        exact absurd ((holeShrink_near_iff hz j).1
          (e ▸ (holeShrink_near_iff hz' j).2 (not_le.1 hlt).le)) (hn j).not_ge
      rwa [holeShrink_far fun j => (hn j).le, holeShrink_far hn'] at e
  · by_cases hn : ∃ j, ‖w - (j : Fin g).val‖ ≤ 207 / 500
    · obtain ⟨j, hj⟩ := hn
      obtain ⟨r, ⟨hr, hr'⟩, er⟩ := intermediate_value_Icc (show (1 / 3 : ℝ) ≤ 207 / 500 by norm_num)
        contDiff_shrunkRadius.continuous.continuousOn
        (show ‖w - j.val‖ ∈ Icc _ _ from
          ⟨shrunkRadius_third.le.trans (hw j), hj.trans (shrunkRadius_of_le le_rfl).ge⟩)
      have hw0 : ‖w - j.val‖ ≠ 0 := by linarith [hw j]
      set z := (j.val : ℂ) + (r / ‖w - j.val‖) • (w - j.val) with hz
      have hzn : ‖z - j.val‖ = r := by
        rw [hz, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_div, abs_norm,
          div_mul_cancel₀ _ hw0, abs_of_nonneg (by linarith)]
      refine ⟨z, fun k => ?_, ?_⟩
      · rcases eq_or_ne k j with rfl | hk
        · rwa [hzn]
        · linarith [one_le_norm_sub_add (z := z) hk]
      · rw [holeShrink_near (hzn.le.trans hr'), hzn, er, hz, add_sub_cancel_left, smul_smul,
          div_mul_div_cancel₀ (by linarith : r ≠ 0), div_self hw0, one_smul, add_sub_cancel]
    · push Not at hn
      exact ⟨w, fun k => by linarith [hn k], holeShrink_far fun k => (hn k).le⟩

theorem continuousOn_holeShrink (g : ℕ) :
    ContinuousOn (holeShrink g) {z | ∀ k : Fin g, 1 / 3 ≤ ‖z - k.val‖} := by
  refine continuousOn_id.add (continuousOn_finsetSum _ fun k _ => ?_)
  exact ((((contDiff_shrunkRadius.continuous.comp (by fun_prop)).continuousOn).div (by fun_prop)
    fun z hz => by linarith [hz k]).sub continuousOn_const).smul (by fun_prop)

/-- Off the discs it is smooth with positive Jacobian. -/
theorem contDiffAt_holeShrink {z : ℂ} (hz : ∀ k : Fin g, 1 / 3 < ‖z - k.val‖) :
    ContDiffAt ℝ ∞ (holeShrink g) z ∧ 0 < (fderiv ℝ (holeShrink g) z).det := by
  have hne : ∀ k : Fin g, z - k.val ≠ 0 := fun k e => by
    have := hz k
    rw [e, norm_zero] at this
    linarith
  have hn : ∀ k : Fin g, ContDiffAt ℝ ∞ (fun v : ℂ => ‖v - k.val‖) z := fun k =>
    (contDiffAt_norm ℝ (hne k)).comp z (contDiff_id.sub contDiff_const).contDiffAt
  have hrad : ∀ k : Fin g,
      ContDiffAt ℝ ∞ (fun v : ℂ => shrunkRadius ‖v - k.val‖ / ‖v - k.val‖) z := fun k =>
    (contDiff_shrunkRadius.contDiffAt.comp z (hn k)).div (hn k) (norm_ne_zero_iff.2 (hne k))
  refine ⟨contDiffAt_id.add (ContDiffAt.sum fun k _ =>
    ((hrad k).sub contDiffAt_const).smul (contDiffAt_id.sub contDiffAt_const)), ?_⟩
  by_cases hnear : ∃ j, ‖z - (j : Fin g).val‖ < 293 / 500
  swap
  · push Not at hnear
    have e : holeShrink g =ᶠ[𝓝 z] id := by
      filter_upwards [eventually_all.2 fun k : Fin g =>
        (continuous_id.sub continuous_const).norm.continuousAt.eventually_const_lt
          (show 207 / 500 < ‖id z - (k.val : ℂ)‖ by rw [id]; linarith [hnear k])] with v hv
      exact holeShrink_far fun k => (hv k).le
    rw [e.fderiv_eq, fderiv_id, det_eq]
    simp
  obtain ⟨k, hk⟩ := hnear
  set φ : ℂ → ℝ := fun v => shrunkRadius ‖v - k.val‖ / ‖v - k.val‖
  have hoth : ∀ j, j ≠ k → 207 / 500 < ‖z - (j : Fin g).val‖ := fun j hj => by
    linarith [one_le_norm_sub_add (z := z) hj]
  have e : holeShrink g =ᶠ[𝓝 z] fun v => (k.val : ℂ) + φ v • (v - k.val) := by
    filter_upwards [eventually_all.2 fun j : Fin g => (eventually_imp_distrib_left.2 fun hj =>
      (continuous_id.sub continuous_const).norm.continuousAt.eventually_const_lt (hoth j hj) :
        ∀ᶠ v in 𝓝 z, j ≠ k → 207 / 500 < ‖v - (j.val : ℂ)‖)] with v hv
    rw [holeShrink, Finset.sum_eq_single k (fun j _ hj => by
      have h := hv j hj
      rw [shrunkRadius_of_le h.le, div_self (by linarith), sub_self, zero_smul]) (by simp),
      sub_smul, one_smul]
    simp only [φ]
    abel
  have hφd : DifferentiableAt ℝ φ z := (hrad k).differentiableAt (by simp)
  rw [e.fderiv_eq, det_fderiv_radial hφd]
  set R := ‖z - (k.val : ℂ)‖
  have hR : 1 / 3 < R := hz k
  have hR0 : 0 < R := by linarith
  have hline : HasDerivAt (fun t : ℝ => (k.val : ℂ) + t • (z - k.val)) (z - k.val) 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).smul_const (z - (k.val : ℂ))).const_add (k.val : ℂ)
  have hd₁ : HasDerivAt (fun t : ℝ => t * φ ((k.val : ℂ) + t • (z - k.val)))
      (φ z + fderiv ℝ φ z (z - k.val)) 1 :=
    ((hasDerivAt_id (1 : ℝ)).mul (hφd.hasFDerivAt.comp_hasDerivAt_of_eq 1 hline
      (by simp))).congr_deriv (by simp)
  have hs : HasDerivAt (fun t : ℝ => shrunkRadius (t * R) / R) (deriv shrunkRadius R) 1 :=
    (((contDiff_shrunkRadius.differentiable (by simp) R).hasDerivAt.comp_of_eq 1
      ((hasDerivAt_id (1 : ℝ)).mul_const R) (by simp)).div_const R).congr_deriv
        (by field_simp)
  have heq : (fun t : ℝ => t * φ ((k.val : ℂ) + t • (z - k.val))) =ᶠ[𝓝 1]
      fun t => shrunkRadius (t * R) / R := by
    filter_upwards [eventually_gt_nhds one_pos] with t ht
    simp only [φ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht, R]
    field_simp
  rw [hd₁.unique (hs.congr_of_eventuallyEq heq)]
  have hpos : 0 < deriv shrunkRadius R := by
    have h := monotone_shrunkRadius_sub.deriv_nonneg (x := R)
    rw [deriv_fun_sub (contDiff_shrunkRadius.differentiable (by simp) R) differentiableAt_fun_id,
      deriv_id''] at h
    linarith
  exact mul_pos (div_pos (by
    linarith [strictMono_shrunkRadius hR, shrunkRadius_third]) hR0) hpos

/-- The distance to a hole, in the quadrilateral. -/
theorem norm_discMap_sub_slot {z : ℂ} (hz : z ∈ referenceQuad g) (k : Fin g) :
    (1 ≤ ‖discMap g N z - 3 * ((k.val : ℂ) + 1)‖ ↔ 1 / 3 ≤ ‖z - k.val‖) ∧
      (1 < ‖discMap g N z - 3 * ((k.val : ℂ) + 1)‖ ↔ 1 / 3 < ‖z - k.val‖) := by
  rcases le_or_gt ‖z - k.val‖ (207 / 500) with h | h
  · rw [(discMap_sub_slot k h).2, norm_mul, Complex.norm_ofNat]
    constructor <;> constructor <;> intro <;> linarith
  · have hlt : 1 < ‖discMap g N z - 3 * ((k.val : ℂ) + 1)‖ := by
      by_contra hle
      push Not at hle
      set z' := (k.val : ℂ) + (discMap g N z - 3 * ((k.val : ℂ) + 1)) / 3 with hz'
      have hn : ‖z' - k.val‖ ≤ 207 / 500 := by
        rw [hz', add_sub_cancel_left, norm_div, Complex.norm_ofNat]
        linarith
      obtain ⟨hq, e⟩ := discMap_sub_slot (N := N) k hn
      rw [hz', add_sub_cancel_left, mul_div_cancel₀ _ (three_ne_zero (α := ℂ)), sub_left_inj] at e
      exact absurd ((bijOn_discMap g N).injOn hq.le hz e ▸ hn) h.not_ge
    exact ⟨iff_of_true hlt.le (by linarith), iff_of_true hlt (by linarith)⟩

/-- The coordinates of a point of the plane as a complex number. -/
def planePoint (u : ℝ × ℝ) : ℂ :=
  ⟨u.1, u.2⟩

/-- Where the profile is positive and where it is not negative. -/
theorem planeProfile_iff (u : ℝ × ℝ) :
    (0 ≤ planeProfile g u ↔ ‖planePoint u‖ ≤ discRadius g ∧
        ∀ k : Fin g, 1 ≤ ‖planePoint u - 3 * ((k.val : ℂ) + 1)‖) ∧
      (0 < planeProfile g u ↔ ‖planePoint u‖ < discRadius g ∧
        ∀ k : Fin g, 1 < ‖planePoint u - 3 * ((k.val : ℂ) + 1)‖) := by
  set q := Skein.ofCoords3 (u.1, u.2, 0)
  have hR : 0 ≤ discRadius g := by linarith [discMiddle_lt g]
  have hn : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h₀ : Canon.HandlebodyProfile.factor g none q = discRadius g ^ 2 - ‖planePoint u‖ ^ 2 := by
    simp [Canon.HandlebodyProfile.factor, q, Skein.ofCoords3_apply, discRadius, hn, planePoint]
  have h₁ : ∀ k : Fin g, Canon.HandlebodyProfile.factor g (some k) q =
      ‖planePoint u - 3 * ((k.val : ℂ) + 1)‖ ^ 2 - 1 := fun k => by
    simp [Canon.HandlebodyProfile.factor, q, Skein.ofCoords3_apply, hn, planePoint]
  refine ⟨?_, ?_⟩
  · rw [← sq_le_sq₀ (norm_nonneg _) hR]
    constructor
    · intro h
      refine ⟨by linarith [Canon.HandlebodyProfile.factor_nonneg h none], fun k => ?_⟩
      exact (one_le_sq_iff₀ (norm_nonneg _)).1
        (by linarith [Canon.HandlebodyProfile.factor_nonneg h (some k), h₁ k])
    · rintro ⟨a, b⟩
      refine Canon.HandlebodyProfile.profile_nonneg_of_factor_nonneg fun k => ?_
      cases k with
      | none => linarith
      | some k => linarith [(one_le_sq_iff₀ (norm_nonneg _)).2 (b k), h₁ k]
  · rw [← sq_lt_sq₀ (norm_nonneg _) hR,
      show planeProfile g u = Canon.HandlebodyProfile.profile g q from rfl,
      Canon.HandlebodyProfile.profile_pos_iff, Option.forall, h₀, sub_pos]
    exact and_congr_right fun _ => forall_congr' fun k => by
      rw [h₁, sub_pos, one_lt_sq_iff₀ (norm_nonneg _)]

/-- **The profile of the image of a point of the quadrilateral.** -/
theorem planeProfile_discMap {z : ℂ} (hz : z ∈ referenceQuad g) :
    (0 ≤ planeProfile g ((discMap g N z).re, (discMap g N z).im) ↔
        ∀ k : Fin g, 1 / 3 ≤ ‖z - k.val‖) ∧
      (0 < planeProfile g ((discMap g N z).re, (discMap g N z).im) ↔
        |quadAcross g z| + |quadUp g z| < 1 ∧ ∀ k : Fin g, 1 / 3 < ‖z - k.val‖) := by
  obtain ⟨h₀, h₁⟩ := norm_discMap (N := N) hz
  have e : planePoint ((discMap g N z).re, (discMap g N z).im) = discMap g N z :=
    Complex.eta _
  rw [(planeProfile_iff _).1, (planeProfile_iff _).2, e, h₁]
  exact ⟨and_iff_right_iff_imp.2 (fun _ => h₀) |>.trans
      (forall_congr' fun k => (norm_discMap_sub_slot hz k).1),
    and_congr_right fun _ => forall_congr' fun k => (norm_discMap_sub_slot hz k).2⟩

/-- The disc back onto the quadrilateral. -/
def discInverse (g N : ℕ) : ℂ → ℂ :=
  Function.invFunOn (discMap g N) (referenceQuad g)

/-- The inverse of the map onto the disc. -/
theorem discInverse_spec {W : ℂ} (hW : ‖W‖ ≤ discRadius g) :
    discInverse g N W ∈ referenceQuad g ∧ discMap g N (discInverse g N W) = W :=
  Function.invFunOn_pos ((bijOn_discMap g N).surjOn (mem_closedBall_zero_iff.2 hW))

theorem discInverse_discMap {z : ℂ} (hz : z ∈ referenceQuad g) :
    discInverse g N (discMap g N z) = z :=
  (bijOn_discMap g N).injOn.leftInvOn_invFunOn hz

theorem continuousOn_discInverse (g N : ℕ) :
    ContinuousOn (discInverse g N) (Metric.closedBall 0 (discRadius g)) :=
  (bijOn_discMap g N).image_eq ▸ continuousOn_invFunOn_of_isCompact (isCompact_referenceQuad g)
    (contDiff_discMap g N).1.continuous.continuousOn (bijOn_discMap g N).injOn

/-- Over the open disc the inverse is smooth with positive Jacobian. -/
theorem contDiffAt_discInverse {W : ℂ} (hW : ‖W‖ < discRadius g) :
    ContDiffAt ℝ ∞ (discInverse g N) W ∧ 0 < (fderiv ℝ (discInverse g N) W).det := by
  obtain ⟨hz, e⟩ := discInverse_spec (N := N) hW.le
  have hs := (norm_discMap (N := N) hz).2.1 (by rwa [e])
  have h := contDiffAt_inverse (contDiff_discMap g N).1.contDiffAt (det_fderiv_discMap_pos hs)
    ((isOpen_lt (continuous_quad g) continuous_const).mem_nhds hs)
    (fun x hx => discInverse_discMap (N := N)
      (show x ∈ referenceQuad g from (show |_| + |_| < (1 : ℝ) from hx).le))
  rwa [e] at h

end FieldTheoryResults.Orbifold

end
