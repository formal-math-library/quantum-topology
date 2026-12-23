/-
A homeomorphism holding discs fixed is the end of a translating motion, up to twists at the discs.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.Motion.Straighten
import Canon.Lemmas.BordismPresentation.GenusZero.Motion.Translating
import Canon.Lemmas.Jordan.CutHomeomorph
import Canon.Lemmas.Jordan.Straighten
import Canon.Other.Proofs.Lemmas.Topology.Plane.Smoothing.Small

/-!
# Maps holding discs as ends of translating motions

A homeomorphism of the plane which fixes the outside of a disc and some small discs is pushed off
the outer circle, made regular everywhere by a motion with support between the discs, and
conjugated by the homotheties about a free point.  The resulting smooth motion is straightened at
the moving points.

Route: the published proofs use the Birman exact sequence and the capping homomorphism; here the
loop of configurations is read off the conjugates by homotheties after smoothing.

## Main results

* `BordismPresentation.GenusZero.exists_translating_motion`: the motion.
-/

open Set Metric Function unitInterval Homeomorph
open scoped Topology ContDiff

noncomputable section

namespace BordismPresentation.GenusZero

variable {ι : Type*} [Fintype ι] {p : ι → ℂ} {R r : ℝ}

omit [Fintype ι] in
/-- Isotopy holding the discs of radius `b` is isotopy holding smaller ones. -/
theorem isotopicThrough_heldSet_anti {a b : ℝ} (h : a ≤ b) {f g : ℂ ≃ₜ ℂ}
    (hfg : IsotopicThrough (fixing (heldSet p R b)) f g) :
    IsotopicThrough (fixing (heldSet p R a)) f g :=
  isotopicThrough_mono (G := fixing (heldSet p R b)) (G' := fixing (heldSet p R a))
    (fun _ hk x hx => hk x (heldSet_mono h hx)) hfg

/-- Pushing off the outer circle: a map holding the discs is isotopic, holding them, to one fixed
outside a smaller disc. -/
theorem exists_isotopic_fixed_outside (hR : 0 < R) (hin : ∀ i, closedBall (p i) r ⊆ ball 0 R)
    {ψ : ℂ ≃ₜ ℂ} (hψ : ψ ∈ fixing (heldSet p R r)) :
    ∃ (ψ₁ : ℂ ≃ₜ ℂ) (R₁ : ℝ), 0 < R₁ ∧ R₁ < R ∧ (∀ z, R₁ ≤ ‖z‖ → ψ₁ z = z) ∧
      IsotopicThrough (fixing (heldSet p R r)) ψ ψ₁ := by
  obtain ⟨R', hR', hR'R, hpR'⟩ : ∃ R' : ℝ, 0 < R' ∧ R' < R ∧
      ∀ i, closedBall (p i) r ⊆ closedBall 0 R' := by
    obtain ⟨M, hM, hMK⟩ : ∃ M < R, (⋃ i, closedBall (p i) r) ⊆ closedBall (0 : ℂ) M := by
      rcases (⋃ i, closedBall (p i) r).eq_empty_or_nonempty with he | hne
      · exact ⟨0, hR, by simp [he]⟩
      obtain ⟨z, hz, hzmax⟩ := (isCompact_iUnion fun i => isCompact_closedBall (p i) r)
        |>.exists_isMaxOn hne continuous_norm.continuousOn
      refine ⟨‖z‖, ?_, fun w hw => mem_closedBall_zero_iff.2 (hzmax hw)⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hz
      exact mem_ball_zero_iff.1 (hin i hi)
    refine ⟨max M (R / 2), lt_max_of_lt_right (by positivity), max_lt hM (by linarith),
      fun i => ?_⟩
    exact ((subset_iUnion (fun i => closedBall (p i) r) i).trans hMK).trans
      (closedBall_subset_closedBall (le_max_left _ _))
  -- a weight vanishing on the smaller disc, one from radius `R` on
  set w : ℂ → ℝ := fun z => max 0 (min 1 ((‖z‖ - R') / (R - R')))
  have hwc : Continuous w := by simp only [w]; fun_prop
  have hw01 : ∀ z, 0 ≤ w z ∧ w z ≤ 1 := fun z =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hw1 : ∀ z, R ≤ ‖z‖ → w z = 1 := fun z hz => by
    have : 1 ≤ (‖z‖ - R') / (R - R') := (one_le_div (by linarith)).2 (by linarith)
    simp [w, min_eq_left this]
  have hw0 : ∀ z, ‖z‖ ≤ R' → w z = 0 := fun z hz => by
    have : (‖z‖ - R') / (R - R') ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    simp [w, min_eq_right (this.trans zero_le_one), max_eq_left this]
  have hwlip : ∀ x y : ℂ, |w x - w y| ≤ ‖x - y‖ / (R - R') := fun x y => by
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by
      rw [sub_self, abs_zero]; exact div_nonneg (norm_nonneg _) (by linarith)) ?_)
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by
      rw [sub_self, abs_zero]; exact div_nonneg (norm_nonneg _) (by linarith)) ?_)
    rw [← sub_div, abs_div, abs_of_pos (by linarith : 0 < R - R'), sub_sub_sub_cancel_right]
    exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le x y) (by linarith)
  set K : ℝ := 1 + R / (R - R')
  have hK : 0 < K := by
    have : 0 ≤ R / (R - R') := div_nonneg hR.le (by linarith)
    positivity
  have hlip : ∀ x y : ℂ, ‖w x • x - w y • y‖ ≤ K * ‖x - y‖ := by
    intro x y
    wlog h : ‖y‖ ≤ ‖x‖ generalizing x y
    · rw [norm_sub_rev, norm_sub_rev x y]
      exact this y x (le_of_not_ge h)
    rw [show w x • x - w y • y = w x • (x - y) + (w x - w y) • y by module, add_mul, one_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg (hw01 x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hw01 x).2
    · rw [norm_smul, Real.norm_eq_abs]
      rcases le_or_gt ‖y‖ R with hy | hy
      · exact (mul_le_mul (hwlip x y) hy (norm_nonneg _) (div_nonneg (norm_nonneg _)
          (by linarith))).trans_eq (by ring)
      · rw [hw1 x (hy.le.trans h), hw1 y hy.le, sub_self, abs_zero, zero_mul]
        exact mul_nonneg (div_nonneg hR.le (by linarith)) (norm_nonneg _)
  obtain ⟨c, hc, hcK, hc1⟩ : ∃ c > 0, c * K < 1 ∧ c < 1 :=
    ⟨1 / (2 * K + 2),
      by positivity, by rw [div_mul_eq_mul_div, div_lt_one (by positivity)]; linarith,
      by rw [div_lt_one (by positivity)]; linarith⟩
  have hq : ∀ u : I, ∃ q : ℂ ≃ₜ ℂ, ∀ z, q z = z + (-((u : ℝ) * c) * w z) • z := fun u =>
    exists_homeomorph_id_add (K := ⟨c * K, by positivity⟩) (by exact_mod_cast hcK)
      (LipschitzWith.of_dist_le_mul fun x y => by
        rw [dist_eq_norm, dist_eq_norm, mul_smul, mul_smul, ← smul_sub, norm_smul, norm_neg,
          Real.norm_of_nonneg (mul_nonneg u.2.1 hc.le)]
        calc (u : ℝ) * c * ‖w x • x - w y • y‖ ≤ 1 * c * (K * ‖x - y‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_right u.2.2 hc.le) (hlip x y) (norm_nonneg _)
                (by linarith)
          _ = _ := by rw [one_mul, ← mul_assoc]; rfl)
  choose q hq using hq
  have hqc : Continuous fun x : I × ℂ => q x.1 x.2 := by simp only [hq]; fun_prop
  have hqi := Teichmuller.continuous_symm_family q hqc
  have hfix : ∀ (u : I) z, R * (1 - (u : ℝ) * c) ≤ ‖z‖ → (q u * ψ * (q u)⁻¹) z = z := by
    intro u z hz
    have huc : (u : ℝ) * c < 1 := lt_of_le_of_lt (mul_le_of_le_one_left hc.le u.2.2) hc1
    show q u (ψ ((q u).symm z)) = z
    have hge : R ≤ ‖(q u).symm z‖ := by
      set y := z / ((1 - (u : ℝ) * c : ℝ) : ℂ) with hy
      have hyn : R ≤ ‖y‖ := by
        rw [hy, norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith),
          le_div_iff₀ (by linarith)]
        exact hz
      have hqy : q u y = z := by
        have hne : ((1 - (u : ℝ) * c : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.2 (by linarith)
        rw [hq, hw1 y hyn, mul_one, Complex.real_smul]
        have : z = y * ((1 - (u : ℝ) * c : ℝ) : ℂ) := by rw [hy, div_mul_cancel₀ _ hne]
        rw [this]
        push_cast
        ring
      rw [← hqy, (q u).symm_apply_apply]
      exact hyn
    rw [hψ _ (Or.inl (by simpa [mem_ball_zero_iff] using hge)), (q u).apply_symm_apply]
  refine ⟨q 1 * ψ * (q 1)⁻¹, R * (1 - c), mul_pos hR (by linarith),
    by nlinarith, fun z hz => ?_, ?_⟩
  · exact hfix 1 z (by simpa using hz)
  refine isotopicThrough_iff.2 ⟨⟨fun x => q x.1 (ψ ((q x.1).symm x.2)),
    hqc.comp (continuous_fst.prodMk (ψ.continuous.comp hqi))⟩, fun z => ?_, fun z => rfl,
    fun u => ⟨q u * ψ * (q u)⁻¹, ?_, fun z => rfl⟩⟩
  · have h0 : ∀ z, q 0 z = z := fun z => by simp [hq]
    show q 0 (ψ ((q 0).symm z)) = ψ z
    rw [h0, (Homeomorph.symm_apply_eq _).2 (h0 z).symm]
  · rintro z (hz | hz)
    · refine hfix u z (le_trans ?_ (by simpa [mem_ball_zero_iff] using hz))
      exact mul_le_of_le_one_right hR.le (by nlinarith [u.2.1])
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
      have hzR' : ‖z‖ ≤ R' := mem_closedBall_zero_iff.1 (hpR' i hi)
      have hqz : q u z = z := by simp [hq, hw0 z hzR']
      show q u (ψ ((q u).symm z)) = z
      rw [(Homeomorph.symm_apply_eq _).2 hqz.symm, hψ z (Or.inr (mem_iUnion.2 ⟨i, hi⟩)), hqz]

/-- Smoothing: a map fixed outside a smaller disc is isotopic, holding smaller discs, to one which
is continuously differentiable with its inverse. -/
theorem exists_isotopic_contDiff (hr : 0 < r) {ψ : ℂ ≃ₜ ℂ} {R₁ : ℝ} (hR₁R : R₁ < R)
    (hout : ∀ z, R₁ ≤ ‖z‖ → ψ z = z) (hψ : ψ ∈ fixing (heldSet p R r)) :
    ∃ ψ₂ : ℂ ≃ₜ ℂ, ContDiff ℝ 1 ψ₂ ∧ ContDiff ℝ 1 ψ₂.symm ∧
      IsotopicThrough (fixing (heldSet p R (r / 2))) ψ ψ₂ := by
  set V : Set ℂ := (heldSet p R (r / 2))ᶜ
  have hV : IsOpen V :=
    (isOpen_ball.isClosed_compl.union
      (isClosed_iUnion_of_finite fun i => isClosed_closedBall)).isOpen_compl
  obtain ⟨R₂, hR₁₂, hR₂R⟩ := exists_between hR₁R
  set C : Set ℂ := closedBall 0 R₂ \ ⋃ i, ball (p i) (3 / 4 * r)
  set O : Set ℂ := V ∩ ((closedBall (0 : ℂ) R₁)ᶜ ∪ ⋃ i, ball (p i) r)
  set K : Set ℂ := V ∩ ((ball (0 : ℂ) R₂)ᶜ ∪ ⋃ i, closedBall (p i) (3 / 4 * r))
  have hC : IsCompact C :=
    (isCompact_closedBall 0 R₂).diff (isOpen_iUnion fun i => isOpen_ball)
  have hCV : C ⊆ V := by
    rintro z ⟨hz, hz'⟩ (h | h)
    · exact h (closedBall_subset_ball hR₂R hz)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact hz' (mem_iUnion.2 ⟨i, closedBall_subset_ball (by linarith) hi⟩)
  have hid : ∀ z ∈ (closedBall (0 : ℂ) R₁)ᶜ ∪ ⋃ i, ball (p i) r, ψ z = z := by
    rintro z (hz | hz)
    · exact hout z (le_of_lt (by simpa [dist_eq_norm] using hz))
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
      exact hψ z (Or.inr (mem_iUnion.2 ⟨i, ball_subset_closedBall hi⟩))
  have hOo : IsOpen ((closedBall (0 : ℂ) R₁)ᶜ ∪ ⋃ i, ball (p i) r) :=
    isClosed_closedBall.isOpen_compl.union (isOpen_iUnion fun i => isOpen_ball)
  have hreg : ∀ z ∈ O, Canon.IsRegularAt ψ z := fun z hz =>
    Canon.IsRegularAt.id.congr_of_eventuallyEq (f := id)
      ((hOo.eventually_mem hz.2).mono hid)
  have hKO : K ⊆ O := by
    rintro z ⟨hz, h | h⟩
    · exact ⟨hz, Or.inl fun h' => h (closedBall_subset_ball hR₁₂ h')⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact ⟨hz, Or.inr (mem_iUnion.2 ⟨i, closedBall_subset_ball (by linarith) hi⟩)⟩
  have hKcl : closure K ∩ V ⊆ K := fun z hz => ⟨hz.2,
    (isOpen_ball.isClosed_compl.union
      (isClosed_iUnion_of_finite fun i => isClosed_closedBall)).closure_subset_iff.2
        inter_subset_right hz.1⟩
  obtain ⟨τ, hτ, -, O', -, -, hKC, hreg'⟩ := Canon.exists_small_motion_regular hV
    ψ.continuous.continuousOn ψ.injective.injOn
    (hV.inter hOo) inter_subset_left hreg hKcl hKO hC hCV one_pos
  obtain ⟨Sτ, hSc, hSV, hτS⟩ := hτ.exists_support
  have hcτ : ∀ t, Continuous (τ t) := fun t =>
    hτ.continuous.comp (continuous_const.prodMk continuous_id)
  choose Φ hΦ using fun t => Jordan.exists_homeomorph_of_bijective (hcτ t) (hτ.bijective t)
  have hVKC : V ⊆ K ∪ C := fun z hz => by
    by_cases h : z ∈ C
    · exact Or.inr h
    refine Or.inl ⟨hz, ?_⟩
    by_cases h1 : ‖z‖ < R₂
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (not_not.1 fun hn => h ⟨mem_closedBall_zero_iff.2 h1.le, hn⟩)
      exact Or.inr (mem_iUnion.2 ⟨i, ball_subset_closedBall hi⟩)
    · exact Or.inl (by simpa [dist_eq_norm] using h1)
  have hmem : ∀ t, ψ * Φ t ∈ fixing (heldSet p R (r / 2)) := fun t z hz => by
    show ψ (Φ t z) = z
    rw [hΦ, hτS t z fun h => hSV h hz]
    exact hψ z (heldSet_mono (by linarith) hz)
  have hregall : ∀ z, Canon.IsRegularAt (ψ * Φ 1) z := by
    intro z
    by_cases hz : z ∈ V
    · refine (hreg' z (hKC (hVKC hz))).congr_of_eventuallyEq (Filter.Eventually.of_forall
        fun y => ?_)
      show ψ (Φ 1 y) = ψ (τ 1 y)
      rw [hΦ]
    · have hzS : z ∉ Sτ := fun h => hz (hSV h)
      have hzid : z ∈ (closedBall (0 : ℂ) R₁)ᶜ ∪ ⋃ i, ball (p i) r := by
        rcases not_not.1 hz with h | h
        · exact Or.inl fun h' => h (closedBall_subset_ball hR₁R h')
        · obtain ⟨i, hi⟩ := mem_iUnion.1 h
          exact Or.inr (mem_iUnion.2 ⟨i, closedBall_subset_ball (by linarith) hi⟩)
      refine Canon.IsRegularAt.id.congr_of_eventuallyEq (f := id) ?_
      filter_upwards [hSc.isClosed.isOpen_compl.eventually_mem hzS, hOo.eventually_mem hzid]
        with y hy hy'
      show ψ (Φ 1 y) = y
      rw [hΦ, hτS 1 y hy, hid y hy']
  refine ⟨ψ * Φ 1, contDiff_iff_contDiffAt.2 fun z => (hregall z).contDiffAt.of_le (by simp),
    contDiff_iff_contDiffAt.2 fun z => ?_, ?_⟩
  · obtain ⟨χ, hχ, -, -, hright⟩ := (hregall ((ψ * Φ 1).symm z)).exists_inverse
    rw [Homeomorph.apply_symm_apply] at hχ hright
    exact (hχ.contDiffAt.of_le (by simp)).congr_of_eventuallyEq
      (hright.mono fun y hy => by rw [Homeomorph.symm_apply_eq]; exact hy.symm)
  · refine isotopicThrough_iff.2 ⟨⟨fun x => ψ (τ x.1 x.2), ψ.continuous.comp hτ.continuous⟩,
      fun z => ?_, fun z => ?_, fun t => ⟨ψ * Φ t, hmem t, fun z => ?_⟩⟩
    · show ψ (τ 0 z) = ψ z
      rw [hτ.zero]
    · show ψ (τ 1 z) = ψ (Φ 1 z)
      rw [hΦ]
    · show ψ (Φ t z) = ψ (τ t z)
      rw [hΦ]

/-- **Maps holding discs as ends of translating motions.**  A homeomorphism fixed off the disc of
radius `R` and on discs about the points is isotopic, holding smaller discs, to the end of a
motion translating these smaller discs after full twists at the points. -/
theorem exists_translating_motion (hr : 0 < r)
    (hdisj : Pairwise fun i j => Disjoint (closedBall (p i) r) (closedBall (p j) r))
    (hin : ∀ i, closedBall (p i) r ⊆ ball 0 R) {o : ℂ} (ho : o ∈ ball (0 : ℂ) R)
    (hfree : ∀ i, r ≤ ‖p i - o‖) {ψ : ℂ ≃ₜ ℂ} (hψ : ψ ∈ fixing (heldSet p R r)) :
    ∃ (δ : ℝ) (F : I → ℂ ≃ₜ ℂ) (k : ι → ℤ) (T : ℂ ≃ₜ ℂ), 0 < δ ∧ 4 * δ ≤ r ∧
      Continuous (fun q : I × ℂ => F q.1 q.2) ∧ F 0 = 1 ∧
      (∀ t, F t ∈ fixing (ball (0 : ℂ) R)ᶜ) ∧
      (∀ t i, ∀ z ∈ closedBall (p i) δ, F t z = F t (p i) + (z - p i)) ∧
      (∀ i, ∀ z ∈ closedBall (p i) (r / 2),
        T z = Surface.Planar.turn (p i) (2 * Real.pi * k i) δ (2 * δ) z) ∧
      (∀ z, (∀ i, z ∉ closedBall (p i) (r / 2)) → T z = z) ∧
      IsotopicThrough (fixing (heldSet p R δ)) ψ (F 1 * T) := by
  have hR : 0 < R := (norm_nonneg o).trans_lt (mem_ball_zero_iff.1 ho)
  obtain ⟨ψ₁, R₁, -, hR₁R, hout, hiso1⟩ := exists_isotopic_fixed_outside hR hin hψ
  obtain ⟨ψ₂, hd, hd', hiso2⟩ := exists_isotopic_contDiff hr hR₁R hout hiso1.mem_right
  have hψ₂ := hiso2.mem_right
  -- a homothety small enough to leave the discs outside
  obtain ⟨s₀, hs₀, hs₀1, hs₀r⟩ : ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ ≤ 1 ∧ s₀ * (2 * R) < r / 2 :=
    ⟨min 1 (r / (8 * R)), by positivity, min_le_left _ _, by
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)) ?_
      field_simp; linarith⟩
  set s : ℝ → ℝ := fun t => Real.exp ((1 - t) * Real.log s₀)
  have hspos : ∀ t, 0 < s t := fun t => Real.exp_pos _
  have hs1 : s 1 = 1 := by simp [s]
  have hs00 : s 0 = s₀ := by simp [s, Real.exp_log hs₀]
  have hsle : ∀ t : I, s t ≤ 1 := fun t => Real.exp_le_one_iff.2
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 t.2.2) (Real.log_nonpos hs₀.le hs₀1))
  have hsc : ContDiff ℝ 1 s := by simp only [s]; fun_prop
  let hom : ℝ → ℂ → ℂ := fun a z => o + (a : ℂ) * (z - o)
  have hhom : ∀ {a : ℝ}, a ≠ 0 → ∀ z, hom a (hom a⁻¹ z) = z := fun ha z => by
    have : (_ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha
    simp only [hom, Complex.ofReal_inv]
    field_simp
    ring
  let H : ℝ → ℂ ≃ₜ ℂ := fun t =>
    { toFun := hom (s t)
      invFun := hom (s t)⁻¹
      left_inv := fun z => by simpa using hhom (inv_ne_zero (hspos t).ne') z
      right_inv := hhom (hspos t).ne'
      continuous_toFun := by simp only [hom]; fun_prop
      continuous_invFun := by simp only [hom]; fun_prop }
  have hfar : ∀ (t : I) z, R ≤ ‖z‖ → R ≤ ‖(H t).symm z‖ := by
    intro t z hz
    by_contra h
    have h1 : H t ((H t).symm z) ∈ ball (0 : ℂ) R := by
      show o + (s t : ℂ) * ((H t).symm z - o) ∈ ball (0 : ℂ) R
      rw [← Complex.real_smul]
      exact (convex_ball (0 : ℂ) R).add_smul_sub_mem ho
        (mem_ball_zero_iff.2 (not_le.1 h)) ⟨(hspos t).le, hsle t⟩
    rw [Homeomorph.apply_symm_apply, mem_ball_zero_iff] at h1
    linarith
  have hconj : ∀ t : I, H t * ψ₂ * (H t)⁻¹ ∈ fixing (ball (0 : ℂ) R)ᶜ := fun t z hz => by
    show H t (ψ₂ ((H t).symm z)) = z
    rw [hψ₂ _ (Or.inl (by
      simpa [mem_ball_zero_iff] using hfar t z (by simpa [mem_ball_zero_iff] using hz))),
      Homeomorph.apply_symm_apply]
  set ψ₀ : ℂ ≃ₜ ℂ := H 0 * ψ₂ * (H 0)⁻¹
  have hψ₀R : ψ₀ ∈ fixing (ball (0 : ℂ) R)ᶜ := by simpa using hconj 0
  have hψ₀out : ∀ z, z ∉ ball o (r / 2) → ψ₀ z = z := by
    intro z hz
    show H 0 (ψ₂ ((H 0).symm z)) = z
    have hz' : R ≤ ‖(H 0).symm z‖ := by
      set y := (H 0).symm z
      have hy : (H 0) y = z := (H 0).apply_symm_apply z
      rw [mem_ball_iff_norm, ← hy, not_lt] at hz
      have : r / 2 ≤ s₀ * ‖y - o‖ := by
        refine hz.trans_eq ?_
        show ‖o + (s 0 : ℂ) * (y - o) - o‖ = _
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hspos 0).le,
          hs00]
      have h2 : 2 * R < ‖y - o‖ := lt_of_mul_lt_mul_left (hs₀r.trans_le this) hs₀.le
      have := norm_sub_le y o
      linarith [mem_ball_zero_iff.1 ho]
    rw [hψ₂ _ (Or.inl (by simpa [mem_ball_zero_iff] using hz')), Homeomorph.apply_symm_apply]
  have hoff : ∀ i, ∀ z ∈ closedBall (p i) (r / 2), z ∉ ball o (r / 2) := fun i z hz hz' => by
    rw [mem_closedBall_iff_norm] at hz
    rw [mem_ball_iff_norm] at hz'
    have := norm_sub_le_norm_sub_add_norm_sub (p i) z o
    rw [norm_sub_rev (p i) z] at this
    linarith [hfree i]
  have hψ₀ : IsotopicThrough (fixing (heldSet p R (r / 2))) ψ₀ 1 := by
    have hsupp : ∀ z, z ∉ ball o (r / 2) ∩ ball (0 : ℂ) R → ψ₀ z = z := fun z hz => by
      by_cases h : z ∈ ball o (r / 2)
      · exact hψ₀R z fun h' => hz ⟨h, h'⟩
      · exact hψ₀out z h
    set A : Set ℂ := ball o (r / 2) ∩ ball (0 : ℂ) R
    have hAi : interior A = A := (isOpen_ball.inter isOpen_ball).interior_eq
    obtain ⟨Ψ, hΨc, hΨ0, hΨ1, hΨ⟩ := Jordan.exists_family_of_convex
      ((convex_ball o (r / 2)).inter (convex_ball (0 : ℂ) R))
      (isBounded_ball.subset inter_subset_left) ψ₀ (by rwa [hAi])
    refine IsotopicThrough.symm (isotopicThrough_iff.2 ⟨⟨fun q => Ψ q.1 q.2, hΨc⟩,
      fun z => by simp [hΨ0], fun z => by simp [hΨ1], fun t => ⟨Ψ t, fun z hz => hΨ t z ?_,
      fun z => rfl⟩⟩)
    rw [hAi]
    rintro ⟨h1, h2⟩
    rcases hz with h | h
    · exact h h2
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact hoff i z hi h1
  -- the motion
  have hG0 : ContDiff ℝ 1 ψ₀.symm := by
    show ContDiff ℝ 1 fun z => hom (s 0) (ψ₂.symm (hom (s 0)⁻¹ z))
    simp only [hom]; fun_prop
  have hG0' : ContDiff ℝ 1 ψ₀ := by
    show ContDiff ℝ 1 fun z => hom (s 0) (ψ₂ (hom (s 0)⁻¹ z))
    simp only [hom]; fun_prop
  let F : I → ℂ ≃ₜ ℂ := fun t => H t * ψ₂ * (H t)⁻¹ * ψ₀⁻¹
  have hinv : ContDiff ℝ 1 fun t => (((s t)⁻¹ : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (hsc.inv fun t => (hspos t).ne')
  have hsC : ContDiff ℝ 1 fun t => ((s t : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp hsc
  obtain ⟨δ, F', k, T, hδ, hδr, hFc, hF0, hFR, hFt, hT, hTo, hEq⟩ :=
    exists_translating_family (p := p) (R := R) (half_pos hr)
      (fun i j hij => (hdisj hij).mono (closedBall_subset_closedBall (by linarith))
        (closedBall_subset_closedBall (by linarith)))
      (fun i => (closedBall_subset_closedBall (by linarith)).trans (hin i)) (F := F)
      (G := fun q => hom (s q.1) (ψ₂ (hom (s q.1)⁻¹ (ψ₀.symm q.2))))
      (G' := fun q => ψ₀ (hom (s q.1) (ψ₂.symm (hom (s q.1)⁻¹ q.2))))
      (contDiff_const.add ((hsC.comp contDiff_fst).mul ((hd.comp (contDiff_const.add
        ((hinv.comp contDiff_fst).mul ((hG0.comp contDiff_snd).sub contDiff_const)))).sub
          contDiff_const)))
      (hG0'.comp (contDiff_const.add ((hsC.comp contDiff_fst).mul ((hd'.comp (contDiff_const.add
        ((hinv.comp contDiff_fst).mul (contDiff_snd.sub contDiff_const)))).sub contDiff_const))))
      (fun t z => rfl) (fun t z => rfl)
      (by show H 0 * ψ₂ * (H 0)⁻¹ * ψ₀⁻¹ = 1; exact mul_inv_cancel ψ₀)
      (fun t => mul_mem (hconj t) (inv_mem hψ₀R))
      (fun i z hz => by
        show H 1 (ψ₂ ((H 1).symm (ψ₀.symm z))) = z
        rw [(Homeomorph.symm_apply_eq _).2 (hψ₀out z (hoff i z hz)).symm]
        have h1 : ∀ w, H 1 w = w := fun w => by
          show o + (s 1 : ℂ) * (w - o) = w
          simp [hs1]
        rw [(Homeomorph.symm_apply_eq _).2 (h1 z).symm, h1,
          hψ₂ z (Or.inr (mem_iUnion.2 ⟨i, hz⟩))])
  refine ⟨δ, F', k, T, hδ, by linarith, hFc, hF0, hFR, hFt, hT, hTo, ?_⟩
  have h1 : H 1 = 1 := Homeomorph.ext fun w => by
    show o + (s 1 : ℂ) * (w - o) = w
    simp [hs1]
  have hlast : IsotopicThrough (fixing (heldSet p R (r / 2))) ψ₂ (F' 1 * T) := by
    have h := (IsotopicThrough.refl hψ₂).mul hψ₀.inv_one.symm
    rw [mul_one] at h
    rwa [← hEq, show F 1 = ψ₂ * ψ₀⁻¹ by simp [F, h1]]
  exact isotopicThrough_heldSet_anti (by linarith)
    (((isotopicThrough_heldSet_anti (by linarith) hiso1).trans hiso2).trans hlast)

end BordismPresentation.GenusZero
