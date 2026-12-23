/-
At a marked boundary point a homeomorphism is corrected to fix the boundary, keeping the image
of a star.
-/
import Canon.Lemmas.MarkedSurface.Moves.ChartHomeomorph
import Canon.Lemmas.MarkedSurface.Moves.VertexMoveHalfPlanar
import Canon.MarkedSurface.CurveDiagram

/-!
# Correcting a homeomorphism on the boundary near a marked point

A homeomorphism supported in a half disc at a boundary point, which it fixes, can be composed
with a homeomorphism fixing a star at the point pointwise so that the product fixes the boundary
in the half disc.  A homeomorphism supported in disjoint open sets, each of which it preserves,
restricts to each of them.

## Main results

* `BordismPresentation.Markings.exists_starCorrection`: in the half plane.
* `BordismPresentation.Markings.exists_boundaryCorrection`: on a surface.
* `BordismPresentation.Markings.exists_homeomorph_restrict`: restriction to one of the supports.
-/

open Set Metric Topology Filter MarkedSurface

noncomputable section

namespace BordismPresentation.Markings

/-- A continuous bijection of a Hausdorff space which fixes every point outside a compact set is
a homeomorphism. -/
theorem exists_homeomorph_of_eqOn_compl {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f : Y → Y}
    (hf : Continuous f) (hb : Function.Bijective f) {K : Set Y} (hK : IsCompact K)
    (hfix : ∀ y, y ∉ K → f y = y) : ∃ e : Y ≃ₜ Y, ⇑e = f := by
  have hcl : IsClosedMap f := by
    intro A hA
    have hid : ∀ y ∈ closure Kᶜ, f y = y := fun y hy =>
      (show EqOn f id Kᶜ from hfix).closure hf continuous_id hy
    have he : f '' A = f '' (A ∩ K) ∪ A ∩ closure Kᶜ := by
      ext y
      constructor
      · rintro ⟨a, ha, rfl⟩
        by_cases hak : a ∈ K
        · exact Or.inl ⟨a, ⟨ha, hak⟩, rfl⟩
        · rw [hfix a hak]
          exact Or.inr ⟨ha, subset_closure hak⟩
      · rintro (⟨a, ha, rfl⟩ | ⟨ha, hk⟩)
        · exact mem_image_of_mem f ha.1
        · exact ⟨y, ha, hid y hk⟩
    rw [he]
    exact ((hK.inter_left hA).image hf).isClosed.union (hA.inter isClosed_closure)
  refine ⟨(Equiv.ofBijective f hb).toHomeomorphOfContinuousClosed hf hcl, rfl⟩

/-- Homeomorphisms of the half plane preserve the bounding line. -/
theorem im_eq_zero_of_halfPlane (k : halfPlane ≃ₜ halfPlane) {w : halfPlane}
    (hw : (w : ℂ).im = 0) : (k w : ℂ).im = 0 :=
  im_eq_zero_of_homeomorph (OpenPartialHomeomorph.refl halfPlane) k (mem_univ w) (mem_univ _) hw

/-- **Correction in the half plane.**  A homeomorphism `k` of the half plane fixing the origin
and every point of norm at least `ρ < r` agrees on the bounding line with a homeomorphism which
is supported in the half disc of radius `r` and fixes every point of a star with directions in
the open half plane. -/
theorem exists_starCorrection (k : halfPlane ≃ₜ halfPlane) {ρ r : ℝ} (hρ : 0 ≤ ρ) (hρr : ρ < r)
    (hk : ∀ w : halfPlane, ρ < ‖(w : ℂ)‖ → k w = w)
    (hk0 : ∀ w : halfPlane, (w : ℂ) = 0 → k w = w) {dirs : Finset ℂ}
    (hd : ∀ u ∈ dirs, 0 < u.im) :
    ∃ (c : halfPlane ≃ₜ halfPlane) (r' : ℝ), 0 ≤ r' ∧ r' < r ∧
      (∀ w : halfPlane, r' < ‖(w : ℂ)‖ → c w = w) ∧
      (∀ w : halfPlane, (w : ℂ) ∈ MarkedSurface.star dirs → c w = w) ∧
      ∀ w : halfPlane, (w : ℂ).im = 0 → c w = k w := by
  classical
  -- the restriction to the line
  have hx0 : ∀ x : ℝ, (x : ℂ) ∈ halfPlane := fun x => by simp [halfPlane]
  set φ : ℝ → ℝ := fun x => (k ⟨x, hx0 x⟩ : ℂ).re with hφ
  have hline : ∀ (j : halfPlane ≃ₜ halfPlane) (x : ℝ),
      j ⟨x, hx0 x⟩ = ⟨((j ⟨x, hx0 x⟩ : ℂ).re : ℂ), hx0 _⟩ := fun j x => by
    refine Subtype.ext (Complex.ext (by simp) ?_)
    simpa using im_eq_zero_of_halfPlane j (w := ⟨x, hx0 x⟩) (by simp)
  have hφc : Continuous φ := by
    exact Complex.continuous_re.comp (continuous_subtype_val.comp
      (k.continuous.comp (Complex.continuous_ofReal.subtype_mk hx0)))
  have hφi : Function.Injective φ := fun x y h => by
    have h' : k ⟨x, hx0 x⟩ = k ⟨y, hx0 y⟩ := by
      rw [hline k x, hline k y]
      exact Subtype.ext (congrArg ((↑) : ℝ → ℂ) h)
    simpa using congrArg Subtype.val (k.injective h')
  have hφout : ∀ x : ℝ, ρ < |x| → φ x = x := fun x hx => by
    show (k ⟨x, hx0 x⟩ : ℂ).re = x
    rw [hk _ (show ρ < ‖(x : ℂ)‖ by simpa using hx)]
    simp
  have hφ0 : φ 0 = 0 := by
    show (k ⟨((0 : ℝ) : ℂ), hx0 0⟩ : ℂ).re = 0
    rw [hk0 _ (by simp)]
    simp
  have hmono : StrictMono φ := by
    rcases hφc.strictMono_of_inj hφi with h | h
    · exact h
    · have := h (show ρ + 1 < ρ + 2 by linarith)
      rw [hφout _ (by rw [abs_of_pos] <;> linarith),
        hφout _ (by rw [abs_of_pos] <;> linarith)] at this
      linarith
  -- the cone containing the star
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ dirs, |u.re| ≤ C * u.im := by
    refine ⟨∑ u ∈ dirs, |u.re| / u.im, Finset.sum_nonneg fun u hu => div_nonneg (abs_nonneg _)
      (hd u hu).le, fun u hu => ?_⟩
    rw [← div_le_iff₀ (hd u hu)]
    exact Finset.single_le_sum (f := fun u : ℂ => |u.re| / u.im)
      (fun v hv => div_nonneg (abs_nonneg _) (hd v hv).le) hu
  obtain ⟨ε, hε, hεr⟩ : ∃ ε : ℝ, 0 < ε ∧ ρ + (C + 1) * ε < r := by
    refine ⟨(r - ρ) / (2 * (C + 1)), div_pos (by linarith) (by linarith), ?_⟩
    have : (C + 1) * ((r - ρ) / (2 * (C + 1))) = (r - ρ) / 2 := by field_simp
    linarith
  set μ : ℝ → ℝ := fun y => max 0 (1 - y / ε) with hμ
  have hμ0 : ∀ y, 0 ≤ μ y := fun y => le_max_left _ _
  have hμ1 : ∀ y, 0 ≤ y → μ y ≤ 1 := fun y hy =>
    max_le zero_le_one (by linarith [div_nonneg hy hε.le])
  set K : ℝ → ℝ → ℝ := fun x y => max (-(C * y)) (min x (C * y)) with hK
  set f : ℝ → ℝ → ℝ := fun x y => x + μ y * (φ (x - K x y) - (x - K x y)) with hf
  have hfc : Continuous fun p : ℝ × ℝ => f p.1 p.2 := by
    simp only [hf, hK, hμ]
    fun_prop
  have hsmono : ∀ x x' y, 0 ≤ y → x < x' →
      x - K x y ≤ x' - K x' y ∧ K x y ≤ K x' y := by
    intro x x' y hy h
    have hCy : 0 ≤ C * y := mul_nonneg hC0 hy
    refine ⟨?_, max_le_max le_rfl (min_le_min h.le le_rfl)⟩
    simp only [hK]
    simp only [max_def, min_def]
    split_ifs <;> linarith
  have hfmono : ∀ y, 0 ≤ y → StrictMono fun x => f x y := by
    intro y hy x x' h
    obtain ⟨h1, h2⟩ := hsmono x x' y hy h
    show x + μ y * (φ (x - K x y) - (x - K x y)) < x' + μ y * (φ (x' - K x' y) - (x' - K x' y))
    rcases eq_or_lt_of_le h1 with e | e
    · rw [e]
      linarith
    · have h3 := hmono e
      rcases eq_or_lt_of_le (hμ0 y) with hm | hm
      · rw [← hm]
        linarith
      · nlinarith [mul_lt_mul_of_pos_left h3 hm, mul_nonneg (sub_nonneg.2 (hμ1 y hy))
          (sub_nonneg.2 h1)]
  have hfout : ∀ x y, 0 ≤ y → (ε ≤ y ∨ ρ + C * ε < |x|) → f x y = x := by
    intro x y hy h
    by_cases hye : ε ≤ y
    · have : μ y = 0 := max_eq_left (by linarith [(one_le_div hε).2 hye])
      simp [hf, this]
    · have hx := h.resolve_left hye
      have hCy : C * y ≤ C * ε := mul_le_mul_of_nonneg_left (not_le.1 hye).le hC0
      have hCy0 : 0 ≤ C * y := mul_nonneg hC0 hy
      have hs : ρ < |x - K x y| := by
        simp only [hK]
        rcases le_total 0 x with hx0 | hx0
        · rw [abs_of_nonneg hx0] at hx
          rw [min_eq_right (by linarith), max_eq_right (by linarith), abs_of_nonneg (by linarith)]
          linarith
        · rw [abs_of_nonpos hx0] at hx
          rw [min_eq_left (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith)]
          linarith
      simp [hf, hφout _ hs]
  let F : halfPlane → halfPlane := fun w =>
    ⟨(f (w : ℂ).re (w : ℂ).im : ℂ) + ((w : ℂ).im : ℂ) * Complex.I, by
      show 0 ≤ ((f (w : ℂ).re (w : ℂ).im : ℂ) + ((w : ℂ).im : ℂ) * Complex.I).im
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
      exact w.2⟩
  have hFre : ∀ w, (F w : ℂ).re = f (w : ℂ).re (w : ℂ).im := fun w => by simp [F]
  have hFim : ∀ w, (F w : ℂ).im = (w : ℂ).im := fun w => by simp [F]
  have hFid : ∀ w : halfPlane, f (w : ℂ).re (w : ℂ).im = (w : ℂ).re → F w = w := fun w h =>
    Subtype.ext (Complex.ext (by rw [hFre, h]) (hFim w))
  have hFsupp : ∀ w : halfPlane, ρ + (C + 1) * ε < ‖(w : ℂ)‖ → F w = w := fun w hw =>
    hFid w (hfout _ _ w.2 (by
      by_contra h
      rw [not_or, not_le, not_lt] at h
      have h1 := Complex.norm_le_abs_re_add_abs_im (w : ℂ)
      rw [abs_of_nonneg (show (0 : ℝ) ≤ (w : ℂ).im from w.2)] at h1
      nlinarith))
  have hFb : Function.Bijective F := by
    refine ⟨fun w w' h => ?_, fun w => ?_⟩
    · have hi : (w : ℂ).im = (w' : ℂ).im := by rw [← hFim w, ← hFim w', h]
      have hre : f (w : ℂ).re (w : ℂ).im = f (w' : ℂ).re (w : ℂ).im := by
        conv_rhs => rw [hi]
        rw [← hFre w, ← hFre w', h]
      exact Subtype.ext (Complex.ext ((hfmono _ w.2).injective hre) hi)
    · have hcont : Continuous fun x => f x (w : ℂ).im :=
        hfc.comp (continuous_id.prodMk continuous_const)
      obtain ⟨x, hx⟩ := hcont.surjective
        (tendsto_id.congr' (by
          filter_upwards [eventually_gt_atTop (ρ + C * ε)] with x hx
          exact (hfout x _ w.2 (Or.inr (hx.trans_le (le_abs_self x)))).symm))
        (tendsto_id.congr' (by
          filter_upwards [eventually_lt_atBot (-(ρ + C * ε))] with x hx
          exact (hfout x _ w.2 (Or.inr ((lt_neg.1 hx).trans_le (neg_le_abs x)))).symm))
        (w : ℂ).re
      refine ⟨⟨(x : ℂ) + ((w : ℂ).im : ℂ) * Complex.I, ?_⟩, ?_⟩
      · show 0 ≤ ((x : ℂ) + ((w : ℂ).im : ℂ) * Complex.I).im
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
        exact w.2
      · refine Subtype.ext (Complex.ext ?_ ?_)
        · rw [hFre]
          simpa using hx
        · rw [hFim]
          simp
  have hFc : Continuous F := by
    refine Continuous.subtype_mk ?_ _
    have : Continuous fun w : halfPlane => f (w : ℂ).re (w : ℂ).im :=
      hfc.comp ((Complex.continuous_re.comp continuous_subtype_val).prodMk
        (Complex.continuous_im.comp continuous_subtype_val))
    fun_prop
  obtain ⟨c, hc⟩ := exists_homeomorph_of_eqOn_compl hFc hFb
    (isCompact_setOf_norm_le_halfPlane (ρ + (C + 1) * ε))
    fun w hw => hFsupp w (not_le.1 hw)
  refine ⟨c, ρ + (C + 1) * ε, by positivity, hεr, fun w hw => by rw [hc]; exact hFsupp w hw,
    fun w hw => ?_, fun w hw => ?_⟩
  · rw [hc]
    refine hFid w ?_
    obtain ⟨u, hu, t, ht, hwu⟩ := hw
    have h1 : |(w : ℂ).re| ≤ C * (w : ℂ).im := by
      rw [hwu, Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul, abs_of_nonneg ht]
      nlinarith [hC u hu]
    have hk' : K (w : ℂ).re (w : ℂ).im = (w : ℂ).re := by
      simp only [hK]
      rw [min_eq_left ((le_abs_self _).trans h1),
        max_eq_right (by linarith [neg_le_abs (w : ℂ).re])]
    simp [hf, hk', hφ0]
  · rw [hc]
    have hw' : (⟨((w : ℂ).re : ℂ), hx0 _⟩ : halfPlane) = w :=
      Subtype.ext (Complex.ext (by simp) (by simp [hw]))
    refine Subtype.ext (Complex.ext ?_ ?_)
    · rw [hFre, hw]
      simp only [hf, hK, hμ, mul_zero, neg_zero, zero_div, sub_zero]
      rw [show max (0 : ℝ) (min (w : ℂ).re 0) = 0 from max_eq_left (min_le_right _ _)]
      simp only [sub_zero, max_eq_right zero_le_one, one_mul, add_sub_cancel, hφ, hw']
    · rw [hFim, hw, im_eq_zero_of_halfPlane k hw]

variable {S : Type*} [TopologicalSpace S] [T2Space S]

/-- **Correction on a surface.**  Let `g` be supported in a compact part of the open half disc of
radius `r` of a half-planar chart centred at `v`, which it fixes, and let `L` be a star in the
chart.  Some homeomorphism supported in that open half disc fixes `v` and each point of `L`, and
followed by `g` fixes the bounding line of the half disc. -/
theorem exists_boundaryCorrection (e : OpenPartialHomeomorph S halfPlane) {v : S}
    (hv : v ∈ e.source) (hv0 : (e v : ℂ) = 0) {r : ℝ} (hr0 : 0 < r)
    (hr : {w : halfPlane | ‖(w : ℂ)‖ ≤ r} ⊆ e.target) {dirs : Finset ℂ}
    (hd : ∀ u ∈ dirs, 0 < u.im) {L : Set S}
    (hL : ∀ y ∈ e.source, y ∈ L → (e y : ℂ) ∈ MarkedSurface.star dirs) (g : S ≃ₜ S) {A : Set S}
    (hA : IsCompact A) (hAr : A ⊆ e.symm '' {w | ‖(w : ℂ)‖ < r}) (hg : ∀ x, x ∉ A → g x = x)
    (hgv : g v = v) :
    ∃ c : S ≃ₜ S, (∀ x, x ∉ e.symm '' {w | ‖(w : ℂ)‖ < r} → c x = x) ∧ c v = v ∧
      (∀ x ∈ L, c x = x) ∧
      ∀ x ∈ e.symm '' {w | ‖(w : ℂ)‖ < r}, (e x : ℂ).im = 0 → g (c x) = x := by
  have hAs : A ⊆ e.source := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := hAr hx
    exact e.map_target (hr (le_of_lt (show ‖(w : ℂ)‖ < r from hw)))
  have hg' : ∀ x, x ∉ A → g.symm x = x := fun x hx => by rw [g.symm_apply_eq, hg x hx]
  obtain ⟨k, hk, hke⟩ := exists_homeomorph_implant_of_chart e.symm hA hAs g.symm hg'
  rw [OpenPartialHomeomorph.symm_symm] at hk
  -- the support of the picture
  obtain ⟨ρ, hρ0, hρr, hρA⟩ : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < r ∧ ∀ x ∈ A, ‖(e x : ℂ)‖ ≤ ρ := by
    rcases A.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, le_rfl, hr0, fun x hx => absurd hx (notMem_empty x)⟩
    · obtain ⟨x₀, hx₀, hmax⟩ := hA.exists_isMaxOn hne (f := fun x => ‖(e x : ℂ)‖)
        ((continuous_norm.comp continuous_subtype_val).comp_continuousOn
          (e.continuousOn.mono hAs))
      refine ⟨_, norm_nonneg _, ?_, fun x hx => hmax hx⟩
      obtain ⟨w, hw, rfl⟩ := hAr hx₀
      rw [e.right_inv (hr (le_of_lt (show ‖(w : ℂ)‖ < r from hw)))]
      exact hw
  have hkρ : ∀ w : halfPlane, ρ < ‖(w : ℂ)‖ → k w = w := fun w hw => hk w (by
    rintro ⟨x, hx, rfl⟩
    exact absurd (hρA x hx) (not_le.2 hw))
  have hk0 : ∀ w : halfPlane, (w : ℂ) = 0 → k w = w := by
    intro w hw
    have hwv : w = e v := Subtype.ext (hw.trans hv0.symm)
    obtain ⟨h1, h2⟩ := hke w (by rw [hwv]; exact e.map_source hv)
    have h3 : g.symm v = v := by rw [g.symm_apply_eq, hgv]
    have h4 : e.symm w = v := by rw [hwv]; exact e.left_inv hv
    rw [h4, h3, ← h4] at h2
    exact e.symm.injOn h1 (by rw [hwv]; exact e.map_source hv) h2
  obtain ⟨j, r', -, hr', hjout, hjstar, hjline⟩ := exists_starCorrection k hρ0 hρr hkρ hk0 hd
  obtain ⟨c, hcout, hcin⟩ := exists_homeomorph_implant_of_chart e
    (isCompact_setOf_norm_le_halfPlane r')
    (fun w hw => hr (le_trans (show ‖(w : ℂ)‖ ≤ r' from hw) hr'.le)) j
    fun w hw => hjout w (not_le.1 hw)
  have hfix : ∀ x ∈ e.source, j (e x) = e x → c x = x := fun x hx h =>
    e.injOn (hcin x hx).1 hx ((hcin x hx).2.trans h)
  refine ⟨c, fun x hx => hcout x ?_,
    hfix v hv ((hjline _ (by rw [hv0]; simp)).trans (hk0 _ hv0)), fun x hx => ?_,
    fun x hx h0 => ?_⟩
  · rintro ⟨w, hw, rfl⟩
    exact hx ⟨w, lt_of_le_of_lt (show ‖(w : ℂ)‖ ≤ r' from hw) hr', rfl⟩
  · by_cases hxs : x ∈ e.source
    · exact hfix x hxs (hjstar _ (hL x hxs hx))
    · refine hcout x ?_
      rintro ⟨w, hw, rfl⟩
      exact hxs (e.map_target (hr (le_trans (show ‖(w : ℂ)‖ ≤ r' from hw) hr'.le)))
  · obtain ⟨w, hw, rfl⟩ := hx
    have hwt := hr (le_of_lt (show ‖(w : ℂ)‖ < r from hw))
    rw [e.right_inv hwt] at h0
    obtain ⟨h1, h2⟩ := hcin _ (e.map_target hwt)
    rw [e.right_inv hwt, hjline w h0] at h2
    obtain ⟨h3, h4⟩ := hke w hwt
    rw [← h2] at h4
    rw [e.left_inv h1] at h4
    rw [h4, g.apply_symm_apply]

/-- **Restriction to one support.**  A homeomorphism which maps the open set `W` onto itself and
fixes the points near the rest of the frontier of `W` restricts to a homeomorphism fixing every
point off `W`. -/
theorem exists_homeomorph_restrict {Y : Type*} [TopologicalSpace Y] (g : Y ≃ₜ Y) {W N : Set Y}
    (hN : IsOpen N) (hWN : closure W ⊆ N) (hgW : g '' W = W)
    (hfix : ∀ x ∈ N, x ∉ W → g x = x) :
    ∃ u : Y ≃ₜ Y, (∀ x, x ∉ W → u x = x) ∧ ∀ x ∈ W, u x = g x := by
  classical
  have key : ∀ j : Y ≃ₜ Y, (∀ x ∈ N, x ∉ W → j x = x) →
      Continuous fun x => if x ∈ W then j x else x := by
    intro j hj
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ N
    · refine j.continuous.continuousAt.congr ?_
      filter_upwards [hN.mem_nhds hx] with y hy
      by_cases hyW : y ∈ W
      · rw [if_pos hyW]
      · rw [if_neg hyW, hj y hy hyW]
    · refine continuousAt_id.congr ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun h => hx (hWN h)] with y hy
      rw [if_neg fun h => hy (subset_closure h)]
      rfl
  have hmem : ∀ x, g x ∈ W ↔ x ∈ W := fun x =>
    ⟨fun h => by
      obtain ⟨y, hy, hyx⟩ := hgW.superset h
      exact g.injective hyx ▸ hy, fun h => hgW.subset (mem_image_of_mem g h)⟩
  have hmem' : ∀ x, g.symm x ∈ W ↔ x ∈ W := fun x => by
    rw [← hmem (g.symm x), g.apply_symm_apply]
  have hfix' : ∀ x ∈ N, x ∉ W → g.symm x = x := fun x hx hxW => by
    rw [g.symm_apply_eq, hfix x hx hxW]
  refine ⟨⟨⟨fun x => if x ∈ W then g x else x, fun x => if x ∈ W then g.symm x else x,
    fun x => ?_, fun x => ?_⟩, key g hfix, key g.symm hfix'⟩, fun x hx => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ W <;> simp [hx, hmem]
  · by_cases hx : x ∈ W <;> simp [hx, hmem']
  · show (if x ∈ W then g x else x) = x
    rw [if_neg hx]
  · show (if x ∈ W then g x else x) = g x
    rw [if_pos hx]

end BordismPresentation.Markings
