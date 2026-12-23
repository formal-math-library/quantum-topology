/-
The contraction of the core in the ray frame, supported in a band of heights.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Shapes
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.CoreContraction
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.RayFrame

/-!
# The contraction of the core in the ray frame

In the ray frame the points over the quadrilateral whose excess of the profile is at least `η` are
scaled about the middle of the slots, over a band of heights; where the excess is less than `η / 2`
and outside the band nothing moves.  Scaled, a point gets no farther from the middle across than it
was, up to the tilt, and at the small factor it is within the tilt of the middle.

Route: the radial motion by a factor of the excess, read in the frame, so that its support is the
image of a compact set of straight points over the band.

## Main results

* `FurtherProofs.Orbifold.add_one_mem_openHexagon`: the quadrilateral lies in the page.
* `FurtherProofs.Orbifold.exists_bandContraction`: the motion.
-/

open Set Filter Topology Function RibbonGraphB
open FieldTheoryResults.Orbifold
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.SurgeryHQFT.OpenBook.Model
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (straightPoint)
open DefectTQFT.SurgeryHQFT.OpenBook.Coordinates (straightScale straightScale_pos openHexagon
  contDiff_straightPoint)
open Canon.HandlebodyProfile (edge)
open scoped ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

variable {g N : ℕ}

/-- **The inside of the quadrilateral, moved one slot on, is in the page.** -/
theorem add_one_mem_openHexagon {w : ℂ} (hw : |quadAcross g w| + |quadUp g w| < 1) :
    w + 1 ∈ openHexagon (g + 2) ∧ |w.re - regionMiddle g| ≤ ((g : ℝ) + 1) / 2 ∧
      |w.im| < peak (g + 2) := by
  obtain ⟨e₁, e₂⟩ := re_im_of_quad g w
  obtain ⟨hA, hσ⟩ := quadSide_re_im g
  have hg : (0 : ℝ) ≤ g := g.cast_nonneg
  set a := quadAcross g w
  set b := quadUp g w
  set A := (quadSide g).re with hAdef
  set H := peak (g + 2) with hH
  have hA0 : 0 < A := quadSide_re_pos g
  have hH1 : 1 < H := one_lt_peak _
  have eH : quadHeight g = H := rfl
  have hA1 : A ≤ ((g : ℝ) + 1) / 2 := by rw [hA]; linarith
  have hre : |w.re - regionMiddle g| = |a| * A := by
    rw [e₁, add_sub_cancel_left, abs_mul, abs_of_pos hA0]
  have him : |w.im| ≤ |b| * H + |a| * (10 / 10001) := by
    rw [e₂, hσ, eH]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < H),
      abs_of_pos (by norm_num : (0 : ℝ) < 10 / 10001)]
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  refine ⟨?_, by rw [hre]; nlinarith, by nlinarith⟩
  have hW : halfWide (g + 2) = ((g : ℝ) + 5) / 2 := by simp [halfWide]; ring
  have hW0 := halfWide_pos (g + 2)
  have hmid : mid (g + 2) = regionMiddle g + 1 := by
    simp only [mid, regionMiddle]
    push_cast
    ring
  show hexSize (g + 2) (w + 1 - (mid (g + 2) : ℂ)) < 1
  simp only [hexSize, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero, add_zero,
    hmid, add_sub_add_right_eq_sub, hre]
  have hHg : H = 1000 * ((g : ℝ) + 3) := eH.symm.trans (quadHeight_eq g)
  refine max_lt ?_ ?_
  · rw [div_lt_one hW0, hW]
    nlinarith
  · have h₁ : |w.im| / H ≤ |b| + |a| * (10 / 10001) / H := by
      rw [div_le_iff₀ (by linarith), add_mul, div_mul_cancel₀ _ (by linarith)]
      exact him
    have h₂ : |a| * (10 / 10001) / H + |a| * A * ((1 - 1 / H) / halfWide (g + 2)) ≤ |a| := by
      have h₃ : A * (1 - 1 / H) ≤ ((g : ℝ) + 1) / 2 := by
        have : 1 / H ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        have : 0 ≤ 1 / H := by positivity
        nlinarith
      have h₄ : 10 / 10001 / H + A * (1 - 1 / H) / halfWide (g + 2) ≤ 1 := by
        have : 10 / 10001 / H ≤ 1 / (((g : ℝ) + 5) / 2) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith), hHg]
          nlinarith
        refine (add_le_add this (div_le_div_of_nonneg_right h₃ hW0.le)).trans ?_
        rw [hW, ← add_div, div_le_one (by linarith)]
        linarith
      have := mul_le_mul_of_nonneg_left h₄ ha
      linarith [show |a| * (10 / 10001) / H + |a| * A * ((1 - 1 / H) / halfWide (g + 2)) =
        |a| * (10 / 10001 / H + A * (1 - 1 / H) / halfWide (g + 2)) by ring]
    linarith

/-- How far across the middle a straight point is seen, the row being `n`. -/
theorem abs_fanPoint_sub (n : ℕ) {z : ℂ} (hz : |z.im| < peak n) :
    |fanPoint n z - mid n| = |z.re - mid n| /
      (1 - |z.im| / peak n * Real.smoothTransition (2 * (100 * z.im) ^ 2 - 1)) := by
  have hp : 0 < peak n := by linarith [one_lt_peak n]
  have h₀ : |z.im| / peak n < 1 := (div_lt_one hp).2 hz
  have h₁ := mul_le_mul_of_nonneg_left
    (Real.smoothTransition.le_one (2 * (100 * z.im) ^ 2 - 1)) (div_nonneg (abs_nonneg z.im) hp.le)
  rw [fanPoint, add_sub_cancel_left, abs_div,
    abs_of_pos (show 0 < 1 - |z.im| / peak n *
      Real.smoothTransition (2 * (100 * z.im) ^ 2 - 1) by linarith)]

/-- The tilt is within one in forty two. -/
theorem abs_fanRay_sub_fanPoint (n : ℕ) (z : ℂ) : |fanRay n z - fanPoint n z| ≤ 1 / 42 := by
  rw [fanRay, add_sub_cancel_left, abs_mul]
  exact (mul_le_mul (abs_fanSide_le n z.im) (abs_sweepWeight_le n _) (abs_nonneg _)
    (by norm_num)).trans (by norm_num)

/-- **Scaling about the middle of the slots moves a point of the quadrilateral across toward the
middle, up to the tilt**, and by a small factor to within the tilt. -/
theorem abs_fanRay_scaled_lt {w : ℂ} (hw : |quadAcross g w| + |quadUp g w| < 1) {c : ℝ}
    (hc₀ : 0 < c) (hc₁ : c ≤ 1) :
    let w' : ℂ := ⟨regionMiddle g + c * (w.re - regionMiddle g), c * w.im⟩
    |fanRay (g + 2) (w' + 1) - mid (g + 2)| < |fanRay (g + 2) (w + 1) - mid (g + 2)| + 1 / 20 ∧
      (c ≤ 1 / (100 * ((g : ℝ) + 1)) → |fanRay (g + 2) (w' + 1) - mid (g + 2)| < 1 / 20) := by
  intro w'
  obtain ⟨-, hre, him⟩ := add_one_mem_openHexagon hw
  have hg : (0 : ℝ) ≤ g := g.cast_nonneg
  have hp : 0 < peak (g + 2) := by linarith [one_lt_peak (g + 2)]
  have hmid : mid (g + 2) = regionMiddle g + 1 := by
    simp only [mid, regionMiddle]
    push_cast
    ring
  have ei : |c * w.im| = c * |w.im| := by rw [abs_mul, abs_of_pos hc₀]
  have him' : |(w' + 1).im| < peak (g + 2) := by
    simp only [w', Complex.add_im, Complex.one_im, add_zero, ei]
    nlinarith [abs_nonneg w.im]
  have e₁ := abs_fanPoint_sub (g + 2) (z := w + 1) (by simpa using him)
  have e₂ := abs_fanPoint_sub (g + 2) him'
  simp only [w', Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero, hmid,
    add_sub_add_right_eq_sub, add_sub_cancel_left, abs_mul, ei, abs_of_pos hc₀] at e₁ e₂
  set P := fanPoint (g + 2) (w + 1) - (regionMiddle g + 1)
  set q := |w.im| / peak (g + 2) * Real.smoothTransition (2 * (100 * w.im) ^ 2 - 1)
  set q' := c * |w.im| / peak (g + 2) *
    Real.smoothTransition (2 * (100 * (c * w.im)) ^ 2 - 1) with hq'
  have hu : |w.im| / peak (g + 2) < 1 := (div_lt_one hp).2 him
  have hu0 : 0 ≤ |w.im| / peak (g + 2) := by positivity
  have hs₀ := Real.smoothTransition.nonneg (2 * (100 * (c * w.im)) ^ 2 - 1)
  have hs₁ := Real.smoothTransition.le_one (2 * (100 * (c * w.im)) ^ 2 - 1)
  have hq1 : q < 1 := lt_of_le_of_lt
    (mul_le_of_le_one_right hu0 (Real.smoothTransition.le_one _)) hu
  have hqq : q' ≤ q := by
    refine mul_le_mul ?_ (Real.smoothTransition.monotone ?_) hs₀ hu0
    · rw [mul_div_assoc]
      exact mul_le_of_le_one_left hu0 hc₁
    · have : c ^ 2 ≤ 1 := pow_le_one₀ hc₀.le hc₁
      nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg (100 * w.im))]
  have hqc : q' ≤ c := by
    rw [hq', mul_div_assoc]
    exact (mul_le_of_le_one_right (by positivity) hs₁).trans
      (mul_le_of_le_one_right hc₀.le hu.le)
  have hr := abs_nonneg (w.re - regionMiddle g)
  have t₁ := abs_fanRay_sub_fanPoint (g + 2) (w' + 1)
  have t₂ := abs_fanRay_sub_fanPoint (g + 2) (w + 1)
  rw [hmid]
  have a₁ := abs_sub_le (fanRay (g + 2) (w' + 1)) (fanPoint (g + 2) (w' + 1))
    (regionMiddle g + 1)
  have a₂ := abs_sub_le (fanPoint (g + 2) (w + 1)) (fanRay (g + 2) (w + 1))
    (regionMiddle g + 1)
  rw [abs_sub_comm (fanPoint (g + 2) (w + 1)) (fanRay (g + 2) (w + 1))] at a₂
  constructor
  · have : |fanPoint (g + 2) (w' + 1) - (regionMiddle g + 1)| ≤ |P| := by
      rw [e₂, e₁]
      exact (div_le_div_of_nonneg_right (mul_le_of_le_one_left hr hc₁) (by linarith)).trans
        (div_le_div_of_nonneg_left hr (by linarith) (by linarith))
    simp only [P] at this
    linarith
  · intro hc
    rw [le_div_iff₀ (by positivity)] at hc
    have : |fanPoint (g + 2) (w' + 1) - (regionMiddle g + 1)| ≤ 1 / 100 := by
      rw [e₂, div_le_iff₀ (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left hre hc₀.le]
    linarith

/-- **The chart of the ray frame over the inside of the quadrilateral**: open, smooth, injective
and keeping the orientation. -/
private theorem frameChart_spec {R : ℝ → ℝ × ℝ → ℝ × ℝ} (hR : IsPlanePath fanDomain R) :
    let O := {p : ℝ × ℝ × ℝ | |quadAcross g (straightPoint p)| + |quadUp g (straightPoint p)| < 1}
    let φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p =>
      ((R 1 (pagePlace (g + 2) (straightPoint p + 1))).1,
        (R 1 (pagePlace (g + 2) (straightPoint p + 1))).2, p.2.2)
    IsOpen O ∧ (∀ p ∈ O, pagePlace (g + 2) (straightPoint p + 1) ∈ fanDomain) ∧
      ContDiffOn ℝ ∞ φ O ∧ InjOn φ O ∧
      ∀ p ∈ O, 0 < det3 (fderiv ℝ φ p (1, 0, 0)) (fderiv ℝ φ p (0, 1, 0))
        (fderiv ℝ φ p (0, 0, 1)) := by
  intro O φ
  have hO : IsOpen O :=
    isOpen_lt ((continuous_quad g).comp contDiff_straightPoint.continuous) continuous_const
  have hmem : ∀ p ∈ O, pagePlace (g + 2) (straightPoint p + 1) ∈ fanDomain := fun p hp =>
    pagePlace_mem_fanDomain (add_one_mem_openHexagon hp).1
  set s := straightScale (g + 2)
  have hs : 0 < s := straightScale_pos _
  set L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
    ((-s) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      ((4 / 3 * s) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
  have hpl : ∀ p, pagePlace (g + 2) (straightPoint p + 1) =
      L p + (1 / 2, 4 / 3 * (s * (1 - mid (g + 2))) + 1 / 2) := fun p => by
    simp [pagePlace, straightPoint, L, s]
    constructor <;> ring
  have hpd : ∀ p, HasFDerivAt (fun p => pagePlace (g + 2) (straightPoint p + 1)) L p := fun p => by
    rw [funext hpl]
    exact L.hasFDerivAt.add_const _
  have hR1d : ContDiffOn ℝ ∞ (R 1) fanDomain :=
    hR.smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun x hx => ⟨trivial, hx⟩
  have hpc : ContDiff ℝ ∞ fun p => pagePlace (g + 2) (straightPoint p + 1) := by
    rw [funext hpl]
    exact L.contDiff.add contDiff_const
  have hφs : ContDiffOn ℝ ∞ φ O := by
    have h := hR1d.comp hpc.contDiffOn fun p hp => hmem p hp
    exact h.fst.prodMk (h.snd.prodMk contDiffOn_snd.snd)
  have hpi : ∀ p p' : ℝ × ℝ × ℝ, pagePlace (g + 2) (straightPoint p + 1) =
      pagePlace (g + 2) (straightPoint p' + 1) → p.1 = p'.1 ∧ p.2.1 = p'.2.1 := fun p p' e => by
    rw [hpl, hpl, add_left_inj, Prod.ext_iff] at e
    simpa [L, hs.ne', and_comm] using e
  have hφi : InjOn φ O := fun p hp p' hp' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    obtain ⟨e₂, e₃⟩ := Prod.mk.inj e₂
    obtain ⟨h₁, h₂⟩ := hpi p p' (hR.injOn 1 ⟨zero_le_one, le_rfl⟩ (hmem p hp) (hmem p' hp')
      (Prod.ext e₁ e₂))
    exact Prod.ext h₁ (Prod.ext h₂ e₃)
  have hφd : ∀ p ∈ O, 0 < det3 (fderiv ℝ φ p (1, 0, 0)) (fderiv ℝ φ p (0, 1, 0))
      (fderiv ℝ φ p (0, 0, 1)) := fun p hp => by
    set M := fderiv ℝ (R 1) (pagePlace (g + 2) (straightPoint p + 1))
    have hd : HasFDerivAt (fun p => R 1 (pagePlace (g + 2) (straightPoint p + 1))) (M.comp L) p :=
      ((hR1d.contDiffAt (hR.isOpen.mem_nhds (hmem p hp))).differentiableAt
        (by simp)).hasFDerivAt.comp p (hpd p)
    have hφ' : HasFDerivAt φ _ p := hd.fst.prodMk (hd.snd.prodMk hasFDerivAt_snd.snd)
    rw [hφ'.fderiv]
    have hM := hR.det_pos 1 ⟨zero_le_one, le_rfl⟩ _ (hmem p hp)
    rw [RibbonGraphB.det_plane] at hM
    have e₃ : L (0, 0, 1) = 0 := by simp [L]
    have := mul_pos (mul_pos hs hs) hM
    have f₁ : L (1, 0, 0) = (0, 4 / 3 * s) := by simp [L]
    have f₂ : L (0, 1, 0) = (-s, 0) := by simp [L]
    have g₁ : M (0, 4 / 3 * s) = (4 / 3 * s) • M (0, 1) := by
      rw [← map_smul]
      simp
    have g₂ : M (-s, 0) = (-s) • M (1, 0) := by
      rw [← map_smul]
      simp
    simp [det3, f₁, f₂, e₃, g₁, g₂]
    nlinarith
  exact ⟨hO, hmem, hφs, hφi, hφd⟩

/-- **The factor of the contraction**: `δ` over the band `[a, b]` where the excess is at least
`η`, one away from a compact set inside the quadrilateral, and not smaller farther along the
rays. -/
private theorem exists_contractionFactor {η δ a₁ a b b₁ : ℝ} (hη : 0 < η) (hδ1 : δ ≤ 1)
    (ha : a₁ < a) (hb : b < b₁) :
    let O := {p : ℝ × ℝ × ℝ | |quadAcross g (straightPoint p)| + |quadUp g (straightPoint p)| < 1}
    let q : ℝ × ℝ × ℝ → ℝ := fun p =>
      rimProfile g N (straightPoint p) - (2 * √edge * (p.2.2 - 1 / 2)) ^ 2
    let K₀ := {p : ℝ × ℝ × ℝ | straightPoint p ∈ referenceQuad g ∧
      p.2.2 ∈ Icc a₁ b₁ ∧ η / 2 ≤ q p}
    IsCompact K₀ ∧ K₀ ⊆ O ∧ ∃ μ : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ μ ∧ (∀ p ∉ K₀, μ p = 1) ∧
      (∀ p, μ p ∈ Icc δ 1) ∧
      (∀ p : ℝ × ℝ × ℝ, 0 ≤ fderiv ℝ μ p (p.1 - regionMiddle g, p.2.1, 0)) ∧
      ∀ p ∈ O, p.2.2 ∈ Icc a b → η ≤ q p → μ p = δ := by
  classical
  intro O q₀ K₁
  have hO : IsOpen O :=
    isOpen_lt ((continuous_quad g).comp contDiff_straightPoint.continuous) continuous_const
  set m := regionMiddle g
  obtain ⟨χ, hχ, hχ01, hχ1, hχ0⟩ := exists_contDiff_one_nhds_of_subset_interior
    (s := Icc a b) (t := Icc a₁ b₁) isClosed_Icc
    (by rw [interior_Icc]; exact fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  set q : ℝ × ℝ × ℝ → ℝ := fun p =>
    rimProfile g N (straightPoint p) - (2 * √edge * (p.2.2 - 1 / 2)) ^ 2 with hqdef
  have hq : ContDiff ℝ ∞ q := ((contDiff_rimProfile g N).comp contDiff_straightPoint).sub
    ((contDiff_const.mul (contDiff_snd.snd.sub contDiff_const)).pow 2)
  set σ : ℝ × ℝ × ℝ → ℝ := fun p => Real.smoothTransition ((q p - η / 2) / (η / 2))
  set k : ℝ × ℝ × ℝ → ℝ := fun p => χ p.2.2 * σ p
  have hk : ContDiff ℝ ∞ k := (hχ.comp contDiff_snd.snd).mul
    (Real.smoothTransition.contDiff.comp ((hq.sub contDiff_const).div_const _))
  have hk01 : ∀ p, k p ∈ Icc (0 : ℝ) 1 := fun p =>
    ⟨mul_nonneg (hχ01 _).1 (Real.smoothTransition.nonneg _),
      mul_le_one₀ (hχ01 _).2 (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩
  set K₀ := {p : ℝ × ℝ × ℝ | straightPoint p ∈ referenceQuad g ∧
    p.2.2 ∈ Icc a₁ b₁ ∧ η / 2 ≤ q p}
  have hK₀ : IsCompact K₀ := by
    have hc := ((isCompact_referenceQuad g).prod (isCompact_Icc (a := a₁)
      (b := b₁))).image (f := fun z : ℂ × ℝ => (z.1.re, z.1.im, z.2)) (by fun_prop)
    refine hc.of_isClosed_subset ?_ fun p hp => ⟨(straightPoint p, p.2.2), ⟨hp.1, hp.2.1⟩, rfl⟩
    exact ((isCompact_referenceQuad g).isClosed.preimage contDiff_straightPoint.continuous).inter
      ((isClosed_Icc.preimage (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => p.2.2)).inter
        (isClosed_le continuous_const hq.continuous))
  have hK₀O : K₀ ⊆ O := fun p hp => inside_of_rimProfile_pos (N := N) hp.1 (by
    have h := hp.2.2
    simp only [hqdef] at h
    nlinarith [sq_nonneg (2 * √edge * (p.2.2 - 1 / 2))])
  set μ : ℝ × ℝ × ℝ → ℝ := fun p => if p ∈ O then 1 - (1 - δ) * k p else 1
  have hμout : ∀ p ∉ K₀, μ p = 1 := fun p hp => by
    simp only [μ]
    split
    · next hpO =>
      suffices k p = 0 by rw [this]; ring
      by_cases h : p.2.2 ∈ Icc a₁ b₁
      · have hlt : q p < η / 2 := not_le.1 fun h' => hp ⟨(show _ < (1 : ℝ) from hpO).le, h, h'⟩
        simp only [k, σ, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.2 hlt.le) (show (0 : ℝ) ≤ η / 2 by linarith)), mul_zero]
      · simp only [k, hχ0 _ h, zero_mul]
    · rfl
  have hμO : ∀ p ∈ O, μ =ᶠ[𝓝 p] fun p => 1 - (1 - δ) * k p := fun p hp => by
    filter_upwards [hO.mem_nhds hp] with x hx
    simp only [μ, if_pos hx]
  have hμnot : ∀ p ∉ O, μ =ᶠ[𝓝 p] fun _ => 1 := fun p hp =>
    eventually_of_mem (hK₀.isClosed.isOpen_compl.mem_nhds fun h => hp (hK₀O h)) hμout
  have hμ : ContDiff ℝ ∞ μ := contDiff_iff_contDiffAt.2 fun p => by
    by_cases hp : p ∈ O
    · exact (contDiff_const.sub (contDiff_const.mul hk)).contDiffAt.congr_of_eventuallyEq
        (hμO p hp)
    · exact contDiffAt_const.congr_of_eventuallyEq (hμnot p hp)
  have hμI : ∀ p, μ p ∈ Icc δ 1 := fun p => by
    simp only [μ]
    obtain ⟨h₁, h₂⟩ := hk01 p
    split
    · constructor <;> nlinarith
    · exact ⟨hδ1, le_rfl⟩
  have hray : ∀ p : ℝ × ℝ × ℝ, 0 ≤ fderiv ℝ μ p (p.1 - m, p.2.1, 0) := fun p => by
    by_cases hp : p ∈ O
    · set v : ℝ × ℝ × ℝ := (p.1 - m, p.2.1, 0)
      have hline : HasDerivAt (fun r : ℝ => p + r • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
      have hzd : HasDerivAt (fun r : ℝ => straightPoint (p + r • v))
          (straightPoint p - (m : ℂ)) 0 := by
        rw [show straightPoint p - (m : ℂ) = straightPoint v from
            Complex.ext (by simp [straightPoint, v]) (by simp [straightPoint, v]),
          show (fun r : ℝ => straightPoint (p + r • v)) = fun r : ℝ =>
            straightPoint p + r • straightPoint v from funext fun r =>
              Complex.ext (by simp [straightPoint]) (by simp [straightPoint])]
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (straightPoint v)).const_add
          (straightPoint p)
      have hq' : HasDerivAt (fun r : ℝ => q (p + r • v))
          (fderiv ℝ (rimProfile g N) (straightPoint p) (straightPoint p - (m : ℂ))) 0 := by
        refine ((HasFDerivAt.comp_hasDerivAt_of_eq (l := rimProfile g N) 0
          ((contDiff_rimProfile g N).differentiable (by simp) (straightPoint p)).hasFDerivAt hzd
          (by simp)).sub_const ((2 * √edge * (p.2.2 - 1 / 2)) ^ 2)).congr_of_eventuallyEq
            (Eventually.of_forall fun r => ?_)
        simp [q, v]
      have hS := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
        ((q p - η / 2) / (η / 2))).hasDerivAt
      have hall := ((((hS.comp_of_eq (0 : ℝ) ((hq'.sub_const (η / 2)).div_const (η / 2))
        (by simp)).const_mul (χ p.2.2)).const_mul (1 - δ)).const_sub 1)
      have hμr : HasDerivAt (fun r : ℝ => μ (p + r • v)) (fderiv ℝ μ p v) 0 :=
        HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hμ.differentiable (by simp) p).hasFDerivAt
          hline (by simp)
      have ht : Tendsto (fun r : ℝ => p + r • v) (𝓝 0) (𝓝 p) := by
        simpa using hline.continuousAt.tendsto
      have hev : (fun r : ℝ => μ (p + r • v)) =ᶠ[𝓝 0]
          fun r => 1 - (1 - δ) * k (p + r • v) := ht.eventually (hμO p hp)
      rw [(hμr.congr_of_eventuallyEq hev.symm).unique
        (hall.congr_of_eventuallyEq (Eventually.of_forall fun r => by simp [k, σ, v]))]
      refine neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (by linarith)
        (mul_nonpos_of_nonneg_of_nonpos (hχ01 _).1 (mul_nonpos_of_nonneg_of_nonpos
          Real.smoothTransition.monotone.deriv_nonneg
          (div_nonpos_of_nonpos_of_nonneg ?_ (by linarith)))))
      exact fderiv_rimProfile_ray_nonpos (N := N) hp
    · rw [(hμnot p hp).fderiv_eq]
      simp
  refine ⟨hK₀, hK₀O, μ, hμ, hμout, hμI, hray, fun p hp hT hge => ?_⟩
  have hσ : σ p = 1 := Real.smoothTransition.one_of_one_le
    ((one_le_div₀ (by linarith)).2 (by linarith))
  simp only [μ, if_pos hp, k, hσ, hχ1.self_of_nhdsSet _ hT]
  ring

/-- **The contraction of the core in the ray frame**, supported over the band `(a', b')`. -/
theorem exists_bandContraction {R : ℝ → ℝ × ℝ → ℝ × ℝ} (hR : IsPlanePath fanDomain R)
    (hR1 : ∀ z ∈ openHexagon (g + 2), R 1 (pagePlace (g + 2) z) =
      ((pagePlace (g + 2) z).1, fanHeight (g + 2) (fanRay (g + 2) z)))
    {η a' a b b' : ℝ} (hη : 0 < η) (ha0 : 0 < a') (ha : a' < a) (hb : b < b') (hb1 : b' < 1) :
    ∃ (G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (K : Set (ℝ × ℝ × ℝ)),
      ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2) ∧ IsCompact K ∧ K ⊆ openCube ∧
      (∀ x, G 0 x = x) ∧ (∀ t, ∀ x ∉ K, G t x = x) ∧ (∀ t, Injective (G t)) ∧
      (∀ t x, 0 < det3 (fderiv ℝ (G t) x (1, 0, 0)) (fderiv ℝ (G t) x (0, 1, 0))
        (fderiv ℝ (G t) x (0, 0, 1))) ∧
      (∀ t x, (G t x).2.2 = x.2.2) ∧
      (∀ y : ℝ × ℝ × ℝ, y.2.2 ∉ Ioo a' b' → G 1 =ᶠ[𝓝 y] id) ∧
      (∀ y, HasExcess (R 1) g N y (· < η / 2) → G 1 =ᶠ[𝓝 y] id) ∧
      ∀ y, HasExcess (R 1) g N y (η ≤ ·) →
        |(G 1 y).2.1 - 1 / 2| < |y.2.1 - 1 / 2| + straightScale (g + 2) / 15 ∧
          (y.2.2 ∈ Icc a b → |(G 1 y).2.1 - 1 / 2| < straightScale (g + 2) / 15) := by
  classical
  set m := regionMiddle g
  set δ : ℝ := 1 / (100 * ((g : ℝ) + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδdef, div_le_one (by positivity)]
    linarith [(g.cast_nonneg : (0 : ℝ) ≤ g)]
  set O := {p : ℝ × ℝ × ℝ | |quadAcross g (straightPoint p)| + |quadUp g (straightPoint p)| < 1}
  set φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p =>
    ((R 1 (pagePlace (g + 2) (straightPoint p + 1))).1,
      (R 1 (pagePlace (g + 2) (straightPoint p + 1))).2, p.2.2) with hφdef
  obtain ⟨hO, hmem, hφs, hφi, hφd⟩ := frameChart_spec (g := g) hR
  set s := straightScale (g + 2)
  have hs : 0 < s := straightScale_pos _
  -- the factor
  set q : ℝ × ℝ × ℝ → ℝ := fun p =>
    rimProfile g N (straightPoint p) - (2 * √edge * (p.2.2 - 1 / 2)) ^ 2
  set K₀ := {p : ℝ × ℝ × ℝ | straightPoint p ∈ referenceQuad g ∧
    p.2.2 ∈ Icc ((a' + a) / 2) ((b + b') / 2) ∧ η / 2 ≤ q p}
  obtain ⟨hK₀, hK₀O, μ, hμ, hμout, hμI, hray, hμδ⟩ :=
    exists_contractionFactor (g := g) (N := N) hη hδ1 (a := a) (b := b)
      (show (a' + a) / 2 < a by linarith) (show b < (b + b') / 2 by linarith)
  obtain ⟨H, hH, hH0, hHid, hHinj, hHdet, hHh, hH1⟩ := exists_radialMotion m hμ hμout
    (fun p => hδ.trans_le (hμI p).1) fun p => by linarith [hray p, (hμI p).1]
  obtain ⟨G, hG, hGK, hG0, hGid, hGinj, hGdet, hGφ⟩ :=
    exists_conjMotion hO hφs hφi hφd hH hK₀ hK₀O hH0 hHid hHinj hHdet
  have hband : ∀ y ∈ φ '' K₀, y.2.2 ∈ Ioo a' b' := by
    rintro _ ⟨p, hp, rfl⟩
    show p.2.2 ∈ Ioo a' b'
    exact ⟨by linarith [hp.2.1.1], by linarith [hp.2.1.2]⟩
  have hcube : φ '' K₀ ⊆ openCube := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨hR.mem 1 ⟨zero_le_one, le_rfl⟩ _ (hmem p (hK₀O hp)),
      show 0 < p.2.2 by linarith [hp.2.1.1], show p.2.2 < 1 by linarith [hp.2.1.2]⟩
  have hrest : ∀ y ∉ φ '' K₀, G 1 =ᶠ[𝓝 y] id := fun y hy =>
    eventually_of_mem (hGK.isClosed.isOpen_compl.mem_nhds hy) fun x hx => hGid 1 x hx
  have hat : ∀ y P, HasExcess (R 1) g N y P → ∃ p ∈ O, φ p = y ∧ P (q p) := by
    rintro y P ⟨w, hw, e, hP⟩
    refine ⟨(w.re, w.im, y.2.2), hw, ?_, hP⟩
    exact Prod.ext (congrArg Prod.fst e).symm (Prod.ext (congrArg Prod.snd e).symm rfl)
  have hGh : ∀ t y, (G t y).2.2 = y.2.2 := fun t y => by
    by_cases hy : y ∈ φ '' K₀
    · obtain ⟨p, hp, rfl⟩ := hy
      rw [hGφ t p (hK₀O hp)]
      exact hHh t p
    · rw [hGid t y hy]
  refine ⟨G, _, hG, hGK, hcube, hG0, hGid, hGinj, hGdet, hGh,
    fun y hy => hrest y fun h => hy (hband y h), fun y hy => hrest y ?_, fun y hy => ?_⟩
  · obtain ⟨p, hp, rfl, hlt⟩ := hat y _ hy
    rintro ⟨p', hp', e⟩
    rw [hφi (hK₀O hp') hp e] at hp'
    linarith [hp'.2.2]
  · obtain ⟨p, hp, rfl, hge⟩ := hat y _ hy
    have hp' : |quadAcross g (straightPoint p)| + |quadUp g (straightPoint p)| < 1 := hp
    obtain ⟨hs₁, hs₂⟩ :=
      abs_fanRay_scaled_lt hp' (hδ.trans_le (hμI p).1) (hμI p).2
    have hin : H 1 p ∈ O := by
      by_contra h
      exact h ((hHinj 1 (hHid 1 _ fun h' => h (hK₀O h'))).symm ▸ hp)
    have hu : ∀ z ∈ O, (φ z).2.1 - 1 / 2 =
        4 / 3 * (s * (fanRay (g + 2) (straightPoint z + 1) - mid (g + 2))) := fun z hz => by
      simp only [hφdef, hR1 _ (add_one_mem_openHexagon hz).1, fanHeight, s]
      ring
    have habs : ∀ r : ℝ, |4 / 3 * (s * r)| = 4 / 3 * (s * |r|) := fun r => by
      rw [abs_mul, abs_mul, abs_of_pos hs, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
    have ez : straightPoint (H 1 p) = ⟨m + μ p * ((straightPoint p).re - m),
        μ p * (straightPoint p).im⟩ := by
      rw [hH1 p]
      rfl
    rw [hGφ 1 p hp, hu _ hin, hu p hp, habs, habs, ez]
    refine ⟨by nlinarith [mul_pos hs (sub_pos.2 hs₁)], fun hT => ?_⟩
    nlinarith [mul_pos hs (sub_pos.2 (hs₂ (hμδ p hp hT hge).le))]

end FurtherProofs.Orbifold

end
