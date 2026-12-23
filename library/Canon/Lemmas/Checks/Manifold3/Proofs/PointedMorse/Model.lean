/-
A gradient-like pair on space with two minima and one saddle, radial far out.
-/
import Canon.Lemmas.Checks.Manifold3.Proofs.PointedMorse.Wells
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Sublevel.LowSystem

/-!
# A minimum split along a plane

On space the square of the distance from the origin, with the radial field, is changed in a ball to
a function with two minima and one saddle between them.  The orbits that come from the saddle fill
a plane, on which the field stays radial.

## Main result

* `Checks.MorseDiagrams.exists_splitMinimum`: the function and the field.
-/

noncomputable section

open Set Real Canon
open scoped Manifold ContDiff Topology

namespace Checks.MorseDiagrams

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Where a function and a field have the normal forms of one index in affine coordinates, these are
a Morse chart in which the field is linear. -/
private theorem exists_affine_morseChart {F : E3 → ℝ} {Y : E3 → E3} {q : E3} {i : ℕ}
    (L : E3 ≃L[ℝ] E3) {U : Set E3} (hU : IsOpen U) (hq : q ∈ U)
    (h1 : ∀ x ∈ U, F x = F q + ∑ l, morseSign i l * L (x - q) l ^ 2)
    (h2 : ∀ x ∈ U, ∀ l, L (Y x) l = morseSign i l * L (x - q) l) :
    ∃ χ : OpenPartialHomeomorph E3 E3, χ.source = U ∧ (∀ x, χ x = L (x - q)) ∧
      IsMorseChart F q i χ ∧ ∀ x ∈ χ.source, ∀ l,
        differential (𝓡 3) (𝓡 3) χ x (Y x) l = morseSign i l * χ x l := by
  set χ := (OpenPartialHomeomorph.ofSet U hU).transHomeomorph
    ((Homeomorph.subRight q).trans L.toHomeomorph) with hχ
  have hχs : χ.source = U := by simp [hχ]
  have hχa : ∀ x, χ x = L (x - q) := fun x => rfl
  have haff : ContMDiff (𝓡 3) (𝓡 3) ∞ fun x : E3 => L (x - q) :=
    (L.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff
  have haff' : ContMDiff (𝓡 3) (𝓡 3) ∞ fun x : E3 => L.symm x + q :=
    (L.symm.contDiff.add contDiff_const).contMDiff
  refine ⟨χ, hχs, hχa, ⟨χ.mem_maximalAtlas_of_contMDiffOn haff.contMDiffOn haff'.contMDiffOn,
    hχs ▸ hq, by rw [hχa, sub_self, map_zero], fun x hx => ?_⟩, fun x hx l => ?_⟩
  · rw [h1 x (hχs ▸ hx)]
    rfl
  · have hd : differential (𝓡 3) (𝓡 3) χ x = (L : E3 →L[ℝ] E3) :=
      (hasMFDerivAt_iff_hasFDerivAt.2
        (L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const q))).mfderiv
    rw [hd]
    exact h2 x (hχs ▸ hx) l

/-- A bump on the half-line, one near zero, whose slope times `B` is below one. -/
private theorem exists_flat_bump (B : ℝ) : ∃ (b : ℝ → ℝ) (L : ℝ), 0 < L ∧ ContDiff ℝ ∞ b ∧
    (∀ s ≤ L, b s = 1) ∧ (∀ s, 2 * L ≤ s → b s = 0) ∧
      ∀ s (c : ℝ), |c| ≤ B → |c * deriv b s| < 1 := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_deriv_smoothTransition
  set L := |B| * C + 1
  have hL : 0 < L := by positivity
  have hb : ContDiff ℝ ∞ fun s => smoothTransition (2 - s / L) :=
    smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const _))
  refine ⟨_, L, hL, hb, fun s hs => smoothTransition.one_of_one_le ?_,
    fun s hs => smoothTransition.zero_of_nonpos ?_, fun s c hc => ?_⟩
  · linarith [(div_le_one hL).2 hs]
  · linarith [(le_div_iff₀ hL).2 hs]
  · have hd : HasDerivAt (fun s => smoothTransition (2 - s / L))
        (deriv smoothTransition (2 - s / L) * -(1 / L)) s :=
      ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt.comp s
        (((hasDerivAt_id s).div_const L).const_sub 2)
    rw [hd.deriv, abs_mul, abs_mul, abs_neg, abs_of_pos (one_div_pos.2 hL), ← mul_assoc,
      mul_one_div, div_lt_one hL]
    calc |c| * |deriv smoothTransition (2 - s / L)| ≤ |B| * C :=
          mul_le_mul (hc.trans (le_abs_self B)) (hC _) (abs_nonneg _) (abs_nonneg _)
      _ < L := lt_add_one _

/-- **A minimum split along a plane**: a function and a gradient-like field on space, the square of
the length and the radial field outside a ball, with two minima and a saddle at the origin, from
which the plane `y 2 = 0` comes, with the radial field on it. -/
theorem exists_splitMinimum : ∃ (F : E3 → ℝ) (Y : E3 → E3) (R : ℝ), 0 < R ∧ ContDiff ℝ ∞ F ∧
    IsGradientLike F Y ∧ (∀ y, R ≤ ‖y‖ → F y = ‖y‖ ^ 2 ∧ Y y = y) ∧ (∀ y, y 2 = 0 → Y y = y) ∧
    (∀ y, IsCriticalPoint (𝓡 3) F y →
      y = 0 ∨ y = EuclideanSpace.single 2 2 ∨ y = EuclideanSpace.single 2 (-2)) ∧
    (∀ z : ℝ, z = 2 ∨ z = -2 → ∃ χ, IsMorseChart F (EuclideanSpace.single 2 z) 0 χ ∧
      IsLinearChart Y (EuclideanSpace.single 2 z) 0 χ) ∧
    ∃ χ, IsMorseChart F 0 1 χ ∧ IsLinearChart Y 0 1 χ ∧ ∀ y, χ y 0 = y 2 := by
  obtain ⟨d, p, hd, hp, hdd, hfar, hzero, h0, h2, h2'⟩ := exists_wells
  have hsupp : HasCompactSupport d := .of_support_subset_isCompact
    (isCompact_Icc (a := -4) (b := 4)) fun t ht => abs_le.1 (not_lt.1 fun h => ht (hfar t h.le).1)
  obtain ⟨B, hB⟩ := hsupp.exists_bound_of_continuous hd.continuous
  obtain ⟨b, L, hL, hb, hb1, hb0, hbB⟩ := exists_flat_bump B
  set s : E3 → ℝ := fun y => y 0 ^ 2 + y 1 ^ 2 with hs
  set F : E3 → ℝ := fun y => s y + y 2 ^ 2 + b (s y) * d (y 2) with hF
  set Y : E3 → E3 := fun y => y - (2 * b (s y) * p (y 2)) • EuclideanSpace.single 2 1 with hY
  have hsc : ContDiff ℝ ∞ s := by
    simp only [hs]
    fun_prop
  have hFc : ContDiff ℝ ∞ F := by
    have h1 := hb.comp hsc
    have h2 : ContDiff ℝ ∞ fun y : E3 => d (y 2) := hd.comp (by fun_prop)
    simp only [hF]
    fun_prop
  have hYc : ContDiff ℝ ∞ Y := by
    have h1 := hb.comp hsc
    have h2 : ContDiff ℝ ∞ fun y : E3 => p (y 2) := hp.comp (by fun_prop)
    simp only [hY]
    fun_prop
  have hY0 : ∀ y, Y y 0 = y 0 := fun y => by simp [hY]
  have hY1 : ∀ y, Y y 1 = y 1 := fun y => by simp [hY]
  have hY2 : ∀ y, Y y 2 = y 2 - 2 * b (s y) * p (y 2) := fun y => by simp [hY]
  -- the derivative
  let c : Fin 3 → E3 →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  have hc : ∀ i (y : E3), HasFDerivAt (fun y : E3 => y i) (c i) y := fun i y => (c i).hasFDerivAt
  have hder : ∀ y, HasFDerivAt F ((1 + deriv b (s y) * d (y 2)) •
      ((2 * y 0) • c 0 + (2 * y 1) • c 1) + (2 * (y 2 - 2 * b (s y) * p (y 2))) • c 2) y := by
    intro y
    have h1 : HasFDerivAt s ((2 * y 0) • c 0 + (2 * y 1) • c 1) y := by
      refine (((hc 0 y).pow 2).add ((hc 1 y).pow 2)).congr_fderiv ?_
      ext v
      simp
    have h2 := ((hb.differentiable (by simp) (s y)).hasDerivAt.comp_hasFDerivAt y h1).mul
      ((hdd (y 2)).comp_hasFDerivAt y (hc 2 y))
    refine ((h1.add ((hc 2 y).pow 2)).add h2).congr_fderiv ?_
    ext v
    simp
    ring
  have hdY : ∀ y, fderiv ℝ F y (Y y) = 2 * ((1 + deriv b (s y) * d (y 2)) * s y) +
      2 * (y 2 - 2 * b (s y) * p (y 2)) ^ 2 := fun y => by
    rw [(hder y).fderiv]
    simp [c, hY0, hY1, hY2, hs]
    ring
  have hpos : ∀ y, 0 < 1 + deriv b (s y) * d (y 2) := fun y => by
    have := (abs_lt.1 (hbB (s y) (d (y 2)) (hB _))).1
    rw [mul_comm] at this
    linarith
  have hs0 : ∀ y, 0 ≤ s y := fun y => by positivity
  have hcrit : ∀ y, fderiv ℝ F y (Y y) ≤ 0 → s y = 0 ∧ y 2 = 2 * p (y 2) := fun y hy => by
    rw [hdY] at hy
    have h1 : s y = 0 := by
      by_contra h
      have := mul_pos (hpos y) ((hs0 y).lt_of_ne' h)
      nlinarith [sq_nonneg (y 2 - 2 * b (s y) * p (y 2))]
    rw [h1, hb1 0 hL.le, mul_zero, mul_zero, zero_add, mul_one] at hy
    exact ⟨h1, sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (by
      nlinarith [sq_nonneg (y 2 - 2 * p (y 2))]))⟩
  have hcrit' : ∀ y, s y = 0 → y 2 = 2 * p (y 2) → fderiv ℝ F y = 0 := fun y h1 h2 => by
    have h3 : y 0 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), h1]
    have h4 : y 1 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), h1]
    rw [(hder y).fderiv, h1, hb1 0 hL.le, h3, h4, mul_one, ← h2]
    simp
  have hpt : ∀ y, s y = 0 → y 2 = 2 * p (y 2) →
      y = 0 ∨ y = EuclideanSpace.single 2 2 ∨ y = EuclideanSpace.single 2 (-2) := fun y h1 h2 => by
    have h3 : y 0 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), h1]
    have h4 : y 1 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), h1]
    rcases hzero (y 2) h2 with h | h | h
    · left; ext l; fin_cases l <;> simp [h, h3, h4]
    · right; left; ext l; fin_cases l <;> simp [h, h3, h4]
    · right; right; ext l; fin_cases l <;> simp [h, h3, h4]
  -- the normal forms
  have hopen : ∀ c r : ℝ, IsOpen {y : E3 | s y < L ∧ |y 2 - c| < r} := fun c r =>
    (isOpen_lt hsc.continuous continuous_const).inter
      (isOpen_lt (show Continuous fun y : E3 => |y 2 - c| by fun_prop) continuous_const)
  have hmin : ∀ z : ℝ, z = 2 ∨ z = -2 → ∃ χ, IsMorseChart F (EuclideanSpace.single 2 z) 0 χ ∧
      ∀ x ∈ χ.source, ∀ l, differential (𝓡 3) (𝓡 3) χ x (Y x) l = morseSign 0 l * χ x l := by
    intro z hz
    have key : ∀ x, |x - z| < 1 → 2 * p x = z ∧ d x = d z - 2 * z * (x - z) := fun x hx => by
      rcases hz with rfl | rfl
      · obtain ⟨e1, e2⟩ := h2 x hx.le
        exact ⟨by rw [e1, mul_one], by rw [e2]; ring⟩
      · obtain ⟨e1, e2⟩ := h2' x (by rw [← sub_neg_eq_add]; exact hx.le)
        exact ⟨by rw [e1]; ring, by rw [e2]; ring⟩
    refine (exists_affine_morseChart (i := 0) (ContinuousLinearEquiv.refl ℝ E3) (hopen z 1)
      ⟨by simpa [hs] using hL, by simp⟩ (fun x hx => ?_) fun x hx l => ?_).imp fun χ h => h.2.2
    · have e := (key (x 2) hx.2).2
      simp only [hF, hb1 _ hx.1.le, e]
      simp [hs, hb1 0 hL.le, Fin.sum_univ_three, morseSign]
      rcases hz with rfl | rfl <;> ring
    · have e := (key (x 2) hx.2).1
      have e' : Y x = x - (2 * p (x 2)) • EuclideanSpace.single 2 1 := by
        simp only [hY, hb1 _ hx.1.le, mul_one]
      rw [e', e]
      fin_cases l <;> simp [morseSign]
  let rot : E3 ≃L[ℝ] E3 :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finRotate 3)).toContinuousLinearEquiv
  have hrot : ∀ y : E3, rot y 0 = y 2 ∧ rot y 1 = y 0 ∧ rot y 2 = y 1 := fun y => ⟨rfl, rfl, rfl⟩
  obtain ⟨χ, hχs, hχa, hχ, hχ'⟩ := exists_affine_morseChart (F := F) (Y := Y) (i := 1) rot
    (hopen 0 (1 / 2)) (q := 0) ⟨by simpa [hs] using hL, by simp⟩ (fun x hx => by
      have e := (h0 (x 2) (by simpa using hx.2.le)).2
      simp only [hF, hb1 _ hx.1.le, e, sub_zero, Fin.sum_univ_three, hrot]
      simp [hs, hb1 0 hL.le, morseSign]
      ring) fun x hx l => by
      have e := (h0 (x 2) (by simpa using hx.2.le)).1
      have e' : Y x = x - (2 * x 2) • EuclideanSpace.single 2 1 := by
        simp only [hY, hb1 _ hx.1.le, mul_one, e]
      rw [e', sub_zero]
      fin_cases l <;> simp [morseSign, hrot]
      ring
  have hcr : ∀ y, IsCriticalPoint (𝓡 3) F y ↔ fderiv ℝ F y = 0 := fun y => by
    rw [IsCriticalPoint, mfderiv_eq_fderiv]
    exact and_iff_right (hder y).differentiableAt.mdifferentiableAt
  have hcr' : ∀ y, IsCriticalPoint (𝓡 3) F y → s y = 0 ∧ y 2 = 2 * p (y 2) := fun y hy =>
    hcrit y (by rw [(hcr y).1 hy]; rfl)
  refine ⟨F, Y, 2 * L + 16, by positivity, hFc, ⟨contMDiff_vectorSpace_iff_contDiff.2 hYc,
    fun y hy => ?_, fun y hy => ?_⟩, fun y hy => ?_, fun y hy => ?_,
    fun y hy => hpt y (hcr' y hy).1 (hcr' y hy).2,
    fun z hz => (hmin z hz).imp fun _ h => ⟨h.1, h.1.1, h.1.2.1, h.1.2.2.1, h.2⟩,
    χ, hχ, ⟨hχ.1, hχ.2.1, hχ.2.2.1, hχ'⟩, fun y => ?_⟩
  · rw [show differential (𝓡 3) 𝓘(ℝ, ℝ) F y = fderiv ℝ F y from mfderiv_eq_fderiv]
    by_contra h
    obtain ⟨h1, h2⟩ := hcrit y (not_lt.1 h)
    exact hy ((hcr y).2 (hcrit' y h1 h2))
  · rcases hpt y (hcr' y hy).1 (hcr' y hy).2 with rfl | rfl | rfl
    · exact ⟨1, χ, hχ, hχ'⟩
    · exact ⟨0, hmin 2 (.inl rfl)⟩
    · exact ⟨0, hmin (-2) (.inr rfl)⟩
  · have hn : ‖y‖ ^ 2 = s y + y 2 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    have hz : b (s y) * d (y 2) = 0 ∧ 2 * b (s y) * p (y 2) = 0 := by
      rcases le_or_gt 4 |y 2| with h | h
      · rw [(hfar _ h).1, (hfar _ h).2, mul_zero, mul_zero]
        exact ⟨rfl, rfl⟩
      · have h1 : y 2 ^ 2 < 16 := by
          rw [← sq_abs]
          nlinarith [abs_nonneg (y 2)]
        rw [hb0 (s y) (by nlinarith), zero_mul, mul_zero, zero_mul]
        exact ⟨rfl, rfl⟩
    exact ⟨by simp only [hF, hz.1, hn, add_zero], by simp only [hY, hz.2, zero_smul, sub_zero]⟩
  · simp only [hY, hy, (h0 0 (by norm_num)).1, mul_zero, zero_smul, sub_zero]
  · rw [hχa, sub_zero]
    exact (hrot y).1

end Checks.MorseDiagrams
