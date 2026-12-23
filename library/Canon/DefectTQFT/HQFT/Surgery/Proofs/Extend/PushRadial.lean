/-
Points near some drawn strands moved away from them by an isotopy of space.
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.DrawnStrands
import Canon.Lemmas.Analysis.FibrewiseInverse
import Canon.Lemmas.Manifold.SupportedFamily
import Canon.Lemmas.RibbonGraph.LineSqueeze
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Radial stretches about drawn strands

Let some slots of a braid word be closed under the permutation of the word.  A change of the
distance from their strands that fixes all small distances and all distances from `1/2` on gives,
page by page, a family of diffeomorphisms of space.  So an isotopy supported in the punctured
tubes of radius `1/2` about these strands moves every point at distance at least `δ` from them to
a distance of at least `2/5`.

## Main results

* `ShortProofs.SurgeryHQFT.exists_strandStretch`: the isotopy.
-/

open Set Filter Function Braid Braid.ClosedBraid
open FieldTheoryResults.SurgeryHQFT
open scoped ContDiff Topology

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {n : ℕ} (w : List (Fin (n - 1) × Bool)) (A : Finset (Fin n))

/-- The union of the punctured tubes of radius `1 / 2` about the strands of the slots. -/
def strandTubes : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | ∃ (p : ℂ) (θ : ℝ) (k : Fin n), k ∈ A ∧ y = spacePoint n p θ ∧
    0 < ‖p - drawnPoint w k θ‖ ∧ ‖p - drawnPoint w k θ‖ < 1 / 2}

/-- The change `f` of the distance from the strands, on the page of an angle. -/
def pageStretch (f : ℝ → ℝ) (θ : ℝ) (p : ℂ) : ℂ :=
  p + ∑ k ∈ A, (f ‖p - drawnPoint w k θ‖ / ‖p - drawnPoint w k θ‖ - 1) • (p - drawnPoint w k θ)

/-- The place of a point of space on its page. -/
def pageOf (n : ℕ) (y : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ⟨(n : ℝ) - √(y 0 ^ 2 + y 1 ^ 2), -y 2⟩

/-- The angle of a point of space. -/
def angleOf (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Complex.arg ⟨y 0, y 1⟩

/-- The change of the distance from the strands, in space. -/
def spaceStretch (f : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  spacePoint n (pageStretch w A f (angleOf y) (pageOf n y)) (angleOf y)

theorem spacePoint_pageOf (y : EuclideanSpace ℝ (Fin 3)) :
    spacePoint n (pageOf n y) (angleOf y) = y := by
  have hn : ‖(⟨y 0, y 1⟩ : ℂ)‖ = √(y 0 ^ 2 + y 1 ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [sq]
  ext i
  fin_cases i
  · simpa [spacePoint, pagePos, pageOf, angleOf, cyl, hn] using
      Complex.norm_mul_cos_arg (⟨y 0, y 1⟩ : ℂ)
  · simpa [spacePoint, pagePos, pageOf, angleOf, cyl, hn] using
      Complex.norm_mul_sin_arg (⟨y 0, y 1⟩ : ℂ)
  · simp [spacePoint, pagePos, pageOf, cyl]

theorem pageOf_re_le (y : EuclideanSpace ℝ (Fin 3)) : (pageOf n y).re ≤ n := by
  simp [pageOf, Real.sqrt_nonneg]

/-- A point within less than one of a strand is off the axis. -/
theorem re_lt_of_near {p : ℂ} {k : Fin n} {θ : ℝ} (h : ‖p - drawnPoint w k θ‖ < 1) :
    p.re < n := by
  have h1 := (Complex.abs_re_le_norm _).trans_lt h
  rw [Complex.sub_re, abs_lt] at h1
  linarith [(Exact.drawnPoint_re_mem w k θ).2]

/-- The distance changed as `f` says moves a point near a strand along the segment from it. -/
theorem pageStretch_of_near {f : ℝ → ℝ} {b : ℝ} (hf : ∀ r, b ≤ r → f r = r) (hb : 0 < b)
    (hb' : b ≤ 1 / 2) {θ : ℝ} {p : ℂ} {k : Fin n} (hk : k ∈ A)
    (h : ‖p - drawnPoint w k θ‖ ≤ 1 / 2) :
    pageStretch w A f θ p = drawnPoint w k θ +
      (f ‖p - drawnPoint w k θ‖ / ‖p - drawnPoint w k θ‖) • (p - drawnPoint w k θ) := by
  rw [pageStretch, Finset.sum_eq_single k]
  · module
  · intro l _ hl
    have h1 := Exact.one_le_norm_drawnPoint_sub w hl θ
    have h2 : (1 : ℝ) ≤ ‖p - drawnPoint w l θ‖ + ‖p - drawnPoint w k θ‖ :=
      h1.trans ((norm_sub_le_norm_sub_add_norm_sub _ p _).trans (by rw [norm_sub_rev _ p]))
    rw [hf _ (by linarith), div_self (by linarith), sub_self, zero_smul]
  · exact fun h => absurd hk h

/-- Points at the distance `b` or more from all strands stay. -/
theorem pageStretch_of_far {f : ℝ → ℝ} {b : ℝ} (hf : ∀ r, b ≤ r → f r = r) (hb : 0 < b)
    {θ : ℝ} {p : ℂ} (h : ∀ k ∈ A, b ≤ ‖p - drawnPoint w k θ‖) :
    pageStretch w A f θ p = p := by
  rw [pageStretch, Finset.sum_eq_zero fun k hk => ?_, add_zero]
  rw [hf _ (h k hk), div_self (by linarith [h k hk]), sub_self, zero_smul]

variable {A} (hA : ∀ (j : ℤ) k, (strandPerm w ^ j) k ∈ A ↔ k ∈ A)

include hA in
/-- The stretch on the pages repeats after a turn. -/
theorem pageStretch_add_int_mul (f : ℝ → ℝ) (θ : ℝ) (p : ℂ) (j : ℤ) :
    pageStretch w A f (θ + j * (2 * Real.pi)) p = pageStretch w A f θ p := by
  simp only [pageStretch, Exact.drawnPoint_add_int_mul]
  congr 1
  exact Finset.sum_equiv (strandPerm w ^ j) (fun k => (hA j k).symm) fun k _ => rfl

include hA in
/-- The stretch in space, over a point of a page. -/
theorem spaceStretch_spacePoint (f : ℝ → ℝ) {p : ℂ} (hp : p.re < n) (θ : ℝ) :
    spaceStretch w A f (spacePoint n p θ) = spacePoint n (pageStretch w A f θ p) θ := by
  obtain ⟨e, j, hj⟩ := eq_of_spacePoint_eq (pageOf_re_le _) hp
    (spacePoint_pageOf (spacePoint n p θ))
  rw [spaceStretch, e, hj, pageStretch_add_int_mul w hA, spacePoint_add_int_mul]

variable {a b : ℝ}

/-- A distance profile: a change of distances that fixes those outside an interval inside the
positive reals below `1 / 2`. -/
def IsProfile (a b : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ (uncurry f) ∧ ∀ t r, r ≤ a ∨ b ≤ r → f t r = r

/-- The terms of a stretch are smooth. -/
theorem contDiff_stretchTerm {f : ℝ → ℝ → ℝ} (hf : IsProfile a b f) (ha : 0 < a) :
    ContDiff ℝ ∞ fun x : ℝ × ℂ => (f x.1 ‖x.2‖ / ‖x.2‖ - 1) • x.2 := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨t, o⟩
  rcases eq_or_ne o 0 with rfl | ho
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.norm.continuousAt.eventually_mem
      (Iio_mem_nhds (show ‖(t, (0 : ℂ)).2‖ < a by simpa using ha))] with x hx
    rcases eq_or_ne x.2 0 with h | h
    · rw [h, smul_zero]
    · rw [hf.2 _ _ (Or.inl (le_of_lt hx)), div_self (norm_ne_zero_iff.2 h), sub_self, zero_smul]
  · have hn : ContDiffAt ℝ ∞ (fun x : ℝ × ℂ => ‖x.2‖) (t, o) := contDiffAt_snd.norm ℝ ho
    exact (((hf.1.contDiffAt.comp (t, o) (contDiffAt_fst.prodMk hn)).div hn
      (norm_ne_zero_iff.2 ho)).sub contDiffAt_const).smul contDiffAt_snd

/-- The stretch on the pages is smooth. -/
theorem contDiff_pageStretch {f : ℝ → ℝ → ℝ} (hf : IsProfile a b f) (ha : 0 < a) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ × ℂ => pageStretch w A (f x.1) x.2.1 x.2.2 :=
  (contDiff_snd.comp contDiff_snd).add (ContDiff.sum fun k _ =>
    (contDiff_stretchTerm hf ha).comp (contDiff_fst.prodMk ((contDiff_snd.comp contDiff_snd).sub
      ((Exact.contDiff_drawnPoint w k).comp (contDiff_fst.comp contDiff_snd)))))

include hA in
/-- The stretch in space is smooth. -/
theorem contDiff_spaceStretch {f : ℝ → ℝ → ℝ} (hf : IsProfile a b f) (ha : 0 < a) (hb : 0 < b)
    (hb' : b < 1 / 2) :
    ContDiff ℝ ∞ (uncurry fun t => spaceStretch w A (f t)) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨t, y⟩
  have hρ : Continuous fun z : EuclideanSpace ℝ (Fin 3) => √(z 0 ^ 2 + z 1 ^ 2) := by fun_prop
  by_cases hy : √(y 0 ^ 2 + y 1 ^ 2) < 1 / 2
  · refine contDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [(hρ.comp continuous_snd).continuousAt.eventually_mem
      (x := (t, y)) (Iio_mem_nhds (show √(y 0 ^ 2 + y 1 ^ 2) < 1 / 2 from hy))] with x hx
    show spaceStretch w A (f x.1) x.2 = x.2
    rw [spaceStretch, pageStretch_of_far w A (fun r hr => hf.2 _ r (Or.inr hr)) hb,
      spacePoint_pageOf]
    intro k _
    have h1 := Complex.abs_re_le_norm (pageOf n x.2 - drawnPoint w k (angleOf x.2))
    rw [Complex.sub_re] at h1
    have h2 := le_abs_self ((pageOf n x.2).re - (drawnPoint w k (angleOf x.2)).re)
    have h3 : (pageOf n x.2).re = n - √(x.2 0 ^ 2 + x.2 1 ^ 2) := rfl
    have hx' : √(x.2 0 ^ 2 + x.2 1 ^ 2) < 1 / 2 := hx
    linarith [(Exact.drawnPoint_re_mem w k (angleOf x.2)).2]
  · push Not at hy
    have hsq : y 0 ^ 2 + y 1 ^ 2 ≠ 0 := fun e => by rw [e, Real.sqrt_zero] at hy; linarith
    set θ₀ := angleOf y
    let u : EuclideanSpace ℝ (Fin 3) → ℂ := fun z =>
      Complex.equivRealProdCLM.symm (z 0 * Real.cos θ₀ + z 1 * Real.sin θ₀,
        z 1 * Real.cos θ₀ - z 0 * Real.sin θ₀)
    let L : EuclideanSpace ℝ (Fin 3) → ℝ := fun z => (Complex.log (u z)).im + θ₀
    have hu : ContDiff ℝ ∞ u := Complex.equivRealProdCLM.symm.contDiff.comp (by fun_prop)
    have huy : u y ∈ Complex.slitPlane := by
      refine Or.inl ?_
      have hn : ‖(⟨y 0, y 1⟩ : ℂ)‖ = √(y 0 ^ 2 + y 1 ^ 2) := by
        rw [Complex.norm_def, Complex.normSq_apply]
        simp [sq]
      have h0 := Complex.norm_mul_cos_arg (⟨y 0, y 1⟩ : ℂ)
      have h1 := Complex.norm_mul_sin_arg (⟨y 0, y 1⟩ : ℂ)
      rw [hn] at h0 h1
      show 0 < y 0 * Real.cos θ₀ + y 1 * Real.sin θ₀
      have h0' : √(y 0 ^ 2 + y 1 ^ 2) * Real.cos θ₀ = y 0 := h0
      have h1' : √(y 0 ^ 2 + y 1 ^ 2) * Real.sin θ₀ = y 1 := h1
      have h2 : 0 < √(y 0 ^ 2 + y 1 ^ 2) := by linarith
      have e2 := Real.cos_sq_add_sin_sq θ₀
      rwa [show y 0 * Real.cos θ₀ + y 1 * Real.sin θ₀ = √(y 0 ^ 2 + y 1 ^ 2) by
        linear_combination -Real.cos θ₀ * h0' - Real.sin θ₀ * h1' + √(y 0 ^ 2 + y 1 ^ 2) * e2]
    have hLd : ContDiffAt ℝ ∞ L y :=
      (Complex.imCLM.contDiff.contDiffAt.comp y (((Complex.contDiffAt_log (n := ∞)
        huy).restrict_scalars ℝ).comp y hu.contDiffAt)).add contDiffAt_const
    have hpg : ContDiffAt ℝ ∞ (pageOf n) y := by
      have : pageOf n = fun z : EuclideanSpace ℝ (Fin 3) =>
          Complex.equivRealProdCLM.symm ((n : ℝ) - √(z 0 ^ 2 + z 1 ^ 2), -z 2) := funext fun z =>
        Complex.ext (by simp [pageOf, Complex.equivRealProdCLM_symm_apply])
          (by simp [pageOf, Complex.equivRealProdCLM_symm_apply])
      rw [this]
      exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp y
        ((contDiffAt_const.sub ((Real.contDiffAt_sqrt hsq).comp y (by fun_prop))).prodMk
          (by fun_prop))
    have hL1 : ContDiffAt ℝ ∞ (fun x : ℝ × EuclideanSpace ℝ (Fin 3) => L x.2) (t, y) :=
      hLd.comp (t, y) contDiffAt_snd
    have hp1 : ContDiffAt ℝ ∞ (fun x : ℝ × EuclideanSpace ℝ (Fin 3) => pageOf n x.2) (t, y) :=
      hpg.comp (t, y) contDiffAt_snd
    have hG : ContDiffAt ℝ ∞ (fun x : ℝ × EuclideanSpace ℝ (Fin 3) =>
        spacePoint n (pageStretch w A (f x.1) (L x.2) (pageOf n x.2)) (L x.2)) (t, y) :=
      ((contDiff_cyl ((contDiff_pagePos n).comp (contDiff_fst (E := ℂ) (F := ℝ)))
        (contDiff_snd (E := ℂ) (F := ℝ))).contDiffAt).comp (t, y)
        (((contDiff_pageStretch w hf ha).contDiffAt.comp (t, y)
          (contDiffAt_fst.prodMk (hL1.prodMk hp1))).prodMk hL1)
    refine hG.congr_of_eventuallyEq ?_
    filter_upwards [(hρ.comp continuous_snd).continuousAt.eventually_mem (x := (t, y))
      (Ioi_mem_nhds (show (0 : ℝ) < √(y 0 ^ 2 + y 1 ^ 2) by linarith))] with x hx
    set z := x.2
    have hx' : 0 < √(z 0 ^ 2 + z 1 ^ 2) := hx
    have hu0 : u z = (⟨z 0, z 1⟩ : ℂ) * Complex.exp (-(θ₀ : ℂ) * Complex.I) := by
      apply Complex.ext
      · show z 0 * Real.cos θ₀ + z 1 * Real.sin θ₀ = _
        simp [Complex.exp_re, Complex.exp_im]
      · show z 1 * Real.cos θ₀ - z 0 * Real.sin θ₀ = _
        simp [Complex.exp_re, Complex.exp_im]
        ring
    have hL : spacePoint n (pageOf n z) (L z) = z := by
      have hne : (⟨z 0, z 1⟩ : ℂ) ≠ 0 := fun e => by
        obtain ⟨e₀, e₁⟩ : z 0 = 0 ∧ z 1 = 0 := Complex.ext_iff.1 e
        simp [e₀, e₁] at hx'
      have hLz : (L z : Real.Angle) = (angleOf z : Real.Angle) := by
        show ((Complex.log (u z)).im + θ₀ : ℝ) = ((Complex.arg (⟨z 0, z 1⟩ : ℂ) : ℝ) : Real.Angle)
        rw [Complex.log_im, Real.Angle.coe_add, hu0,
          Complex.arg_mul_coe_angle hne (Complex.exp_ne_zero _),
          show (-(θ₀ : ℂ) * Complex.I) = ((-θ₀ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.arg_exp_mul_I]
        simp [add_assoc]
      obtain ⟨j, hj⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hLz
      rw [show L z = angleOf z + j * (2 * Real.pi) by linarith, spacePoint_add_int_mul,
        spacePoint_pageOf]
    show spaceStretch w A (f x.1) z = _
    conv_lhs => rw [← hL]
    exact spaceStretch_spacePoint w hA _ (by
      show (pageOf n z).re < n
      simp [pageOf, hx']) _

include hA in
/-- Inverse profiles give inverse stretches. -/
theorem spaceStretch_spaceStretch {f g : ℝ → ℝ} (ha : 0 < a) (hb : a < b) (hb' : b < 1 / 2)
    (hf : ∀ r, r ≤ a ∨ b ≤ r → f r = r) (hg : ∀ r, r ≤ a ∨ b ≤ r → g r = r)
    (hfi : ∀ r ∈ Ioo a b, f r ∈ Ioo a b) (hgf : ∀ r, g (f r) = r)
    (y : EuclideanSpace ℝ (Fin 3)) : spaceStretch w A g (spaceStretch w A f y) = y := by
  have hb0 : 0 < b := ha.trans hb
  set p := pageOf n y
  set θ := angleOf y
  have hfar : (∀ k ∈ A, b ≤ ‖p - drawnPoint w k θ‖) → spaceStretch w A f y = y := fun h => by
    rw [spaceStretch, pageStretch_of_far w A (fun r hr => hf r (Or.inr hr)) hb0 h,
      spacePoint_pageOf]
  by_cases hp : ∃ k ∈ A, ‖p - drawnPoint w k θ‖ < b
  · obtain ⟨k, hk, hr⟩ := hp
    set o := p - drawnPoint w k θ
    have e1 : pageStretch w A f θ p = drawnPoint w k θ + (f ‖o‖ / ‖o‖) • o :=
      pageStretch_of_near w A (fun r hr => hf r (Or.inr hr)) hb0 hb'.le hk
        (hr.le.trans hb'.le)
    rcases le_or_gt ‖o‖ a with hoa | hoa
    · have : pageStretch w A f θ p = p := by
        rw [e1, hf _ (Or.inl hoa)]
        rcases eq_or_ne o 0 with h | h
        · rw [h, smul_zero, add_zero]; exact (sub_eq_zero.1 h).symm
        · rw [div_self (norm_ne_zero_iff.2 h), one_smul, add_sub_cancel]
      have hy : spaceStretch w A f y = y := by
        rw [spaceStretch, this, spacePoint_pageOf]
      rw [hy, spaceStretch, pageStretch_of_near w A (fun r hr => hg r (Or.inr hr)) hb0 hb'.le hk
        (hr.le.trans hb'.le), hg _ (Or.inl hoa)]
      rcases eq_or_ne o 0 with h | h
      · have hp0 : p = drawnPoint w k θ := sub_eq_zero.1 h
        show spacePoint n (drawnPoint w k θ + (‖o‖ / ‖o‖) • o) θ = y
        rw [h, smul_zero, add_zero, ← hp0, spacePoint_pageOf]
      · rw [div_self (norm_ne_zero_iff.2 h), one_smul, add_sub_cancel, spacePoint_pageOf]
    · obtain ⟨h1, h2⟩ := hfi _ ⟨hoa, hr⟩
      have hn : ‖o‖ ≠ 0 := by linarith
      have ho' : ‖(f ‖o‖ / ‖o‖) • o‖ = f ‖o‖ := by
        rw [norm_smul_of_nonneg (div_nonneg (by linarith) (norm_nonneg _)), div_mul_cancel₀ _ hn]
      have hd : ‖pageStretch w A f θ p - drawnPoint w k θ‖ = f ‖o‖ := by
        rw [e1, add_sub_cancel_left, ho']
      show spaceStretch w A g (spacePoint n (pageStretch w A f θ p) θ) = y
      rw [spaceStretch_spacePoint w hA _ (re_lt_of_near w (k := k) (θ := θ) (by rw [hd]; linarith)),
        pageStretch_of_near w A (fun r hr => hg r (Or.inr hr)) hb0 hb'.le hk
          (by rw [hd]; linarith), hd, e1, add_sub_cancel_left, hgf, smul_smul,
        show ‖o‖ / f ‖o‖ * (f ‖o‖ / ‖o‖) = 1 by field_simp [(by linarith : f ‖o‖ ≠ 0)],
        one_smul, add_sub_cancel, spacePoint_pageOf]
  · push Not at hp
    rw [hfar hp, spaceStretch, pageStretch_of_far w A (fun r hr => hg r (Or.inr hr)) hb0 hp,
      spacePoint_pageOf]

include hA in
/-- **The stretch about strands.**  An isotopy supported in the punctured tubes of radius `1 / 2`
about the strands of the slots moves the points at the distance `δ` or more from them to the
distance `2 / 5` or more. -/
theorem exists_strandStretch {δ : ℝ} (hδ : 0 < δ) :
    ∃ Θ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      Manifold.IsSupportedFamily (strandTubes w A) Θ ∧
      ∀ y, (∀ p θ, ∀ k ∈ A, y = spacePoint n p θ → δ ≤ ‖p - drawnPoint w k θ‖) →
        ∀ p θ, ∀ k ∈ A, Θ 1 y = spacePoint n p θ → 2 / 5 ≤ ‖p - drawnPoint w k θ‖ := by
  classical
  set d := min δ (1 / 5) with hd
  have hd0 : 0 < d := lt_min hδ (by norm_num)
  have hd5 : d ≤ 1 / 5 := min_le_right _ _
  set e := min (d / 2) (1 / 100)
  have he : 0 < e := lt_min (by linarith) (by norm_num)
  have he2 : e ≤ d / 2 := min_le_left _ _
  have he1 : e ≤ 1 / 100 := min_le_right _ _
  set a := d - e with ha
  set b := 9 / 20 + e with hb
  have ha0 : 0 < a := by linarith
  have hab : a < b := by linarith
  have hb2 : b < 1 / 2 := by linarith
  let c : ℝ → ℝ := fun t => 49 / 50 * Real.smoothTransition t
  have hcs : ContDiff ℝ ∞ c := contDiff_const.mul Real.smoothTransition.contDiff
  have hc : ∀ t, 0 ≤ c t ∧ c t < 1 := fun t => by
    constructor <;> simp only [c] <;>
      nlinarith [Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t]
  let f : ℝ → ℝ → ℝ := fun t => RibbonGraphB.squeezeLine e d (9 / 20) (9 / 20) (c t)
  have hfs : ContDiff ℝ ∞ (uncurry f) :=
    (RibbonGraphB.contDiff_squeezeLine e d (9 / 20) (9 / 20)).comp
      ((hcs.comp contDiff_fst).prodMk contDiff_snd)
  have hmono : ∀ t, StrictMono (f t) := fun t =>
    RibbonGraphB.strictMono_squeezeLine he (by linarith) le_rfl (hc t).1 (hc t).2
  have hf : IsProfile a b f := ⟨hfs, fun t r hr => RibbonGraphB.squeezeLine_eq_self he hr⟩
  obtain ⟨G, hG, hGl, hGr⟩ := Real.exists_contDiff_fibrewise_inverse (P := ℝ)
    (f := fun p => f p.1 p.2) hfs
    (fun t _ => RibbonGraphB.deriv_squeezeLine_pos he (by linarith) le_rfl (hc t).1 (hc t).2)
    (fun t => (RibbonGraphB.squeezeLine_surjective he : Surjective (f t)))
  let g : ℝ → ℝ → ℝ := fun t r => G (t, r)
  have hg : IsProfile a b g := ⟨hG, fun t r hr => by
    show G (t, r) = r
    conv_lhs => rw [← hf.2 t r hr]
    exact hGl t r⟩
  have hfi : ∀ t, ∀ r ∈ Ioo a b, f t r ∈ Ioo a b := fun t r hr =>
    ⟨(hf.2 t a (Or.inl le_rfl)).symm.trans_lt (hmono t hr.1),
      (hmono t hr.2).trans_eq (hf.2 t b (Or.inr le_rfl))⟩
  have hgi : ∀ t, ∀ r ∈ Ioo a b, g t r ∈ Ioo a b := fun t r hr => by
    refine ⟨not_le.1 fun h => ?_, not_le.1 fun h => ?_⟩
    · have h' : f t (G (t, r)) = g t r := hf.2 t _ (Or.inl h)
      rw [hGr t r] at h'
      linarith [hr.1]
    · have h' : f t (G (t, r)) = g t r := hf.2 t _ (Or.inr h)
      rw [hGr t r] at h'
      linarith [hr.2]
  -- where the stretch moves points
  set K : Set (Fin n × ℂ × ℝ) := {x | x.1 ∈ A ∧ ‖x.2.1‖ ∈ Icc a b ∧ x.2.2 ∈ Icc (-Real.pi) Real.pi}
  have hK : IsCompact K := by
    have : K = (A : Set (Fin n)) ×ˢ
        ((Metric.closedBall (0 : ℂ) b ∩ {o | a ≤ ‖o‖}) ×ˢ Icc (-Real.pi) Real.pi) := by
      ext x
      simp [K, and_comm]
    rw [this]
    exact A.finite_toSet.isCompact.prod (((isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const continuous_norm)).prod isCompact_Icc)
  set C : Set (EuclideanSpace ℝ (Fin 3)) :=
    (fun x : Fin n × ℂ × ℝ => spacePoint n (drawnPoint w x.1 x.2.2 + x.2.1) x.2.2) '' K
  have hC : IsCompact C := by
    refine hK.image ?_
    rw [continuous_prod_of_discrete_left]
    intro k
    exact (contDiff_cyl ((contDiff_pagePos n).comp (((Exact.contDiff_drawnPoint w k).comp
      (contDiff_snd (E := ℂ) (F := ℝ))).add (contDiff_fst (E := ℂ) (F := ℝ))))
      (contDiff_snd (E := ℂ) (F := ℝ))).continuous
  have hCO : C ⊆ strandTubes w A := by
    rintro _ ⟨⟨k, o, θ⟩, ⟨hk, ho, -⟩, rfl⟩
    exact ⟨_, θ, k, hk, rfl, by rw [add_sub_cancel_left]; linarith [ho.1],
      by rw [add_sub_cancel_left]; linarith [ho.2]⟩
  have hfix : ∀ t, ∀ y ∉ C, spaceStretch w A (f t) y = y := fun t y hy => by
    have hout : ∀ k ∈ A, ‖pageOf n y - drawnPoint w k (angleOf y)‖ ∉ Icc a b := fun k hk h =>
      hy ⟨(k, pageOf n y - drawnPoint w k (angleOf y), angleOf y),
        ⟨hk, h, Complex.neg_pi_lt_arg _ |>.le, Complex.arg_le_pi _⟩,
        by simp only [add_sub_cancel]; exact spacePoint_pageOf y⟩
    rw [spaceStretch, pageStretch, Finset.sum_eq_zero fun k hk => ?_, add_zero, spacePoint_pageOf]
    rcases eq_or_ne (pageOf n y - drawnPoint w k (angleOf y)) 0 with h | h
    · rw [h, smul_zero]
    · rw [hf.2 _ _ ?_, div_self (norm_ne_zero_iff.2 h), sub_self, zero_smul]
      simpa [mem_Icc, not_and_or] using (hout k hk) |> fun h => by
        rcases not_and_or.1 h with h | h
        exacts [Or.inl (not_le.1 h).le, Or.inr (not_le.1 h).le]
  refine ⟨fun t => spaceStretch w A (f t), ⟨contDiff_spaceStretch w hA hf ha0 (by linarith) hb2,
    fun y => ?_, ⟨fun t => spaceStretch w A (g t),
      contDiff_spaceStretch w hA hg ha0 (by linarith) hb2, fun t y => ⟨?_, ?_⟩⟩,
    C, hC, hCO, hfix⟩, fun y hy p θ k hk e' => ?_⟩
  · have h0 : ∀ r, f 0 r = r := fun r => by
      simp [f, c, RibbonGraphB.squeezeLine, Real.smoothTransition.zero]
    show spaceStretch w A (f 0) y = y
    rw [spaceStretch, pageStretch, Finset.sum_eq_zero fun k _ => ?_, add_zero, spacePoint_pageOf]
    rw [h0]
    rcases eq_or_ne (pageOf n y - drawnPoint w k (angleOf y)) 0 with h | h
    · rw [h, smul_zero]
    · rw [div_self (norm_ne_zero_iff.2 h), sub_self, zero_smul]
  · exact spaceStretch_spaceStretch w hA ha0 hab hb2 (hf.2 t) (hg.2 t) (hfi t) (hGl t) y
  · exact spaceStretch_spaceStretch w hA ha0 hab hb2 (hg.2 t) (hf.2 t) (hgi t) (hGr t) y
  by_contra hlt
  push Not at hlt
  -- the point comes from the inverse stretch
  have hpn : p.re < n := re_lt_of_near w (k := k) (θ := θ) (by linarith)
  have hy' : y = spacePoint n (pageStretch w A (g 1) θ p) θ := by
    rw [← spaceStretch_spacePoint w hA _ hpn θ, ← e']
    exact (spaceStretch_spaceStretch w hA ha0 hab hb2 (hf.2 1) (hg.2 1) (hfi 1) (hGl 1) y).symm
  have hgd : ∀ r, 0 ≤ r → r < 2 / 5 → 0 ≤ g 1 r ∧ g 1 r < d := fun r hr hr' => by
    have hfd : f 1 d = 9 / 20 + 1 / 50 * (d - 9 / 20) := by
      show RibbonGraphB.squeezeLine e d (9 / 20) (9 / 20) (c 1) d = _
      rw [RibbonGraphB.squeezeLine_eq he le_rfl (by linarith)]
      simp only [c, Real.smoothTransition.one]
      ring
    have hd' : f 1 0 = 0 := hf.2 1 0 (Or.inl ha0.le)
    constructor
    · refine le_of_not_gt fun h => ?_
      have := hmono 1 h
      rw [show f 1 (g 1 r) = r from hGr 1 r, hd'] at this
      linarith
    · refine lt_of_not_ge fun h => ?_
      have := (hmono 1).monotone h
      rw [show f 1 (g 1 r) = r from hGr 1 r, hfd] at this
      linarith
  obtain ⟨hg0, hgd⟩ := hgd _ (norm_nonneg _) hlt
  have := hy _ θ k hk hy'
  rw [pageStretch_of_near w A (fun r hr => hg.2 1 r (Or.inr hr)) (by linarith) hb2.le hk
    (by linarith), add_sub_cancel_left, norm_smul_of_nonneg (div_nonneg hg0 (norm_nonneg _))] at this
  rcases eq_or_ne ‖p - drawnPoint w k θ‖ 0 with h | h
  · rw [h, mul_zero] at this
    linarith
  · rw [div_mul_cancel₀ _ h] at this
    linarith [min_le_left δ (1 / 5)]

end ShortProofs.SurgeryHQFT

end
