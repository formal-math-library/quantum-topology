/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Book
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.SupportedFamily
import Canon.Lemmas.Knot.GaussLinking
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Isotopies of space that keep the pages of the half-planes

A point of the picture plane at a time is the point of space at the angle `2π t` in the
half-plane of its page.  Families of maps of the plane that are periodic in the time act on space
off the axis.  A family of diffeomorphisms fixed outside the box of the braid is an isotopy of
space with compact support; a family of injective immersions of a neighbourhood of a compact
periodic set extends to one.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Coordinates.spot`: the point of space.
* `DefectTQFT.SurgeryHQFT.OpenBook.Coordinates.pageAt`, `timeAt`: its page point and its time.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Coordinates.exists_turnFamily`: diffeomorphisms of the pages.
* `DefectTQFT.SurgeryHQFT.OpenBook.Coordinates.exists_pageFamily`: germs of immersions of the
  pages.
-/

open Set Filter Function Manifold Braid Braid.ClosedBraid
open scoped ContDiff Topology Real

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Coordinates

variable {n : ℕ}

/-- The point of space of the point `z` of the picture plane at the time `t`. -/
def spot (n : ℕ) (z : ℂ) (t : ℝ) : ℝ × ℝ × ℝ :=
  Knot.coords3 (cyl (pagePos n z) (2 * π * t))

/-- The point of the picture plane of a point of space. -/
def pageAt (n : ℕ) (x : ℝ × ℝ × ℝ) : ℂ :=
  ⟨(n : ℝ) - ‖Complex.mk x.1 x.2.1‖, -x.2.2⟩

/-- The time of a point of space, in `(-1/2, 1/2]`. -/
def timeAt (x : ℝ × ℝ × ℝ) : ℝ :=
  (Complex.mk x.1 x.2.1).arg / (2 * π)

theorem spot_eq (z : ℂ) (t : ℝ) : spot n z t = (((n : ℝ) - z.re) * Real.cos (2 * π * t),
    ((n : ℝ) - z.re) * Real.sin (2 * π * t), -z.im) := by
  simp [spot, Knot.coords3_apply, cyl_apply_zero, cyl_apply_one, cyl_apply_two, pagePos]

theorem spot_add_int (z : ℂ) (t : ℝ) (k : ℤ) : spot n z (t + k) = spot n z t := by
  rw [spot, spot, mul_add, show 2 * π * (k : ℝ) = k * (2 * π) by ring, cyl_add_int_mul_two_pi]

theorem contDiff_spot (n : ℕ) : ContDiff ℝ ∞ fun y : ℝ × ℂ => spot n y.2 y.1 :=
  Knot.coords3.contDiff.comp (contDiff_cyl ((contDiff_pagePos n).comp contDiff_snd)
    (contDiff_const.mul contDiff_fst))

theorem re_pageAt_le (x : ℝ × ℝ × ℝ) : (pageAt n x).re ≤ n :=
  sub_le_self _ (norm_nonneg _)

theorem re_pageAt_lt_iff {x : ℝ × ℝ × ℝ} :
    (pageAt n x).re < n ↔ Complex.mk x.1 x.2.1 ≠ 0 :=
  sub_lt_self_iff _ |>.trans norm_pos_iff

theorem spot_pageAt (x : ℝ × ℝ × ℝ) : spot n (pageAt n x) (timeAt x) = x := by
  rw [spot_eq, pageAt, timeAt, mul_div_cancel₀ _ (by positivity : (2 * π) ≠ 0)]
  simp only [sub_sub_cancel, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg, neg_neg]

theorem spot_plane (z : ℂ) (t : ℝ) :
    Complex.mk (spot n z t).1 (spot n z t).2.1 =
      (((n : ℝ) - z.re : ℝ) : ℂ) * Complex.exp ((2 * π * t : ℝ) * Complex.I) := by
  rw [spot_eq]
  apply Complex.ext
  · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

theorem pageAt_spot {z : ℂ} (hz : z.re ≤ n) (t : ℝ) : pageAt n (spot n z t) = z := by
  have h : ‖Complex.mk (spot n z t).1 (spot n z t).2.1‖ = (n : ℝ) - z.re := by
    rw [spot_plane, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.2 hz)]
  rw [pageAt, h]
  exact Complex.ext (by simp) (by simp [spot_eq])

theorem exists_timeAt_spot {z : ℂ} (hz : z.re < n) (t : ℝ) :
    ∃ k : ℤ, timeAt (spot n z t) = t + k := by
  have harg : (((Complex.mk (spot n z t).1 (spot n z t).2.1).arg : ℝ) : Real.Angle) =
      ((2 * π * t : ℝ) : Real.Angle) := by
    rw [spot_plane, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simpa using Complex.arg_mul_cos_add_sin_mul_I_coe_angle (sub_pos.2 hz)
      ((2 * π * t : ℝ) : Real.Angle)
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 harg
  refine ⟨k, ?_⟩
  rw [timeAt, div_eq_iff (by positivity : (2 * π) ≠ 0)]
  linarith

theorem contDiffAt_pageAt {x : ℝ × ℝ × ℝ} (hx : (pageAt n x).re < n) :
    ContDiffAt ℝ ∞ (pageAt n) x := by
  have hm : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℝ => Complex.mk y.1 y.2.1 :=
    Complex.equivRealProdCLM.symm.contDiff.comp
      (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  exact Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp x
    ((contDiffAt_const.sub ((contDiffAt_norm ℝ (re_pageAt_lt_iff.1 hx)).comp
      (f := fun y : ℝ × ℝ × ℝ => Complex.mk y.1 y.2.1) x hm.contDiffAt)).prodMk
      (contDiff_snd.comp contDiff_snd).neg.contDiffAt)

/-- Off the axis the time has smooth lifts. -/
theorem exists_timeLift {x : ℝ × ℝ × ℝ} (hx : (pageAt n x).re < n) :
    ∃ l : ℝ × ℝ × ℝ → ℝ, ContDiffAt ℝ ∞ l x ∧ l x = timeAt x ∧
      ∀ᶠ y in 𝓝 x, ∃ k : ℤ, timeAt y = l y + k := by
  set z₀ := Complex.mk x.1 x.2.1 with hz₀
  have h0 : z₀ ≠ 0 := re_pageAt_lt_iff.1 hx
  have hm : ContDiff ℝ ∞ fun y : ℝ × ℝ × ℝ => Complex.mk y.1 y.2.1 :=
    Complex.equivRealProdCLM.symm.contDiff.comp
      (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  refine ⟨fun y => (z₀.arg + (Complex.log (Complex.mk y.1 y.2.1 / z₀)).im) / (2 * π), ?_, ?_, ?_⟩
  · refine (contDiffAt_const.add (Complex.imCLM.contDiff.contDiffAt.comp
      (f := fun y : ℝ × ℝ × ℝ => Complex.log (Complex.mk y.1 y.2.1 / z₀)) x ?_)).div_const _
    exact ((Complex.contDiffAt_log (x := z₀ / z₀)
      (by rw [div_self h0]; exact Complex.one_mem_slitPlane)).restrict_scalars ℝ).comp
        (f := fun y : ℝ × ℝ × ℝ => Complex.mk y.1 y.2.1 / z₀) x (hm.contDiffAt.div_const z₀)
  · show (z₀.arg + (Complex.log (z₀ / z₀)).im) / (2 * π) = _
    rw [div_self h0, Complex.log_one, Complex.zero_im, add_zero]
    rfl
  · filter_upwards [hm.continuous.continuousAt.eventually_ne h0] with y hy
    have h : (((Complex.mk y.1 y.2.1).arg : ℝ) : Real.Angle) =
        ((z₀.arg + (Complex.mk y.1 y.2.1 / z₀).arg : ℝ) : Real.Angle) := by
      rw [Real.Angle.coe_add, Complex.arg_div_coe_angle hy h0]
      abel
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h
    refine ⟨k, ?_⟩
    rw [timeAt, Complex.log_im]
    have := Real.pi_pos
    field_simp
    linarith

/-- A map of times and page points that is periodic in the time is smooth on space where it is
smooth. -/
theorem contDiffAt_descend {S E : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : S × ℝ × ℂ → E}
    (hg : ∀ s t z (k : ℤ), g (s, t + k, z) = g (s, t, z)) {s : S} {x : ℝ × ℝ × ℝ}
    (hx : (pageAt n x).re < n) (h : ContDiffAt ℝ ∞ g (s, timeAt x, pageAt n x)) :
    ContDiffAt ℝ ∞ (fun y : S × (ℝ × ℝ × ℝ) => g (y.1, timeAt y.2, pageAt n y.2)) (s, x) := by
  obtain ⟨l, hl, hlx, hev⟩ := exists_timeLift hx
  have h' : ContDiffAt ℝ ∞ (fun y : S × (ℝ × ℝ × ℝ) => g (y.1, l y.2, pageAt n y.2)) (s, x) :=
    ContDiffAt.comp (f := fun y : S × (ℝ × ℝ × ℝ) => (y.1, l y.2, pageAt n y.2)) (s, x)
      (g := g) (by rw [hlx]; exact h)
      (contDiffAt_fst.prodMk ((hl.comp (s, x) contDiffAt_snd).prodMk
        ((contDiffAt_pageAt hx).comp (s, x) contDiffAt_snd)))
  refine h'.congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.eventually hev] with y ⟨k, hk⟩
  rw [hk, hg]

/-- A map of times and page points carried to space. -/
def descended (n : ℕ) (f : ℝ → ℝ → ℂ → ℂ) (r : ℝ) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  spot n (f r (timeAt x) (pageAt n x)) (timeAt x)

theorem descended_spot {f : ℝ → ℝ → ℂ → ℂ} (hper : ∀ r t z (k : ℤ), f r (t + k) z = f r t z)
    (r : ℝ) {z : ℂ} (hz : z.re < n) (t : ℝ) :
    descended n f r (spot n z t) = spot n (f r t z) t := by
  obtain ⟨k, hk⟩ := exists_timeAt_spot hz t
  rw [descended, pageAt_spot hz.le, hk, hper, spot_add_int]

theorem contDiffAt_descended {f : ℝ → ℝ → ℂ → ℂ}
    (hper : ∀ r t z (k : ℤ), f r (t + k) z = f r t z) {r : ℝ} {x : ℝ × ℝ × ℝ}
    (hx : (pageAt n x).re < n)
    (h : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ × ℂ => f y.1 y.2.1 y.2.2) (r, timeAt x, pageAt n x)) :
    ContDiffAt ℝ ∞ (uncurry (descended n f)) (r, x) :=
  contDiffAt_descend (g := fun y : ℝ × ℝ × ℂ => spot n (f y.1 y.2.1 y.2.2) y.2.1)
    (fun s t z k => by simp only [hper, spot_add_int]) hx
    ((contDiff_spot n).contDiffAt.comp
      (f := fun y : ℝ × ℝ × ℂ => (y.2.1, f y.1 y.2.1 y.2.2)) _
      ((contDiff_fst.comp contDiff_snd).contDiffAt.prodMk h))

/-! ### Diffeomorphisms of the pages -/

section Turn

variable {H : ℝ → ℝ → ℂ → ℂ}

/-- A family fixed outside the box keeps a point of a closed half-plane in it. -/
theorem re_le_of_fix (hfix : ∀ s t z, z ∉ box n → H s t z = z) {s t : ℝ}
    (hinj : Injective (H s t)) {z : ℂ} (hz : z.re ≤ n) : (H s t z).re ≤ n := by
  by_cases h : H s t z ∈ box n
  · linarith [h.2.1]
  · exact (hinj (hfix s t _ h)).symm ▸ hz

theorem contDiff_descended (hper : ∀ r t z (k : ℤ), H r (t + k) z = H r t z)
    (hH : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℂ => H x.1 x.2.1 x.2.2)
    (hfix : ∀ s t z, z ∉ box n → H s t z = z) : ContDiff ℝ ∞ (uncurry (descended n H)) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨r, x⟩
  rcases lt_or_ge (pageAt n x).re n with hx | hx
  · exact contDiffAt_descended hper hx hH.contDiffAt
  refine contDiffAt_snd.congr_of_eventuallyEq ?_
  have hc : Continuous fun y : ℝ × (ℝ × ℝ × ℝ) => (pageAt n y.2).re := by
    show Continuous fun y : ℝ × (ℝ × ℝ × ℝ) => (n : ℝ) - ‖Complex.mk y.2.1 y.2.2.1‖
    exact continuous_const.sub (Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_fst.comp continuous_snd).prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_snd)))).norm
  filter_upwards [hc.continuousAt.eventually_const_lt
    (show (n : ℝ) - 1 / 2 < (pageAt n (r, x).2).re by linarith)] with y hy
  show descended n H y.1 y.2 = y.2
  rw [descended, hfix _ _ _ fun h => by linarith [h.2.1], spot_pageAt]

theorem descended_comp {H' : ℝ → ℝ → ℂ → ℂ} (hper : ∀ r t z (k : ℤ), H r (t + k) z = H r t z)
    (hinv : ∀ r t z, H r t (H' r t z) = z) (hfix : ∀ s t z, z ∉ box n → H' s t z = z)
    (r : ℝ) (x : ℝ × ℝ × ℝ) : descended n H r (descended n H' r x) = x := by
  set z := H' r (timeAt x) (pageAt n x) with hz
  show descended n H r (spot n z (timeAt x)) = x
  have hinj : Injective (H' r (timeAt x)) :=
    (show LeftInverse (H r (timeAt x)) (H' r (timeAt x)) from hinv r _).injective
  rcases lt_or_ge z.re n with h | h
  · rw [descended_spot hper r h, hz, hinv, spot_pageAt]
  have e : z = pageAt n x := hinj (hfix _ _ z fun hb => by linarith [hb.2.1])
  have h' : z ∉ box n := fun hb => by linarith [hb.2.1]
  rw [e, spot_pageAt, descended, ← e]
  have : H r (timeAt x) z = z := by
    conv_lhs => rw [← hfix r (timeAt x) z h', hinv]
  rw [this, e, spot_pageAt]

/-- **Diffeomorphisms of the pages fixed outside the box move space with compact support.** -/
theorem exists_turnFamily {H' : ℝ → ℝ → ℂ → ℂ}
    (hH : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℂ => H x.1 x.2.1 x.2.2)
    (hH' : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℂ => H' x.1 x.2.1 x.2.2)
    (hper : ∀ r t z (k : ℤ), H r (t + k) z = H r t z)
    (hper' : ∀ r t z (k : ℤ), H' r (t + k) z = H' r t z)
    (hinv : ∀ r t z, H r t (H' r t z) = z) (hinv' : ∀ r t z, H' r t (H r t z) = z)
    (h0 : ∀ t z, H 0 t z = z) (hfix : ∀ s t z, z ∉ box n → H s t z = z) :
    ∃ Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, IsSupportedFamily univ Θ ∧
      ∀ s t (z : ℂ), z.re < n → Θ s (spot n z t) = spot n (H s t z) t := by
  have hfix' : ∀ s t z, z ∉ box n → H' s t z = z := fun s t z hz => by
    conv_lhs => rw [← hfix s t z hz, hinv']
  refine ⟨descended n H, ⟨contDiff_descended hper hH hfix, fun x => ?_, ⟨descended n H',
    contDiff_descended hper' hH' hfix', fun r x => ⟨descended_comp hper' hinv' hfix r x,
      descended_comp hper hinv hfix' r x⟩⟩,
    (fun y : ℝ × ℂ => spot n y.2 y.1) ''
      (Icc (-1 : ℝ) 1 ×ˢ (Icc (-1 : ℝ) ((n : ℝ) - 1 / 2) ×ℂ Icc (-1 : ℝ) 1)),
    (isCompact_Icc.prod (isCompact_Icc.reProdIm isCompact_Icc)).image (contDiff_spot n).continuous,
    subset_univ _, fun r x hx => ?_⟩, fun s t z hz => descended_spot hper s hz t⟩
  · rw [descended, h0, spot_pageAt]
  · rw [descended, hfix _ _ _ fun hb => hx ⟨(timeAt x, pageAt n x), ⟨?_, ?_⟩, spot_pageAt x⟩,
      spot_pageAt]
    · have hπ := Real.pi_pos
      have h₁ := Complex.neg_pi_lt_arg (Complex.mk x.1 x.2.1)
      have h₂ := Complex.arg_le_pi (Complex.mk x.1 x.2.1)
      rw [timeAt, mem_Icc, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
      constructor <;> linarith
    · exact ⟨⟨hb.1.le, hb.2.1.le⟩, abs_le.1 hb.2.2.le⟩

end Turn

/-! ### Germs of immersions of the pages -/

/-- The differential of `spot` off the axis is injective. -/
theorem injective_fderiv_spot {y : ℝ × ℂ} (hy : y.2.re < n) :
    Injective (fderiv ℝ (fun y : ℝ × ℂ => spot n y.2 y.1) y) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hd := ((contDiff_spot n).differentiable (by simp) y).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y) (by simp)
  rw [one_smul, hv] at hd
  simp only [Function.comp_def, id_eq, spot_eq] at hd
  have hr : HasDerivAt (fun u : ℝ => (n : ℝ) - (y + u • v).2.re) (-v.2.re) 0 := by
    simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const v.2.re).const_add y.2.re).const_sub (n : ℝ))
  have hang : HasDerivAt (fun u : ℝ => 2 * π * (y + u • v).1) (2 * π * v.1) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add y.1).const_mul (2 * π)
  have e₁ := (hr.fun_mul hang.cos).unique (by simpa using hd.hasFDerivAt.fst.hasDerivAt)
  have e₂ := (hr.fun_mul hang.sin).unique (by simpa using hd.hasFDerivAt.snd.fst.hasDerivAt)
  have e₃ : -v.2.im = 0 := HasDerivAt.unique
    (by simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const v.2.im).const_add y.2.im).fun_neg))
    (by simpa using hd.hasFDerivAt.snd.snd.hasDerivAt)
  simp only [zero_smul, add_zero] at e₁ e₂
  have hcs := Real.cos_sq_add_sin_sq (2 * π * y.1)
  set c := Real.cos (2 * π * y.1)
  set s := Real.sin (2 * π * y.1)
  have hre : v.2.re = 0 := by linear_combination (-c) * e₁ - s * e₂ - v.2.re * hcs
  have ht : ((n : ℝ) - y.2.re) * (2 * π) * v.1 = 0 := by
    linear_combination (-s) * e₁ + c * e₂ - ((n : ℝ) - y.2.re) * (2 * π) * v.1 * hcs
  have hπ := Real.pi_pos
  refine Prod.ext ((mul_eq_zero.1 ht).resolve_left (by nlinarith [mul_pos (sub_pos.2 hy) hπ]))
    (Complex.ext hre (neg_eq_zero.1 e₃))

variable {f : ℝ → ℝ → ℂ → ℂ} {Ω K : Set (ℝ × ℂ)}

/-- The differential of an immersion of the pages carried to space is bijective. -/
theorem bijective_fderiv_descended (hper : ∀ r t z (k : ℤ), f r (t + k) z = f r t z) {r : ℝ}
    {x : ℝ × ℝ × ℝ} (hx : (pageAt n x).re < n)
    (hre : (f r (timeAt x) (pageAt n x)).re < n)
    (hf : ContDiffAt ℝ ∞ (fun y : ℝ × ℂ => f r y.1 y.2) (timeAt x, pageAt n x))
    (hder : Bijective (fderiv ℝ (f r (timeAt x)) (pageAt n x))) :
    Bijective (fderiv ℝ (descended n f r) x) := by
  obtain ⟨l, hl, hlx, hev⟩ := exists_timeLift hx
  set y₀ : ℝ × ℂ := (timeAt x, pageAt n x) with hy₀
  set chart : ℝ × ℝ × ℝ → ℝ × ℂ := fun y => (l y, pageAt n y)
  have hc : HasFDerivAt chart (fderiv ℝ chart x) x :=
    ((hl.prodMk (contDiffAt_pageAt hx)).differentiableAt (by simp)).hasFDerivAt
  have hcx : chart x = y₀ := by simp only [chart, hlx, hy₀]
  set F : ℝ × ℂ → ℝ × ℂ := fun y => (y.1, f r y.1 y.2)
  have hF : HasFDerivAt F ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      (fderiv ℝ (fun y : ℝ × ℂ => f r y.1 y.2) y₀)) y₀ :=
    hasFDerivAt_fst.prodMk (hf.differentiableAt (by simp)).hasFDerivAt
  have hs : ∀ y, HasFDerivAt (fun y : ℝ × ℂ => spot n y.2 y.1)
      (fderiv ℝ (fun y : ℝ × ℂ => spot n y.2 y.1) y) y := fun y =>
    ((contDiff_spot n).differentiable (by simp) y).hasFDerivAt
  -- the chart is inverse to the point of space
  have hid : (fderiv ℝ (fun y : ℝ × ℂ => spot n y.2 y.1) y₀).comp (fderiv ℝ chart x) =
      ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := by
    have h := (hs (chart x)).comp x hc
    rw [hcx] at h
    refine h.unique ((hasFDerivAt_id x).congr_of_eventuallyEq ?_)
    filter_upwards [hev] with y ⟨k, hk⟩
    show spot n (pageAt n y) (l y) = y
    conv_rhs => rw [← spot_pageAt (n := n) y, hk, spot_add_int]
  have hdesc : HasFDerivAt (descended n f r)
      ((fderiv ℝ (fun y : ℝ × ℂ => spot n y.2 y.1) (F y₀)).comp
        (((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
          (fderiv ℝ (fun y : ℝ × ℂ => f r y.1 y.2) y₀)).comp (fderiv ℝ chart x))) x := by
    have hF' := hF
    rw [← hcx] at hF'
    have h := (hs (F (chart x))).comp x (hF'.comp x hc)
    rw [hcx] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hev] with y ⟨k, hk⟩
    show descended n f r y = spot n (f r (l y) (pageAt n y)) (l y)
    rw [descended, hk, hper, spot_add_int]
  rw [hdesc.fderiv]
  have hinj : Injective ((fderiv ℝ (fun y : ℝ × ℂ => spot n y.2 y.1) (F y₀)).comp
      (((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        (fderiv ℝ (fun y : ℝ × ℂ => f r y.1 y.2) y₀)).comp (fderiv ℝ chart x))) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h1 := (injective_iff_map_eq_zero _).1 (injective_fderiv_spot (y := F y₀) hre) _ hv
    obtain ⟨ht, hz⟩ := Prod.mk_eq_zero.1 h1
    set w := fderiv ℝ chart x v with hw
    change w.1 = 0 at ht
    have hsec : fderiv ℝ (f r (timeAt x)) (pageAt n x) w.2 =
        fderiv ℝ (fun y : ℝ × ℂ => f r y.1 y.2) y₀ (0, w.2) := by
      have e : HasFDerivAt (f r (timeAt x))
          ((fderiv ℝ (fun y : ℝ × ℂ => f r y.1 y.2) y₀).comp (ContinuousLinearMap.inr ℝ ℝ ℂ))
          (pageAt n x) :=
        (hf.differentiableAt (by simp)).hasFDerivAt.comp (pageAt n x)
          (hasFDerivAt_prodMk_right (timeAt x) (pageAt n x))
      rw [e.fderiv]
      rfl
    change fderiv ℝ (fun y : ℝ × ℂ => f r y.1 y.2) y₀ w = 0 at hz
    rw [← show (0, w.2) = w from Prod.ext ht.symm rfl, ← hsec] at hz
    have h2 : w = 0 := Prod.ext ht ((injective_iff_map_eq_zero _).1 hder.1 _ hz)
    have := congrArg (fun L => L v) hid
    simpa [← hw, h2] using this.symm
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-- **Germs of injective immersions of the pages extend to isotopies of space.**  The set `K` is
periodic with a compact part over the interval. -/
theorem exists_pageFamily (hΩ : IsOpen Ω) (hΩre : ∀ y ∈ Ω, y.2.re < n)
    (hΩper : ∀ t z (k : ℤ), (t, z) ∈ Ω → (t + k, z) ∈ Ω) (hKΩ : K ⊆ Ω)
    (hKper : ∀ t z (k : ℤ), (t, z) ∈ K → (t + k, z) ∈ K)
    (hK : IsCompact (K ∩ Icc (0 : ℝ) 1 ×ˢ univ))
    (hf : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ × ℂ => f x.1 x.2.1 x.2.2) (univ ×ˢ Ω))
    (hper : ∀ r t z (k : ℤ), f r (t + k) z = f r t z) (h0 : ∀ y ∈ Ω, f 0 y.1 y.2 = y.2)
    (hre : ∀ r ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, (f r y.1 y.2).re < n)
    (hinj : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t z z', (t, z) ∈ K → (t, z') ∈ K →
      f r t z = f r t z' → z = z')
    (hder : ∀ r ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, Bijective (fderiv ℝ (f r y.1) y.2)) :
    ∃ Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, IsSupportedFamily univ Θ ∧
      ∀ y ∈ K, ∀ᶠ x in 𝓝 y, Θ 1 (spot n x.2 x.1) = spot n (f 1 x.1 x.2) x.1 := by
  set W : Set (ℝ × ℝ × ℝ) := {x | (timeAt x, pageAt n x) ∈ Ω}
  have hW : IsOpen W := isOpen_iff_mem_nhds.2 fun x hx => by
    obtain ⟨l, hl, hlx, hev⟩ := exists_timeLift (hΩre _ hx)
    filter_upwards [hev, (hl.continuousAt.prodMk
      (contDiffAt_pageAt (hΩre _ hx)).continuousAt).preimage_mem_nhds
      (hΩ.mem_nhds (by rw [hlx]; exact hx))] with y ⟨k, hk⟩ hy
    show (timeAt y, pageAt n y) ∈ Ω
    rw [hk]
    exact hΩper _ _ k hy
  set K' : Set (ℝ × ℝ × ℝ) := (fun y : ℝ × ℂ => spot n y.2 y.1) '' (K ∩ Icc (0 : ℝ) 1 ×ˢ univ)
  have hK' : IsCompact K' := hK.image (contDiff_spot n).continuous
  have hback : ∀ x ∈ K', (timeAt x, pageAt n x) ∈ K ∧ (pageAt n x).re < n := by
    rintro _ ⟨⟨t, z⟩, ⟨hy, -⟩, rfl⟩
    have hz := hΩre _ (hKΩ hy)
    obtain ⟨k, hk⟩ := exists_timeAt_spot hz t
    dsimp only
    rw [pageAt_spot hz.le, hk]
    exact ⟨hKper _ _ k hy, hz⟩
  have hmem : ∀ y ∈ K, spot n y.2 y.1 ∈ K' := fun y hy =>
    ⟨(Int.fract y.1, y.2), ⟨by simpa [Int.fract, sub_eq_add_neg] using hKper y.1 y.2 (-⌊y.1⌋) hy,
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, mem_univ _⟩, by
      dsimp only
      conv_rhs => rw [← Int.fract_add_floor y.1, spot_add_int]⟩
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ1, -, hev⟩ := exists_supportedFamily_extending hK' hW
    (fun x hx => hKΩ (hback x hx).1) (f := descended n f) (O := univ) (V := ∅)
    (fun x hx => by
      have hW' := hΩre _ hx.2
      exact (contDiffAt_descended hper hW' (hf.contDiffAt
        ((isOpen_univ.prod hΩ).mem_nhds (⟨mem_univ _, hx.2⟩ :
          (x.1, timeAt x.2, pageAt n x.2) ∈ univ ×ˢ Ω)))).contDiffWithinAt)
    (fun x hx => by rw [descended, h0 _ hx, spot_pageAt]) isOpen_univ isOpen_empty
    (fun _ _ h => h.1.elim)
    (fun r hr x hx x' hx' e => by
      obtain ⟨hxK, -⟩ := hback x hx
      obtain ⟨hxK', -⟩ := hback x' hx'
      have e₁ := congrArg (pageAt n) e
      simp only [descended, pageAt_spot (hre r hr _ hxK).le,
        pageAt_spot (hre r hr _ hxK').le] at e₁
      obtain ⟨k, hk⟩ := exists_timeAt_spot (hre r hr _ hxK) (timeAt x)
      obtain ⟨k', hk'⟩ := exists_timeAt_spot (hre r hr _ hxK') (timeAt x')
      have e₂ := congrArg timeAt e
      simp only [descended, hk, hk'] at e₂
      have et : timeAt x' = timeAt x + ((k - k' : ℤ) : ℝ) := by push_cast; linarith
      have hxK'' : (timeAt x, pageAt n x') ∈ K := by
        simpa [et, add_assoc] using hKper _ _ (k' - k) hxK'
      rw [et, hper] at e₁
      rw [← spot_pageAt (n := n) x, ← spot_pageAt (n := n) x', et, spot_add_int,
        hinj r hr _ _ _ hxK hxK'' e₁])
    (fun r hr x hx => by
      obtain ⟨hxK, hxre⟩ := hback x hx
      exact bijective_fderiv_descended hper hxre (hre r hr _ hxK)
        ((hf.contDiffAt ((isOpen_univ.prod hΩ).mem_nhds (⟨mem_univ _, hKΩ hxK⟩ :
          (r, timeAt x, pageAt n x) ∈ univ ×ˢ Ω))).comp (timeAt x, pageAt n x)
          (g := fun y : ℝ × ℝ × ℂ => f y.1 y.2.1 y.2.2)
          (f := fun y : ℝ × ℂ => (r, y.1, y.2))
          (contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd)).contDiffAt)
        (hder r hr _ hxK))
    (fun _ _ _ _ => Or.inl (mem_univ _))
  refine ⟨Θ, hΘ, fun y hy => ?_⟩
  filter_upwards [(contDiff_spot n).continuous.continuousAt.eventually
    (eventually_nhdsSet_iff_forall.1 hev _ (hmem y hy)), hΩ.mem_nhds (hKΩ hy)] with x hx hxΩ
  rw [hx 1, hτ1, descended_spot hper 1 (hΩre _ hxΩ)]

end DefectTQFT.SurgeryHQFT.OpenBook.Coordinates

end
