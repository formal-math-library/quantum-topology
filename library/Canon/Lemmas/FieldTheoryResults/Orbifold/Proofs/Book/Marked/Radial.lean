/-
Isotopies of space that change the distance from the axis.
-/
import Canon.Lemmas.Braid.ClosedBraid.Link
import Canon.Lemmas.Braid.ConfLoop
import Canon.Lemmas.IsotopyExtension.Ambient
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Changes of the distance from the axis

A smooth increasing function of the distance from the axis that is the identity near `0` and has
bounded displacement extends to an isotopy of space.  In particular all large radii can be moved
by a translation, outwards or inwards.

## Main results

* `FieldTheoryResults.Orbifold.exists_radial_isotopy`: the isotopy.
* `FieldTheoryResults.Orbifold.exists_radial_shift`: the translation of the radii and its inverse.
-/

open Set Function
open Braid Braid.ClosedBraid IsotopyExtension
open scoped ContDiff Topology

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- The factor of a profile `h` of radii, as a function of the square of the radius. -/
def radialFactor (h : ℝ → ℝ) (q : ℝ) : ℝ :=
  1 + (h (√q) - √q) / √q

/-- The map of space with the profile `h`. -/
def radialFun (h : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[radialFactor h (x 0 ^ 2 + x 1 ^ 2) * x 0, radialFactor h (x 0 ^ 2 + x 1 ^ 2) * x 1, x 2]

/-- The map of space with a profile `h` in cylindrical coordinates. -/
theorem radialFun_cyl (h : ℝ → ℝ) {p : ℝ × ℝ} (hp : 0 < p.1) (θ : ℝ) :
    radialFun h (cyl p θ) = cyl (h p.1, p.2) θ := by
  have hq : radialFactor h (p.1 ^ 2) = h p.1 / p.1 := by
    rw [radialFactor, Real.sqrt_sq hp.le]
    field_simp
    ring
  have hsq : cyl p θ 0 ^ 2 + cyl p θ 1 ^ 2 = p.1 ^ 2 := by
    rw [cyl_apply_zero, cyl_apply_one]
    linear_combination p.1 ^ 2 * Real.cos_sq_add_sin_sq θ
  simp only [radialFun, hsq, hq]
  ext i
  fin_cases i <;> simp [cyl_apply_zero, cyl_apply_one, cyl_apply_two] <;> field_simp

/-- The map of space with the inverse profile undoes the map with a profile. -/
theorem radialFun_leftInverse {h g : ℝ → ℝ} (h0 : h 0 = 0) (hm : StrictMono h)
    (hgh : ∀ x, g (h x) = x) (x : EuclideanSpace ℝ (Fin 3)) :
    radialFun g (radialFun h x) = x := by
  set q := x 0 ^ 2 + x 1 ^ 2 with hq
  rcases eq_or_lt_of_le (add_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1))) with e | e
  · have e0 : x 0 = 0 := by nlinarith [sq_nonneg (x 1)]
    have e1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0)]
    ext i
    fin_cases i <;> simp [radialFun, e0, e1]
  · have hρ : 0 < √q := Real.sqrt_pos.2 e
    have hh : 0 < h (√q) := h0 ▸ hm hρ
    have ha : radialFactor h q = h (√q) / √q := by
      rw [radialFactor]; field_simp; ring
    have hsq : (radialFactor h q * x 0) ^ 2 + (radialFactor h q * x 1) ^ 2 = h (√q) ^ 2 := by
      rw [mul_pow, mul_pow, ← mul_add, ← hq, ha, div_pow, Real.sq_sqrt e.le, div_mul_cancel₀ _ e.ne']
    have hb : radialFactor g (h (√q) ^ 2) * radialFactor h q = 1 := by
      rw [radialFactor, Real.sqrt_sq hh.le, hgh, ha]
      field_simp
      ring
    ext i
    fin_cases i <;> simp [radialFun, ← hq, hsq, ← mul_assoc, hb]

/-- A profile that is the identity up to `c` gives a smooth map of space. -/
theorem contDiff_radialFun_family {h : ℝ → ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => h p.1 p.2) (hid : ∀ u, ∀ x ≤ c, h u x = x) :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => radialFun (h p.1) p.2 := by
  have hf : ContDiff ℝ ∞ fun p : ℝ × ℝ => radialFactor (h p.1) p.2 := by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨u, q⟩
    rcases lt_or_ge q (c ^ 2) with hq | hq
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds hq] with p hp
      rw [radialFactor, hid, sub_self, zero_div, add_zero]
      calc √p.2 ≤ √(c ^ 2) := Real.sqrt_le_sqrt (le_of_lt hp)
        _ = c := Real.sqrt_sq hc.le
    · have hq0 : q ≠ 0 := (lt_of_lt_of_le (pow_pos hc 2) hq).ne'
      have hsq : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => √p.2) (u, q) := contDiffAt_snd.sqrt hq0
      exact contDiffAt_const.add (((hs.contDiffAt.comp (u, q) (contDiffAt_fst.prodMk hsq)).sub
        hsq).div hsq (Real.sqrt_ne_zero'.2 (lt_of_lt_of_le (pow_pos hc 2) hq)))
  have hx : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.2 i := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have ha : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
      radialFactor (h p.1) (p.2 0 ^ 2 + p.2 1 ^ 2) :=
    hf.comp (contDiff_fst.prodMk (((hx 0).pow 2).add ((hx 1).pow 2)))
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa [radialFun] using ha.mul (hx 0)
  · simpa [radialFun] using ha.mul (hx 1)
  · simpa [radialFun] using hx 2

/-- A smooth function with positive derivative and bounded displacement has a smooth inverse. -/
theorem exists_smooth_inverse {h : ℝ → ℝ} (hs : ContDiff ℝ ∞ h) (hd : ∀ x, 0 < deriv h x) {C : ℝ}
    (hC : ∀ x, |h x - x| ≤ C) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ StrictMono g ∧ (∀ x, g (h x) = x) ∧ ∀ x, h (g x) = x := by
  have hm : StrictMono h := strictMono_of_deriv_pos hd
  have hsurj : Surjective h := hs.continuous.surjective
    (Filter.tendsto_atTop_mono (fun x => by simp only [id_eq]; linarith [(abs_le.1 (hC x)).1])
      (Filter.tendsto_atTop_add_const_right _ (-C) Filter.tendsto_id))
    (Filter.tendsto_atBot_mono (fun x => by simp only [id_eq]; linarith [(abs_le.1 (hC x)).2])
      (Filter.tendsto_atBot_add_const_right _ C Filter.tendsto_id))
  set e := (hm.orderIsoOfSurjective h hsurj).toHomeomorph
  exact ⟨e.symm, Homeomorph.contDiff_symm_deriv e (fun x => (hd x).ne')
    (fun x => ((hs.differentiable (by simp)) x).hasDerivAt) hs,
    (hm.orderIsoOfSurjective h hsurj).symm.strictMono, e.symm_apply_apply, e.apply_symm_apply⟩

/-- **A change of the radii.**  A profile with positive derivative and bounded displacement that
is the identity up to `c > 0` extends to an isotopy of space. -/
theorem exists_radial_isotopy {h : ℝ → ℝ} (hs : ContDiff ℝ ∞ h) (hd : ∀ x, 0 < deriv h x) {c C : ℝ}
    (hc : 0 < c) (hid : ∀ x ≤ c, h x = x) (hC : ∀ x, |h x - x| ≤ C) :
    ∃ H : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      IsAmbientIsotopyRel ∅ H ∧ ∀ p θ, 0 < p.1 → H 1 (cyl p θ) = cyl (h p.1, p.2) θ := by
  let τ : ℝ → ℝ := Real.smoothTransition
  let f : ℝ → ℝ → ℝ := fun u x => x + τ u * (h x - x)
  have hfs : ContDiff ℝ ∞ fun p : ℝ × ℝ => f p.1 p.2 :=
    contDiff_snd.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      ((hs.comp contDiff_snd).sub contDiff_snd))
  have hfid : ∀ u, ∀ x ≤ c, f u x = x := fun u x hx => by simp [f, hid x hx]
  have hτ : ∀ u, 0 ≤ τ u ∧ τ u ≤ 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hfd : ∀ u x, 0 < deriv (f u) x := fun u x => by
    have h1 : HasDerivAt (f u) (1 + τ u * (deriv h x - 1)) x :=
      (hasDerivAt_id x).add ((((hs.differentiable (by simp)) x).hasDerivAt.sub
        (hasDerivAt_id x)).const_mul (τ u))
    rw [h1.deriv]
    rcases le_or_gt 1 (deriv h x) with h' | h'
    · nlinarith [(hτ u).1]
    · nlinarith [hd x, mul_le_of_le_one_left (sub_nonneg.2 h'.le) (hτ u).2]
  have hfC : ∀ u x, |f u x - x| ≤ C := fun u x => by
    simp only [f, add_sub_cancel_left, abs_mul, abs_of_nonneg (hτ u).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hτ u).2).trans (hC x)
  have hfu : ∀ u, ContDiff ℝ ∞ (f u) := fun u =>
    contDiff_id.add (contDiff_const.mul (hs.sub contDiff_id))
  have h1 : f 1 = h := funext fun x => by simp [f, τ]
  refine ⟨fun u => radialFun (f u), ⟨contDiff_radialFun_family hc hfs hfid, fun x => ?_,
    fun u => ⟨?_, by simp, mapsTo_empty _ _, fun x _ => notMem_empty _⟩⟩,
    fun p θ hp => by simp only [h1]; exact radialFun_cyl h hp θ⟩
  · ext i
    fin_cases i <;> simp [radialFun, radialFactor, f, τ]
  obtain ⟨g, hgs, hgm, hgf, hfg⟩ := exists_smooth_inverse (hfu u) (hfd u) (hfC u)
  have hgid : ∀ x ≤ c, g x = x := fun x hx => by
    conv_lhs => rw [← hfid u x hx]
    exact hgf x
  have hG : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => radialFun g p.2 :=
    contDiff_radialFun_family (h := fun _ => g) hc (hgs.comp contDiff_snd) fun _ => hgid
  have hK : ContDiff ℝ ∞ (radialFun g) := hG.comp (f := fun x => ((0 : ℝ), x))
    (contDiff_const.prodMk contDiff_id)
  exact ⟨radialFun g, hK,
    radialFun_leftInverse (hfid u 0 hc.le) (strictMono_of_deriv_pos (hfd u)) hgf,
    radialFun_leftInverse (hgid 0 hc.le) hgm hfg⟩

/-- **Translating the radii.**  For `T ≥ 0` there are increasing changes of the radii that undo
each other, the first moving all radii from `1/4` on outwards by `T`, and isotopies of space that
realise them. -/
theorem exists_radial_shift {T : ℝ} (hT : 0 ≤ T) :
    ∃ h g : ℝ → ℝ, (∀ x, g (h x) = x) ∧ (∀ x, h (g x) = x) ∧ (∀ x, 1 / 4 ≤ x → h x = x + T) ∧
      ∀ f ∈ [h, g], ContDiff ℝ ∞ f ∧ StrictMono f ∧ (∀ x, 0 < x → 0 < f x) ∧
        ∃ H : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
          IsAmbientIsotopyRel ∅ H ∧ ∀ p θ, 0 < p.1 → H 1 (cyl p θ) = cyl (f p.1, p.2) θ := by
  set h : ℝ → ℝ := fun x => x + T * step (1 / 8) (1 / 4) x with hh
  have hs : ContDiff ℝ ∞ h := contDiff_id.add (contDiff_const.mul (contDiff_step _ _))
  have hd : ∀ x, 1 ≤ deriv h x := fun x => by
    have h1 : HasDerivAt h (1 + T * deriv (step (1 / 8) (1 / 4)) x) x :=
      (hasDerivAt_id x).add
        ((((contDiff_step _ _).differentiable (by simp)) x).hasDerivAt.const_mul T)
    rw [h1.deriv]
    linarith [mul_nonneg hT ((monotone_step (α := 1 / 8) (β := 1 / 4) (by norm_num)).deriv_nonneg
      (x := x))]
  have hC : ∀ x, |h x - x| ≤ T := fun x => by
    simp only [hh, add_sub_cancel_left, abs_mul, abs_of_nonneg hT,
      abs_of_nonneg (step_nonneg _ _ x)]
    exact mul_le_of_le_one_right hT (step_le_one _ _ x)
  have hid : ∀ x ≤ 1 / 8, h x = x := fun x hx => by
    simp only [hh, step_of_le (by norm_num : (1 / 8 : ℝ) < 1 / 4) hx, mul_zero, add_zero]
  have hd0 : ∀ x, 0 < deriv h x := fun x => one_pos.trans_le (hd x)
  obtain ⟨g, hgs, hgm, hgh, hhg⟩ := exists_smooth_inverse hs hd0 hC
  have hgid : ∀ x ≤ 1 / 8, g x = x := fun x hx => by
    conv_lhs => rw [← hid x hx]
    exact hgh x
  have hgd : ∀ x, 0 < deriv g x := fun x => by
    have h1 := (((hs.differentiable (by simp)) (g x)).hasDerivAt.comp x
      ((hgs.differentiable (by simp)) x).hasDerivAt)
    have h2 : h ∘ g = id := funext hhg
    rw [h2] at h1
    have h3 := h1.unique (hasDerivAt_id x)
    exact (mul_pos_iff.1 (h3.symm ▸ one_pos)).elim (fun h => h.2)
      fun h => absurd h.1 (hd0 (g x)).not_gt
  have hgC : ∀ x, |g x - x| ≤ T := fun x => by
    conv_lhs => rw [← hhg x, abs_sub_comm]
    rw [hgh]
    exact hC (g x)
  refine ⟨h, g, hgh, hhg, fun x hx => by
      simp only [hh, step_of_ge (by norm_num : (1 / 8 : ℝ) < 1 / 4) hx, mul_one],
    fun f hf => ?_⟩
  rcases List.mem_cons.1 hf with rfl | hf
  · refine ⟨hs, strictMono_of_deriv_pos hd0, fun x hx => ?_,
      exists_radial_isotopy hs hd0 (by norm_num) hid hC⟩
    have := strictMono_of_deriv_pos hd0 hx
    rwa [hid 0 (by norm_num)] at this
  · obtain rfl := List.mem_singleton.1 hf
    refine ⟨hgs, hgm, fun x hx => ?_, exists_radial_isotopy hgs hgd (by norm_num) hgid hgC⟩
    have := hgm hx
    rwa [hgid 0 (by norm_num)] at this

end FieldTheoryResults.Orbifold

end
