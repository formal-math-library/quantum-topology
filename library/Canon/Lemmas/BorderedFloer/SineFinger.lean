/-
Bigons between a horizontal curve and its copy pushed off by the sine.
-/
import Canon.BorderedFloer.DecoratedCurve
import Canon.Lemmas.BorderedFloer.CosFactor
import Canon.Lemmas.BorderedFloer.PlaneArea
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A curve and a finger pushed off it

The horizontal curve and its copy pushed off by the sine meet at the half periods.  A map of the
lens that preserves the orientation, avoids the lattice and runs along the two curves goes from an
even crossing to one of the two neighbouring ones; weighted areas with the weight on either lobe
show this, and there are such maps.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedFloer.SineFinger.exists_lobe`: the two maps of the lens.
* `BorderedFloer.SineFinger.bigon_classification`: there are no others.
* `BorderedFloer.SineFinger.finsum_two`: a sum over the periods has the two terms of the lobes.
-/

open Set Real
open scoped ContDiff Topology

noncomputable section

namespace BorderedFloer.SineFinger

open PlaneArea

/-- The horizontal curve through the centre of the square. -/
def level (t : ℝ) : ℝ × ℝ := (1 / 2 + t, 1 / 2)

/-- The horizontal curve pushed off by the sine. -/
def finger (t : ℝ) : ℝ × ℝ := (1 / 2 + t, 1 / 2 + sin (2 * π * t) / 8)

/-- The velocity of the horizontal curve is horizontal. -/
theorem hasDerivAt_level (t : ℝ) : HasDerivAt level (1, 0) t :=
  HasDerivAt.prodMk ((hasDerivAt_id t).const_add (1 / 2 : ℝ)) (hasDerivAt_const t (1 / 2 : ℝ))

/-- The velocity of the pushed copy. -/
theorem hasDerivAt_finger (t : ℝ) : HasDerivAt finger (1, cos (2 * π * t) * (π / 4)) t := by
  refine HasDerivAt.prodMk ((hasDerivAt_id t).const_add (1 / 2 : ℝ)) ?_
  refine ((((hasDerivAt_id t).const_mul (2 * π)).sin.div_const 8).const_add _).congr_deriv ?_
  simp; ring

/-- The pushed copy stays strictly between two rows. -/
theorem finger_snd_mem (t : ℝ) : (finger t).2 ∈ Ioo (0 : ℝ) 1 := by
  have := abs_le.1 (abs_sin_le_one (2 * π * t))
  constructor <;> simp only [finger] <;> linarith

/-- A point strictly between two rows is no lattice point. -/
theorem ne_latticePoint {x : ℝ × ℝ} (h : x.2 ∈ Ioo (0 : ℝ) 1) (q : ℤ × ℤ) : x ≠ latticePoint q := by
  rintro rfl
  simp only [latticePoint, mem_Ioo] at h
  have h1 : (0 : ℤ) < q.2 := by exact_mod_cast h.1
  have h2 : q.2 < 1 := by exact_mod_cast h.2
  omega

/-- The two bigons between the crossings of the horizontal curve and its pushed copy: one on each
side, with the parameters `0` to `σ / 2`. -/
theorem exists_lobe {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ (f : ℝ × ℝ → ℝ × ℝ) (φ ψ : ℝ → ℝ) (p : ℤ × ℤ),
      ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ ψ ∧
      φ (-1) = 0 ∧ φ 1 = σ / 2 ∧ ψ (-1) = 0 ∧ ψ 1 = σ / 2 ∧
      (∀ z ∈ {z : ℝ × ℝ | |z.2| ≤ (1 - z.1 ^ 2) / 2},
        0 < (fderiv ℝ f z (1, 0)).1 * (fderiv ℝ f z (0, 1)).2 -
            (fderiv ℝ f z (1, 0)).2 * (fderiv ℝ f z (0, 1)).1 ∧
          ∀ q, f z ≠ latticePoint q) ∧
      ∀ u ∈ Icc (-1 : ℝ) 1, f (u, -((1 - u ^ 2) / 2)) = level (φ u) ∧
        f (u, (1 - u ^ 2) / 2) = finger (ψ u) + latticePoint p := by
  obtain ⟨h, hh, hpos⟩ := CosFactor.exists_cos_factor
  let f : ℝ × ℝ → ℝ × ℝ := fun z =>
    (1 / 2 + σ * (z.1 + 1) / 4, 1 / 2 + σ / 8 * (z.2 + (1 - z.1 ^ 2) / 2) * h z.1)
  have hf : ContDiff ℝ ∞ f := by
    have : ContDiff ℝ ∞ fun z : ℝ × ℝ => h z.1 := hh.comp contDiff_fst
    exact ContDiff.prodMk (by fun_prop) (contDiff_const.add ((by fun_prop : ContDiff ℝ ∞
      fun z : ℝ × ℝ => σ / 8 * (z.2 + (1 - z.1 ^ 2) / 2)).mul this))
  have hu : ∀ z ∈ {z : ℝ × ℝ | |z.2| ≤ (1 - z.1 ^ 2) / 2}, z.1 ∈ Icc (-1 : ℝ) 1 := fun z hz => by
    have h1 : 0 ≤ (1 - z.1 ^ 2) / 2 := (abs_nonneg _).trans hz
    constructor <;> nlinarith
  refine ⟨f, fun u => σ * (u + 1) / 4, fun u => σ * (u + 1) / 4, 0, hf, by fun_prop, by fun_prop,
    by ring, by ring, by ring, by ring, fun z hz => ⟨?_, fun q => ne_latticePoint ?_ q⟩,
    fun u hu' => ?_⟩
  · have hD := (hf.differentiable (by simp) z).hasFDerivAt
    have hx : fderiv ℝ f z (0, 1) = (0, σ / 8 * h z.1) := by
      have hline : HasDerivAt (fun v : ℝ => (z.1, v)) ((0, 1) : ℝ × ℝ) z.2 :=
        HasDerivAt.prodMk (hasDerivAt_const _ _) (hasDerivAt_id _)
      have hY := ((((hasDerivAt_id z.2).add_const ((1 - z.1 ^ 2) / 2)).const_mul (σ / 8)).mul_const
        (h z.1)).const_add (1 / 2 : ℝ)
      simp only [id_eq, mul_one] at hY
      exact (hD.comp_hasDerivAt z.2 hline).unique
        (HasDerivAt.prodMk (hasDerivAt_const z.2 (1 / 2 + σ * (z.1 + 1) / 4)) hY)
    have hy : (fderiv ℝ f z (1, 0)).1 = σ / 4 := by
      have hline : HasDerivAt (fun u : ℝ => (u, z.2)) ((1, 0) : ℝ × ℝ) z.1 :=
        HasDerivAt.prodMk (hasDerivAt_id _) (hasDerivAt_const _ _)
      refine (hD.fst.comp_hasDerivAt z.1 hline).unique ?_
      have := ((((hasDerivAt_id z.1).add_const 1).const_mul σ).div_const 4).const_add (1 / 2 : ℝ)
      simp only [mul_one, id_eq] at this
      exact this
    have := (hpos z.1 (hu z hz)).1
    simp only [hx, hy]
    rcases hσ with rfl | rfl <;> linarith
  · obtain ⟨hp, he⟩ := hpos z.1 (hu z hz)
    have hb := abs_le.1 (show |z.2| ≤ (1 - z.1 ^ 2) / 2 from hz)
    have hc := cos_le_one (π / 2 * z.1)
    have b1 : 0 ≤ (z.2 + (1 - z.1 ^ 2) / 2) * h z.1 := mul_nonneg (by linarith) hp.le
    have b2 : (z.2 + (1 - z.1 ^ 2) / 2) * h z.1 ≤ 1 := by nlinarith
    rcases hσ with rfl | rfl <;> constructor <;> simp only [f] <;> linarith
  · constructor
    · refine Prod.ext ?_ ?_ <;> simp only [f, level]
      ring
    · have he := (hpos u hu').2
      refine Prod.ext ?_ ?_ <;>
        simp only [f, finger, latticePoint, Prod.fst_add, Prod.snd_add, Prod.fst_zero,
          Prod.snd_zero, Int.cast_zero, add_zero]
      rcases hσ with rfl | rfl
      · rw [show 2 * π * ((1 : ℝ) * (u + 1) / 4) = π / 2 * u + π / 2 by ring, sin_add_pi_div_two]
        linear_combination he / 8
      · rw [show 2 * π * ((-1 : ℝ) * (u + 1) / 4) = -(π / 2 * u + π / 2) by ring, sin_neg,
          sin_add_pi_div_two]
        linear_combination -he / 8

/-- The pushed copy is an immersed closed curve. -/
theorem isImmersed_finger : IsImmersedCurve finger := by
  refine ⟨⟨(show ContDiff ℝ ∞ finger by unfold finger; fun_prop).continuous, ⟨(1, 0), fun t => ?_⟩,
    fun t p => ne_latticePoint (finger_snd_mem t) p⟩, (show ContDiff ℝ ∞ finger by unfold finger; fun_prop), fun t => ?_⟩
  · simp [finger, latticePoint, mul_add, sin_add_two_pi]; ring
  · rw [(hasDerivAt_finger t).deriv]; simp

/-- The horizontal curve is an immersed closed curve. -/
theorem isImmersed_level : IsImmersedCurve level := by
  refine ⟨⟨by unfold level; fun_prop, ⟨(1, 0), fun t => by simp [level, latticePoint]; ring⟩,
    fun t p => ne_latticePoint (by norm_num [level]) p⟩, by unfold level; fun_prop, fun t => ?_⟩
  rw [(hasDerivAt_level t).deriv]; simp

/-- A square weight supported mostly on one lobe. -/
def lobeWeight (σ x : ℝ) : ℝ := (1 - σ * sin (2 * π * (x - 1 / 2))) ^ 2

/-- The primitive of the weighted height of the pushed copy. -/
def lobeIntegral (σ t : ℝ) : ℝ :=
  (-2 * cos (2 * π * t) + cos (2 * π * t) ^ 3 / 3 - σ * (2 * π * t) +
    σ * (sin (2 * π * t) * cos (2 * π * t))) / (16 * π)

/-- The weights are smooth. -/
theorem contDiff_lobeWeight (σ : ℝ) : ContDiff ℝ 1 (lobeWeight σ) := by
  unfold lobeWeight; fun_prop

/-- The weight along the pushed copy. -/
theorem lobeWeight_finger (σ t : ℝ) (k : ℤ) :
    lobeWeight σ ((finger t).1 + k) = (1 - σ * sin (2 * π * t)) ^ 2 := by
  have h : 2 * π * (1 / 2 + t + k - 1 / 2) = 2 * π * t + k * (2 * π) := by ring
  simp only [lobeWeight, finger]
  rw [h, sin_add_int_mul_two_pi]

/-- The primitive has the weighted height as derivative. -/
theorem hasDerivAt_lobeIntegral {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (t : ℝ) :
    HasDerivAt (lobeIntegral σ) ((1 - σ * sin (2 * π * t)) ^ 2 * (sin (2 * π * t) / 8)) t := by
  have hθ : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  refine (((((hθ.cos.const_mul (-2)).fun_add ((hθ.cos.fun_pow 3).div_const 3)).fun_sub
    (hθ.const_mul σ)).fun_add ((hθ.sin.fun_mul hθ.cos).const_mul σ)).div_const
    (16 * π)).congr_deriv ?_
  have hs := sin_sq_add_cos_sq (2 * π * t)
  rcases hσ with rfl | rfl <;> field_simp <;> push_cast <;> ring_nf at hs ⊢ <;>
    rw [show cos (π * t * 2) ^ 2 = 1 - sin (π * t * 2) ^ 2 by linarith] <;> ring

/-- The weights compare the lobes that a bigon or annulus sweeps. -/
theorem lobeIntegral_half_mul (σ : ℝ) (k : ℤ) :
    lobeIntegral σ (k / 2) = (-(5 / 3) * (-1) ^ k - σ * (π * k)) / (16 * π) := by
  have h : 2 * π * ((k : ℝ) / 2) = k * π := by ring
  simp only [lobeIntegral, h, sin_int_mul_pi, cos_int_mul_pi]
  rcases Int.even_or_odd k with hk | hk
  · rw [hk.neg_one_zpow]; ring
  · rw [hk.neg_one_zpow]; ring

/-- The crossings are at the half periods. -/
theorem level_eq_finger {s t : ℝ} {p : ℤ × ℤ} (h : level s = finger t + latticePoint p) :
    s = t + p.1 ∧ p.2 = 0 ∧ ∃ k : ℤ, t = k / 2 := by
  simp [level, finger, latticePoint, Prod.ext_iff] at h
  obtain ⟨h1, h2⟩ := h
  have hs := abs_le.1 (abs_sin_le_one (2 * π * t))
  have a1 : (-1 : ℝ) < p.2 := by linarith
  have a2 : (p.2 : ℝ) < 1 := by linarith
  have b1 : -1 < p.2 := by exact_mod_cast a1
  have b2 : p.2 < 1 := by exact_mod_cast a2
  have hp : p.2 = 0 := by omega
  rw [hp, Int.cast_zero] at h2
  obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 (show sin (2 * π * t) = 0 by linarith)
  exact ⟨by linarith, hp, k, mul_left_cancel₀ pi_ne_zero (by linear_combination -hk / 2)⟩

/-- The endpoints and weighted areas of a bigon between the two curves. -/
theorem bigon_constraints {f : ℝ × ℝ → ℝ × ℝ} {φ ψ : ℝ → ℝ} {p : ℤ × ℤ} {s t t' : ℝ}
    (hf : ContDiff ℝ ∞ f) (hψ : ContDiff ℝ ∞ ψ) (h1 : φ (-1) = s)
    (h3 : ψ (-1) = t) (h4 : ψ 1 = t')
    (hdet : ∀ z ∈ {z : ℝ × ℝ | |z.2| ≤ (1 - z.1 ^ 2) / 2},
      0 < (fderiv ℝ f z (1, 0)).1 * (fderiv ℝ f z (0, 1)).2 -
          (fderiv ℝ f z (1, 0)).2 * (fderiv ℝ f z (0, 1)).1 ∧
        ∀ q, f z ≠ latticePoint q)
    (hside : ∀ u ∈ Icc (-1 : ℝ) 1, f (u, -((1 - u ^ 2) / 2)) = level (φ u) ∧
      f (u, (1 - u ^ 2) / 2) = finger (ψ u) + latticePoint p) :
    t' ≠ t ∧ ∀ σ : ℝ, σ = 1 ∨ σ = -1 → lobeIntegral σ t ≤ lobeIntegral σ t' := by
  simp only [show ∀ u : ℝ, -((1 - u ^ 2) / 2) = (u ^ 2 - 1) / 2 from fun u => by ring] at hside
  have hline : ∀ u : ℝ, HasDerivAt (fun x : ℝ => (x, (1 - x ^ 2) / 2)) ((1, -u) : ℝ × ℝ) u :=
    fun u => HasDerivAt.prodMk (hasDerivAt_id u)
      ((((hasDerivAt_pow 2 u).const_sub 1).div_const 2).congr_deriv (by simp; ring))
  have hlens : ∀ u ∈ Icc (-1 : ℝ) 1, ∀ v ∈ Icc (-1 : ℝ) 1,
      ((u, v * ((1 - u ^ 2) / 2)) : ℝ × ℝ) ∈ {z : ℝ × ℝ | |z.2| ≤ (1 - z.1 ^ 2) / 2} := fun u hu v hv => by
    have hw : 0 ≤ (1 - u ^ 2) / 2 := by nlinarith [hu.1, hu.2]
    simp only [mem_ofPred_eq, abs_le]
    constructor <;> nlinarith [hv.1, hv.2]
  have hp2 : p.2 = 0 := by
    have e := hside (-1) (by norm_num)
    norm_num [h1, h3] at e
    exact (level_eq_finger (e.1.symm.trans e.2)).2.1
  refine ⟨fun hne => ?_, fun σ hσ => ?_⟩
  · obtain ⟨u, hu, hu'⟩ := exists_deriv_eq_zero (f := ψ) (a := -1) (b := 1) (by norm_num)
      hψ.continuous.continuousOn (by rw [h3, h4, hne])
    have hu1 := Ioo_subset_Icc_self hu
    have e1 := ((hf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt u (hline u)
    have e2 : HasDerivAt (fun x => finger (ψ x) + latticePoint p) (0 : ℝ × ℝ) u := by
      have := ((hasDerivAt_finger (ψ u)).scomp u
        (hψ.differentiable (by simp) u).hasDerivAt).add_const (latticePoint p)
      simpa [hu', Function.comp_def] using this
    have e3 := e1.unique (e2.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hu) fun x hx => (hside x (Ioo_subset_Icc_self hx)).2))
    have hsum : ((1, -u) : ℝ × ℝ) = (1, 0) + (-u) • (0, 1) := by simp
    rw [hsum, map_add, map_smul] at e3
    have hm := hlens u hu1 1 (by norm_num)
    rw [one_mul] at hm
    have hd := (hdet _ hm).1
    have e4 : fderiv ℝ f (u, (1 - u ^ 2) / 2) (1, 0) =
        u • fderiv ℝ f (u, (1 - u ^ 2) / 2) (0, 1) := by
      rw [eq_neg_of_add_eq_zero_left e3, neg_smul, neg_neg]
    simp only [e4, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hd
    linarith
  let F : ℝ × ℝ → ℝ × ℝ := fun z => f (z.1, z.2 * ((1 - z.1 ^ 2) / 2))
  have hF : ContDiff ℝ ∞ F := hf.comp (by fun_prop)
  have hFd : ∀ (z : ℝ × ℝ), Differentiable ℝ F := fun _ => hF.differentiable (by simp)
  have hD : ∀ z : ℝ × ℝ, HasFDerivAt F (fderiv ℝ F z) z := fun z => (hFd z z).hasFDerivAt
  have hD0 : ∀ u v, fderiv ℝ F (u, v) (0, 1) =
      ((1 - u ^ 2) / 2) • fderiv ℝ f (u, v * ((1 - u ^ 2) / 2)) (0, 1) := fun u v => by
    have l1 : HasDerivAt (fun x : ℝ => (u, x)) ((0, 1) : ℝ × ℝ) v :=
      HasDerivAt.prodMk (hasDerivAt_const _ _) (hasDerivAt_id _)
    have l2 : HasDerivAt (fun x : ℝ => (u, x * ((1 - u ^ 2) / 2)))
        ((0, (1 - u ^ 2) / 2) : ℝ × ℝ) v :=
      HasDerivAt.prodMk (hasDerivAt_const _ _) (by simpa using (hasDerivAt_id v).mul_const ((1 - u ^ 2) / 2))
    rw [← map_smul, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
    exact ((hD _).comp_hasDerivAt v l1).unique
      ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt v l2)
  have hD1 : ∀ u v, fderiv ℝ F (u, v) (1, 0) = fderiv ℝ f (u, v * ((1 - u ^ 2) / 2)) (1, 0) +
      (-(v * u)) • fderiv ℝ f (u, v * ((1 - u ^ 2) / 2)) (0, 1) := fun u v => by
    have l1 : HasDerivAt (fun x : ℝ => (x, v)) ((1, 0) : ℝ × ℝ) u :=
      HasDerivAt.prodMk (hasDerivAt_id _) (hasDerivAt_const _ _)
    have l2 : HasDerivAt (fun x : ℝ => (x, v * ((1 - x ^ 2) / 2)))
        ((1, -(v * u)) : ℝ × ℝ) u :=
      HasDerivAt.prodMk (hasDerivAt_id u) (((((hasDerivAt_pow 2 u).const_sub 1).div_const 2).const_mul
        v).congr_deriv (by simp; ring))
    rw [← map_smul, ← map_add]
    refine ((hD _).comp_hasDerivAt u l1).unique
      (((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u l2).congr_deriv ?_)
    simp
  have hjac : ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, 0 ≤ jacobian F z := fun ⟨u, v⟩ ⟨hu, hv⟩ => by
    have hd := (hdet _ (hlens u hu v hv)).1
    simp only [jacobian, hD0, hD1, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hd ⊢
    nlinarith [hu.1, hu.2, mul_nonneg (show (0 : ℝ) ≤ (1 - u ^ 2) / 2 by nlinarith [hu.1, hu.2])
      hd.le]
  have hI := boundary_integral_nonneg (F := F) (a := lobeWeight σ) (hF.of_le (WithTop.coe_le_coe.2 le_top))
    (contDiff_lobeWeight σ) (fun x => sq_nonneg _) (1 / 2) (by norm_num : (-1 : ℝ) ≤ 1)
    (by norm_num : (-1 : ℝ) ≤ 1) hjac
  have hzero : ∀ u : ℝ, u = 1 ∨ u = -1 → ∀ v,
      boundaryTerm F (lobeWeight σ) (1 / 2) (0, 1) (u, v) = 0 := fun u hu v => by
    rcases hu with rfl | rfl <;> simp [boundaryTerm, hD0]
  have hbot : ∀ u ∈ Icc (-1 : ℝ) 1,
      boundaryTerm F (lobeWeight σ) (1 / 2) (1, 0) (u, -1) = 0 := fun u hu => by
    have : F (u, -1) = level (φ u) := by
      rw [← (hside u hu).1]; simp only [F]; ring_nf
    simp [boundaryTerm, this, level]
  have htop : ∀ u ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (fun u => lobeIntegral σ (ψ u))
        (boundaryTerm F (lobeWeight σ) (1 / 2) (1, 0) (u, 1)) u := fun u hu => by
    have hu1 := Ioo_subset_Icc_self hu
    have hval : F (u, 1) = finger (ψ u) + latticePoint p := by
      rw [← (hside u hu1).2]; simp [F]
    have l1 : HasDerivAt (fun x : ℝ => (x, (1 : ℝ))) ((1, 0) : ℝ × ℝ) u :=
      HasDerivAt.prodMk (hasDerivAt_id _) (hasDerivAt_const _ _)
    have hψd := (hψ.differentiable (by simp) u).hasDerivAt
    have e : fderiv ℝ F (u, 1) (1, 0) =
        deriv ψ u • ((1, cos (2 * π * ψ u) * (π / 4)) : ℝ × ℝ) :=
      ((hD _).comp_hasDerivAt u l1).unique
        ((((hasDerivAt_finger (ψ u)).scomp u hψd).add_const (latticePoint p)).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hu) fun x hx => by
            simp [F, (hside x (Ioo_subset_Icc_self hx)).2]))
    refine ((hasDerivAt_lobeIntegral hσ (ψ u)).comp u hψd).congr_deriv ?_
    simp only [boundaryTerm, hval, e, Prod.fst_add, Prod.snd_add, latticePoint, hp2, Int.cast_zero,
      add_zero, lobeWeight_finger, Prod.smul_fst, smul_eq_mul, mul_one]
    simp only [finger]
    ring
  have hcont : Continuous fun u : ℝ => boundaryTerm F (lobeWeight σ) (1 / 2) (1, 0) (u, 1) :=
    (contDiff_boundaryTerm (hF.of_le (WithTop.coe_le_coe.2 le_top)) (contDiff_lobeWeight σ) _ _).continuous.comp
      (by fun_prop)
  have hW : Continuous fun u => lobeIntegral σ (ψ u) := by
    have := hψ.continuous
    unfold lobeIntegral; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hW.continuousOn htop
    (hcont.intervalIntegrable _ _), h3, h4,
    intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))
      (fun u hu => hbot u (by rwa [uIcc_of_le (by norm_num)] at hu))] at hI
  simp only [hzero 1 (Or.inl rfl), hzero (-1) (Or.inr rfl), intervalIntegral.integral_zero,
    sub_zero] at hI
  linarith

/-- Every map of the lens between the curves is one of the two: it moves both parameters alike,
starts at an even crossing and ends at a neighbouring one. -/
theorem bigon_classification {f : ℝ × ℝ → ℝ × ℝ} {φ ψ : ℝ → ℝ} {p : ℤ × ℤ} {s s' t t' : ℝ}
    {k j : ℤ} (ht : t = k / 2) (ht' : t' = j / 2) (hf : ContDiff ℝ ∞ f) (hψ : ContDiff ℝ ∞ ψ) (h1 : φ (-1) = s) (h2 : φ 1 = s')
    (h3 : ψ (-1) = t) (h4 : ψ 1 = t')
    (hdet : ∀ z ∈ {z : ℝ × ℝ | |z.2| ≤ (1 - z.1 ^ 2) / 2},
      0 < (fderiv ℝ f z (1, 0)).1 * (fderiv ℝ f z (0, 1)).2 -
          (fderiv ℝ f z (1, 0)).2 * (fderiv ℝ f z (0, 1)).1 ∧
        ∀ q, f z ≠ latticePoint q)
    (hside : ∀ u ∈ Icc (-1 : ℝ) 1, f (u, -((1 - u ^ 2) / 2)) = level (φ u) ∧
      f (u, (1 - u ^ 2) / 2) = finger (ψ u) + latticePoint p) :
    s' - s = t' - t ∧ Even k ∧ (j = k + 1 ∨ j = k - 1) := by
  obtain ⟨hne, hW⟩ := bigon_constraints hf hψ h1 h3 h4 hdet hside
  refine ⟨?_, ?_⟩
  · have e1 := hside (-1) (by norm_num)
    have e2 := hside 1 (by norm_num)
    norm_num [h1, h3] at e1
    norm_num [h2, h4] at e2
    rw [(level_eq_finger (e1.1.symm.trans e1.2)).1, (level_eq_finger (e2.1.symm.trans e2.2)).1]
    ring
  have hjk : j ≠ k := fun e => hne (by rw [ht, ht', e])
  have hd : j - k ≠ 0 := sub_ne_zero.2 hjk
  have hpi := pi_gt_three
  have hp := pi_pos
  have key : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      σ * (π * ((j : ℝ) - k)) ≤ 5 / 3 * ((-1) ^ k - (-1) ^ j) := fun σ hσ => by
    have := hW σ hσ
    rw [ht, ht', lobeIntegral_half_mul, lobeIntegral_half_mul,
      div_le_div_iff_of_pos_right (by positivity)] at this
    linarith
  have k1 := key 1 (Or.inl rfl)
  have k2 := key (-1) (Or.inr rfl)
  have hnp : 1 ≤ j - k ∨ j - k ≤ -1 := by omega
  rcases Int.even_or_odd k with hk | hk <;> rcases Int.even_or_odd j with hj | hj <;>
    rw [hk.neg_one_zpow, hj.neg_one_zpow] at k1 k2
  · exfalso
    rcases hnp with h | h
    · have : (1 : ℝ) ≤ (j : ℝ) - k := by exact_mod_cast h
      nlinarith
    · have : (j : ℝ) - k ≤ -1 := by exact_mod_cast h
      nlinarith
  · refine ⟨hk, ?_⟩
    have u1 : (j : ℝ) - k < 2 := by nlinarith
    have u2 : -2 < (j : ℝ) - k := by nlinarith
    have v1 : j - k < 2 := by exact_mod_cast u1
    have v2 : -2 < j - k := by exact_mod_cast u2
    omega
  · exfalso
    rcases hnp with h | h
    · have : (1 : ℝ) ≤ (j : ℝ) - k := by exact_mod_cast h
      nlinarith
    · have : (j : ℝ) - k ≤ -1 := by exact_mod_cast h
      nlinarith
  · exfalso
    rcases hnp with h | h
    · have : (1 : ℝ) ≤ (j : ℝ) - k := by exact_mod_cast h
      nlinarith
    · have : (j : ℝ) - k ≤ -1 := by exact_mod_cast h
      nlinarith


/-- A sum over the shifts by whole periods of the terms with a map of the lens from the crossing
`(0, 0)` to a translate of `(1 / 2, 1 / 2)` has the two terms of the lobes. -/
theorem finsum_two {P : ℝ → ℝ → ℝ → ℝ → Prop} [∀ n : ℤ × ℤ, Decidable (P 0 (1 / 2 + n.1) 0 (1 / 2 + n.2))]
    (h : ∀ s s' t t', P s s' t t' ↔ ∃ (f : ℝ × ℝ → ℝ × ℝ) (φ ψ : ℝ → ℝ) (p : ℤ × ℤ),
      ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ ψ ∧
      φ (-1) = s ∧ φ 1 = s' ∧ ψ (-1) = t ∧ ψ 1 = t' ∧
      (∀ z ∈ {z : ℝ × ℝ | |z.2| ≤ (1 - z.1 ^ 2) / 2},
        0 < (fderiv ℝ f z (1, 0)).1 * (fderiv ℝ f z (0, 1)).2 -
            (fderiv ℝ f z (1, 0)).2 * (fderiv ℝ f z (0, 1)).1 ∧
          ∀ q, f z ≠ latticePoint q) ∧
      ∀ u ∈ Icc (-1 : ℝ) 1, f (u, -((1 - u ^ 2) / 2)) = level (φ u) ∧
        f (u, (1 - u ^ 2) / 2) = finger (ψ u) + latticePoint p)
    {M : Type*} [AddCommMonoid M] (w : ℤ × ℤ → M) :
    (∑ᶠ n : ℤ × ℤ, if P 0 (1 / 2 + n.1) 0 (1 / 2 + n.2) then w n else 0) =
      w (0, 0) + w (-1, -1) := by
  rw [finsum_eq_sum_of_support_subset _ (s := {(0, 0), (-1, -1)}) fun n hn => ?_,
    Finset.sum_pair (by decide)]
  · rw [if_pos, if_pos]
    · exact (h _ _ _ _).2 (by
        convert exists_lobe (σ := -1) (Or.inr rfl) using 10 <;> norm_num)
    · exact (h _ _ _ _).2 (by
        convert exists_lobe (σ := 1) (Or.inl rfl) using 10 <;> norm_num)
  · by_contra hn'
    refine hn (if_neg fun hP => hn' ?_)
    obtain ⟨f, φ, ψ, p, hf, -, hψ, h1, h2, h3, h4, hdet, hside⟩ := (h _ _ _ _).1 hP
    obtain ⟨hst, -, hj⟩ := bigon_classification (k := 0) (j := 1 + 2 * n.2) (by norm_num)
      (by push_cast; ring) hf hψ h1 h2 h3 h4 hdet hside
    have he : n.1 = n.2 := by exact_mod_cast (by linarith : (n.1 : ℝ) = n.2)
    obtain ⟨i, j⟩ := n
    obtain rfl : i = j := he
    rcases hj with hj | hj
    · obtain rfl : i = 0 := by simp only at hj; omega
      simp
    · obtain rfl : i = -1 := by simp only at hj; omega
      simp

end BorderedFloer.SineFinger
