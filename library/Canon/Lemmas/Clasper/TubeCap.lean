/-
Extending a circle-valued function across the core of the standard solid torus.
-/
import Canon.Lemmas.Clasper.StdTube
import Canon.Lemmas.Jordan.CurveIsotopy
import Canon.Lemmas.Topology.CircleDegree
import Canon.Lemmas.Knot.CircleWinding

/-!
# Capping a circle-valued function at a core

A continuous circle-valued function on a set minus the core of the standard solid torus extends
across the core, after a change inside a thin solid torus, as soon as it has degree `0` along a
meridian.

## Main results

* `Clasper.tubeDir`, `Clasper.tubeDisc`: the coordinates of the standard solid torus.
* `Clasper.exists_cap_stdTube`: the extension.
-/

open Set Topology Filter
open scoped Real

noncomputable section

namespace Clasper

/-- The angle of a point of the model space about the vertical axis of the standard core. -/
def tubeDir (p : ℝ × ℂ) : Circle := Jordan.dir (p.2 - 1)

/-- The disc coordinate of a point of the model space with respect to the standard core: on the
standard solid torus it inverts `Clasper.stdTube`. -/
def tubeDisc (p : ℝ × ℂ) : ℂ :=
  ⟨20 * (‖p.2 - 1‖ - 2), -20 * (p.1 + ((tubeDir p : ℂ) ^ 3).im / 4)⟩

/-- The imaginary part of the cube of `exp (t i)` is `sin (3 t)`. -/
theorem im_exp_pow_three (t : ℝ) :
    (((Circle.exp t : Circle) : ℂ) ^ 3).im = Real.sin (3 * t) := by
  rw [Circle.coe_exp, ← Complex.exp_nat_mul,
    show ((3 : ℕ) : ℂ) * ((t : ℂ) * Complex.I) = ((3 * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_im]

/-- The two coordinates on the standard solid torus invert its parametrisation. -/
theorem tubeDir_stdTube (t : ℝ) {w : ℂ} (hw : -40 < w.re) :
    tubeDir (stdTube (t, w)) = Circle.exp t ∧ tubeDisc (stdTube (t, w)) = w := by
  have hρ : 0 < 2 + w.re / 20 := by linarith
  have e : (stdTube (t, w)).2 - 1 =
      ((2 + w.re / 20 : ℝ) : ℂ) * ((Circle.exp t : Circle) : ℂ) := by
    simp [stdTube, Circle.coe_exp]
  have hd : tubeDir (stdTube (t, w)) = Circle.exp t := by
    rw [tubeDir, e, Jordan.dir_ofReal_mul hρ]
  refine ⟨hd, Complex.ext ?_ ?_⟩
  · show 20 * (‖(stdTube (t, w)).2 - 1‖ - 2) = w.re
    rw [e, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    ring
  · show -20 * ((stdTube (t, w)).1 + ((tubeDir (stdTube (t, w)) : ℂ) ^ 3).im / 4) = w.im
    rw [hd, im_exp_pow_three, (stdTube_coords t w).1]
    ring

/-- A point whose disc coordinate has real part above `-40` is the point of the standard solid
torus with its coordinates. -/
theorem exists_eq_stdTube {p : ℝ × ℂ} (hp : -40 < (tubeDisc p).re) :
    ∃ t : ℝ, Circle.exp t = tubeDir p ∧ stdTube (t, tubeDisc p) = p := by
  obtain ⟨t, ht⟩ := Circle.exp_surjective (tubeDir p)
  have h1 : (-40 : ℝ) < 20 * (‖p.2 - 1‖ - 2) := hp
  have hne : p.2 - 1 ≠ 0 := fun h => by rw [h, norm_zero] at h1; linarith
  refine ⟨t, ht, Prod.ext ?_ ?_⟩
  · rw [(stdTube_coords t _).1, ← im_exp_pow_three, ht]
    show -(((tubeDir p : ℂ) ^ 3).im / 4) - (-20 * (p.1 + ((tubeDir p : ℂ) ^ 3).im / 4)) / 20 = p.1
    ring
  · show 1 + ((2 + (20 * (‖p.2 - 1‖ - 2)) / 20 : ℝ) : ℂ) * Complex.exp ((t : ℂ) * Complex.I) = p.2
    rw [← Circle.coe_exp, ht, tubeDir,
      show (2 + 20 * (‖p.2 - 1‖ - 2) / 20 : ℝ) = ‖p.2 - 1‖ by ring, Jordan.norm_mul_dir hne]
    ring

/-- The angle is continuous off the vertical axis through `1`. -/
theorem continuousOn_tubeDir : ContinuousOn tubeDir {p : ℝ × ℂ | p.2 ≠ 1} :=
  Jordan.continuousOn_dir.comp (by fun_prop : Continuous fun p : ℝ × ℂ => p.2 - 1).continuousOn
    fun _ hp => sub_ne_zero.2 hp

/-- The disc coordinate is continuous off the vertical axis through `1`. -/
theorem continuousOn_tubeDisc : ContinuousOn tubeDisc {p : ℝ × ℂ | p.2 ≠ 1} := by
  have h : tubeDisc = fun p : ℝ × ℂ => ((20 * (‖p.2 - 1‖ - 2) : ℝ) : ℂ) +
      ((-20 * (p.1 + ((tubeDir p : ℂ) ^ 3).im / 4) : ℝ) : ℂ) * Complex.I := by
    funext p
    apply Complex.ext <;> simp [tubeDisc]
  have hd : ContinuousOn (fun p => (tubeDir p : ℂ)) {p : ℝ × ℂ | p.2 ≠ 1} :=
    continuous_subtype_val.comp_continuousOn continuousOn_tubeDir
  rw [h]
  refine ((Complex.continuous_ofReal.comp (by fun_prop)).continuousOn).add ?_
  refine (Complex.continuous_ofReal.comp_continuousOn ?_).mul continuousOn_const
  exact continuousOn_const.mul (continuousOn_fst.add
    (((Complex.continuous_im.comp_continuousOn (hd.pow 3))).div_const 4))

/-- The core of the standard solid torus is closed. -/
theorem isClosed_range_stdTube_core : IsClosed (range fun t : ℝ => stdTube (t, 0)) := by
  have hper : Function.Periodic (fun t : ℝ => stdTube (t, 0)) (2 * π) := fun t => by
    have he : Complex.exp ((t + 2 * π : ℝ) * Complex.I) = Complex.exp ((t : ℂ) * Complex.I) := by
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    show stdTube (t + 2 * π, 0) = stdTube (t, 0)
    unfold stdTube
    simp only [he, mul_add, show 3 * (2 * π) = (3 : ℕ) * (2 * π) by simp,
      Real.sin_add_nat_mul_two_pi]
  rw [← hper.image_Icc (by positivity) 0]
  exact (isCompact_Icc.image (contDiff_stdTube.continuous.comp (by fun_prop))).isClosed

/-- A circle-valued function on the torus which is `1` on the first circle and has degree `0`
on one fibre has a logarithm which is `0` on the first circle. -/
theorem exists_log_torus (F : C(Circle × Circle, Circle)) (h1 : ∀ z, F (z, 1) = 1)
    (hdeg : Circle.degree ⟨fun v => F (1, v), by fun_prop⟩ = 0) :
    ∃ D : C(Circle × Circle, ℝ), (∀ q, Circle.exp (D q) = F q) ∧ ∀ z, D (z, 1) = 0 := by
  obtain ⟨G₀, hG₀⟩ := Circle.exists_lift_plane
    ⟨fun q => F (Circle.exp q.1, Circle.exp q.2), by fun_prop⟩
  obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq
    (F := fun s => G₀ (s, 0)) (G := fun _ : ℝ => (0 : ℝ)) (by fun_prop) continuous_const
    fun s => by rw [hG₀]; simp [h1]
  let G : C(ℝ × ℝ, ℝ) := ⟨fun q => G₀ q - m * (2 * π), by fun_prop⟩
  have hG : ∀ q, Circle.exp (G q) = F (Circle.exp q.1, Circle.exp q.2) := fun q => by
    show Circle.exp (G₀ q - m * (2 * π)) = _
    rw [Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one]
    exact hG₀ q
  have hG0 : ∀ s, G (s, 0) = 0 := fun s => by
    show G₀ (s, 0) - m * (2 * π) = 0
    rw [hm s]; ring
  have hfib : ∀ b, G (0, b + 2 * π) = G (0, b) := fun b => by
    have := Circle.lift_add_two_pi (f := ⟨fun v => F (1, v), by fun_prop⟩)
      (F := fun b => G (0, b)) (by fun_prop) (fun b => by simp [hG]) b
    simpa [hdeg] using this
  obtain ⟨m₂, hm₂⟩ := Circle.exists_int_of_exp_eq
    (F := fun q : ℝ × ℝ => G (q.1, q.2 + 2 * π)) (G := G) (by fun_prop) G.continuous
    fun q => by simp [hG, Circle.exp_add]
  have hm₂0 : (m₂ : ℝ) * (2 * π) = 0 := by
    have := hm₂ (0, 0)
    rw [hfib] at this
    linarith
  obtain ⟨m₁, hm₁⟩ := Circle.exists_int_of_exp_eq
    (F := fun q : ℝ × ℝ => G (q.1 + 2 * π, q.2)) (G := G) (by fun_prop) G.continuous
    fun q => by simp [hG, Circle.exp_add]
  have hm₁0 : (m₁ : ℝ) * (2 * π) = 0 := by
    have := hm₁ (0, 0)
    rw [hG0] at this
    simpa [hG0] using this.symm
  have p₁ : ∀ b, Function.Periodic (fun s => G (s, b)) (2 * π) := fun b s => by
    show G (s + 2 * π, b) = G (s, b)
    rw [hm₁ (s, b), hm₁0, add_zero]
  have p₂ : ∀ s, Function.Periodic (fun b => G (s, b)) (2 * π) := fun s b => by
    show G (s, b + 2 * π) = G (s, b)
    rw [hm₂ (s, b), hm₂0, add_zero]
  have hexp : IsOpenMap (Circle.exp : ℝ → Circle) :=
    Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap
  let e : C(ℝ × ℝ, Circle × Circle) := ⟨Prod.map Circle.exp Circle.exp, by fun_prop⟩
  have hq : IsQuotientMap e :=
    (hexp.prodMap hexp).isQuotientMap e.continuous
      (Circle.exp_surjective.prodMap Circle.exp_surjective)
  have hfac : Function.FactorsThrough G e := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ hab
    obtain ⟨i, hi⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst hab)
    obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 (congrArg Prod.snd hab)
    rw [hi, hj]
    exact ((p₁ _).int_mul i a').trans ((p₂ a').int_mul j b')
  have hlift : ∀ q, hq.lift G hfac (e q) = G q := fun q =>
    congrArg (fun k : C(ℝ × ℝ, ℝ) => k q) (hq.lift_comp G hfac)
  refine ⟨hq.lift G hfac, fun q => ?_, fun z => ?_⟩
  · obtain ⟨q, rfl⟩ := hq.surjective q
    rw [hlift, hG]
    rfl
  · obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    have h2 : e (s, 0) = (Circle.exp s, 1) := by simp [e]
    rw [← h2, hlift, hG0]

/-- **Capping at a core.**  Let `g` be continuous on `U` without the core of the standard solid
torus, let the closed solid torus of radius `r` lie in `U`, and let `g` have degree `0` along
the meridian of radius `r` at the angle `0`.  Then a function continuous on all of `U` agrees
with `g` outside the open solid torus of radius `r`. -/
theorem exists_cap_stdTube {g : ℝ × ℂ → Circle} {U : Set (ℝ × ℂ)}
    (hg : ContinuousOn g (U \ range fun t : ℝ => stdTube (t, 0))) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 2) (hU : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ r → stdTube (t, w) ∈ U)
    (hdeg : ∀ m : C(Circle, Circle),
      (∀ v : Circle, m v = g (stdTube (0, (r : ℂ) * (v : ℂ)))) → Circle.degree m = 0) :
    ∃ g' : ℝ × ℂ → Circle, ContinuousOn g' U ∧
      ∀ p, (∀ (t : ℝ) (w : ℂ), ‖w‖ < r → p ≠ stdTube (t, w)) → g' p = g p := by
  classical
  set C : Set (ℝ × ℂ) := range fun t : ℝ => stdTube (t, 0) with hC
  have hre : ∀ w : ℂ, ‖w‖ ≤ r → -40 < w.re := fun w hw => by
    have := (abs_le.1 ((Complex.abs_re_le_norm w).trans hw)).1
    linarith
  let pt : Circle × Circle → ℝ × ℂ := fun q =>
    (-(((q.1 : ℂ) ^ 3).im / 4) - ((r : ℂ) * q.2).im / 20,
      1 + ((2 + ((r : ℂ) * q.2).re / 20 : ℝ) : ℂ) * (q.1 : ℂ))
  have hpt : ∀ (s : ℝ) (v : Circle), pt (Circle.exp s, v) = stdTube (s, (r : ℂ) * v) := fun s v => by
    simp only [pt, im_exp_pow_three]
    simp [stdTube, Circle.coe_exp]
  have hnr : ∀ v : Circle, ‖(r : ℂ) * v‖ = r := fun v => by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hptU : ∀ q, pt q ∈ U \ C := fun q => by
    obtain ⟨s, hs⟩ := Circle.exp_surjective q.1
    rw [show q = (Circle.exp s, q.2) by rw [hs], hpt]
    refine ⟨hU _ _ (hnr _).le, ?_⟩
    rintro ⟨t, ht⟩
    obtain ⟨h0, -⟩ := exists_int_of_stdTube_eq (by simp) (hre _ (hnr q.2).le) ht
    have := congrArg norm h0
    rw [norm_zero, hnr] at this
    linarith
  have hgpt : Continuous fun q => g (pt q) :=
    hg.comp_continuous (by fun_prop) hptU
  obtain ⟨D, hD, hD1⟩ := exists_log_torus
    ⟨fun q => g (pt q) / g (pt (q.1, 1)), hgpt.div' (hgpt.comp (by fun_prop))⟩
    (fun z => by simp) (by
      have hc : Continuous fun v : Circle => g (pt (1, v)) := hgpt.comp (by fun_prop)
      have h0 := hdeg ⟨_, hc⟩ fun v => by simp [← hpt 0 v]
      have h := Circle.degree_zpow_mul_zpow ⟨_, hc⟩
        (ContinuousMap.const _ (g (pt (1, 1)))) 1 (-1)
      rw [h0, Circle.degree_const] at h
      simp only [mul_zero, add_zero] at h
      rw [← h]
      congr 1
      ext v
      simp [div_eq_mul_inv])
  -- the cap: the logarithm is scaled by the distance from the core
  let E : Circle × ℂ → ℝ := fun q => ‖q.2‖ * D (q.1, Jordan.dir q.2)
  have hE : Continuous E := by
    refine continuous_iff_continuousAt.2 fun q => ?_
    by_cases hq : q.2 = 0
    · obtain ⟨C₀, hC₀⟩ := (isCompact_range D.continuous).isBounded.exists_norm_le
      refine Metric.continuousAt_iff'.2 fun ε hε => ?_
      have hC0 : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ _ (mem_range_self (q.1, (1 : Circle))))
      have hlim : ∀ᶠ q' in 𝓝 q, ‖q'.2‖ * (C₀ + 1) < ε :=
        (by fun_prop : Continuous fun q' : Circle × ℂ => ‖q'.2‖ * (C₀ + 1)).continuousAt
          |>.eventually_lt_const (by simp [hq, hε])
      filter_upwards [hlim] with q' hq'
      have hE0 : E q = 0 := by simp [E, hq]
      rw [hE0, Real.dist_eq, sub_zero]
      calc |E q'| = ‖q'.2‖ * |D (q'.1, Jordan.dir q'.2)| := by
            rw [abs_mul, abs_norm]
        _ ≤ ‖q'.2‖ * (C₀ + 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            have := hC₀ _ (mem_range_self (q'.1, Jordan.dir q'.2))
            rw [Real.norm_eq_abs] at this
            linarith
        _ < ε := hq'
    · refine ((continuous_norm.comp continuous_snd).continuousAt).mul ?_
      refine D.continuous.continuousAt.comp (continuousAt_fst.prodMk ?_)
      exact (Jordan.continuousOn_dir.continuousAt (isOpen_ne.mem_nhds hq)).comp continuousAt_snd
  let cap : ℝ × ℂ → Circle := fun p =>
    Circle.exp (E (tubeDir p, tubeDisc p) / r) * g (pt (tubeDir p, 1))
  refine ⟨fun p => if ‖tubeDisc p‖ < r then cap p else g p, ?_, ?_⟩
  swap
  · intro p hp
    refine if_neg fun h => ?_
    obtain ⟨t, -, ht⟩ := exists_eq_stdTube (hre _ h.le)
    exact hp t _ h ht.symm
  have hcapc : ∀ p : ℝ × ℂ, p.2 ≠ 1 → ContinuousAt cap p := fun p hp => by
    have hd := continuousOn_tubeDir.continuousAt
      ((isOpen_ne.preimage continuous_snd).mem_nhds hp)
    have hw := continuousOn_tubeDisc.continuousAt
      ((isOpen_ne.preimage continuous_snd).mem_nhds hp)
    refine (Circle.exp.continuous.continuousAt.comp
      ((hE.continuousAt.comp (hd.prodMk hw)).div_const r)).mul ?_
    exact hgpt.continuousAt.comp (f := fun p => (tubeDir p, (1 : Circle)))
      (hd.prodMk continuousAt_const)
  have hne : ∀ p : ℝ × ℂ, ‖tubeDisc p‖ ≤ r → p.2 ≠ 1 := fun p hp h1 => by
    have := hre _ hp
    simp [tubeDisc, h1] at this
    linarith
  intro p hpU
  by_cases hlt : ‖tubeDisc p‖ < r
  · have hev : ∀ᶠ p' in 𝓝 p, ‖tubeDisc p'‖ < r :=
      ((continuousOn_tubeDisc.continuousAt
        ((isOpen_ne.preimage continuous_snd).mem_nhds (hne p hlt.le))).norm).eventually_lt_const hlt
    exact ((hcapc p (hne p hlt.le)).congr (hev.mono fun p' h => (if_pos h).symm))
      |>.continuousWithinAt
  have hcore : p ∉ C := by
    rintro ⟨t, rfl⟩
    exact hlt (by rw [(tubeDir_stdTube t (by simp)).2]; simpa using hr0)
  have hgc : ContinuousWithinAt g U p :=
    (hg p ⟨hpU, hcore⟩).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin U (isClosed_range_stdTube_core.isOpen_compl.mem_nhds hcore))
  by_cases heq : ‖tubeDisc p‖ = r
  · obtain ⟨t, ht, hpe⟩ := exists_eq_stdTube (hre _ heq.le)
    have hw0 : tubeDisc p ≠ 0 := fun h => by rw [h, norm_zero] at heq; linarith
    have hpq : pt (tubeDir p, Jordan.dir (tubeDisc p)) = p := by
      rw [← ht, hpt, ← heq, Jordan.norm_mul_dir hw0, hpe]
    have hcg : cap p = g p := by
      show Circle.exp (E _ / r) * _ = _
      simp only [E, heq, mul_div_assoc]
      rw [mul_div_cancel₀ _ hr0.ne', hD]
      simp [hpq]
    refine Tendsto.if' ?_ ?_
    · simp only [if_neg hlt]
      rw [← hcg]
      exact (hcapc p (hne p heq.le)).continuousWithinAt
    · simp only [if_neg hlt]
      exact hgc
  · have hgt : r < ‖tubeDisc p‖ := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm heq)
    have hev : ∀ᶠ p' in 𝓝 p, ¬ ‖tubeDisc p'‖ < r := by
      by_cases h1 : p.2 = 1
      · have hlim : ∀ᶠ p' in 𝓝 p, 20 * (‖p'.2 - 1‖ - 2) < -r :=
          (by fun_prop : Continuous fun p' : ℝ × ℂ => 20 * (‖p'.2 - 1‖ - 2)).continuousAt
            |>.eventually_lt_const (by simp [h1]; linarith)
        filter_upwards [hlim] with p' hp' h
        have := (abs_le.1 ((Complex.abs_re_le_norm (tubeDisc p')).trans h.le)).1
        simp only [tubeDisc] at this
        linarith
      · exact (((continuousOn_tubeDisc.continuousAt
          ((isOpen_ne.preimage continuous_snd).mem_nhds h1)).norm).eventually_const_lt hgt).mono
            fun p' h => not_lt.2 h.le
    exact hgc.congr_of_eventuallyEq
      ((eventually_nhdsWithin_of_eventually_nhds hev).mono fun p' h => if_neg h) (if_neg hlt)

end Clasper
