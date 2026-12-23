/-
The direction into a tube at the side of a band that misses it.
-/
import Canon.Bridge.Proofs.Kirby.SlideSumIsotopy
import Canon.Bridge.Proofs.Kirby.SmallPushes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandSum.Exists

/-!
# Pushes off the side of a band into a tube

A loop on the boundary of a tube runs down the side `x = 1` of a flat band in a chart, and the
band misses the open tube.  The inward direction of the tube then never points into the band.  So
it can be turned, through directions that do not point into the band, to `-∂z` along the side, and
the small pushes in these directions miss the band.

## Main definitions

* `Kirby.IsSmoothTubeMap`: a smooth tube of period one.

## Main results

* `Kirby.IsSmoothTubeMap.exists_sideDirections`: directions turning from the tube to the vertical.
* `Kirby.IsSmoothTubeMap.exists_bandPush`: small pushes along them that miss the band.
-/

noncomputable section

open Set Filter Function Canon Real
open scoped Topology ContDiff

namespace Kirby

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A smooth tube of period one: an immersion of `ℝ × ℂ` that is injective up to the period. -/
structure IsSmoothTubeMap (P : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) : Prop where
  smooth : ContDiff ℝ ∞ P
  periodic : ∀ t z, P (t + 1, z) = P (t, z)
  eq_imp : ∀ p q, P p = P q → p.2 = q.2 ∧ ∃ k : ℤ, q.1 = p.1 + k
  deriv_bijective : ∀ p, Bijective (fderiv ℝ P p)

/-- The point `(1, 2 - 16 t, 0)` of the side of a band. -/
def sidePoint (t : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[1, 2 - 16 * t, 0]

/-- The side of a band is a smooth line. -/
theorem contDiff_sidePoint : ContDiff ℝ ∞ sidePoint := contDiff_euclidean.2 fun k => by
  fin_cases k
  exacts [contDiff_const, contDiff_const.sub (contDiff_const.mul contDiff_id), contDiff_const]

/-- The velocity along the side of a band. -/
theorem hasDerivAt_sidePoint (t : ℝ) :
    HasDerivAt sidePoint ((-16 : ℝ) • EuclideanSpace.single 1 1) t := by
  have e : sidePoint = fun s : ℝ =>
      (!₂[1, 2, 0] : E3) + s • ((-16 : ℝ) • EuclideanSpace.single 1 1) := funext fun s => by
    ext k
    fin_cases k <;> simp [sidePoint]
    ring
  rw [e]
  simpa using ((hasDerivAt_id t).smul_const
      ((-16 : ℝ) • (EuclideanSpace.single 1 1 : E3))).const_add
    (!₂[1, 2, 0] : E3)

/-- The square `|x| ≤ 1`, `|y| ≤ 2` of the plane of a band. -/
def innerSquare : Set (EuclideanSpace ℝ (Fin 3)) :=
  {q | |q 0| ≤ 1 ∧ |q 1| ≤ 2 ∧ q 2 = 0}

namespace IsSmoothTubeMap

variable {Q : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}

/-- A tube in another parameter of its circle. -/
theorem reparam (hQ : IsSmoothTubeMap Q) (g : CircleReparam) :
    IsSmoothTubeMap fun p => Q (g.toFun p.1, p.2) where
  smooth := hQ.smooth.comp ((g.smooth.comp contDiff_fst).prodMk contDiff_snd)
  periodic t z := by simp only [g.map_add_one, hQ.periodic]
  eq_imp p q e := by
    obtain ⟨h, k, hk⟩ := hQ.eq_imp _ _ e
    exact ⟨h, k, g.strictMono.injective (by rw [g.map_add_int]; exact hk)⟩
  deriv_bijective p := by
    have h : HasFDerivAt (fun p : ℝ × ℂ => (g.toFun p.1, p.2))
        ((deriv g.toFun p.1 • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
          (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
      ((g.differentiable p.1).hasDerivAt.comp_hasFDerivAt p hasFDerivAt_fst).prodMk hasFDerivAt_snd
    have hc : HasFDerivAt (fun p : ℝ × ℂ => Q (g.toFun p.1, p.2)) _ p :=
      (hQ.smooth.differentiable (by simp) (g.toFun p.1, p.2)).hasFDerivAt.comp p h
    rw [hc.fderiv]
    refine (hQ.deriv_bijective _).comp (Function.bijective_iff_has_inverse.2
      ⟨fun v => ((deriv g.toFun p.1)⁻¹ * v.1, v.2), fun v => ?_, fun v => ?_⟩)
    · simp [inv_mul_cancel_left₀ (g.deriv_pos p.1).ne']
    · simp [mul_inv_cancel_left₀ (g.deriv_pos p.1).ne']

/-- A parallel of a tube as an embedded loop. -/
theorem isEmbeddedLoop (hQ : IsSmoothTubeMap Q) (z : ℂ) : IsEmbeddedLoop fun t => Q (t, z) where
  smooth := hQ.smooth.comp (contDiff_id.prodMk contDiff_const)
  periodic t := hQ.periodic t z
  deriv_ne_zero t h := by
    have hd : HasDerivAt (fun t => Q (t, z)) (fderiv ℝ Q (t, z) (1, 0)) t :=
      (hQ.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))
    rw [hd.deriv] at h
    simpa using (hQ.deriv_bijective (t, z)).1 (h.trans (map_zero _).symm)
  eq_imp s t e := (hQ.eq_imp _ _ e).2

/-- **The tube side of a band.** Where a parallel of the tube is the side `x = 1` of a band that
misses the open tube, the inward direction has, in the chart, a vertical component or points away
from the band. -/
theorem direction_not_inward (hQ : IsSmoothTubeMap Q) {ψ : E3 → E3} (hψ : IsBandChart ψ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (1 / 4)) (hside : ∀ᶠ s in 𝓝 t, Q (s, 1) = ψ (sidePoint s))
    (hmiss : ∀ q ∈ innerSquare, ∀ s, ∀ z : ℂ, ‖z‖ < 1 → Q (s, z) ≠ ψ q) {d : E3}
    (hd : fderiv ℝ ψ (sidePoint t) d = fderiv ℝ Q (t, 1) (0, -1)) : d 2 ≠ 0 ∨ 0 < d 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h2, h0⟩ := hcon
  set M := fderiv ℝ Q (t, 1)
  set N := fderiv ℝ ψ (sidePoint t)
  have hvel : M (1, 0) = N ((-16 : ℝ) • EuclideanSpace.single 1 1) := by
    have h₁ : HasDerivAt (fun s => Q (s, 1)) (M (1, 0)) t :=
      (hQ.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t (1 : ℂ)))
    have h₂ : HasDerivAt (fun s => ψ (sidePoint s)) (N ((-16 : ℝ) • EuclideanSpace.single 1 1)) t :=
      (hψ.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_sidePoint t)
    exact h₁.unique (h₂.congr_of_eventuallyEq hside)
  -- a direction in the plane of the band with the same radial part
  have hN : N (d 0 • EuclideanSpace.single 0 1) = M (d 1 / 16, -1) := by
    have e : d = d 0 • EuclideanSpace.single 0 1 + (-(d 1) / 16) •
        ((-16 : ℝ) • EuclideanSpace.single 1 1 : E3) := by
      ext k
      fin_cases k <;> simp [h2]
    rw [e, map_add, map_smul _ (-(d 1) / 16), ← hvel, ← eq_sub_iff_add_eq] at hd
    rw [hd, ← map_smul, ← map_sub]
    congr 1
    simp [neg_div]
  rcases h0.eq_or_lt with h0 | h0
  · rw [h0, zero_smul, map_zero] at hN
    simpa using (hQ.deriv_bijective (t, 1)).1 (hN.symm.trans (map_zero M).symm)
  -- the segment of the band below that direction enters the tube
  let e : (ℝ × ℂ) ≃L[ℝ] E3 :=
    (LinearEquiv.ofBijective M.toLinearMap (hQ.deriv_bijective (t, 1))).toContinuousLinearEquiv
  have hMe : (e : ℝ × ℂ →L[ℝ] E3) = M := ContinuousLinearMap.ext fun v => rfl
  have hs : HasStrictFDerivAt Q (e : ℝ × ℂ →L[ℝ] E3) (t, 1) := by
    rw [hMe]
    exact hQ.smooth.contDiffAt.hasStrictFDerivAt (by simp)
  set Y : ℝ → E3 := fun h => ψ (sidePoint t + (h * d 0) • EuclideanSpace.single 0 1)
  have hY : HasDerivAt Y (M (d 1 / 16, -1)) 0 := by
    have h1 : HasDerivAt (fun h : ℝ => sidePoint t + (h * d 0) • EuclideanSpace.single 0 1)
        (d 0 • EuclideanSpace.single 0 1) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (d 0)).smul_const
        (EuclideanSpace.single 0 1 : E3)).const_add (sidePoint t)
    rw [← hN]
    exact (hψ.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq 0 h1
      (by simp)
  have hY0 : Y 0 = Q (t, 1) := by simp [Y, hside.self_of_nhds]
  set k : ℝ → ℝ × ℂ := fun h => hs.localInverse Q e (t, 1) (Y h)
  have hk0 : k 0 = (t, 1) := by simp only [k, hY0, hs.localInverse_apply_image]
  have hk : HasDerivAt k (d 1 / 16, -1) 0 := by
    have := hs.to_localInverse.hasFDerivAt.comp_hasDerivAt_of_eq 0 hY hY0.symm
    rw [← hMe] at this
    simpa [k, Function.comp_def] using this
  have hz : HasDerivAt (fun h => (k h).2.re) (-1) 0 ∧
      HasDerivAt (fun h => (k h).2.im) 0 0 := by
    have hk2 : HasDerivAt (fun h => (k h).2) (-1 : ℂ) 0 := by
      simpa [Function.comp_def] using
        (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt 0 hk
    exact ⟨by simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hk2,
      by simpa [Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hk2⟩
  have hnorm : HasDerivAt (fun h => (k h).2.re * (k h).2.re + (k h).2.im * (k h).2.im) (-2) 0 :=
    ((hz.1.fun_mul hz.1).fun_add (hz.2.fun_mul hz.2)).congr_deriv (by simp [hk0]; norm_num)
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), (k h).2.re * (k h).2.re + (k h).2.im * (k h).2.im < 1 := by
    have hsl := hnorm.hasDerivWithinAt (s := Ioi 0)
    rw [hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi] at hsl
    filter_upwards [hsl.eventually_lt_const (show (-2 : ℝ) < 0 by norm_num), self_mem_nhdsWithin]
      with h h1 (h2 : 0 < h)
    simp only [slope_def_field, hk0, sub_zero, div_neg_iff, Complex.one_re, Complex.one_im] at h1
    rcases h1 with ⟨-, h3⟩ | ⟨h3, -⟩ <;> linarith
  have hinv : ∀ᶠ h in 𝓝 (0 : ℝ), Q (k h) = Y h := by
    have := hs.eventually_right_inverse
    rw [← hY0] at this
    exact hY.continuousAt.eventually this
  have hx : ∀ᶠ h in 𝓝 (0 : ℝ), |h * d 0| ≤ 1 :=
    ((continuous_id.mul continuous_const).abs.tendsto' 0 0 (by simp)).eventually_le_const one_pos
  obtain ⟨h, ⟨hin, (hpos : 0 < h)⟩, hi, hx⟩ := ((hev.and self_mem_nhdsWithin).and
    ((hinv.and hx).filter_mono nhdsWithin_le_nhds)).exists
  refine hmiss (sidePoint t + (h * d 0) • EuclideanSpace.single 0 1) ⟨?_, ?_, ?_⟩ (k h).1 (k h).2
    ?_ hi
  · simp only [sidePoint, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    norm_num
    rw [abs_le] at hx ⊢
    constructor <;> nlinarith [hx.1, mul_neg_of_pos_of_neg hpos h0]
  · simp only [sidePoint, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    norm_num
    exact abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · simp [sidePoint]
  · rw [← Real.sqrt_one, Complex.norm_def]
    exact Real.sqrt_lt_sqrt (Complex.normSq_nonneg _) (by rwa [Complex.normSq_apply])

/-- **Directions at the side of a band.**  The inward direction of a tube at a parallel that is
the side of a band missing the open tube turns to the downward vertical of the band along the
side, through directions transverse to the parallel that do not point into the band. -/
theorem exists_sideDirections (hQ : IsSmoothTubeMap Q) {ψ : E3 → E3} (hψ : IsBandChart ψ) {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 100)
    (hside : ∀ t ∈ Icc (-δ) (1 / 4 + δ), Q (t, 1) = ψ (sidePoint t))
    (hmiss : ∀ q ∈ innerSquare, ∀ s, ∀ z : ℂ, ‖z‖ < 1 → Q (s, z) ≠ ψ q) :
    ∃ v : ℝ → ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ (uncurry v) ∧
      (∀ u, Periodic (v u) 1) ∧ (∀ t, v 0 t = fderiv ℝ Q (t, 1) (0, -1)) ∧
      (∀ u t, ∀ a r : ℝ, a • deriv (fun t => Q (t, 1)) t + r • v u t = 0 → a = 0 ∧ r = 0) ∧
      (∀ t ∈ Icc (0 : ℝ) (1 / 4), v 1 t = -Skein.Slide.chartVertical ψ (sidePoint t)) ∧
      ∀ t ∈ Icc (0 : ℝ) (1 / 4), ∀ u, ∃ D : E3, fderiv ℝ ψ (sidePoint t) D = v u t ∧
        (D 2 ≠ 0 ∨ 0 < D 0) ∧ (u = 1 → D 2 < 0) := by
  set β : ℝ → E3 := fun t => Q (t, 1)
  have hβ : IsEmbeddedLoop β := hQ.isEmbeddedLoop 1
  set N : ℝ → E3 →L[ℝ] E3 := fun t => fderiv ℝ ψ (sidePoint t)
  set R : ℝ → E3 := fun t => fderiv ℝ Q (t, 1) (0, -1)
  have hR : ContDiff ℝ ∞ R :=
    ((hQ.smooth.fderiv_right (by simp)).comp (contDiff_id.prodMk contDiff_const)).clm_apply
      contDiff_const
  have hRp : Periodic R 1 := fun t => by
    show fderiv ℝ Q (t + 1, 1) (0, -1) = fderiv ℝ Q (t, 1) (0, -1)
    rw [show ((t + 1, 1) : ℝ × ℂ) = (t, 1) + (1, 0) by simp, ← fderiv_comp_add_right,
      show (fun p : ℝ × ℂ => Q (p + (1, 0))) = Q from funext fun p => by
        rw [Prod.add_def, add_zero]; exact hQ.periodic p.1 p.2]
  -- the inward direction in the chart
  set d : ℝ → E3 := fun t => fderiv ℝ (Function.invFun ψ) (β t) (R t)
  have hNd : ∀ t ∈ Icc (-δ) (1 / 4 + δ), N t (d t) = R t := fun t ht => by
    simp only [d, N, β, hside t ht, hψ.fderiv_fderiv_invFun]
  have hgerm : ∀ t ∈ Ioo (-δ) (1 / 4 + δ), ∀ᶠ s in 𝓝 t, Q (s, 1) = ψ (sidePoint s) :=
    fun t ht => by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact hside s (Ioo_subset_Icc_self hs)
  set U := Ioo (-δ) (1 / 4 + δ) ∩ {t | d t 2 ≠ 0 ∨ 0 < d t 0}
  have hU : IsOpen U := by
    have hc : ∀ t ∈ Ioo (-δ) (1 / 4 + δ), ContinuousAt d t := fun t ht => by
      have h1 : ContinuousAt (fun y => fderiv ℝ (Function.invFun ψ) y) (β t) := by
        simp only [β, hside t (Ioo_subset_Icc_self ht)]
        exact ((hψ.contDiffAt_invFun _).fderiv_right (m := 0) (by simp)).continuousAt
      exact (h1.comp hβ.smooth.continuous.continuousAt).clm_apply hR.continuous.continuousAt
    refine isOpen_iff_mem_nhds.2 fun t ⟨ht, h⟩ => inter_mem (isOpen_Ioo.mem_nhds ht) ?_
    have hk : ∀ k, ContinuousAt (fun t => d t k) t := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.continuousAt.comp (hc t ht)
    rcases h with h | h
    · exact mem_of_superset ((hk 2).eventually_ne h) fun s hs => .inl hs
    · exact mem_of_superset ((hk 0).eventually_const_lt h) fun s hs => .inr hs
  have hIU : Icc (0 : ℝ) (1 / 4) ⊆ U := fun t ht => by
    have ht' : t ∈ Ioo (-δ) (1 / 4 + δ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨ht', hQ.direction_not_inward hψ ht (hgerm t ht') hmiss
      (hNd t (Ioo_subset_Icc_self ht'))⟩
  -- the weight and the parameter, continued periodically
  obtain ⟨μ, hμ, hμ1, hμU⟩ := exists_windowWeight (show (0 : ℝ) < 1 / 4 by norm_num) hU hIU
  obtain ⟨χ, hχ, hχ1, hχU⟩ := exists_windowWeight (show -δ < 1 / 4 + δ by linarith)
    (isOpen_Ioo (a := -(1 / 4)) (b := 1 / 2)) fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  set g : ℝ → E3 := fun t => !₂[μ t, χ t * t, 0]
  set c : ℝ → E3 := windowExtension (-(1 / 3)) g
  have hg : ContDiff ℝ ∞ g := contDiff_euclidean.2 fun k => by
    fin_cases k
    exacts [hμ, hχ.mul contDiff_id, contDiff_const]
  have hc : ContDiff ℝ ∞ c :=
    (contDiff_windowExtension (b := 1 / 2) (by norm_num) (D := fun _ => g)
      (hg.comp contDiff_snd) (a' := -(1 / 4)) (by norm_num) fun _ t ht => by
        have h₁ : t ∉ tsupport χ := fun h => ht (Ioo_subset_Icc_self (hχU h))
        have h₂ : t ∉ tsupport μ := fun h =>
          ht ⟨by linarith [(hμU h).1.1], by linarith [(hμU h).1.2]⟩
        ext k
        fin_cases k <;> simp [g, image_eq_zero_of_notMem_tsupport h₁,
          image_eq_zero_of_notMem_tsupport h₂]).comp
      (contDiff_const (c := (0 : ℝ)) |>.prodMk contDiff_id)
  have hcp : Periodic c 1 := periodic_windowExtension _ _
  have hcI : ∀ t ∈ Icc (-δ) (1 / 4 + δ), c t 0 = μ t ∧ c t 1 = t := fun t ht => by
    simp only [c]
    rw [windowExtension_of_mem _ _ ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    simp [g, hχ1 t ht]
  have hc0 : ∀ t, c t 0 ≠ 0 → ∃ n : ℤ, t + n ∈ U := fun t h => by
    refine ⟨-⌊t - -(1 / 3)⌋, ?_⟩
    have hm : μ (-(1 / 3) + Int.fract (t - -(1 / 3))) ≠ 0 := by
      simpa [c, windowExtension, g] using h
    have := hμU (subset_tsupport _ hm)
    convert this using 1
    simp only [Int.fract]
    push_cast
    ring
  -- the directions
  set O : Fin 3 → ℝ → E3 := fun k t => fderiv ℝ ψ (sidePoint (c t 1)) (EuclideanSpace.single k 1)
  have hO : ∀ k, ContDiff ℝ ∞ (O k) := fun k =>
    ((hψ.smooth.fderiv_right (by simp)).comp
      (contDiff_sidePoint.comp (contDiff_euclidean.1 hc 1))).clm_apply contDiff_const
  set A : ℝ → ℝ → ℝ := fun u t => smoothTransition (2 * u * c t 0)
  set B : ℝ → ℝ → ℝ := fun u t => smoothTransition (2 * u * c t 0 - 1)
  set v : ℝ → ℝ → E3 := fun u t =>
    (1 - A u t) • R t + A u t • ((1 - B u t) • O 0 t - B u t • O 2 t)
  have hA : ContDiff ℝ ∞ (uncurry A) := smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_fst).mul ((contDiff_euclidean.1 hc 0).comp contDiff_snd))
  have hB : ContDiff ℝ ∞ (uncurry B) := smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_fst).mul
      ((contDiff_euclidean.1 hc 0).comp contDiff_snd)).sub contDiff_const)
  have hv : ContDiff ℝ ∞ (uncurry v) :=
    ((contDiff_const.sub hA).smul (hR.comp contDiff_snd)).add
      (hA.smul (((contDiff_const.sub hB).smul ((hO 0).comp contDiff_snd)).sub
        (hB.smul ((hO 2).comp contDiff_snd))))
  have hvp : ∀ u, Periodic (v u) 1 := fun u t => by simp only [v, A, B, O, hRp t, hcp t]
  have hvd : ∀ t ∈ U, ∀ u, ∃ D : E3, N t D = v u t ∧ (D 2 ≠ 0 ∨ 0 < D 0) ∧
      (t ∈ Icc (0 : ℝ) (1 / 4) → u = 1 → D 2 < 0) := fun t ⟨ht, hd⟩ u => by
    have ht' := Ioo_subset_Icc_self ht
    obtain ⟨e0, e1⟩ := hcI t ht'
    refine ⟨(1 - A u t) • d t + A u t • ((1 - B u t) • EuclideanSpace.single 0 1 -
      B u t • EuclideanSpace.single 2 1), ?_, ?_, fun htI hu => ?_⟩
    · simp only [map_add, map_sub, map_smul, hNd t ht', v, O, e1, N]
    · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      norm_num [Fin.ext_iff]
      rcases (smoothTransition.le_one (2 * u * c t 0)).eq_or_lt with hA1 | hA1
      · rcases (smoothTransition.nonneg (2 * u * c t 0 - 1)).eq_or_lt with hB0 | hB0
        · right; simp [A, B, hA1, ← hB0]
        · left; simp [A, B, hA1, hB0.ne']
      · have hB0 : B u t = 0 := smoothTransition.zero_of_nonpos <| by
          by_contra hh
          exact hA1.ne (smoothTransition.one_of_one_le (by linarith))
        have h1 : 0 < 1 - A u t := sub_pos.2 hA1
        rw [hB0]
        rcases hd with hd | hd
        · left; simp [h1.ne', hd]
        · right
          have := smoothTransition.nonneg (2 * u * c t 0)
          nlinarith [mul_pos h1 hd]
    · have hm : c t 0 = 1 := e0.trans (hμ1 t htI)
      simp [A, B, hu, hm, smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 by norm_num),
        show (2 : ℝ) - 1 = 1 by norm_num]
  have hv0 : ∀ t, v 0 t = R t := fun t => by
    simp [v, A, smoothTransition.zero_of_nonpos le_rfl]
  -- the directions are transverse to the loop
  have hvel : ∀ t ∈ Ioo (-δ) (1 / 4 + δ),
      deriv β t = N t ((-16 : ℝ) • EuclideanSpace.single 1 1) := fun t ht =>
    ((((hψ.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_sidePoint t))).congr_of_eventuallyEq (hgerm t ht)).deriv
  have hβd : Periodic (deriv β) 1 := fun t => by
    rw [← deriv_comp_add_const]; exact congrArg (deriv · t) (funext hβ.periodic)
  have htr : ∀ u t, ∀ a r : ℝ, a • deriv β t + r • v u t = 0 → a = 0 ∧ r = 0 := fun u t a r e => by
    by_cases hm : c t 0 = 0
    · have hvR : v u t = R t := by
        simp [v, A, hm, smoothTransition.zero_of_nonpos le_rfl]
      have hd : deriv β t = fderiv ℝ Q (t, 1) (1, 0) :=
        ((hQ.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_id t).prodMk (hasDerivAt_const t (1 : ℂ)))).deriv
      simp only [hvR, R, hd, ← map_smul, ← map_add] at e
      have := (hQ.deriv_bijective (t, 1)).1 (e.trans (map_zero _).symm)
      simpa [Prod.ext_iff] using this
    obtain ⟨n, hn⟩ := hc0 t hm
    obtain ⟨D, hD, hD', -⟩ := hvd _ hn u
    rw [← (hvp u).int_mul n t, ← hβd.int_mul n t, mul_one, hvel _ hn.1, ← hD, ← map_smul,
      ← map_smul, ← map_add] at e
    have h := hψ.deriv_injective _ (e.trans (map_zero _).symm)
    have hk : ∀ k : Fin 3, (a • ((-16 : ℝ) • (EuclideanSpace.single 1 1 : E3)) + r • D) k = 0 :=
      fun k => by rw [h]; rfl
    have h0 := hk 0
    have h1 := hk 1
    have h2 := hk 2
    simp at h0 h1 h2
    have hr : r = 0 := by
      rcases hD' with hD' | hD'
      · exact h2.resolve_right hD'
      · exact h0.resolve_right hD'.ne'
    exact ⟨by rw [hr] at h1; linarith, hr⟩
  refine ⟨v, hv, hvp, hv0, htr, fun t ht => ?_, fun t ht u => ?_⟩
  · obtain ⟨e0, e1⟩ := hcI t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp [v, A, B, O, e1, e0.trans (hμ1 t ht), Skein.Slide.chartVertical,
      smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 by norm_num),
      show (2 : ℝ) - 1 = 1 by norm_num, smoothTransition.one_of_one_le le_rfl]
  · obtain ⟨D, h₁, h₂, h₃⟩ := hvd t (hIU ht) u
    exact ⟨D, h₁, h₂, h₃ ht⟩

/-- **Pushes that do not enter a band.**  If the slopes of pushes of the side of a band have
along the side a vertical component or point away from the band, the last one downwards, then
small pushes miss the band. -/
theorem _root_.Kirby.IsPushFamily.eventually_notMem_band {β : ℝ → E3} {G : ℝ → ℝ → ℝ → E3}
    (hG : IsPushFamily β G) {ψ : E3 → E3} (hψ : IsBandChart ψ)
    (hside : ∀ t ∈ Icc (0 : ℝ) (1 / 4), ∀ᶠ s in 𝓝 t, β s = ψ (sidePoint s))
    (hcube : ∀ t, ∀ q ∈ bandCube, ψ q = β t → ∃ n : ℤ, t + n ∈ Icc (0 : ℝ) (1 / 4))
    (hdir : ∀ t ∈ Icc (0 : ℝ) (1 / 4), ∀ u, ∃ D : E3,
      fderiv ℝ ψ (sidePoint t) D = deriv (fun w => G w u t) 0 ∧
        (D 2 ≠ 0 ∨ 0 < D 0) ∧ (u = 1 → D 2 < 0)) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ t, (∀ u ∈ Icc (0 : ℝ) 1, ∀ q ∈ innerSquare, ψ q ≠ G w u t) ∧
      ∀ q ∈ bandCube, q 2 = 0 → ψ q ≠ G w 1 t := by
  -- the pushes miss the band
  have hK : IsClosed (ψ '' bandCube) := (isCompact_bandCube.image hψ.smooth.continuous).isClosed
  have hboth : ∀ᶠ w in 𝓝 (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, 0 < w →
      ∀ q ∈ bandCube, q 2 = 0 → ψ q = G w u t → 1 < q 0 ∧ u < 1 := by
    refine Eventually.mono (hG.eventually_forall (P := fun w u x => 0 < w →
      ∀ q ∈ bandCube, q 2 = 0 → ψ q = x → 1 < q 0 ∧ u < 1) isCompact_Icc fun u hu t _ => ?_)
      fun w h u hu t => h u hu t
    by_cases hb : β t ∈ ψ '' bandCube
    swap
    · have := (hG.smooth.continuous.continuousAt (x := (0, u, t))).eventually_mem
        (hK.isOpen_compl.mem_nhds (show G 0 u t ∈ _ by rw [hG.eq_zero]; exact hb))
      filter_upwards [this] with z hz _ q hq _ e
      exact absurd ⟨q, hq, e⟩ hz
    obtain ⟨q₀, hq₀, e₀⟩ := hb
    obtain ⟨n, hn⟩ := hcube t q₀ hq₀ e₀
    have hT : Tendsto (fun z : ℝ × ℝ × ℝ => (z.1, z.2.1, z.2.2 + n)) (𝓝 (0, u, t))
        (𝓝 (0, u, t + n)) :=
      Continuous.tendsto' (by fun_prop) _ _ rfl
    obtain ⟨D, hD, hD', hD1⟩ := hdir _ hn u
    have hline : ∀ k : Fin 3, k = 0 ∨ k = 2 →
        ∀ᶠ s in 𝓝 (t + n), ∃ q : E3, q k = (sidePoint 0) k ∧ ψ q = β s := fun k hk => by
      filter_upwards [hside _ hn] with s hs
      exact ⟨sidePoint s, by rcases hk with rfl | rfl <;> simp [sidePoint], hs.symm⟩
    have key : ∀ (k : Fin 3) (σ : ℝ), k = 0 ∨ k = 2 → 0 < σ * D k →
        ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (0, u, t), 0 < z.1 → ∀ q, ψ q = G z.1 z.2.1 z.2.2 →
          σ * sidePoint 0 k < σ * q k := fun k σ hk hs => by
      have h := hG.eventually_flat_coordinate hψ (u₀ := u) (hline k hk)
        ⟨sidePoint (t + n), D, (hside _ hn).self_of_nhds.symm, hD, hs⟩
      filter_upwards [hT.eventually h] with z hz hpos q e
      refine hz hpos q (e.trans ?_)
      simpa using ((hG.periodic z.1 z.2.1).int_mul n z.2.2).symm
    by_cases hz2 : D 2 = 0
    · have h0 : 0 < D 0 := hD'.resolve_left (by simpa using hz2)
      have hu1 : u < 1 := hu.2.lt_of_ne fun h1 => (hD1 h1).ne hz2
      filter_upwards [key 0 1 (.inl rfl) (by simpa using h0),
        ((continuous_fst.comp continuous_snd).tendsto' (0, u, t) u rfl).eventually_lt_const hu1]
        with z hz hzu hpos q _ _ e
      exact ⟨by simpa [sidePoint] using hz hpos q e, hzu⟩
    · filter_upwards [key 2 (D 2) (.inr rfl) (mul_self_pos.2 hz2)] with z hz hpos q _ h2 e
      have := hz hpos q e
      simp [sidePoint, h2] at this
  filter_upwards [nhdsWithin_le_nhds hboth, self_mem_nhdsWithin] with w hw (hpos : 0 < w) t
  refine ⟨fun u hu q hq e => ?_,
      fun q hq h2 e => (hw 1 ⟨zero_le_one, le_rfl⟩ t hpos q hq h2 e).2.false⟩
  have hmem : q ∈ bandCube := fun k => by
    fin_cases k
    exacts [hq.1.trans one_le_two, hq.2.1, by simp [hq.2.2]]
  linarith [(hw u hu t hpos q hmem hq.2.2 e).1, (abs_le.1 hq.1).2]

/-- **Pushes off the side of a band.**  A parallel of a tube that is the side of a band missing
the open tube has a framing, vertical along the side, and a family of pushes from the smaller
parallels to the pushes against that framing, which miss the band. -/
theorem exists_bandPush (hQ : IsSmoothTubeMap Q) {ψ : E3 → E3} (hψ : IsBandChart ψ) {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 100)
    (hside : ∀ t ∈ Icc (-δ) (1 / 4 + δ), Q (t, 1) = ψ (sidePoint t))
    (hmiss : ∀ q ∈ innerSquare, ∀ s, ∀ z : ℂ, ‖z‖ < 1 → Q (s, z) ≠ ψ q)
    (hcube : ∀ t, ∀ q ∈ bandCube, ψ q = Q (t, 1) →
      ∃ n : ℤ, t + n ∈ Icc (0 : ℝ) (1 / 4)) :
    ∃ (vb : ℝ → EuclideanSpace ℝ (Fin 3)) (G : ℝ → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)),
      IsPushFamily (fun t => Q (t, 1)) G ∧ IsFraming (fun t => Q (t, 1)) vb ∧
      (∀ w t, G w 0 t = Q (t, ((1 - w : ℝ) : ℂ))) ∧ (∀ w t, G w 1 t = Q (t, 1) - w • vb t) ∧
      (∀ t ∈ Icc (0 : ℝ) (1 / 4), vb t = Skein.Slide.chartVertical ψ (sidePoint t)) ∧
      ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ t, (∀ u ∈ Icc (0 : ℝ) 1, ∀ q ∈ innerSquare, ψ q ≠ G w u t) ∧
        ∀ q ∈ bandCube, q 2 = 0 → ψ q ≠ G w 1 t := by
  obtain ⟨v, hv, hvp, hv0, htr, hv1, hdir⟩ := hQ.exists_sideDirections hψ hδ hδ' hside hmiss
  set β : ℝ → E3 := fun t => Q (t, 1)
  have hβ : IsEmbeddedLoop β := hQ.isEmbeddedLoop 1
  set R : ℝ → E3 := fun t => fderiv ℝ Q (t, 1) (0, -1)
  have hR : ContDiff ℝ ∞ R :=
    ((hQ.smooth.fderiv_right (by simp)).comp (contDiff_id.prodMk contDiff_const)).clm_apply
      contDiff_const
  have hRp : Periodic R 1 := fun t => by simpa [hv0] using hvp 0 t
  set vb : ℝ → E3 := fun t => -v 1 t
  -- the family
  set lam : ℝ → ℝ := fun u => smoothTransition (2 * u - 1)
  set G : ℝ → ℝ → ℝ → E3 := fun w u t =>
    (1 - lam u) • (Q (t, ((1 - w : ℝ) : ℂ)) + w • (v (smoothTransition (2 * u)) t - R t)) +
      lam u • (β t + w • v 1 t)
  have hstep : ∀ u, lam u ≠ 0 → smoothTransition (2 * u) = 1 := fun u h =>
    smoothTransition.one_of_one_le (by
      by_contra hh
      exact h (smoothTransition.zero_of_nonpos (by linarith)))
  have hslope : ∀ u t, deriv (fun w => G w u t) 0 = v (smoothTransition (2 * u)) t := fun u t => by
    have h1 : HasDerivAt (fun w : ℝ => Q (t, ((1 - w : ℝ) : ℂ))) (R t) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).const_sub 1).ofReal_comp
      exact (hQ.smooth.differentiable (by simp) (t, (1 : ℂ))).hasFDerivAt.comp_hasDerivAt_of_eq 0
        ((hasDerivAt_const (0 : ℝ) t).prodMk (by simpa using h)) (by simp)
    refine (((h1.add ((hasDerivAt_id (0 : ℝ)).smul_const _)).const_smul (1 - lam u)).add
      (((hasDerivAt_id (0 : ℝ)).smul_const (v 1 t)).const_add (β t) |>.const_smul
        (lam u))).deriv.trans ?_
    simp only [one_smul, add_sub_cancel]
    by_cases h : lam u = 0
    · simp [h]
    · rw [hstep u h]; module
  have hG : IsPushFamily β G :=
    { loop := hβ
      smooth := by
        have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => smoothTransition (2 * p.2.1) :=
          smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_fst.comp contDiff_snd))
        have hl : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => lam p.2.1 :=
          smoothTransition.contDiff.comp
            ((contDiff_const.mul (contDiff_fst.comp contDiff_snd)).sub contDiff_const)
        have ht : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
        exact ((contDiff_const.sub hl).smul ((hQ.smooth.comp (ht.prodMk
          (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_fst)))).add
          (contDiff_fst.smul ((hv.comp (hu.prodMk ht)).sub (hR.comp ht))))).add
          (hl.smul ((hβ.smooth.comp ht).add
            (contDiff_fst.smul (hv.comp (contDiff_const.prodMk ht)))))
      periodic := fun w u t => by
        simp only [G, hQ.periodic, hvp _ t, hRp t, hβ.periodic t]
      eq_zero := fun u t => by simp [G, β, ← add_smul]
      transverse := fun u _ t a r e => by
        rw [hslope] at e
        exact htr _ t a r e }
  refine ⟨vb, G, hG, ⟨((hv.comp (contDiff_const.prodMk contDiff_id))).neg,
    fun t => by simp only [vb, hvp 1 t], fun t r e => ?_⟩, fun w t => ?_, fun w t => ?_,
    fun t ht => by simp [vb, hv1 t ht], ?_⟩
  · have := (htr 1 t r 1 (by rw [one_smul, ← e]; simp [vb])).2
    norm_num at this
  · simp [G, lam, R, smoothTransition.zero_of_nonpos, hv0]
  · simp only [G, lam, vb, β, show (2 : ℝ) * 1 - 1 = 1 by norm_num, smoothTransition.one, sub_self,
      zero_smul, zero_add, one_smul, smul_neg, sub_neg_eq_add]
  · refine hG.eventually_notMem_band hψ (fun t ht => ?_) hcube fun t ht u => ?_
    · filter_upwards [Ioo_mem_nhds (show -δ < t by linarith [ht.1])
        (show t < 1 / 4 + δ by linarith [ht.2])] with s hs
      exact hside s (Ioo_subset_Icc_self hs)
    · obtain ⟨D, h₁, h₂, h₃⟩ := hdir t ht (smoothTransition (2 * u))
      refine ⟨D, by rw [hslope]; exact h₁, h₂, fun hu => h₃ ?_⟩
      rw [hu]
      exact smoothTransition.one_of_one_le (by norm_num)

end IsSmoothTubeMap

end Kirby
