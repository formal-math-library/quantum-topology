/-
The coordinates of a handle in a column.
-/
import Canon.Bridge.Proofs.Kirby.Dotted.Exists.Radius
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Handles in columns

The product of the unit discs is mapped onto the part of a column off the open hollow ball: the
second factor by the disc diffeomorphism, each ray of the first factor increasingly, linearly near
the centre and onto the segment up to the radius of the column.

## Main definitions

* `Kirby.handlePoint`.

## Main results

* `Kirby.IsColumns.contDiff_handlePoint`, `Kirby.IsColumns.bijective_fderiv_handlePoint`,
  `Kirby.IsColumns.exists_handlePoint_eq`.
-/

open Set Filter Metric Topology Function Canon Canon.FlowHandle
open scoped Manifold ContDiff

noncomputable section

namespace Kirby

/-- Four-dimensional Euclidean space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The weight of the radius at a point of the first disc: zero near the centre, one at the
circle. -/
def handleWeight (a : ℂ) : ℝ := Real.smoothTransition ((4 * ‖a‖ ^ 2 - 1) / 3)

/-- The weight is smooth. -/
theorem contDiff_handleWeight : ContDiff ℝ ∞ handleWeight :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const).div_const _)

/-- The weight is between zero and one. -/
theorem handleWeight_mem (a : ℂ) : handleWeight a ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The weight is one on the unit circle. -/
theorem handleWeight_of_norm_eq_one {a : ℂ} (ha : ‖a‖ = 1) : handleWeight a = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [ha]; norm_num)

/-- The weight vanishes near the centre. -/
theorem handleWeight_eventually_eq_zero : ∀ᶠ a : ℂ in 𝓝 0, handleWeight a = 0 := by
  filter_upwards [ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 2 by norm_num)] with a ha
  rw [mem_ball_zero_iff] at ha
  exact Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg a])

/-- The disc diffeomorphism reaches every point of a smaller disc. -/
theorem exists_columnDisc_eq {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : ‖w‖ < r * √2) :
    ∃ z, columnDisc r z = w := by
  have h2 : 0 < 2 * r ^ 2 - ‖w‖ ^ 2 := by
    have := pow_lt_pow_left₀ hw (norm_nonneg _) two_ne_zero
    rw [mul_pow, Real.sq_sqrt zero_le_two] at this
    linarith
  refine ⟨(1 / √(2 * r ^ 2 - ‖w‖ ^ 2)) • w, ?_⟩
  have hz : 1 + ‖(1 / √(2 * r ^ 2 - ‖w‖ ^ 2)) • w‖ ^ 2 =
      (r * √2 / √(2 * r ^ 2 - ‖w‖ ^ 2)) ^ 2 := by
    rw [norm_smul_of_nonneg (by positivity), mul_pow, div_pow, div_pow, mul_pow,
      Real.sq_sqrt h2.le, Real.sq_sqrt zero_le_two]
    field_simp
    ring
  rw [columnDisc, hz, Real.sqrt_sq (by positivity), smul_smul]
  convert one_smul ℝ w
  field_simp
  exact div_self (Real.sqrt_pos.2 (by linarith)).ne'

variable {W : Type} [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W]
  {f : W → ℝ} {φ : ℝ → W → W} {b : ℝ} {k m : ℕ}
  {c : Fin k → ℂ} {ε δ ρ r : ℝ} {Φ : E4 → W} {B : Fin m → ℂ × ℂ → W}

/-- The factor of the first coordinate. -/
def handleScale (φ : ℝ → W → W) (Φ : E4 → W) (c : Fin k → ℂ) (ε : ℝ) (B : ℂ × ℂ → W) (ρ r : ℝ)
    (q : ℂ × ℂ) : ℝ :=
  Real.exp (handleWeight q.1 * Real.log (columnRadius φ Φ c ε B ρ (q.1, columnDisc r q.2)) -
    (1 - handleWeight q.1) * Real.log ρ)

/-- The point of a column over a point of a handle. -/
def handlePoint (φ : ℝ → W → W) (Φ : E4 → W) (c : Fin k → ℂ) (ε : ℝ) (B : ℂ × ℂ → W) (ρ r : ℝ)
    (q : ℂ × ℂ) : ℂ × ℂ :=
  (handleScale φ Φ c ε B ρ r q • q.1, columnDisc r q.2)

omit [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W] in
/-- The norm of the first coordinate of a point over a handle. -/
theorem norm_fst_handlePoint (B : ℂ × ℂ → W) (q : ℂ × ℂ) :
    ‖(handlePoint φ Φ c ε B ρ r q).1‖ = handleScale φ Φ c ε B ρ r q * ‖q.1‖ :=
  norm_smul_of_nonneg (Real.exp_pos _).le _

namespace IsColumns

variable (hC : IsColumns f φ b Φ c ε B δ ρ) (hr : 0 < r) (hrδ : r * √2 ≤ δ) (j : Fin m)
include hC hr hrδ

omit [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W] in
/-- The factor increases along the rays and is at most the radius. -/
theorem handleScale_spec {q : ℂ × ℂ} (ha : q.1 ≠ 0) :
    (∀ s t : ℝ, 0 < s → s ≤ t →
      handleScale φ Φ c ε (B j) ρ r (s • q.1, q.2) ≤
        handleScale φ Φ c ε (B j) ρ r (t • q.1, q.2)) ∧
    handleScale φ Φ c ε (B j) ρ r q ≤
      columnRadius φ Φ c ε (B j) ρ (q.1, columnDisc r q.2) ∧
    (‖q.1‖ = 1 → handleScale φ Φ c ε (B j) ρ r q =
      columnRadius φ Φ c ε (B j) ρ (q.1, columnDisc r q.2)) := by
  obtain ⟨h1, -, -⟩ := hC.radius_spec j (q := (q.1, columnDisc r q.2)) ha
    ((norm_columnDisc_lt hr q.2).le.trans hrδ)
  set R := columnRadius φ Φ c ε (B j) ρ (q.1, columnDisc r q.2) with hRdef
  have hρ : 0 < ρ := zero_lt_one.trans_le hC.one_le
  have hR : 0 < R := (inv_pos.2 hρ).trans h1.1
  have hlog : -Real.log ρ ≤ Real.log R := by
    rw [← Real.log_inv]
    exact Real.log_le_log (inv_pos.2 hρ) h1.1.le
  have hval : ∀ s : ℝ, 0 < s → handleScale φ Φ c ε (B j) ρ r (s • q.1, q.2) =
      Real.exp (handleWeight (s • q.1) * Real.log R - (1 - handleWeight (s • q.1)) * Real.log ρ) :=
    fun s hs => by
      rw [handleScale]
      simp only
      rw [← columnRadius_smul (φ := φ) (Φ := Φ) (c := c) (ε := ε) (ρ := ρ) (B j) hs
        (q.1, columnDisc r q.2)] at hRdef
      rw [hRdef]
  refine ⟨fun s t hs hst => ?_, ?_, fun h' => ?_⟩
  · rw [hval s hs, hval t (hs.trans_le hst), Real.exp_le_exp]
    have hw : handleWeight (s • q.1) ≤ handleWeight (t • q.1) := by
      refine Real.smoothTransition.monotone ?_
      rw [norm_smul_of_nonneg hs.le, norm_smul_of_nonneg (hs.trans_le hst).le]
      gcongr
    nlinarith
  · rw [handleScale, ← hRdef]
    refine (Real.exp_le_exp.2 ?_).trans (Real.exp_log hR).le
    nlinarith [(handleWeight_mem q.1).2]
  · rw [handleScale, ← hRdef, handleWeight_of_norm_eq_one h']
    simp [Real.exp_log hR]

omit [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W] in
/-- The coordinates are smooth. -/
theorem contDiff_handlePoint : ContDiff ℝ ∞ (handlePoint φ Φ c ε (B j) ρ r) := by
  refine ContDiff.prodMk (contDiff_iff_contDiffAt.2 fun q => ?_)
    ((contDiff_columnDisc r).comp contDiff_snd)
  refine ContDiffAt.smul (f := handleScale φ Φ c ε (B j) ρ r) ?_ contDiffAt_fst
  refine Real.contDiff_exp.contDiffAt.comp q ?_
  by_cases ha : q.1 = 0
  · refine (contDiffAt_const (c := -Real.log ρ)).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually (ha.symm ▸ handleWeight_eventually_eq_zero)]
      with x hx
    simp [hx]
  · have hw : ContDiffAt ℝ ∞ (fun x : ℂ × ℂ => handleWeight x.1) q :=
      (contDiff_handleWeight.comp contDiff_fst).contDiffAt
    have hR : ContDiffAt ℝ ∞
        (fun x : ℂ × ℂ => columnRadius φ Φ c ε (B j) ρ (x.1, columnDisc r x.2)) q :=
      ContDiffAt.comp q (g := columnRadius φ Φ c ε (B j) ρ)
        (f := fun x : ℂ × ℂ => (x.1, columnDisc r x.2))
        (hC.contDiffAt_columnRadius j (q := (q.1, columnDisc r q.2)) ha
          ((norm_columnDisc_lt hr q.2).trans_le hrδ))
        (contDiffAt_fst.prodMk ((contDiff_columnDisc r).comp contDiff_snd).contDiffAt)
    have hne : columnRadius φ Φ c ε (B j) ρ (q.1, columnDisc r q.2) ≠ 0 :=
      ((inv_pos.2 (zero_lt_one.trans_le hC.one_le)).trans (hC.radius_spec j
        (q := (q.1, columnDisc r q.2)) ha ((norm_columnDisc_lt hr q.2).le.trans hrδ)).1.1).ne'
    exact (hw.mul (hR.log hne)).sub ((contDiffAt_const.sub hw).mul contDiffAt_const)

omit [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W] in
/-- The coordinates are injective. -/
theorem injective_handlePoint : Injective (handlePoint φ Φ c ε (B j) ρ r) := by
  rintro ⟨a, z⟩ ⟨a', z'⟩ e
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
  simp only [handlePoint] at e1 e2
  obtain rfl := injective_columnDisc hr e2
  set g := fun x : ℂ => handleScale φ Φ c ε (B j) ρ r (x, z)
  change g a • a = g a' • a' at e1
  have hpos : ∀ x, 0 < g x := fun x => Real.exp_pos _
  rcases eq_or_ne a 0 with ha | ha
  · rw [ha, smul_zero, eq_comm, smul_eq_zero] at e1
    rw [ha, e1.resolve_left (hpos a').ne']
  set s := g a / g a'
  have hs : 0 < s := div_pos (hpos a) (hpos a')
  have ha' : a' = s • a := by
    rw [show s • a = (g a')⁻¹ • g a • a by
        rw [smul_smul, inv_mul_eq_div], e1,
      inv_smul_smul₀ (hpos a').ne']
  have hmono := (hC.handleScale_spec hr hrδ j (q := (a, z)) ha).1
  have hga : g (s • a) = g a' := by rw [← ha']
  have h1 : s = 1 := by
    rcases le_total s 1 with h | h
    · have := hmono s 1 hs h
      simp only [one_smul] at this
      change g (s • a) ≤ g a at this
      rw [hga] at this
      exact le_antisymm h ((one_le_div (hpos a')).2 this)
    · have := hmono 1 s one_pos h
      simp only [one_smul] at this
      change g a ≤ g (s • a) at this
      rw [hga] at this
      exact le_antisymm ((div_le_one (hpos a')).2 this) h
  rw [ha', h1, one_smul]

omit [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W] in
/-- The coordinates have bijective derivative. -/
theorem bijective_fderiv_handlePoint (q : ℂ × ℂ) :
    Bijective (fderiv ℝ (handlePoint φ Φ c ε (B j) ρ r) q) := by
  suffices hinj : Injective (fderiv ℝ (handlePoint φ Φ c ε (B j) ρ r) q) from
    ⟨hinj, (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ (handlePoint φ Φ c ε (B j) ρ r) q).toLinearMap)).1 hinj⟩
  set g := fun x => handleScale φ Φ c ε (B j) ρ r x
  have hgpos : 0 < g q := Real.exp_pos _
  have hg : DifferentiableAt ℝ g q := by
    have h1 := ((hC.contDiff_handlePoint hr hrδ j).differentiable (by simp) q)
    by_cases ha : q.1 = 0
    · refine (differentiableAt_const (Real.exp (-Real.log ρ))).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_fst.eventually (ha.symm ▸ handleWeight_eventually_eq_zero)]
        with x hx
      simp [g, handleScale, hx]
    · have hn : DifferentiableAt ℝ
          (fun x : ℂ × ℂ => ‖(handlePoint φ Φ c ε (B j) ρ r x).1‖ / ‖x.1‖) q := by
        have hne : (handlePoint φ Φ c ε (B j) ρ r q).1 ≠ 0 :=
          smul_ne_zero (Real.exp_pos _).ne' ha
        exact (h1.fst.norm ℝ hne).mul ((differentiableAt_fst.norm ℝ ha).inv
          (norm_ne_zero_iff.2 ha))
      refine hn.congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_fst.eventually (isOpen_ne.mem_nhds ha)] with x hx
      rw [norm_fst_handlePoint, mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 hx)]
  have hder : HasFDerivAt (handlePoint φ Φ c ε (B j) ρ r)
      ((g q • ContinuousLinearMap.fst ℝ ℂ ℂ + (fderiv ℝ g q).smulRight q.1).prod
        ((fderiv ℝ (columnDisc r) q.2).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))) q :=
    (hg.hasFDerivAt.smul hasFDerivAt_fst).prodMk
      (((contDiff_columnDisc r).differentiable (by simp) q.2).hasFDerivAt.comp q hasFDerivAt_snd)
  rw [hder.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hv
  simp only [ContinuousLinearMap.prod_apply, add_apply,
    smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', Prod.fst_zero, Prod.snd_zero] at h1 h2
  have hv2 : v.2 = 0 := injective_fderiv_columnDisc hr q.2 (h2.trans (map_zero _).symm)
  have hv1 : v.1 = (-(fderiv ℝ g q v) / g q) • q.1 := by
    rw [div_eq_inv_mul, mul_smul, neg_smul, ← eq_neg_of_add_eq_zero_left h1,
      inv_smul_smul₀ hgpos.ne']
  rcases eq_or_ne q.1 0 with ha | ha
  · exact Prod.ext (by rw [hv1, ha, smul_zero]; rfl) hv2
  set t := -(fderiv ℝ g q v) / g q
  have hvt : v = t • ((q.1, 0) : ℂ × ℂ) := Prod.ext hv1 (by simp [hv2])
  have hnn : 0 ≤ fderiv ℝ g q (q.1, 0) := by
    have hd : HasDerivAt (fun s : ℝ => g (s • q.1, q.2)) (fderiv ℝ g q (q.1, 0)) 1 := by
      refine HasFDerivAt.comp_hasDerivAt (x := (1 : ℝ)) (f := fun s : ℝ => (s • q.1, q.2))
        (by simpa using hg.hasFDerivAt) (HasDerivAt.prodMk ?_ (hasDerivAt_const _ _))
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const q.1
    refine ge_of_tendsto (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 1)) ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
    rw [slope_def_field]
    exact div_nonneg
      (sub_nonneg.2 (by simpa using (hC.handleScale_spec hr hrδ j ha).1 1 s one_pos hs.le))
      (sub_nonneg.2 hs.le)
  have ht : t * (g q + fderiv ℝ g q (q.1, 0)) = 0 := by
    have h3 : t = -(t * fderiv ℝ g q (q.1, 0)) / g q := by
      conv_lhs => rw [show t = -(fderiv ℝ g q v) / g q from rfl, hvt, map_smul, smul_eq_mul]
    field_simp at h3
    linarith
  rw [hvt, (mul_eq_zero.1 ht).resolve_right (by linarith), zero_smul]

omit [TopologicalSpace W] [ChartedSpace E4 W] [IsManifold (𝓡 4) ∞ W] in
/-- The coordinates reach every point of the column up to the radius. -/
theorem exists_handlePoint_eq {p : ℂ × ℂ} (hp : ‖p.2‖ ≤ r)
    (hu : p.1 ≠ 0 → ‖p.1‖ ≤ columnRadius φ Φ c ε (B j) ρ p) :
    ∃ q : ℂ × ℂ, ‖q.1‖ ≤ 1 ∧ ‖q.2‖ ≤ 1 ∧ handlePoint φ Φ c ε (B j) ρ r q = p := by
  obtain ⟨z, hz⟩ := exists_columnDisc_eq hr
    (hp.trans_lt (lt_mul_of_one_lt_right hr (Real.one_lt_sqrt_two)))
  have hz1 : ‖z‖ ≤ 1 := (norm_columnDisc_le_iff hr z).1.1 (hz ▸ hp)
  by_cases hu0 : p.1 = 0
  · exact ⟨(0, z), by simp, hz1, Prod.ext (by simp [handlePoint, hu0]) hz⟩
  set v : ℂ := ‖p.1‖⁻¹ • p.1
  have hv : ‖v‖ = 1 := norm_smul_inv_norm hu0
  have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (hv ▸ one_ne_zero)
  set G := fun s : ℝ => ‖(handlePoint φ Φ c ε (B j) ρ r (s • v, z)).1‖
  have hG : Continuous G := ((hC.contDiff_handlePoint hr hrδ j).continuous.comp
    ((continuous_id.smul continuous_const).prodMk continuous_const)).fst.norm
  have hG1 : G 1 = columnRadius φ Φ c ε (B j) ρ p := by
    simp only [G, one_smul, norm_fst_handlePoint, hv, mul_one]
    rw [(hC.handleScale_spec hr hrδ j (q := (v, z)) hv0).2.2 hv, hz]
    exact columnRadius_smul (B j) (inv_pos.2 (norm_pos_iff.2 hu0)) p
  obtain ⟨s, hs, hsG⟩ := intermediate_value_Icc zero_le_one hG.continuousOn
    (show ‖p.1‖ ∈ Icc (G 0) (G 1) by
      rw [hG1]
      exact ⟨by simp [G, handlePoint], hu hu0⟩)
  have hns : ‖s • v‖ = s := by rw [norm_smul_of_nonneg hs.1, hv, mul_one]
  refine ⟨(s • v, z), hns.trans_le hs.2, hz1, Prod.ext ?_ hz⟩
  simp only [G, norm_fst_handlePoint, hns] at hsG
  show handleScale φ Φ c ε (B j) ρ r (s • v, z) • s • v = p.1
  rw [smul_smul, hsG, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hu0), one_smul]

end IsColumns

end Kirby

end
