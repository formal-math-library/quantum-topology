/-
The free side of the rounded handle and its parametrisation by a solid torus.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.HandleCoordinates
import Canon.Lemmas.Kirby.ZeroTrace.RoundedTrace
import Canon.Lemmas.Manifold.ChartSign

/-!
# The free side of the rounded handle

The boundary of the rounded region is where its defining function vanishes.  It is the image,
by the rounding map, of the free side of the handle and the adjacent top of the slab, which a
solid torus `ℝ × ℂ` parametrises smoothly: the point `(t, w)` with `r = ‖w‖` has radii
`min r 1` and `max r 1` before rounding.

## Main definitions

* `FloerAnalysis.outMap`: the parametrisation.

## Main results

* `FloerAnalysis.isBoundaryPoint_region_iff`.
* `FloerAnalysis.roundCorner_radii`, `FloerAnalysis.contDiff_outMap`,
  `FloerAnalysis.exists_outMap_eq`.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FloerAnalysis

open Kirby Kirby.HandleRounding CornerRounding

/-- The defining function of the rounded region. -/
def regionFun (p : ℂ × ℂ) : ℝ := wCoord p + profile (uCoord p)

/-- The profile is nonnegative. -/
theorem profile_nonneg (u : ℝ) : 0 ≤ profile u :=
  mul_nonneg (sub_nonneg.2 (window_le_one _)) (abs_nonneg _)

/-- A point of the rounded region where the defining function vanishes is not in its interior. -/
theorem notMem_interior_region {p : ℂ × ℂ} (h : regionFun p = 0) :
    p ∉ interior region := by
  obtain ⟨q, rfl⟩ := surjective_roundCorner p
  intro hmem
  rw [regionFun, wCoord_roundCorner, uCoord_roundCorner] at h
  have hlift : lift (uCoord q) (wCoord q) = lift (uCoord q) (-|uCoord q|) := by
    rw [lift_neg_abs]
    exact add_eq_zero_iff_eq_neg.1 h
  have hw := (strictMono_lift (uCoord q)).injective hlift
  have hb : ‖q.1‖ ≤ 1 ∧ 1 ≤ ‖q.2‖ := by
    simp only [wCoord, uCoord] at hw
    constructor <;> linarith [le_abs_self (‖q.1‖ + ‖q.2‖ - 2), neg_le_abs (‖q.1‖ + ‖q.2‖ - 2)]
  set γ : ℝ → ℂ × ℂ := fun t => ((1 - t) • q.1, (1 + t) • q.2) with hγ
  have hc : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).prodMk
      ((continuous_const.add continuous_id).smul continuous_const)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), roundCorner (γ t) ∈ interior region ∧ t < 1 := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), roundCorner (γ t) ∈ interior region :=
      (continuous_roundCorner.comp hc).continuousAt.eventually (isOpen_interior.mem_nhds
        (by simpa [hγ] using hmem))
    exact (h1.and (eventually_lt_nhds one_pos)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ⟨ht, ht1⟩, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
  have ht0' : (0 : ℝ) < t := ht0
  obtain ⟨-, hor⟩ := (roundCorner_mem_region_iff _).1 (interior_subset ht)
  simp only [hγ, norm_smul, Real.norm_of_nonneg (show (0 : ℝ) ≤ 1 - t from sub_nonneg.2 ht1.le),
    Real.norm_of_nonneg (show (0 : ℝ) ≤ 1 + t from add_nonneg zero_le_one ht0.le)] at hor
  rcases hor with h' | h'
  · nlinarith [norm_nonneg q.1]
  · nlinarith

/-- The boundary of the rounded region is the zero set of its defining function. -/
theorem isBoundaryPoint_region_iff (p : region) :
    (𝓡∂ 4).IsBoundaryPoint p ↔ regionFun p = 0 := by
  constructor
  · intro hp
    by_contra hne
    have hpos : 0 < regionFun p := lt_of_le_of_ne p.2.2 (Ne.symm hne)
    set D : Set (ℂ × ℂ) := {q | ‖q.1‖ < 5 / 4 ∧ 0 < regionFun q} with hD
    have hDo : IsOpen D := (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_const continuous_regionFun)
    have hsub : ∀ q ∈ D, q ∈ region := fun q hq => ⟨hq.1, hq.2.le⟩
    have hval : ∀ q ∈ D, (toRegion q : ℂ × ℂ) = q := fun q hq => val_toRegion (hsub q hq)
    have hint := Manifold.isInteriorPoint_of_chart (I := 𝓡∂ 4) (g := toRegion) (F := ℂ × ℂ)
      (by simp [Complex.finrank_real_complex]) hDo
      (Topology.IsInducing.subtypeVal.continuousOn_iff.2 (continuousOn_id.congr hval))
      (fun a ha b hb hab => by rw [← hval a ha, ← hval b hb, hab])
      (fun U hU hUo => by
        convert hUo.preimage (continuous_subtype_val (p := fun q => q ∈ region)) using 1
        ext x
        exact ⟨fun ⟨q, hq, hqx⟩ => by rw [mem_preimage, ← hqx, hval q (hU hq)]; exact hq,
          fun hx => ⟨x, hx, Subtype.ext (hval _ (hU hx))⟩⟩)
      (show (p : ℂ × ℂ) ∈ D from ⟨p.2.1, hpos⟩)
    rw [show toRegion (p : ℂ × ℂ) = p from Subtype.ext (val_toRegion p.2)] at hint
    exact ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint p).1 hint hp
  · intro h
    rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint]
    intro hint
    refine notMem_interior_region h ?_
    have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ (ℂ × ℂ) := by
      simp [Complex.finrank_real_complex]
    obtain ⟨Φ, hx, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv
      (n := ∞) (I := 𝓡∂ 4) (f := (Subtype.val : region → ℂ × ℂ)) (by simp) hint
      (Eventually.of_forall fun x => Manifold.DomainChart.contMDiff_val exists_domainChart x)
      (Manifold.DomainChart.bijective_mfderiv_val exists_domainChart hdim p)
    refine mem_interior.2 ⟨Φ.target, ?_, Φ.open_target, hΦ hx ▸ Φ.map_source hx⟩
    intro q hq
    obtain ⟨x, hxs, rfl⟩ : ∃ x ∈ Φ.source, Φ.toPartialEquiv x = q :=
      ⟨Φ.toPartialEquiv.symm q, Φ.toPartialEquiv.map_target hq, Φ.toPartialEquiv.right_inv hq⟩
    exact hΦ hxs ▸ x.2

/-- The first radius on the free side at the parameter radius `r`, divided by `r`. -/
def innerScale (r : ℝ) : ℝ := if r ≤ 1 / 2 then 1 else (r + 1 - profile (r - 1)) / (2 * r)

/-- The second radius on the free side at the parameter radius `r`. -/
def outerRadius (r : ℝ) : ℝ := (r + 1 + profile (r - 1)) / 2

/-- The profile away from the corner, below it. -/
theorem profile_sub_one_of_le {r : ℝ} (h : r ≤ 9 / 10) : profile (r - 1) = 1 - r := by
  rw [profile_eq_abs (by rw [abs_of_nonpos (by linarith)]; linarith), abs_of_nonpos
      (sub_nonpos.2 (h.trans (by norm_num)))]
  exact neg_sub _ _

/-- The first radius times the parameter radius. -/
theorem innerScale_mul (r : ℝ) : innerScale r * r = (r + 1 - profile (r - 1)) / 2 := by
  rw [innerScale]
  split_ifs with h
  · rw [profile_sub_one_of_le (h.trans (by norm_num)), one_mul]
    ring
  · push Not at h
    field_simp

/-- Near small parameter radii the scale is one. -/
theorem innerScale_eq_one {r : ℝ} (h : r ≤ 9 / 10) : innerScale r = 1 := by
  rw [innerScale]
  split_ifs with h'
  · rfl
  · push Not at h'
    rw [profile_sub_one_of_le h, div_eq_one_iff_eq
        ((mul_pos zero_lt_two (lt_of_le_of_lt (by norm_num) h')).ne')]
    ring

/-- The scale is positive. -/
theorem innerScale_pos (r : ℝ) : 0 < innerScale r := by
  rw [innerScale]
  split_ifs with h
  · exact one_pos
  · push Not at h
    refine div_pos ?_ (mul_pos zero_lt_two (lt_of_le_of_lt (by norm_num) h))
    have := profile_le_abs (r - 1)
    rcases abs_cases (r - 1) with ⟨e, -⟩ | ⟨e, -⟩ <;> linarith

/-- The scale is smooth. -/
theorem contDiff_innerScale : ContDiff ℝ ∞ innerScale := by
  refine contDiff_iff_contDiffAt.2 fun r => ?_
  rcases lt_or_ge r (9 / 10) with h | h
  · exact (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
      (Filter.mem_of_superset (Iio_mem_nhds h) fun s hs => innerScale_eq_one (le_of_lt hs))
  · refine ContDiffAt.congr_of_eventuallyEq ?_ (Filter.mem_of_superset
      (Ioi_mem_nhds (show 1 / 2 < r by linarith)) fun s hs => if_neg (not_le.2 hs))
    exact ((contDiffAt_id.add contDiffAt_const).sub (contDiff_profile.contDiffAt.comp r
      (contDiffAt_id.sub contDiffAt_const))).div (contDiffAt_const.mul contDiffAt_id)
      (mul_ne_zero two_ne_zero (show r ≠ 0 from (lt_of_lt_of_le (by norm_num) h).ne'))

/-- The parametrisation of the free side by a solid torus. -/
def outMap (p : ℝ × ℂ) : ℂ × ℂ :=
  (innerScale ‖p.2‖ • (p.2 * Complex.exp (((-p.1 : ℝ) : ℂ) * Complex.I)),
    outerRadius ‖p.2‖ • Complex.exp ((p.1 : ℂ) * Complex.I))

/-- The parametrisation has period `2π`. -/
theorem outMap_add_two_pi (t : ℝ) (w : ℂ) : outMap (t + 2 * Real.pi, w) = outMap (t, w) := by
  have e1 : Complex.exp (((-(t + 2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((-t : ℝ) : ℂ) * Complex.I) :=
    Complex.exp_eq_exp_iff_exists_int.2 ⟨-1, by push_cast; ring⟩
  have e2 : Complex.exp (((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((t : ℂ) * Complex.I) :=
    Complex.exp_eq_exp_iff_exists_int.2 ⟨1, by push_cast; ring⟩
  simp only [outMap, e1, e2]

/-- The first radius of the parametrisation. -/
theorem norm_outMap_fst (p : ℝ × ℂ) :
    ‖(outMap p).1‖ = (‖p.2‖ + 1 - profile (‖p.2‖ - 1)) / 2 := by
  rw [outMap, norm_smul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Real.norm_of_nonneg (innerScale_pos _).le, innerScale_mul]

/-- The second radius of the parametrisation. -/
theorem norm_outMap_snd (p : ℝ × ℂ) :
    ‖(outMap p).2‖ = outerRadius ‖p.2‖ := by
  rw [outMap, norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg]
  exact div_nonneg (by linarith [norm_nonneg p.2, profile_nonneg (‖p.2‖ - 1)]) two_pos.le

/-- The radii of the parametrisation sum to the parameter radius plus one. -/
theorem norm_outMap_add (p : ℝ × ℂ) : ‖(outMap p).1‖ + ‖(outMap p).2‖ = ‖p.2‖ + 1 := by
  rw [norm_outMap_fst, norm_outMap_snd, outerRadius]
  ring

/-- The parametrisation lies on the free side. -/
theorem regionFun_outMap (p : ℝ × ℂ) : regionFun (outMap p) = 0 := by
  rw [regionFun, uCoord, norm_outMap_add, wCoord, norm_outMap_fst, norm_outMap_snd, outerRadius]
  ring_nf

/-- The parametrisation lies in the rounded region. -/
theorem outMap_mem_region (p : ℝ × ℂ) : outMap p ∈ region := by
  refine ⟨?_, (regionFun_outMap p).ge⟩
  rw [norm_outMap_fst]
  rcases lt_or_ge |‖p.2‖ - 1| (3 / 2000) with h | h
  · linarith [profile_nonneg (‖p.2‖ - 1), (abs_lt.1 h).2]
  · rw [profile_eq_abs h]
    rcases abs_cases (‖p.2‖ - 1) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith

/-- The parametrisation is smooth. -/
theorem contDiff_outMap : ContDiff ℝ ∞ outMap := by
  have hexp : ∀ {f : ℝ × ℂ → ℝ}, ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ fun p => Complex.exp ((f p : ℂ) * Complex.I) := fun hf =>
    ((Complex.ofRealCLM.contDiff.comp hf).mul contDiff_const).cexp
  have hn : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → (∀ r ≤ (9 : ℝ) / 10, f r = 1) →
      ContDiff ℝ ∞ fun p : ℝ × ℂ => f ‖p.2‖ := by
    intro f hf hf1
    refine contDiff_iff_contDiffAt.2 fun p => ?_
    by_cases hp : p.2 = 0
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq (Filter.mem_of_superset
        ((isOpen_lt continuous_snd.norm continuous_const).mem_nhds
          (show ‖p.2‖ < 9 / 10 by simp [hp])) fun q hq => hf1 _ (le_of_lt hq))
    · exact hf.contDiffAt.comp p ((contDiffAt_norm ℝ hp).comp p contDiffAt_snd)
  refine ContDiff.prodMk ((hn _ contDiff_innerScale fun r hr => innerScale_eq_one hr).smul
    (contDiff_snd.mul (hexp contDiff_fst.neg))) ((hn outerRadius ?_ fun r hr => ?_).smul (hexp contDiff_fst))
  · exact ((contDiff_id.add contDiff_const).add (contDiff_profile.comp
      (contDiff_id.sub contDiff_const))).div_const _
  · rw [outerRadius, profile_sub_one_of_le hr]
    ring

/-- Rounding turns the cornered radii into those of the parametrisation. -/
theorem roundCorner_radii (t : ℝ) (z : ℂ) :
    roundCorner
        (min (Real.exp z.re) 1 • Complex.exp (((z.im - t : ℝ) : ℂ) * Complex.I),
          max (Real.exp z.re) 1 • Complex.exp ((t : ℂ) * Complex.I)) =
      outMap (t, Complex.exp z) := by
  set r := Real.exp z.re with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hmin : 0 < min r 1 := lt_min hr0 one_pos
  set q : ℂ × ℂ := (min r 1 • Complex.exp (((z.im - t : ℝ) : ℂ) * Complex.I),
    max r 1 • Complex.exp ((t : ℂ) * Complex.I)) with hq
  have h1 : ‖q.1‖ = min r 1 := by
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg hmin.le]
  have h2 : ‖q.2‖ = max r 1 := by
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_of_nonneg (le_max_of_le_right zero_le_one)]
  have hu : uCoord q = r - 1 := by
    rw [uCoord, h1, h2, min_add_max]
    ring
  have hw : wCoord q = -|r - 1| := by
    rw [wCoord, h1, h2, ← neg_sub, max_sub_min_eq_abs']
  have hpush : push q = (|r - 1| - profile (r - 1)) / 2 := by
    rw [push, hu, hw]
    have h := lift_neg_abs (r - 1)
    rw [lift] at h
    linarith
  have he : Complex.exp z * Complex.exp (((-t : ℝ) : ℂ) * Complex.I) =
      r • Complex.exp (((z.im - t : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.real_smul, hr, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp [sub_eq_add_neg]
  have hn : ‖Complex.exp z‖ = r := Complex.norm_exp z
  rw [roundCorner, h1, h2, hpush, outMap, hn, he, hq]
  refine Prod.ext ?_ ?_
  · show _ • (_ : ℝ) • _ = _ • _ • _
    rw [smul_smul, smul_smul]
    congr 1
    rw [innerScale_mul]
    rcases lt_or_ge (min r 1) (1 / 2) with h | h
    · have hr2 : r < 1 / 2 := (min_lt_iff.1 h).resolve_right (by norm_num)
      rw [profile_sub_one_of_le (by linarith), abs_of_nonpos
          (sub_nonpos.2 (hr2.le.trans (by norm_num))),
        min_eq_left (hr2.le.trans (by norm_num))]
      ring
    · rw [max_eq_left h]
      field_simp
      rcases le_total r 1 with h' | h'
      · rw [abs_of_nonpos (sub_nonpos.2 h'), min_eq_left h']
        ring
      · rw [abs_of_nonneg (sub_nonneg.2 h'), min_eq_right h']
        ring
  · show _ • (_ : ℝ) • _ = _ • _
    rw [smul_smul]
    congr 1
    have hM : 1 ≤ max r 1 := le_max_right _ _
    rw [max_eq_left (show (1 : ℝ) / 2 ≤ max r 1 from le_trans (by norm_num) hM), outerRadius]
    field_simp
    rcases le_total r 1 with h' | h'
    · rw [abs_of_nonpos (by linarith), max_eq_right h']
      ring
    · rw [abs_of_nonneg (by linarith), max_eq_left h']
      ring

/-- The parameter radius of a point of the free side. -/
def sideRadius (p : ℂ × ℂ) : ℝ := ‖p.1‖ + ‖p.2‖ - 1

/-- The coordinates `(exp (i t), conj w)` of the parameters of a point of the free side. -/
def outInv (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.2, conj ((innerScale (sideRadius p))⁻¹ • p.1 * (‖p.2‖⁻¹ • p.2)))

/-- The inverse of the parametrisation recovers the parameters. -/
theorem outInv_outMap (p : ℝ × ℂ) :
    outInv (outMap p) =
      (outerRadius ‖p.2‖ • Complex.exp ((p.1 : ℂ) * Complex.I), conj p.2) := by
  have hr : sideRadius (outMap p) = ‖p.2‖ := by
    rw [sideRadius, norm_outMap_add]
    exact add_sub_cancel_right _ _
  have hpos : 0 < outerRadius ‖p.2‖ :=
    div_pos (by linarith [norm_nonneg p.2, profile_nonneg (‖p.2‖ - 1)]) two_pos
  rw [outInv, hr, norm_outMap_snd]
  refine Prod.ext rfl (congrArg conj ?_)
  simp only [outMap]
  rw [inv_smul_smul₀ (innerScale_pos _).ne', inv_smul_smul₀ hpos.ne', mul_assoc,
    ← Complex.exp_add]
  simp

/-- Every point where the defining function vanishes is a value of the parametrisation. -/
theorem exists_outMap_eq {p : ℂ × ℂ} (h : regionFun p = 0) : ∃ x, outMap x = p := by
  have h' : ‖p.1‖ - ‖p.2‖ + profile (‖p.1‖ + ‖p.2‖ - 2) = 0 := h
  have hr : 0 ≤ sideRadius p := by
    rw [sideRadius]
    by_contra hn
    push Not at hn
    rw [profile_eq_abs (by rw [abs_of_neg (by linarith)]; linarith),
      abs_of_neg (by linarith)] at h'
    linarith [norm_nonneg p.1]
  have hu : ‖p.1‖ + ‖p.2‖ - 2 = sideRadius p - 1 := by rw [sideRadius]; ring
  rw [hu] at h'
  have hb : ‖p.2‖ = outerRadius (sideRadius p) := by
    rw [outerRadius]
    have hs : ‖p.1‖ + ‖p.2‖ = sideRadius p + 1 := by rw [sideRadius]; ring
    linarith
  have hb0 : 0 < ‖p.2‖ := by
    rw [hb, outerRadius]
    linarith [profile_nonneg (sideRadius p - 1)]
  refine ⟨(Complex.arg p.2,
    (innerScale (sideRadius p))⁻¹ • p.1 * (‖p.2‖⁻¹ • p.2)), ?_⟩
  have hw : ‖(innerScale (sideRadius p))⁻¹ • p.1 * (‖p.2‖⁻¹ • p.2)‖ = sideRadius p := by
    rw [norm_mul, norm_smul, norm_smul, norm_inv, norm_inv,
      Real.norm_of_nonneg (innerScale_pos _).le, norm_norm, inv_mul_cancel₀ hb0.ne', mul_one]
    have ha : ‖p.1‖ = innerScale (sideRadius p) * sideRadius p := by
      rw [innerScale_mul]
      have hs : ‖p.1‖ + ‖p.2‖ = sideRadius p + 1 := by rw [sideRadius]; ring
      linarith
    rw [ha, inv_mul_cancel_left₀ (innerScale_pos _).ne']
  have he : ‖p.2‖⁻¹ • p.2 = Complex.exp ((Complex.arg p.2 : ℂ) * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I p.2]
    rw [norm_mul, Complex.norm_real, norm_norm, Complex.norm_exp_ofReal_mul_I, mul_one,
      ← Complex.real_smul, inv_smul_smul₀ hb0.ne']
  refine Prod.ext ?_ ?_
  · simp only [outMap]
    rw [hw, he, mul_assoc, ← Complex.exp_add]
    simp [(innerScale_pos _).ne']
  · simp only [outMap]
    rw [hw, ← hb, ← he, smul_inv_smul₀ hb0.ne']

end FloerAnalysis

end
