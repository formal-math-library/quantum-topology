/-
The polar curves and surfaces into which the maps of the box models take hairpins.
-/
import Canon.Bridge.Proofs.Clasper.Model.ForthMaps
import Canon.Bridge.Proofs.Clasper.Model.HairpinPosition

/-!
# The images of hairpins and framing planes as polar graphs

The map of the plane of a hairpin is a diffeomorphism near the loop of half an edge.  Hence the
image of the plane near the loop is a graph over a neighbourhood of the polar curve of the loop.

## Main definitions and results

* `Clasper.ModelBridge.hairpinRadius`, `Clasper.ModelBridge.hairpinHeight`: the radius of the
  curve and the height of the surface.
* `Clasper.ModelBridge.kindMap_core`, `Clasper.ModelBridge.kindMap_plane`: the images of hairpins
  and of framing planes.
-/

noncomputable section

open Set Filter Topology Function Real
open scoped ContDiff

namespace Clasper.ModelBridge

open Canon.UnknotTube (V)
open Canon.Clasper (Constituent nodeTurn edgeTurn hairpin framingPlane slab hairpinProfile
  ovalFactor_mul ovalFactor_symm)
open Canon.ClaspModel (clamp clamp_props exists_hasDerivAt_clamp)

/-- The point of the oval with parameter `t`. -/
def loopParam (t : ℝ) : ℝ × ℝ := (loopA t, loopB t)

/-- The vertical projection of the plane of a hairpin. -/
def planeShadow (arm : V → ℝ × ℂ) (x : ℝ × ℝ) : ℂ := (planeArm arm x).2

/-- The part of the plane that lies in the framing planes of the two hairpins. -/
def planeRegion : Set (ℝ × ℝ) :=
  {x | (-3 < x.1 ∧ x.1 < 58 / 5) ∧ |x.2| < 2 ∧
    1 / 4 < x.1 ^ 2 + x.2 ^ 2 ∧ 1 / 4 < (10 - x.1) ^ 2 + x.2 ^ 2}

theorem isOpen_planeRegion : IsOpen planeRegion :=
  ((isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_fst continuous_const)).inter
    ((isOpen_lt continuous_snd.abs continuous_const).inter
      ((isOpen_lt continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))).inter
        (isOpen_lt continuous_const
          (((continuous_const.sub continuous_fst).pow 2).add (continuous_snd.pow 2)))))

theorem continuous_loopParam : Continuous loopParam :=
  (contDiff_loopA.prodMk contDiff_loopB).continuous

theorem loopParam_mem (t : ℝ) : loopParam t ∈ planeRegion := by
  obtain ⟨h1, h2⟩ := loopA_bounds t
  have hb := abs_loopB_le t
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp only [loopParam]
  · linarith
  · linarith
  · linarith
  all_goals
    rcases lt_or_ge (loopA t) (-1 / 2) with h | h
    · nlinarith [sq_nonneg (loopB t)]
    rcases le_or_gt (loopA t) (21 / 2) with h' | h'
    · rw [loopB_sq_eq_one h h']; nlinarith [sq_nonneg (loopA t), sq_nonneg (10 - loopA t)]
    · nlinarith [sq_nonneg (loopB t)]

theorem isCompact_range_loopParam : IsCompact (range loopParam) := by
  have hp : Periodic loopParam (2 * π) := fun t =>
    Prod.ext (periodic_loopA t) (periodic_loopB t)
  rw [← hp.image_Icc two_pi_pos 0]
  exact isCompact_Icc.image continuous_loopParam

/-- A linear map of the plane with nonzero determinant is invertible. -/
theorem exists_equiv_of_det {L : (ℝ × ℝ) →L[ℝ] ℂ}
    (h : (L (1, 0)).re * (L (0, 1)).im - (L (0, 1)).re * (L (1, 0)).im ≠ 0) :
    ∃ e : (ℝ × ℝ) ≃L[ℝ] ℂ, (e : (ℝ × ℝ) →L[ℝ] ℂ) = L := by
  have hinj : Injective L.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ hab
    have e : L (a, b) = a • L (1, 0) + b • L (0, 1) := by
      rw [← map_smul, ← map_smul, ← map_add]; simp
    have hr : a * (L (1, 0)).re + b * (L (0, 1)).re = 0 := by
      simpa [show L (a, b) = 0 from hab] using (congrArg Complex.re e).symm
    have hi : a * (L (1, 0)).im + b * (L (0, 1)).im = 0 := by
      simpa [show L (a, b) = 0 from hab] using (congrArg Complex.im e).symm
    have ha : a = 0 := (mul_eq_zero.1 (by
      linear_combination (L (0, 1)).im * hr - (L (0, 1)).re * hi :
        a * ((L (1, 0)).re * (L (0, 1)).im - (L (0, 1)).re * (L (1, 0)).im) = 0)).resolve_right h
    have hb : b = 0 := (mul_eq_zero.1 (by
      linear_combination (L (1, 0)).re * hi - (L (1, 0)).im * hr :
        b * ((L (1, 0)).re * (L (0, 1)).im - (L (0, 1)).re * (L (1, 0)).im) = 0)).resolve_right h
    simp [ha, hb]
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Complex.finrank_real_complex])).1 hinj⟩).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ => rfl⟩

variable {arm : V → ℝ × ℂ} {k m : ℝ}

theorem contDiffAt_planeShadow (h : IsArmMap arm) {x : ℝ × ℝ} (hx : x.2 < 103 / 50) :
    ContDiffAt ℝ ∞ (planeShadow arm) x :=
  contDiff_snd.contDiffAt.comp x (contDiffAt_planeArm h hx)

/-- Where the coordinate across the band only depends on `b` the shadow is regular. -/
theorem exists_fderiv_equiv {G : ℝ × ℝ → ℂ} {x : ℝ × ℝ} (hG : DifferentiableAt ℝ G x) {r i : ℝ}
    (hr0 : r ≠ 0) (hi0 : i ≠ 0) (hr : HasDerivAt (fun a => (G (a, x.2)).re) r x.1)
    (hi : HasDerivAt (fun b => (G (x.1, b)).im) i x.2)
    (hzero : (fun a => (G (a, x.2)).im) =ᶠ[𝓝 x.1] fun _ => (G x).im) :
    ∃ e : (ℝ × ℝ) ≃L[ℝ] ℂ, (e : (ℝ × ℝ) →L[ℝ] ℂ) = fderiv ℝ G x := by
  have h1 : HasDerivAt (fun s : ℝ => (s, x.2)) ((1 : ℝ), (0 : ℝ)) x.1 :=
    (hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2)
  have h2 : HasDerivAt (fun s : ℝ => (x.1, s)) ((0 : ℝ), (1 : ℝ)) x.2 :=
    (hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2)
  have hre : HasFDerivAt (fun y => (G y).re) (Complex.reCLM.comp (fderiv ℝ G x)) x :=
    Complex.reCLM.hasFDerivAt.comp x hG.hasFDerivAt
  have him : HasFDerivAt (fun y => (G y).im) (Complex.imCLM.comp (fderiv ℝ G x)) x :=
    Complex.imCLM.hasFDerivAt.comp x hG.hasFDerivAt
  have e1 : (fderiv ℝ G x (1, 0)).re = r := (hre.comp_hasDerivAt (l := fun y => (G y).re) x.1
      h1).unique hr
  have e2 : (fderiv ℝ G x (1, 0)).im = 0 := (him.comp_hasDerivAt (l := fun y => (G y).im) x.1
      h1).unique
    ((hasDerivAt_const x.1 (G x).im).congr_of_eventuallyEq hzero)
  have e3 : (fderiv ℝ G x (0, 1)).im = i := (him.comp_hasDerivAt (l := fun y => (G y).im) x.2
      h2).unique hi
  refine exists_equiv_of_det ?_
  rw [e1, e2, e3]
  simpa using mul_ne_zero hr0 hi0

/-- Near the loop the shadow of the plane is regular. -/
theorem IsPlaneShape.exists_fderiv_loopParam (h : IsPlaneShape arm k m) (t : ℝ) :
    ∃ e : (ℝ × ℝ) ≃L[ℝ] ℂ, (e : (ℝ × ℝ) →L[ℝ] ℂ) = fderiv ℝ (planeShadow arm) (loopParam t) := by
  have hd : DifferentiableAt ℝ (planeShadow arm) (loopParam t) :=
    (contDiffAt_planeShadow h.isArmMap (loopB_lt t)).differentiableAt (by simp)
  have hb := abs_loopB_le t
  have hsq := squeeze_eq_self hb
  obtain ⟨db, hdb, hSb⟩ := exists_hasDerivAt_squeeze (loopB t)
  have hbr : breadth ≠ 0 := by norm_num [breadth]
  have hbev : ∀ᶠ b in 𝓝 (loopB t), b < 103 / 50 := gt_mem_nhds (loopB_lt t)
  rcases lt_or_ge (loopA t) (1 / 2) with hc | hc
  · obtain ⟨W, hW, hWc⟩ := h.centre
    have hb2 := loopB_sq.1 (by linarith : loopA t ≤ 6)
    obtain ⟨hx, -, -⟩ := along_bounds h.mem_Icc (abs_squeeze_lt (loopA t)) hb
      (by simpa [hsq] using profile_along_lt hb2)
    obtain ⟨d, hd0, -, hWd⟩ := hW.exists_hasDerivAt _ hx
    obtain ⟨da, hda, hSa⟩ := exists_hasDerivAt_squeeze (loopA t)
    set C : ℝ × ℝ → ℝ :=
      fun x => m * squeeze x.1 + W (squeeze x.2 - m * squeeze x.1) with hC
    have heq : ∀ᶠ x : ℝ × ℝ in 𝓝 (loopParam t), planeShadow arm x =
        ⟨k * (squeeze x.1 - m * C x), breadth * C x⟩ := by
      filter_upwards [hWc _ _ hc hb2, continuousAt_fst.eventually (gt_mem_nhds hc),
        continuousAt_snd.eventually hbev] with x hx h1 h2
      rw [planeShadow, planeArm_eq_arm h.isArmMap (by linarith) h2]
      exact hx
    have hWd' : HasDerivAt W d (squeeze (loopB t) - m * squeeze (loopA t)) := by rwa [hsq]
    have hCa : HasDerivAt (fun a => C (a, loopB t)) (m * da + d * -(m * da)) (loopA t) :=
      (hSa.const_mul m).add (hWd'.comp (loopA t) ((hSa.const_mul m).const_sub (squeeze (loopB t))))
    have hCb : HasDerivAt (fun b => C (loopA t, b)) (d * db) (loopB t) :=
      (hWd'.comp (loopB t) (hSb.sub_const (m * squeeze (loopA t)))).const_add
          (m * squeeze (loopA t))
    have ha : ∀ᶠ a in 𝓝 (loopA t), planeShadow arm (a, loopB t) =
        ⟨k * (squeeze a - m * C (a, loopB t)), breadth * C (a, loopB t)⟩ :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually heq
    have hb' : ∀ᶠ b in 𝓝 (loopB t), planeShadow arm (loopA t, b) =
        ⟨k * (squeeze (loopA t) - m * C (loopA t, b)), breadth * C (loopA t, b)⟩ :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually heq
    have h1 : HasDerivAt (fun s : ℝ => (s, loopB t)) ((1 : ℝ), (0 : ℝ)) (loopA t) :=
      (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
    have h2 : HasDerivAt (fun s : ℝ => (loopA t, s)) ((0 : ℝ), (1 : ℝ)) (loopB t) :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    have Hre : HasFDerivAt (fun y => (planeShadow arm y).re)
        (Complex.reCLM.comp (fderiv ℝ (planeShadow arm) (loopParam t))) (loopParam t) :=
      Complex.reCLM.hasFDerivAt.comp (loopParam t) hd.hasFDerivAt
    have Him : HasFDerivAt (fun y => (planeShadow arm y).im)
        (Complex.imCLM.comp (fderiv ℝ (planeShadow arm) (loopParam t))) (loopParam t) :=
      Complex.imCLM.hasFDerivAt.comp (loopParam t) hd.hasFDerivAt
    have e1 : (fderiv ℝ (planeShadow arm) (loopParam t) (1, 0)).re =
        k * (da - m * (m * da + d * -(m * da))) :=
      (Hre.comp_hasDerivAt (l := fun y => (planeShadow arm y).re) (loopA t) h1).unique
        (((hSa.sub (hCa.const_mul m)).const_mul k).congr_of_eventuallyEq
          (ha.mono fun a e => congrArg Complex.re e))
    have e2 : (fderiv ℝ (planeShadow arm) (loopParam t) (1, 0)).im =
        breadth * (m * da + d * -(m * da)) :=
      (Him.comp_hasDerivAt (l := fun y => (planeShadow arm y).im) (loopA t) h1).unique
        ((hCa.const_mul breadth).congr_of_eventuallyEq (ha.mono fun a e => congrArg Complex.im e))
    have e3 : (fderiv ℝ (planeShadow arm) (loopParam t) (0, 1)).re = k * -(m * (d * db)) :=
      (Hre.comp_hasDerivAt (l := fun y => (planeShadow arm y).re) (loopB t) h2).unique
        ((((hCb.const_mul m).const_sub (squeeze (loopA t))).const_mul k).congr_of_eventuallyEq
          (hb'.mono fun b e => congrArg Complex.re e))
    have e4 : (fderiv ℝ (planeShadow arm) (loopParam t) (0, 1)).im = breadth * (d * db) :=
      (Him.comp_hasDerivAt (l := fun y => (planeShadow arm y).im) (loopB t) h2).unique
        ((hCb.const_mul breadth).congr_of_eventuallyEq (hb'.mono fun b e => congrArg Complex.im e))
    refine exists_equiv_of_det ?_
    rw [e1, e2, e3, e4]
    have hne : k * breadth * da * (d * db) ≠ 0 := by simp [h.pos.ne', hbr, hda.ne', hd0.ne',
        hdb.ne']
    exact fun e => hne (by linear_combination e)
  rcases lt_or_ge (loopA t) 6 with h6 | h6
  · obtain ⟨U, hU⟩ := h.side _ (loopB_sq_eq_one (by linarith : -1 / 2 ≤ loopA t) (by linarith))
    obtain ⟨⟨du, hdu, hUd⟩, -⟩ := hU _ (by linarith) h6
    have ha : ∀ᶠ a in 𝓝 (loopA t),
        planeShadow arm (a, loopB t) = ⟨U a, breadth * loopB t⟩ := by
      filter_upwards [lt_mem_nhds (show 0 < loopA t by linarith), gt_mem_nhds h6] with a h0 h1
      rw [planeShadow, planeArm_eq_arm h.isArmMap (by linarith) (loopB_lt t)]
      exact (hU a h0 h1).2
    refine exists_fderiv_equiv hd (r := du) (i := breadth * db) hdu.ne'
      (mul_ne_zero hbr hdb.ne') ?_ ?_ ?_
    · exact hUd.congr_of_eventuallyEq (ha.mono fun a e => congrArg Complex.re e)
    · refine (hSb.const_mul breadth).congr_of_eventuallyEq (hbev.mono fun b hb' => ?_)
      show (planeShadow arm (loopA t, b)).im = breadth * squeeze b
      rw [planeShadow, planeArm_eq_arm h.isArmMap (by linarith) hb']
      exact h.across _ _ (by linarith) hb'
    · filter_upwards [ha] with a e
      show (planeShadow arm (a, loopB t)).im = (planeShadow arm (loopParam t)).im
      rw [e, loopParam, ha.self_of_nhds]
  -- at the edge the position along the band only depends on `a`
  have hu : ∀ a b, 39 / 10 ≤ a → b < 103 / 50 → planeShadow arm (a, b) =
      ⟨edgeU (a - 10), clamp (17 / 10) (9 / 5)
        (ownScale (a - 10) * squeeze b / (1 + tilt (a - 10)))⟩ := fun a b ha hb' => by
    rw [planeShadow, planeArm_eq_edge h.isArmMap ha hb', planeChart_apply]
    refine Complex.ext ?_ ?_ <;>
      simp [halfStages, halfShear, halfScale, planePoint,
        squeeze_eq_self (by norm_num : |(0 : ℝ)| ≤ 1)]
  obtain ⟨du, hdu, hUd⟩ := exists_hasDerivAt_edgeU (loopA t - 10)
  set c := ownScale (loopA t - 10) / (1 + tilt (loopA t - 10)) with hc'
  have hcp : 0 < c := div_pos (ownScale_pos _) (by linarith [tilt_nonneg (loopA t - 10)])
  obtain ⟨dv, hdv, hV⟩ := exists_hasDerivAt_clamp (b := (17 : ℝ) / 10) (B := 9 / 5)
    (by norm_num) (by norm_num) (c * squeeze (loopB t))
  have hre : HasDerivAt (fun a => (planeShadow arm (a, loopB t)).re) du (loopA t) := by
    have := HasDerivAt.comp_sub_const (loopA t) 10 hUd
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (show 39 / 10 < loopA t by linarith)] with a ha
    rw [hu a _ ha.le (loopB_lt t)]
  have him : HasDerivAt (fun b => (planeShadow arm (loopA t, b)).im) (dv * (c * db)) (loopB t) := by
    refine (hV.comp (loopB t) (hSb.const_mul c)).congr_of_eventuallyEq (hbev.mono fun b hb' => ?_)
    show (planeShadow arm (loopA t, b)).im = clamp _ _ (c * squeeze b)
    rw [hu _ b (by linarith) hb', hc', div_mul_eq_mul_div]
  have hre2 : HasDerivAt (fun b => (planeShadow arm (loopA t, b)).re) 0 (loopB t) :=
    (hasDerivAt_const _ (edgeU (loopA t - 10))).congr_of_eventuallyEq
      (hbev.mono fun b hb' => by
        show (planeShadow arm (loopA t, b)).re = _
        rw [hu _ b (by linarith) hb'])
  have h1 : HasDerivAt (fun s : ℝ => (s, loopB t)) ((1 : ℝ), (0 : ℝ)) (loopA t) :=
    (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  have h2 : HasDerivAt (fun s : ℝ => (loopA t, s)) ((0 : ℝ), (1 : ℝ)) (loopB t) :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have Hre : HasFDerivAt (fun y => (planeShadow arm y).re)
      (Complex.reCLM.comp (fderiv ℝ (planeShadow arm) (loopParam t))) (loopParam t) :=
    Complex.reCLM.hasFDerivAt.comp (loopParam t) hd.hasFDerivAt
  have Him : HasFDerivAt (fun y => (planeShadow arm y).im)
      (Complex.imCLM.comp (fderiv ℝ (planeShadow arm) (loopParam t))) (loopParam t) :=
    Complex.imCLM.hasFDerivAt.comp (loopParam t) hd.hasFDerivAt
  have e1 : (fderiv ℝ (planeShadow arm) (loopParam t) (1, 0)).re = du :=
    (Hre.comp_hasDerivAt (l := fun y => (planeShadow arm y).re) (loopA t) h1).unique hre
  have e2 : (fderiv ℝ (planeShadow arm) (loopParam t) (0, 1)).re = 0 :=
    (Hre.comp_hasDerivAt (l := fun y => (planeShadow arm y).re) (loopB t) h2).unique hre2
  have e3 : (fderiv ℝ (planeShadow arm) (loopParam t) (0, 1)).im = dv * (c * db) :=
    (Him.comp_hasDerivAt (l := fun y => (planeShadow arm y).im) (loopB t) h2).unique him
  refine exists_equiv_of_det ?_
  rw [e1, e2, e3]
  have : 0 < du * (dv * (c * db)) := by positivity
  linarith [this]

/-- The conclusion about a radius that `Clasper.ModelBridge.exists_polarRadius` gives for a
loop. -/
def IsLoopRadius (arm : V → ℝ × ℂ) (R : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ R ∧ Periodic R (2 * π) ∧ (∀ φ, 0 < R φ) ∧
    (∀ t, ‖(loop arm t).2‖ = R (loop arm t).2.arg) ∧
    ∀ φ, ∃ t, (loop arm t).2 = (R φ : ℂ) * Complex.exp (φ * Complex.I)

theorem IsPlaneShape.exists_isLoopRadius (h : IsPlaneShape arm k m) : ∃ R, IsLoopRadius arm R :=
  exists_polarRadius (contDiff_loop_snd h.isArmMap)
    (fun t => congrArg Prod.snd (periodic_loop arm t)) h.turning h.eq_of_mem_ray

theorem IsPlaneShape.injOn_planeShadow (h : IsPlaneShape arm k m) :
    InjOn (planeShadow arm) (range loopParam) := by
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ e
  obtain ⟨n, rfl⟩ := h.eq_of_mem_ray s t 1 one_pos (by rw [one_smul]; exact e)
  exact Prod.ext ((periodic_loopA.int_mul n) t) ((periodic_loopB.int_mul n) t)

/-- **The image of the plane near the loop is a graph over a neighbourhood of the polar curve.** -/
theorem IsPlaneShape.exists_height (h : IsPlaneShape arm k m) {R : ℝ → ℝ}
    (hR : IsLoopRadius arm R) :
    ∃ H : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (uncurry H) ∧ (∀ a, Periodic (fun φ => H φ a) (2 * π)) ∧
      (∀ φ t, (loop arm t).2 = (R φ : ℂ) * Complex.exp (φ * Complex.I) →
        H φ 0 = (loop arm t).1) ∧
      ∃ ε > 0, ∀ φ a, |a| < ε →
        ∃ x ∈ planeRegion, planeArm arm x = Polar.polarPoint φ (R φ + a) (H φ a) := by
  obtain ⟨hRc, hRp, hR0, -, hRe⟩ := hR
  set G := planeShadow arm
  set U₀ : Set (ℝ × ℝ) := {x | x ∈ planeRegion ∧
    fderiv ℝ G x ∈ range ((↑) : ((ℝ × ℝ) ≃L[ℝ] ℂ) → ((ℝ × ℝ) →L[ℝ] ℂ))} with hU₀
  have hlt : ∀ x ∈ planeRegion, x.2 < 103 / 50 := fun x hx => by
    linarith [(abs_lt.1 hx.2.1).2]
  have hU₀o : IsOpen U₀ := by
    refine ContinuousOn.isOpen_inter_preimage (f := fderiv ℝ G)
      (t := range ((↑) : ((ℝ × ℝ) ≃L[ℝ] ℂ) → ((ℝ × ℝ) →L[ℝ] ℂ))) (fun x hx => ?_)
      isOpen_planeRegion ContinuousLinearEquiv.isOpen
    exact (((contDiffAt_planeShadow h.isArmMap (hlt x hx)).fderiv_right (m := 0)
      (by simp)).continuousAt).continuousWithinAt
  have hΓ : range loopParam ⊆ U₀ := by
    rintro _ ⟨t, rfl⟩
    exact ⟨loopParam_mem t, h.exists_fderiv_loopParam t⟩
  have hd : ∀ x ∈ U₀, ∃ e : (ℝ × ℝ) ≃L[ℝ] ℂ,
      HasFDerivAt G (e : (ℝ × ℝ) →L[ℝ] ℂ) x := fun x hx => by
    obtain ⟨e, he⟩ := hx.2
    exact ⟨e, he ▸ ((contDiffAt_planeShadow h.isArmMap (hlt x hx.1)).differentiableAt
      (by simp)).hasFDerivAt⟩
  obtain ⟨O₁, hO₁, hΓO₁, hinj₁⟩ := h.injOn_planeShadow.exists_isOpen_superset
    isCompact_range_loopParam
    (fun x hx => (contDiffAt_planeShadow h.isArmMap (hlt x (hΓ hx).1)).continuousAt)
    fun x hx => by
      obtain ⟨e, he⟩ := hd x (hΓ hx)
      have hs := (contDiffAt_planeShadow h.isArmMap (hlt x (hΓ hx).1)).hasStrictFDerivAt' he
        (by simp)
      refine ⟨(hs.toOpenPartialHomeomorph G).source,
        (hs.toOpenPartialHomeomorph G).open_source.mem_nhds
          hs.mem_toOpenPartialHomeomorph_source, ?_⟩
      intro a ha b hb e'
      exact (hs.toOpenPartialHomeomorph G).injOn ha hb (by
        rw [hs.toOpenPartialHomeomorph_coe]; exact e')
  set O := O₁ ∩ U₀
  have hΓO : range loopParam ⊆ O := subset_inter hΓO₁ hΓ
  have hinj : InjOn G O := hinj₁.mono inter_subset_left
  set W := G '' O
  set g := invFunOn G O
  have hlocal : ∀ x ∈ O, W ∈ 𝓝 (G x) ∧ ContDiffAt ℝ ∞ g (G x) := by
    intro x hx
    obtain ⟨e, he⟩ := hd x hx.2
    have hc := contDiffAt_planeShadow h.isArmMap (hlt x hx.2.1)
    have hs := hc.hasStrictFDerivAt' he (by simp)
    have hO : O ∈ 𝓝 x := (hO₁.inter hU₀o).mem_nhds hx
    refine ⟨by rw [← hs.map_nhds_eq_of_equiv]; exact image_mem_map hO, ?_⟩
    have hl := hc.to_localInverse he (by simp)
    have hl0 : hc.localInverse he (by simp) (G x) = x := hc.localInverse_apply_image he (by simp)
    refine hl.congr_of_eventuallyEq ?_
    have h1 : ∀ᶠ y in 𝓝 (G x), G (hc.localInverse he (by simp) y) = y :=
      hs.eventually_right_inverse
    have h2 : ∀ᶠ y in 𝓝 (G x), hc.localInverse he (by simp) y ∈ O := by
      have := hl.continuousAt
      rw [ContinuousAt, hl0] at this
      exact this hO
    filter_upwards [h1, h2] with y e1 e2
    show invFunOn G O y = _
    conv_lhs => rw [← e1]
    exact hinj.leftInvOn_invFunOn e2
  have hW : IsOpen W := isOpen_iff_mem_nhds.2 fun y ⟨x, hx, e⟩ => e ▸ (hlocal x hx).1
  -- the points of the curve, and a uniform width
  set c : ℝ × ℝ → ℂ := fun y => ((R y.1 + y.2 : ℝ) : ℂ) * Complex.exp (y.1 * Complex.I)
  have hc : ContDiff ℝ ∞ c :=
    (Complex.ofRealCLM.contDiff.comp ((hRc.comp contDiff_fst).add contDiff_snd)).mul
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).cexp
  have hcp : ∀ φ a, c (φ + 2 * π, a) = c (φ, a) := fun φ a => by
    simp only [c, hRp φ]
    push_cast
    rw [add_mul (φ : ℂ), Complex.exp_periodic]
  have hsub : Icc 0 (2 * π) ×ˢ ({0} : Set ℝ) ⊆ c ⁻¹' W := by
    rintro ⟨φ, a⟩ ⟨-, rfl : a = 0⟩
    obtain ⟨t, ht⟩ := hRe φ
    exact ⟨loopParam t, hΓO ⟨t, rfl⟩, by simpa [c, G, planeShadow, loop, loopParam] using ht⟩
  obtain ⟨δ, hδ, hδW⟩ := (isCompact_Icc.prod isCompact_singleton).exists_thickening_subset_open
    (hW.preimage hc.continuous) hsub
  have hall : ∀ φ a, |a| < δ → c (φ, a) ∈ W := by
    intro φ a ha
    have e : c (φ, a) = c (toIcoMod two_pi_pos 0 φ, a) := by
      exact ((Periodic.sub_zsmul_eq (f := fun x => c (x, a)) (fun x => hcp x a)) _).symm
    rw [e]
    refine hδW (Metric.mem_thickening_iff.2 ⟨(toIcoMod two_pi_pos 0 φ, 0), ⟨?_, rfl⟩, ?_⟩)
    · exact Ico_subset_Icc_self (by simpa using toIcoMod_mem_Ico two_pi_pos 0 φ)
    · simpa [Prod.dist_eq, hδ, Real.dist_eq] using ha
  have hclamp := clamp_props (half_pos hδ).le (half_lt_self hδ)
  refine ⟨fun φ a => (planeArm arm (g (c (φ, clamp (δ / 2) δ a)))).1, ?_, fun a φ => ?_,
    fun φ t ht => ?_, δ / 2, half_pos hδ, fun φ a ha => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun y => ?_
    obtain ⟨x, hx, hxy⟩ := hall y.1 _ (hclamp y.2).2
    have hg : g (c (y.1, clamp (δ / 2) δ y.2)) = x := hxy ▸ hinj.leftInvOn_invFunOn hx
    refine contDiff_fst.contDiffAt.comp y ?_
    have hP : ContDiffAt ℝ ∞ (planeArm arm) (g (c (y.1, clamp (δ / 2) δ y.2))) :=
      contDiffAt_planeArm h.isArmMap (by rw [hg]; exact hlt x hx.2.1)
    refine hP.comp (f := fun y => g (c (y.1, clamp (δ / 2) δ y.2))) y ?_
    refine ContDiffAt.comp (f := fun y : ℝ × ℝ => c (y.1, clamp (δ / 2) δ y.2)) y
      (hxy ▸ (hlocal x hx).2) ?_
    exact (hc.comp (contDiff_fst.prodMk
      (Canon.ClaspModel.contDiff_clamp.comp contDiff_snd))).contDiffAt
  · simp only [hcp]
  · have h0 : clamp (δ / 2) δ 0 = 0 := (hclamp 0).1 (by simpa using (half_pos hδ).le)
    have e : c (φ, 0) = G (loopParam t) := by simpa [c, G, planeShadow, loop, loopParam] using
        ht.symm
    simp only [h0, e, g, hinj.leftInvOn_invFunOn (hΓO ⟨t, rfl⟩)]
    rfl
  · obtain ⟨x, hx, hxy⟩ := hall φ a (ha.trans (half_lt_self hδ))
    refine ⟨x, hx.2.1, ?_⟩
    have hcl : clamp (δ / 2) δ a = a := (hclamp a).1 ha.le
    simp only [hcl, ← hxy, g, hinj.leftInvOn_invFunOn hx]
    refine Prod.ext rfl ?_
    show G x = _
    rw [hxy]
    rfl

/-! ### The constituents -/

theorem exists_isPlaneShape (c : Constituent) : ∃ k m, IsPlaneShape (kindMap c) k m := by
  cases c
  exacts [⟨_, _, isPlaneShape_nodeMap⟩, ⟨_, _, isPlaneShape_endMap⟩, ⟨_, _, isPlaneShape_endMap⟩]

theorem isArmMap_kindMap (c : Constituent) : IsArmMap (kindMap c) := by
  obtain ⟨_, _, h⟩ := exists_isPlaneShape c
  exact h.isArmMap

theorem exists_isLoopRadius_kindMap (c : Constituent) : ∃ R, IsLoopRadius (kindMap c) R := by
  obtain ⟨_, _, h⟩ := exists_isPlaneShape c
  exact h.exists_isLoopRadius

/-- The radius of the image of the hairpins of half an edge. -/
def hairpinRadius (c : Constituent) : ℝ → ℝ := (exists_isLoopRadius_kindMap c).choose

theorem isLoopRadius_hairpinRadius (c : Constituent) :
    IsLoopRadius (kindMap c) (hairpinRadius c) :=
  (exists_isLoopRadius_kindMap c).choose_spec

theorem exists_hairpinHeight (c : Constituent) :
    ∃ H : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (uncurry H) ∧ (∀ a, Periodic (fun φ => H φ a) (2 * π)) ∧
      (∀ φ t, (loop (kindMap c) t).2 = (hairpinRadius c φ : ℂ) * Complex.exp (φ * Complex.I) →
        H φ 0 = (loop (kindMap c) t).1) ∧
      ∃ ε > 0, ∀ φ a, |a| < ε → ∃ x ∈ planeRegion,
        planeArm (kindMap c) x = Polar.polarPoint φ (hairpinRadius c φ + a) (H φ a) := by
  obtain ⟨_, _, h⟩ := exists_isPlaneShape c
  exact h.exists_height (isLoopRadius_hairpinRadius c)

/-- The height of the image of the framing planes over the given distance from the image of the
hairpins. -/
def hairpinHeight (c : Constituent) : ℝ → ℝ → ℝ := (exists_hairpinHeight c).choose

theorem contDiff_hairpinRadius (c : Constituent) : ContDiff ℝ ∞ (hairpinRadius c) :=
  (isLoopRadius_hairpinRadius c).1

theorem periodic_hairpinRadius (c : Constituent) : Periodic (hairpinRadius c) (2 * π) :=
  (isLoopRadius_hairpinRadius c).2.1

theorem hairpinRadius_pos (c : Constituent) (φ : ℝ) : 0 < hairpinRadius c φ :=
  (isLoopRadius_hairpinRadius c).2.2.1 φ

theorem contDiff_hairpinHeight (c : Constituent) : ContDiff ℝ ∞ (uncurry (hairpinHeight c)) :=
  (exists_hairpinHeight c).choose_spec.1

theorem periodic_hairpinHeight (c : Constituent) (a : ℝ) :
    Periodic (fun φ => hairpinHeight c φ a) (2 * π) :=
  (exists_hairpinHeight c).choose_spec.2.1 a

/-- Each point of the polar curve is a point of the loop. -/
theorem exists_loop_eq_polarPoint (c : Constituent) (φ : ℝ) :
    ∃ t, loop (kindMap c) t =
      Polar.polarPoint φ (hairpinRadius c φ) (hairpinHeight c φ 0) := by
  obtain ⟨t, ht⟩ := (isLoopRadius_hairpinRadius c).2.2.2.2 φ
  exact ⟨t, Prod.ext ((exists_hairpinHeight c).choose_spec.2.2.1 φ t ht).symm ht⟩

/-- The points of the loop and of the polar curve are the same. -/
theorem range_loop (c : Constituent) :
    range (loop (kindMap c)) =
      range fun φ => Polar.polarPoint φ (hairpinRadius c φ) (hairpinHeight c φ 0) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, rfl⟩
    have e : (loop (kindMap c) t).2 = (hairpinRadius c (loop (kindMap c) t).2.arg : ℂ) *
        Complex.exp ((loop (kindMap c) t).2.arg * Complex.I) := by
      rw [← (isLoopRadius_hairpinRadius c).2.2.2.1 t, Complex.norm_mul_exp_arg_mul_I]
    exact ⟨_, Prod.ext ((exists_hairpinHeight c).choose_spec.2.2.1 _ t e) e.symm⟩
  · rintro _ ⟨φ, rfl⟩
    obtain ⟨t, ht⟩ := exists_loop_eq_polarPoint c φ
    exact ⟨t, ht⟩

/-- A constituent map commutes with the turns to its ends. -/
theorem kindMap_turn (c : Constituent) (j : Fin c.numEnds) (p : V) :
    kindMap c (c.turn j p) = slotRot (endSlotOf c j) (kindMap c p) := by
  cases c
  · exact nodeMap_nodeTurn _ p
  all_goals
    have hj : endSlotOf _ j = 0 := Fin.ext (Nat.lt_one_iff.1 j.isLt)
    show endMap (nodeTurn (endSlotOf _ j) p) = slotRot (endSlotOf _ j) (endMap p)
    rw [hj, slotRot_zero, show nodeTurn 0 p = p by ext i; simp [nodeTurn]]

/-- The change of sign of the coordinate across the band at an end of an edge. -/
def endSign (b tw : Bool) : ℝ := if b then twistSign tw else 1

theorem endSign_sq (b tw : Bool) : endSign b tw ^ 2 = 1 := by
  cases b <;> simp [endSign, pow_two, twistSign_mul]

theorem abs_endSign_mul (b tw : Bool) (y : ℝ) : |endSign b tw * y| = |y| := by
  rcases sq_eq_one_iff.1 (endSign_sq b tw) with h | h <;> simp [h]

/-- The plane of the hairpin at an end of an edge, seen from the constituent. -/
theorem endFlip_edgeMap_plane (b tw : Bool) {x : ℝ} (y : ℝ) (hx : x ≤ 58 / 5) :
    endFlip b tw (edgeMap tw (edgeTurn b (planePoint (10 - x) (endSign b tw * y)))) =
      planeChart (halfStages (planePoint (x - 10) y)) := by
  cases b
  · have e : edgeTurn false (planePoint (10 - x) (endSign false tw * y)) = planePoint (x - 10)
        y := by
      ext i; fin_cases i <;> simp [edgeTurn, planePoint, endSign]
    rw [e]
    exact edgeMap_plane_eq tw (by simp [planePoint]) (by simp [planePoint]; linarith)
  · have e : boxFlip tw (edgeTurn true (planePoint (10 - x) (endSign true tw * y))) =
        planePoint (x - 10) y := by
      ext i; fin_cases i <;> simp [boxFlip, edgeTurn, planePoint, endSign, ← mul_assoc,
          twistSign_mul]
    show stdFlip tw _ = _
    rw [← edgeMap_boxFlip, e]
    exact edgeMap_plane_eq tw (by simp [planePoint]) (by simp [planePoint]; linarith)

/-- **The hairpins of half an edge go onto the polar curve.** -/
theorem kindMap_core (c : Constituent) (j : Fin c.numEnds) (b tw : Bool) :
    kindMap c '' (c.turn j '' hairpin) ∪ slotRot (endSlotOf c j) '' (endFlip b tw ''
        (edgeMap tw '' (edgeTurn b '' hairpin))) =
      range fun φ => slotRot (endSlotOf c j)
        (Polar.polarPoint φ (hairpinRadius c φ) (hairpinHeight c φ 0)) := by
  have harm := isArmMap_kindMap c
  have hcomp : (range fun φ => slotRot (endSlotOf c j)
      (Polar.polarPoint φ (hairpinRadius c φ) (hairpinHeight c φ 0))) =
      slotRot (endSlotOf c j) '' range (loop (kindMap c)) := by
    rw [range_loop, ← range_comp]; rfl
  rw [hcomp, image_image, show (fun p => kindMap c (c.turn j p)) =
    fun p => slotRot (endSlotOf c j) (kindMap c p) from funext (kindMap_turn c j),
    ← image_image (g := slotRot (endSlotOf c j)) (f := kindMap c), ← image_union]
  refine congrArg _ (Subset.antisymm ?_ ?_)
  · rintro _ (⟨p, ⟨h6, hb, h2⟩, rfl⟩ | ⟨_, ⟨_, ⟨p, ⟨h6, hb, h2⟩, rfl⟩, rfl⟩, rfl⟩)
    · obtain ⟨t, ha, hbt⟩ := exists_loop_param (a := p 0) (b := p 1)
        (by rw [hb, ovalFactor_mul h6])
      refine ⟨t, ?_⟩
      rw [loop, planeArm_eq_arm harm (by linarith) (loopB_lt t), ha, hbt]
      congr 1
      ext i; fin_cases i <;> simp [planePoint, h2]
    · obtain ⟨t, ha, hbt⟩ := exists_loop_param (a := 10 - p 0) (b := endSign b tw * p 1)
        (by rw [mul_pow, endSign_sq, one_mul, hb, ovalFactor_symm, ← ovalFactor_mul h6]; ring)
      refine ⟨t, ?_⟩
      have h0 : -3 / 2 ≤ p 0 := Canon.Clasper.neg_three_half_le_of_mem ⟨h6, hb, h2⟩
      rw [loop, planeArm_eq_edge harm (by linarith) (loopB_lt t),
        ← endFlip_edgeMap_plane b tw _ (by linarith : loopA t ≤ 58 / 5), ha, hbt, sub_sub_cancel,
        ← mul_assoc, ← pow_two, endSign_sq, one_mul]
      congr 3
      ext i; fin_cases i <;> simp [planePoint, h2]
  · rintro _ ⟨t, rfl⟩
    rcases le_or_gt (loopA t) 5 with h | h
    · refine .inl ⟨planePoint (loopA t) (loopB t), ⟨by simp [planePoint]; linarith,
        by simpa [planePoint] using loopB_sq.1 (by linarith : loopA t ≤ 6), by simp
            [planePoint]⟩, ?_⟩
      rw [loop, planeArm_eq_arm harm (by linarith) (loopB_lt t)]
    · refine .inr ⟨_, ⟨_, ⟨planePoint (10 - loopA t) (endSign b tw * loopB t),
        ⟨by simp [planePoint]; linarith, ?_, by simp [planePoint]⟩, rfl⟩, rfl⟩, ?_⟩
      · simpa [planePoint, mul_pow, endSign_sq] using loopB_sq.2 (by linarith : 4 ≤ loopA t)
      · rw [endFlip_edgeMap_plane b tw _ (by linarith [(loopA_bounds t).2] : loopA t ≤ 58 / 5),
          loop, planeArm_eq_edge harm (by linarith) (loopB_lt t)]

/-- **The polar surface near the curve is in the image of the framing planes.** -/
theorem kindMap_plane (c : Constituent) (j : Fin c.numEnds) (b tw : Bool) (φ : ℝ) :
    ∀ᶠ x : ℝ × ℝ in 𝓝 (φ, 0), slotRot (endSlotOf c j)
        (Polar.polarPoint x.1 (hairpinRadius c x.1 + x.2) (hairpinHeight c x.1 x.2)) ∈
      kindMap c '' (c.turn j '' framingPlane) ∪ slotRot (endSlotOf c j) ''
        (endFlip b tw '' (edgeMap tw '' (edgeTurn b '' framingPlane))) := by
  obtain ⟨ε, hε, hx⟩ := (exists_hairpinHeight c).choose_spec.2.2.2
  have hev : ∀ᶠ x : ℝ × ℝ in 𝓝 (φ, 0), |x.2| < ε :=
    continuous_snd.abs.continuousAt.eventually (gt_mem_nhds (by simpa using hε))
  filter_upwards [hev] with y hy
  obtain ⟨⟨u, v⟩, ⟨⟨hu1, hu2⟩, hv, h0, h10⟩, e⟩ := hx y.1 y.2 hy
  simp only at hu1 hu2 hv h0 h10
  obtain ⟨hv1, hv2⟩ := abs_lt.1 hv
  show slotRot _ (Polar.polarPoint y.1 _ ((exists_hairpinHeight c).choose y.1 y.2)) ∈ _
  rw [← e]
  have harm := isArmMap_kindMap c
  have hmem : ∀ a w : ℝ, -3 ≤ a → a ≤ 6 → |w| < 2 → 1 / 4 < a ^ 2 + w ^ 2 →
      planePoint a w ∈ framingPlane := fun a w h1 h2 h3 h4 => by
    obtain ⟨h3a, h3b⟩ := abs_lt.1 h3
    exact ⟨⟨⟨by simpa [planePoint] using h1, by simpa [planePoint] using h2⟩,
      ⟨by simp [planePoint]; linarith, by simp [planePoint]; linarith⟩,
      by simp [planePoint], by simp [planePoint]⟩, by simp [planePoint],
      by simpa [planePoint] using h4.le⟩
  rcases le_or_gt u 5 with h | h
  · left
    rw [image_image]
    refine ⟨planePoint u v, hmem u v hu1.le (by linarith) hv h0, ?_⟩
    show kindMap c (c.turn j (planePoint u v)) = _
    rw [kindMap_turn, planeArm_eq_arm harm (by linarith) (by linarith)]
  · right
    refine ⟨_, ⟨_, ⟨_, ⟨planePoint (10 - u) (endSign b tw * v),
      hmem _ _ (by linarith) (by linarith) ((abs_endSign_mul b tw v).trans_lt hv)
        (by rw [mul_pow, endSign_sq, one_mul]; exact h10), rfl⟩, rfl⟩, rfl⟩, ?_⟩
    rw [endFlip_edgeMap_plane b tw _ hu2.le, planeArm_eq_edge harm (by linarith) (by linarith)]

end Clasper.ModelBridge
