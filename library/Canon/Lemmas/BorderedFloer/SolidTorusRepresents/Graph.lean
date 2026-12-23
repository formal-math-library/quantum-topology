/-
The punctured torus of the diagram inside the solid torus.
-/
import Canon.Lemmas.BorderedFloer.SolidTorusRepresents.Boundary
import Canon.Lemmas.BorderedFloer.SolidTorusRepresents.TwistedBody

/-!
# The wall

The torus of two angles, with the point `(1, 1)` swollen to the round circle, is the wall of the
solid torus: over the angles `z` it is at the distance `1 - depth ‖z‖` from the core.

## Main results

* `BorderedFloer.SolidModel.isEmbedding_wallMap`, `BorderedFloer.SolidModel.image_wallMap`: the
  punctured torus is embedded onto the open wall.
* `BorderedFloer.SolidModel.wallMap_regular`: smoothly, regularly, in the interior.
* `BorderedFloer.SolidModel.continuousOn_collar`: at the puncture it fills up to the marked circle.
* `BorderedFloer.SolidModel.isCooriented_wallMap`: its orientation followed by a vector towards the
  core is positive.
-/

open scoped Manifold ContDiff Real Topology
open Set Complex ComplexConjugate Filter Module BorderedFloer.PlanarBand
open HeegaardFloer (AngleTorus)
open BorderedFloer.AnalyticDiagramTest (solidTorus torusCircle)

noncomputable section

namespace BorderedFloer.SolidModel

/-- The two angles of a point of the torus. -/
def lift (q : AngleTorus) : ℂ := ⟨(q.1 : ℂ).arg, (q.2 : ℂ).arg⟩

/-- The square with the origin swollen to the round circle. -/
def blow (z : ℂ) : ℂ := ((swell ‖z‖ / ‖z‖ : ℝ) : ℂ) * z

/-- The wall over the torus of two angles. -/
def wallMap (q : AngleTorus) : SolidModel :=
  atAngles (1 - depth ‖blow (lift q)‖) (blow (lift q))

/-- The pair of the wall over the square. -/
def graphMap (z : ℂ) : ℂ × ℂ :=
  (((1 - depth ‖blow z‖ : ℝ) : ℂ) * exp (((blow z).re : ℂ) * I), exp (((blow z).im : ℂ) * I))

/-- The angles give the point of the torus back, and lie in the square. -/
theorem lift_spec (q : AngleTorus) :
    exp (((lift q).re : ℂ) * I) = q.1 ∧ exp (((lift q).im : ℂ) * I) = q.2 ∧ side (lift q) ≤ π ∧
      AngleTorus.proj (lift q) = q :=
  ⟨exp_arg_of_norm (Circle.norm_coe _), exp_arg_of_norm (Circle.norm_coe _),
    max_le (abs_arg_le_pi _) (abs_arg_le_pi _), Prod.ext (Circle.exp_arg _) (Circle.exp_arg _)⟩

/-- The angles of the point over a point inside the square. -/
theorem lift_proj {z : ℂ} (hz : side z < π) : lift (AngleTorus.proj z) = z := by
  have h1 := (le_max_left |z.re| |z.im|).trans_lt hz
  have h2 := (le_max_right |z.re| |z.im|).trans_lt hz
  refine Complex.ext ?_ ?_
  · change (Circle.exp z.re : ℂ).arg = z.re
    rw [Circle.coe_exp]
    exact arg_exp_small h1
  · change (Circle.exp z.im : ℂ).arg = z.im
    rw [Circle.coe_exp]
    exact arg_exp_small h2

/-- The norm of the angles is the distance from `(1, 1)`. -/
theorem norm_lift (q : AngleTorus) : ‖lift q‖ = torusDist q.1 q.2 := by
  obtain ⟨h1, h2, h3, -⟩ := lift_spec q
  rw [← torusDist_exp h3, h1, h2]

/-- Only the puncture has no angles. -/
theorem lift_ne_zero {q : AngleTorus} (hq : q ≠ solidTorus.puncture) : lift q ≠ 0 := by
  intro h
  refine hq (Prod.ext (Circle.ext ?_) (Circle.ext ?_))
  · rw [← (lift_spec q).1, h]
    simp [solidTorus, AngleTorus.mk]
  · rw [← (lift_spec q).2.1, h]
    simp [solidTorus, AngleTorus.mk]

/-- Swelling the square: norms, and rest from one on. -/
theorem blow_spec {z : ℂ} (hz : z ≠ 0) : ‖blow z‖ = swell ‖z‖ ∧ radius < ‖blow z‖ ∧
    (1 ≤ ‖z‖ → blow z = z) ∧ (side z ≤ π → side (blow z) ≤ π) ∧ (‖z‖ < 1 → ‖blow z‖ < 1) := by
  obtain ⟨-, -, -, hgt, hid, hlt⟩ := swell_spec
  have hp := norm_pos_iff.2 hz
  have h0 : 0 < swell ‖z‖ := radius_mem.1.trans (hgt _ hp)
  have e : ‖blow z‖ = swell ‖z‖ := by
    rw [blow, norm_mul, norm_real, Real.norm_of_nonneg (div_nonneg h0.le hp.le),
      div_mul_cancel₀ _ hp.ne']
  have hfix : 1 ≤ ‖z‖ → blow z = z := fun h => by
    rw [blow, hid _ h, div_self hp.ne', ofReal_one, one_mul]
  refine ⟨e, e ▸ hgt _ hp, hfix, fun hs => ?_, fun h => e ▸ hlt _ h⟩
  rcases le_or_gt 1 ‖z‖ with h | h
  · rwa [hfix h]
  · exact (side_le_norm _).trans ((e ▸ hlt _ h).le.trans (by linarith [Real.pi_gt_three]))

/-- The pair of the wall. -/
theorem coe_wallMap (q : AngleTorus) : coe (wallMap q) = graphMap (lift q) := by
  obtain ⟨d0, d1, -, -, -⟩ := depth_spec ‖blow (lift q)‖
  exact coe_atAngles (by rw [abs_le]; constructor <;> linarith) _

/-- The place of a point of the wall. -/
theorem wallMap_spec {q : AngleTorus} (hq : q ≠ solidTorus.puncture) :
    ‖(coe (wallMap q)).1‖ = 1 - depth ‖blow (lift q)‖ ∧ angleDist (wallMap q) = ‖blow (lift q)‖ ∧
      1 / 2 ≤ ‖(coe (wallMap q)).1‖ ∧ ‖(coe (wallMap q)).1‖ < 1 ∧
      radius < angleDist (wallMap q) := by
  obtain ⟨-, hR, -, hs, -⟩ := blow_spec (lift_ne_zero hq)
  obtain ⟨d0, d1, -, d3, -⟩ := depth_spec ‖blow (lift q)‖
  have e1 : ‖(coe (wallMap q)).1‖ = 1 - depth ‖blow (lift q)‖ :=
    norm_fst_atAngles (by linarith) (by linarith) _
  have e2 : angleDist (wallMap q) = ‖blow (lift q)‖ :=
    angleDist_atAngles (by linarith) (by linarith) (hs (lift_spec q).2.2.1)
  exact ⟨e1, e2, by rw [e1]; linarith, by rw [e1]; linarith [d3 hR], e2 ▸ hR⟩

/-! ### Embedding -/

/-- The wall off the marked circle, as a set where the inverse is continuous. -/
def offDisc : Set SolidModel := {y | (coe y).1 ≠ 0 ∧ radius < angleDist y}

/-- The factor of the inverse. -/
def backFactor (d : ℝ) : ℝ := shrink d / d

/-- The inverse of the wall map. -/
def wallBack (y : SolidModel) : AngleTorus :=
  AngleTorus.proj (((backFactor (angleDist y) : ℝ) : ℂ) * angles y)

/-- The inverse gives back the point of the torus. -/
theorem wallBack_wallMap {q : AngleTorus} (hq : q ≠ solidTorus.puncture) :
    wallBack (wallMap q) = q := by
  obtain ⟨e, hR, hfix, hs, hsmall⟩ := blow_spec (lift_ne_zero hq)
  obtain ⟨h1, h2, h3, h4, h5⟩ := wallMap_spec hq
  obtain ⟨d0, d1, -, -, -⟩ := depth_spec ‖blow (lift q)‖
  have hp := norm_pos_iff.2 (lift_ne_zero hq)
  rw [wallBack, h2, backFactor]
  rcases le_or_gt 1 ‖lift q‖ with h | h
  · rw [hfix h, shrink_of_one_le h, div_self hp.ne', ofReal_one, one_mul]
    obtain ⟨u1, u2, u3, -⟩ := lift_spec q
    obtain ⟨a1, a2⟩ := angles_spec (wallMap q)
    obtain ⟨-, b1, b2⟩ := (atAngles_eq_iff (by rw [h1]; linarith) (norm_fst _)
      (show 0 < 1 - depth ‖blow (lift q)‖ by linarith) (by linarith) _ _).1 a2
    rw [hfix h] at b1 b2
    refine Prod.ext (Circle.ext ?_) (Circle.ext ?_)
    · exact (Circle.coe_exp _).trans (b1.trans u1)
    · exact (Circle.coe_exp _).trans (b2.trans u2)
  · have hlt : side (blow (lift q)) < π :=
      (side_le_norm _).trans_lt ((hsmall h).trans (by linarith [Real.pi_gt_three]))
    obtain ⟨a1, a2⟩ := angles_spec (wallMap q)
    obtain ⟨-, b1, b2⟩ := (atAngles_eq_iff (by rw [h1]; linarith) (norm_fst _)
      (show 0 < 1 - depth ‖blow (lift q)‖ by linarith) (by linarith) _ _).1 a2
    have ea : angles (wallMap q) = blow (lift q) :=
      (eq_or_side_eq a1 hlt.le b1 b2).resolve_right fun h' => hlt.ne h'.2
    rw [ea, e, shrink_swell, blow, ← mul_assoc, ← ofReal_mul]
    rw [div_mul_div_comm, mul_comm ‖lift q‖, div_self (mul_ne_zero ?_ hp.ne'), ofReal_one, one_mul,
      (lift_spec q).2.2.2]
    exact (radius_mem.1.trans (e ▸ hR)).ne'

/-- The distance is continuous off the core. -/
theorem continuousAt_angleDist {y : SolidModel} (hy : (coe y).1 ≠ 0) :
    ContinuousAt angleDist y := by
  have h1 : ContinuousAt (fun y : SolidModel => (coe y).1) y :=
    continuous_coe.fst.continuousAt
  have hr : ContinuousAt (fun y : SolidModel => ‖(coe y).1‖⁻¹) y :=
    h1.norm.inv₀ (norm_ne_zero_iff.2 hy)
  have hc : ContinuousAt (fun y : SolidModel => ((‖(coe y).1‖⁻¹ : ℝ) : ℂ)) y :=
    ContinuousAt.comp (g := fun t : ℝ => (t : ℂ)) (f := fun y : SolidModel => ‖(coe y).1‖⁻¹)
      continuous_ofReal.continuousAt hr
  exact ContinuousAt.comp (g := fun x : ℂ × ℂ => torusDist x.1 x.2)
    (f := fun y : SolidModel => (((‖(coe y).1‖⁻¹ : ℝ) : ℂ) * (coe y).1, (coe y).2))
    continuous_torusDist.continuousAt ((hc.mul h1).prodMk continuous_coe.snd.continuousAt)

/-- The inverse is continuous off the disc. -/
theorem continuousOn_wallBack : ContinuousOn wallBack offDisc := fun y hy => by
  have hd := continuousAt_angleDist hy.1
  refine ContinuousAt.continuousWithinAt ?_
  rcases le_or_gt 2 (angleDist y) with h | h
  · -- beyond the unit disc it reads the two angles
    let back : SolidModel → ℂ × ℂ :=
      fun z => (((‖(coe z).1‖⁻¹ : ℝ) : ℂ) * (coe z).1, (coe z).2)
    have hev : (fun z => ((wallBack z).1.1, (wallBack z).2.1)) =ᶠ[𝓝 y] back := by
      filter_upwards [hd.preimage_mem_nhds (Ioi_mem_nhds (show (1 : ℝ) < angleDist y by linarith)),
        continuous_coe.fst.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hy.1)] with z hz hz0
      have hz1 : (1 : ℝ) < angleDist z := hz
      rw [wallBack, backFactor, shrink_of_one_le hz1.le, div_self (by linarith), ofReal_one,
        one_mul]
      obtain ⟨-, a2⟩ := angles_spec z
      have a3 := congrArg coe a2
      rw [coe_atAngles (by rw [abs_of_nonneg (norm_nonneg _)]; exact norm_fst z)] at a3
      refine Prod.ext ?_ ?_
      · change (Circle.exp (angles z).re : ℂ) = ((‖(coe z).1‖⁻¹ : ℝ) : ℂ) * (coe z).1
        conv_rhs => rw [← congrArg Prod.fst a3]
        simp only
        rw [Circle.coe_exp, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, norm_norm,
          ← mul_assoc, ← ofReal_mul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz0), ofReal_one, one_mul]
      · change (Circle.exp (angles z).im : ℂ) = (coe z).2
        conv_rhs => rw [← congrArg Prod.snd a3]
        rw [Circle.coe_exp]
    have hback : ContinuousAt back y :=
      ((continuous_ofReal.continuousAt.comp (continuous_coe.fst.continuousAt.norm.inv₀
        (norm_ne_zero_iff.2 hy.1))).mul continuous_coe.fst.continuousAt).prodMk
          continuous_coe.snd.continuousAt
    have hind : Topology.IsInducing fun q : Circle × Circle => ((q.1 : ℂ), (q.2 : ℂ)) :=
      Topology.IsInducing.subtypeVal.prodMap Topology.IsInducing.subtypeVal
    exact hind.continuousAt_iff.2 (hback.congr hev.symm)
  · -- inside, the angles are continuous
    have hn : ‖angles y‖ < π := by
      rw [← angleDist_eq hy.1]
      linarith [Real.pi_gt_three]
    have hslit : ∀ w : ℂ, w ≠ 0 → |w.arg| < π → w ∈ slitPlane := fun w h0 h =>
      mem_slitPlane_iff_arg.2 ⟨fun e => by rw [e, abs_of_pos Real.pi_pos] at h; linarith, h0⟩
    have hang : ContinuousAt angles y := by
      have h1 := hslit _ hy.1 ((abs_re_le_norm (angles y)).trans_lt hn)
      have h2 := hslit _ (norm_pos_iff.1 (by rw [norm_snd]; exact one_pos))
        ((abs_im_le_norm (angles y)).trans_lt hn)
      exact ContinuousAt.comp (g := fun x : ℝ × ℝ => (⟨x.1, x.2⟩ : ℂ))
        (f := fun y : SolidModel => ((coe y).1.arg, (coe y).2.arg))
        (Manifold3.SphereSplitting.continuous_complex_mk continuous_fst
          continuous_snd).continuousAt
        ((ContinuousAt.comp (f := fun y : SolidModel => (coe y).1) (continuousAt_arg h1)
          continuous_coe.fst.continuousAt).prodMk
        (ContinuousAt.comp (f := fun y : SolidModel => (coe y).2) (continuousAt_arg h2)
          continuous_coe.snd.continuousAt))
    have hfac : ContinuousAt (fun z => backFactor (angleDist z)) y :=
      (continuous_shrink.continuousAt.comp hd).div hd (by linarith [hy.2, radius_mem.1])
    exact AngleTorus.continuous_proj.continuousAt.comp
      ((continuous_ofReal.continuousAt.comp hfac).mul hang)

/-- The torus off the puncture is carried onto the open wall. -/
theorem image_wallMap : wallMap '' {solidTorus.puncture}ᶜ =
    {y | radius < angleDist y ∧ ‖(coe y).1‖ = wall y} := by
  ext y
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨h1, h2, -, -, h5⟩ := wallMap_spec hq
    exact ⟨h5, by rw [wall, h2, h1]⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨d0, d1, -, -, -⟩ := depth_spec (angleDist y)
    have hw : (coe y).1 ≠ 0 := norm_pos_iff.1 (by rw [h2, wall]; linarith)
    obtain ⟨a1, a2⟩ := angles_spec y
    rw [angleDist_eq hw] at h1
    obtain ⟨-, -, -, hgt, hid, -⟩ := swell_spec
    set d := ‖angles y‖ with hddef
    have hd0 : 0 < d := radius_mem.1.trans h1
    set r := shrink d with hrdef
    have hr0 : 0 < r := by
      have := strictMono_shrink h1
      rwa [show shrink radius = 0 by simp [shrink]] at this
    set z := ((r / d : ℝ) : ℂ) * angles y with hz
    have hnz : ‖z‖ = r := by
      rw [hz, norm_mul, norm_real, Real.norm_of_nonneg (by positivity), ← hddef,
        div_mul_cancel₀ _ hd0.ne']
    have hbz : blow z = angles y := by
      rw [blow, hnz, hrdef, swell_shrink, ← hrdef, hz, ← mul_assoc, ← ofReal_mul]
      rw [div_mul_div_comm, mul_comm d r, div_self (by positivity), ofReal_one, one_mul]
    set q := AngleTorus.proj z with hqdef
    have hlift : lift q ≠ 0 ∧ exp (((blow (lift q)).re : ℂ) * I) = exp (((angles y).re : ℂ) * I) ∧
        exp (((blow (lift q)).im : ℂ) * I) = exp (((angles y).im : ℂ) * I) ∧
          ‖blow (lift q)‖ = d := by
      rcases lt_or_ge d 1 with h | h
      · have hr1 : r < 1 := by
          have := strictMono_shrink h
          rwa [shrink_of_one_le le_rfl] at this
        have hzl : lift q = z :=
          lift_proj ((side_le_norm z).trans_lt (by rw [hnz]; linarith [Real.pi_gt_three]))
        rw [hzl, hbz]
        exact ⟨norm_pos_iff.1 (hnz ▸ hr0), rfl, rfl, rfl⟩
      · have hrd : r = d := shrink_of_one_le h
        have hzy : z = angles y := by rw [hz, hrd, div_self hd0.ne', ofReal_one, one_mul]
        have e1 : ‖lift q‖ = d := by
          rw [norm_lift, hddef, ← torusDist_exp a1, hqdef, hzy]
          simp [AngleTorus.proj, AngleTorus.mk]
        have hl0 : lift q ≠ 0 := norm_pos_iff.1 (e1 ▸ hd0)
        obtain ⟨u1, u2, -, -⟩ := lift_spec q
        rw [(blow_spec hl0).2.2.1 (e1 ▸ h), u1, u2, hqdef, hzy]
        refine ⟨?_, Circle.coe_exp _, Circle.coe_exp _, ?_⟩
        · rw [← hzy, ← hqdef]; exact hl0
        · rw [← hzy, ← hqdef]; exact e1
    obtain ⟨l0, l1, l2, l3⟩ := hlift
    refine ⟨q, fun e => l0 ?_, ?_⟩
    · rw [show q = solidTorus.puncture from e]
      simp [lift, solidTorus, AngleTorus.mk, Complex.ext_iff]
    · conv_rhs => rw [← a2]
      rw [h2, wall, angleDist_eq hw, ← hddef, wallMap, l3]
      exact (atAngles_eq_iff (by obtain ⟨-, v, -⟩ := depth_spec d; linarith)
        (by linarith [(depth_spec d).1]) (by obtain ⟨-, v, -⟩ := depth_spec d; linarith)
        (by linarith [(depth_spec d).1]) _ _).2 ⟨rfl, l1, l2⟩

/-! ### Smoothness -/

/-- Near a point off the puncture the wall map is the graph over a translated chart. -/
theorem wallMap_eventuallyEq (p : AngleTorus) :
    (fun z => coe (wallMap (AngleTorus.proj z))) =ᶠ[𝓝 (lift p)] graphMap := by
  obtain ⟨-, -, h3, hproj⟩ := lift_spec p
  rcases h3.lt_or_eq with h | h
  · filter_upwards [continuous_side.continuousAt.preimage_mem_nhds (Iio_mem_nhds h)] with z hz
    rw [coe_wallMap, lift_proj hz]
  · have h1 : 1 < ‖lift p‖ := by linarith [side_le_norm (lift p), Real.pi_gt_three]
    have hpair : Continuous fun z : ℂ => ((Circle.exp z.re : ℂ), (Circle.exp z.im : ℂ)) :=
      (continuous_subtype_val.comp (Circle.exp.continuous.comp continuous_re)).prodMk
        (continuous_subtype_val.comp (Circle.exp.continuous.comp continuous_im))
    have hcont : Continuous fun z : ℂ =>
        torusDist (Circle.exp z.re : ℂ) (Circle.exp z.im : ℂ) :=
      (continuous_torusDist.comp hpair).congr fun z => by simp only [Function.comp_apply]
    have hval : ∀ z : ℂ, ‖lift (AngleTorus.proj z)‖ =
        torusDist (Circle.exp z.re : ℂ) (Circle.exp z.im : ℂ) := fun z => norm_lift _
    have e1 : ∀ᶠ z in 𝓝 (lift p), 1 < ‖z‖ :=
      continuous_norm.continuousAt.preimage_mem_nhds (Ioi_mem_nhds h1)
    have e2 : ∀ᶠ z in 𝓝 (lift p), 1 < torusDist (Circle.exp z.re : ℂ) (Circle.exp z.im : ℂ) :=
      hcont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (by rw [← hval, hproj]; exact h1))
    filter_upwards [e1, e2] with z hz' hl
    have hl' : 1 < ‖lift (AngleTorus.proj z)‖ := by rw [hval]; exact hl
    obtain ⟨u1, u2, -, -⟩ := lift_spec (AngleTorus.proj z)
    rw [coe_wallMap, graphMap, graphMap,
      (blow_spec (norm_pos_iff.1 (zero_lt_one.trans hl'))).2.2.1 hl'.le,
      (blow_spec (norm_pos_iff.1 (zero_lt_one.trans hz'))).2.2.1 hz'.le,
      (depth_spec _).2.2.2.2 hl'.le, (depth_spec _).2.2.2.2 hz'.le, u1, u2]
    simp [AngleTorus.proj, AngleTorus.mk]

/-- Swelling is smooth off the origin. -/
theorem contDiffAt_blow {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ blow z := by
  have hn : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖) z := contDiffAt_norm ℝ hz
  exact (ofRealCLM.contDiff.contDiffAt.comp z
    (((contDiffAt_swell (norm_pos_iff.2 hz)).1.comp z hn).div hn (norm_ne_zero_iff.2 hz))).mul
      contDiffAt_id

/-- The graph is smooth off the origin. -/
theorem contDiffAt_graphMap {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ graphMap z := by
  have hb := contDiffAt_blow hz
  have hb0 : blow z ≠ 0 :=
    norm_pos_iff.1 (radius_mem.1.trans (blow_spec hz).2.1)
  have hd : ContDiffAt ℝ ∞ (fun w : ℂ => ((1 - depth ‖blow w‖ : ℝ) : ℂ)) z :=
    ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_const.sub
      (contDiff_depth.contDiffAt.comp z (hb.norm ℝ hb0)))
  have hre : ContDiffAt ℝ ∞ (fun w : ℂ => exp (((blow w).re : ℂ) * I)) z :=
    ((ofRealCLM.contDiff.contDiffAt.comp z (reCLM.contDiff.contDiffAt.comp z hb)).mul
      contDiffAt_const).cexp
  have him : ContDiffAt ℝ ∞ (fun w : ℂ => exp (((blow w).im : ℂ) * I)) z :=
    ((ofRealCLM.contDiff.contDiffAt.comp z (imCLM.contDiff.contDiffAt.comp z hb)).mul
      contDiffAt_const).cexp
  exact (hd.mul hre).prodMk him

/-- In the chart at a point the wall map is the translated graph. -/
theorem wallMap_chart (p : AngleTorus) :
    extChartAt 𝓘(ℝ, ℂ) p p = 0 ∧
      (writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) p fun q => coe (wallMap q)) =ᶠ[𝓝 0]
        fun z => graphMap (z + lift p) := by
  have h0 : extChartAt 𝓘(ℝ, ℂ) p p = 0 := by
    simp only [extChartAt_coe, modelWithCornersSelf_coe, Function.comp, id]
    change AngleTorus.chart p p = 0
    simp [AngleTorus.chart_apply, AngleTorus.angleChart_apply]
  refine ⟨h0, ?_⟩
  have hc : ContinuousAt (fun z : ℂ => z + lift p) 0 := by fun_prop
  have h := hc.tendsto.eventually (by rw [zero_add]; exact wallMap_eventuallyEq p)
  filter_upwards [h] with z hz
  change coe (wallMap ((AngleTorus.chart p).symm z)) = _
  rw [AngleTorus.chart_symm_eq_proj]
  have : lift p = ((p.1 : ℂ).arg : ℂ) + ((p.2 : ℂ).arg : ℂ) * I := by
    apply Complex.ext <;> simp [lift]
  rw [← this]
  exact hz

/-- The pair of the wall map is smooth, with the differential of the graph. -/
theorem hasMFDerivAt_coe_wallMap {p : AngleTorus} (hp : p ≠ solidTorus.puncture) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (fun q => coe (wallMap q)) p
        (fderiv ℝ graphMap (lift p)) ∧
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (fun q => coe (wallMap q)) p := by
  obtain ⟨h0, hw⟩ := wallMap_chart p
  have hg := contDiffAt_graphMap (lift_ne_zero hp)
  have hid : HasFDerivAt (fun z : ℂ => z + lift p) (ContinuousLinearMap.id ℝ ℂ) 0 :=
    (hasFDerivAt_id (0 : ℂ)).add_const (lift p)
  have hd : HasFDerivAt (fun z : ℂ => graphMap (z + lift p)) (fderiv ℝ graphMap (lift p)) 0 := by
    have hgd : HasFDerivAt graphMap (fderiv ℝ graphMap (lift p))
        ((fun z : ℂ => z + lift p) 0) := by
      simpa using (hg.differentiableAt (by simp)).hasFDerivAt
    exact (hgd.comp (0 : ℂ) hid).congr_fderiv (ContinuousLinearMap.comp_id _)
  have hz : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) p (fun q => coe (wallMap q)) 0 =
      graphMap (0 + lift p) := hw.eq_of_nhds
  have hcont : ContinuousAt (fun q => coe (wallMap q)) p := by
    have h1 : ContinuousAt (fun z : ℂ => graphMap (z + lift p)) 0 := hd.continuousAt
    have h2 := h1.congr hw.symm
    have h3 : ContinuousAt (extChartAt 𝓘(ℝ, ℂ) p) p := continuousAt_extChartAt p
    rw [← h0] at h2
    refine (ContinuousAt.comp h2 h3).congr ?_
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, ℂ)) p] with q hq
    change coe (wallMap ((extChartAt 𝓘(ℝ, ℂ) p).symm (extChartAt 𝓘(ℝ, ℂ) p q))) = _
    rw [(extChartAt 𝓘(ℝ, ℂ) p).left_inv hq]
  constructor
  · refine ⟨hcont, ?_⟩
    rw [h0]
    exact (hd.congr_of_eventuallyEq hw).hasFDerivWithinAt
  · refine contMDiffAt_iff.2 ⟨hcont, ?_⟩
    rw [h0]
    have hs : ContDiffAt ℝ ∞ (fun z : ℂ => graphMap (z + lift p)) 0 := by
      have : ContDiffAt ℝ ∞ graphMap ((fun z : ℂ => z + lift p) 0) := by simpa using hg
      exact this.comp (0 : ℂ) (contDiffAt_id.add contDiffAt_const)
    exact (hs.congr_of_eventuallyEq hw).contDiffWithinAt

/-- The derivative of a radial map along a line. -/
theorem fderiv_blow {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    fderiv ℝ blow z v = ((swell ‖z‖ / ‖z‖ : ℝ) : ℂ) * v +
      (((deriv swell ‖z‖ * ‖z‖ - swell ‖z‖) / ‖z‖ ^ 3 * (z.re * v.re + z.im * v.im) : ℝ) : ℂ) *
        z := by
  have hp := norm_pos_iff.2 hz
  have hl : HasDerivAt (fun t : ℝ => z + (t : ℂ) * v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const v).const_add z
  have hb : HasFDerivAt blow (fderiv ℝ blow z) (z + ((0 : ℝ) : ℂ) * v) := by
    simpa using ((contDiffAt_blow hz).differentiableAt (by simp)).hasFDerivAt
  refine (hb.comp_hasDerivAt (0 : ℝ) hl).unique ?_
  have hline : ∀ a b : ℝ, HasDerivAt (fun t : ℝ => a + t * b) b 0 := fun a b => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  have hn2 : z.re * z.re + z.im * z.im = ‖z‖ ^ 2 := by
    rw [← normSq_apply, normSq_eq_norm_sq]
  have hsq : HasDerivAt (fun t : ℝ => √((z.re + t * v.re) ^ 2 + (z.im + t * v.im) ^ 2))
      ((z.re * v.re + z.im * v.im) / ‖z‖) 0 := by
    refine ((((hline z.re v.re).pow 2).add ((hline z.im v.im).pow 2)).sqrt ?_).congr_deriv ?_
    · simp only [Pi.add_apply, Pi.pow_apply, zero_mul, add_zero]
      nlinarith
    · simp only [Pi.add_apply, Pi.pow_apply, zero_mul, add_zero]
      rw [show z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 by linarith, Real.sqrt_sq hp.le]
      field_simp
      ring
  have hnorm : HasDerivAt (fun t : ℝ => ‖z + (t : ℂ) * v‖)
      ((z.re * v.re + z.im * v.im) / ‖z‖) 0 := by
    refine hsq.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp [Complex.norm_eq_sqrt_sq_add_sq]
  have hsw : HasDerivAt swell (deriv swell ‖z‖) ‖z + ((0 : ℝ) : ℂ) * v‖ := by
    simpa using ((contDiffAt_swell hp).1.differentiableAt (by simp)).hasDerivAt
  have h0 : ‖z + ((0 : ℝ) : ℂ) * v‖ ≠ 0 := by simpa using hz
  have hfin : HasDerivAt (fun t : ℝ =>
      ((swell ‖z + (t : ℂ) * v‖ / ‖z + (t : ℂ) * v‖ : ℝ) : ℂ) * (z + (t : ℂ) * v)) _ 0 :=
    (((hsw.comp (0 : ℝ) hnorm).div hnorm h0).ofReal_comp).mul hl
  refine hfin.congr_deriv ?_
  simp only [Function.comp_apply, Pi.div_apply, ofReal_zero, zero_mul, add_zero,
    show ∀ r : ℝ, shrinkHomeo.symm r = swell r from fun _ => rfl]
  apply Complex.ext <;>
    simp only [add_re, add_im, re_ofReal_mul, im_ofReal_mul] <;> field_simp <;> ring

/-- Along a tangent vector the graph moves the two angles by the differential of the swelling. -/
theorem fderiv_graphMap {z : ℂ} (hz : z ≠ 0) : ∃ a : ℂ → ℝ, ∀ v, fderiv ℝ graphMap z v =
    (((a v : ℂ) + ((1 - depth ‖blow z‖ : ℝ) : ℂ) * ((fderiv ℝ blow z v).re : ℂ) * I) *
        exp (((blow z).re : ℂ) * I),
      ((fderiv ℝ blow z v).im : ℂ) * I * exp (((blow z).im : ℂ) * I)) := by
  refine ⟨fun v => deriv (fun t : ℝ => 1 - depth ‖blow (z + (t : ℂ) * v)‖) 0, fun v => ?_⟩
  have hl : HasDerivAt (fun t : ℝ => z + (t : ℂ) * v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const v).const_add z
  have e0 : z + ((0 : ℝ) : ℂ) * v = z := by simp
  have hG : HasFDerivAt graphMap (fderiv ℝ graphMap z) (z + ((0 : ℝ) : ℂ) * v) := by
    rw [e0]; exact ((contDiffAt_graphMap hz).differentiableAt (by simp)).hasFDerivAt
  have hB : HasFDerivAt blow (fderiv ℝ blow z) (z + ((0 : ℝ) : ℂ) * v) := by
    rw [e0]; exact ((contDiffAt_blow hz).differentiableAt (by simp)).hasFDerivAt
  refine (hG.comp_hasDerivAt (0 : ℝ) hl).unique ?_
  have hF := hB.comp_hasDerivAt (0 : ℝ) hl
  have hre := (reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hF).ofReal_comp
  have him := (imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hF).ofReal_comp
  have hdep : DifferentiableAt ℝ (fun t : ℝ => 1 - depth ‖blow (z + (t : ℂ) * v)‖) 0 := by
    refine (differentiableAt_const (1 : ℝ)).sub ?_
    refine DifferentiableAt.comp (g := depth) (0 : ℝ)
      ((contDiff_depth.differentiable (by simp)).differentiableAt) ?_
    refine DifferentiableAt.norm (𝕜 := ℝ) hF.differentiableAt ?_
    simp only [e0]
    exact norm_pos_iff.1 (radius_mem.1.trans (blow_spec hz).2.1)
  refine ((((hdep.hasDerivAt.ofReal_comp).mul ((hre.mul_const I).cexp)).prodMk
    ((him.mul_const I).cexp))).congr_deriv ?_
  simp only [Function.comp_apply, e0, reCLM_apply, imCLM_apply]
  exact Prod.ext (by simp only; ring) (by simp only; ring)

/-- Swelling preserves the orientation of the plane. -/
theorem det_fderiv_blow_pos {z : ℂ} (hz : z ≠ 0) :
    0 < (fderiv ℝ blow z 1).re * (fderiv ℝ blow z I).im -
      (fderiv ℝ blow z I).re * (fderiv ℝ blow z 1).im := by
  have hp := norm_pos_iff.2 hz
  have hs : 0 < swell ‖z‖ := radius_mem.1.trans (swell_spec.2.2.2.1 _ hp)
  have hd := (contDiffAt_swell hp).2
  have hn2 : z.re * z.re + z.im * z.im = ‖z‖ ^ 2 := by
    rw [← normSq_apply, normSq_eq_norm_sq]
  have key : (fderiv ℝ blow z 1).re * (fderiv ℝ blow z I).im -
      (fderiv ℝ blow z I).re * (fderiv ℝ blow z 1).im =
      swell ‖z‖ / ‖z‖ * deriv swell ‖z‖ := by
    rw [fderiv_blow hz, fderiv_blow hz]
    simp only [add_re, add_im, re_ofReal_mul, im_ofReal_mul, one_re, one_im, I_re, I_im,
      ofReal_re, ofReal_im, mul_zero, mul_one, add_zero, zero_add]
    set c := swell ‖z‖ / ‖z‖ with hc
    set k := (deriv swell ‖z‖ * ‖z‖ - swell ‖z‖) / ‖z‖ ^ 3 with hk
    have hck : c + k * ‖z‖ ^ 2 = deriv swell ‖z‖ := by
      rw [hc, hk]; field_simp; ring
    rw [← hck]
    linear_combination c * k * hn2
  rw [key]
  positivity

/-- The frame of the wall and a vector towards the core has positive coordinates. -/
theorem det_wall_pos {p : AngleTorus} (hp : p ≠ solidTorus.puncture) :
    0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun i : Fin 3 =>
      tangentCoords (coe (wallMap p)).2 (![fderiv ℝ graphMap (lift p) 1,
        fderiv ℝ graphMap (lift p) I, (-(coe (wallMap p)).1, 0)] i) := by
  obtain ⟨a, ha⟩ := fderiv_graphMap (lift_ne_zero hp)
  obtain ⟨d0, d1, -, -, -⟩ := depth_spec ‖blow (lift p)‖
  have hdet := det_fderiv_blow_pos (lift_ne_zero hp)
  rw [coe_wallMap, ha, ha, graphMap]
  set s := 1 - depth ‖blow (lift p)‖ with hs
  have hs0 : 0 < s := by linarith
  set E1 := exp (((blow (lift p)).re : ℂ) * I) with hE1
  set E2 := exp (((blow (lift p)).im : ℂ) * I) with hE2
  have h2 : ∀ y : ℝ, ((y : ℂ) * I * E2 * conj E2).im = y := fun y => by
    rw [mul_assoc, mul_conj, normSq_eq_norm_sq, hE2, norm_exp_ofReal_mul_I]
    simp
  have h1 : E1.re * E1.re + E1.im * E1.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, hE1, norm_exp_ofReal_mul_I, one_pow]
  have key : ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun i : Fin 3 =>
      tangentCoords E2 (![(((a 1 : ℂ) + (s : ℂ) * ((fderiv ℝ blow (lift p) 1).re : ℂ) * I) * E1,
          ((fderiv ℝ blow (lift p) 1).im : ℂ) * I * E2),
        (((a I : ℂ) + (s : ℂ) * ((fderiv ℝ blow (lift p) I).re : ℂ) * I) * E1,
          ((fderiv ℝ blow (lift p) I).im : ℂ) * I * E2), (-((s : ℂ) * E1), 0)] i)) =
      s * s * ((fderiv ℝ blow (lift p) 1).re * (fderiv ℝ blow (lift p) I).im -
        (fderiv ℝ blow (lift p) I).re * (fderiv ℝ blow (lift p) 1).im) := by
    rw [Basis.det_apply, Matrix.det_fin_three]
    simp only [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, tangentCoords, triple_zero, triple_one, triple_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, h2, zero_mul, zero_im]
    simp only [mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im, neg_re, neg_im]
    linear_combination (s * s * ((fderiv ℝ blow (lift p) 1).re * (fderiv ℝ blow (lift p) I).im -
        (fderiv ℝ blow (lift p) I).re * (fderiv ℝ blow (lift p) 1).im)) * h1
  rw [key]
  positivity

/-- The coordinates of tangent vectors, as a linear map. -/
def tangentCoordsMap (v : ℂ) : ℂ × ℂ →ₗ[ℝ] (EuclideanSpace ℝ (Fin 3)) where
  toFun := tangentCoords v
  map_add' a b := by ext i; fin_cases i <;> simp [tangentCoords, triple, add_mul]
  map_smul' c a := by ext i; fin_cases i <;> simp [tangentCoords, triple, mul_assoc]

/-- The wall map is a smooth regular map into the interior. -/
theorem wallMap_regular {p : AngleTorus} (hp : p ≠ solidTorus.puncture) :
    (𝓡∂ 3).IsInteriorPoint (wallMap p) ∧ ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ wallMap p ∧
      (∀ v : ℂ, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℂ × ℂ) coe (wallMap p) (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) wallMap p v) =
        fderiv ℝ graphMap (lift p) v) ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) wallMap p) := by
  obtain ⟨hd, hs⟩ := hasMFDerivAt_coe_wallMap hp
  have hc : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ wallMap p := contMDiffAt_of_coe hs
  have hcomp := ((hasMFDerivAt_coe (wallMap p)).1.comp p
    (hc.mdifferentiableAt (by simp)).hasMFDerivAt)
  have hval : ∀ v : ℂ, mfderiv (𝓡∂ 3) 𝓘(ℝ, ℂ × ℂ) coe (wallMap p)
      (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) wallMap p v) = fderiv ℝ graphMap (lift p) v := fun v => by
    rw [(hasMFDerivAt_coe (wallMap p)).1.mfderiv]
    exact congrArg (fun L : ℂ →L[ℝ] ℂ × ℂ => L v) (hcomp.mfderiv.symm.trans hd.mfderiv)
  refine ⟨(isInteriorPoint_iff _).2 (wallMap_spec hp).2.2.2.1, hc, hval, fun v w e => ?_⟩
  have h := congrArg (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℂ × ℂ) coe (wallMap p)) e
  replace h := (hval v).symm.trans (h.trans (hval w))
  have hpos := det_wall_pos hp
  have hli : LinearIndependent ℝ fun i : Fin 3 =>
      tangentCoords (coe (wallMap p)).2 (![fderiv ℝ graphMap (lift p) 1,
        fderiv ℝ graphMap (lift p) I, (-(coe (wallMap p)).1, 0)] i) :=
    ((Basis.is_basis_iff_det (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis).2
        (isUnit_iff_ne_zero.2 hpos.ne')).1
  have hcomb : ∀ u : ℂ, fderiv ℝ graphMap (lift p) u =
      u.re • fderiv ℝ graphMap (lift p) 1 + u.im • fderiv ℝ graphMap (lift p) I := fun u => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp [Complex.real_smul, re_add_im]
  rw [hcomb v, hcomb w] at h
  have h3 := congrArg (tangentCoordsMap (coe (wallMap p)).2) h
  simp only [map_add, map_smul] at h3
  simp only [tangentCoordsMap, LinearMap.coe_mk, AddHom.coe_mk] at h3
  have hco := (Fintype.linearIndependent_iff.1 hli) ![v.re - w.re, v.im - w.im, 0] (by
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, zero_smul, add_zero, sub_smul]
    linear_combination (norm := module) h3)
  exact Complex.ext (sub_eq_zero.1 (hco 0)) (sub_eq_zero.1 (hco 1))

/-- The wall is embedded. -/
theorem isEmbedding_wallMap :
    Topology.IsEmbedding (({solidTorus.puncture}ᶜ : Set AngleTorus).domRestrict wallMap) := by
  have hmem : ∀ q : ({solidTorus.puncture}ᶜ : Set AngleTorus), wallMap q ∈ offDisc := fun q => by
    obtain ⟨h1, -, h3, -, h5⟩ := wallMap_spec q.2
    exact ⟨norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) h3), h5⟩
  let f : ({solidTorus.puncture}ᶜ : Set AngleTorus) → offDisc := fun q => ⟨_, hmem q⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun q => ?_) _
    exact (wallMap_regular q.2).2.1.continuousAt.comp continuous_subtype_val.continuousAt
  have hg : Continuous (offDisc.domRestrict wallBack) :=
    continuousOn_iff_continuous_domRestrict.1 continuousOn_wallBack
  have hgf : offDisc.domRestrict wallBack ∘ f = Subtype.val := funext fun q =>
    wallBack_wallMap q.2
  have hfe : Topology.IsEmbedding f :=
    Topology.IsEmbedding.of_comp hf hg (by rw [hgf]; exact Topology.IsEmbedding.subtypeVal)
  exact Topology.IsEmbedding.subtypeVal.comp hfe

/-- The turn of the puncture. -/
def turn (t : ℝ) : ℝ := -(2 * π) * t

/-- At the puncture the wall fills up continuously to the marked circle. -/
theorem continuousOn_collar :
    ContinuousOn (fun v : ℝ × ℝ => if v.2 = 0 then
        boundaryMap (PointedMatchedCircle.Surface.markedCircle torusCircle v.1)
      else wallMap (solidTorus.endChart.symm
        ((v.2 : ℂ) * Complex.exp ((turn v.1 : ℂ) * Complex.I)))) (Icc 0 1 ×ˢ Ico 0 1) := by
  obtain ⟨hsc, -, hs0, -, -, -⟩ := swell_spec
  let G : ℝ × ℝ → SolidModel := fun v => atAngles (1 - depth (swell v.2))
    ((swell v.2 : ℂ) * exp (((π / 4 - 2 * π * v.1 : ℝ) : ℂ) * I))
  have hG : Continuous G := by
    refine continuousOn_univ.1 (continuousOn_point (Continuous.continuousOn ?_) fun v _ => ?_)
    · have : Continuous fun v : ℝ × ℝ => depth (swell v.2) :=
        contDiff_depth.continuous.comp (hsc.comp continuous_snd)
      fun_prop
    · obtain ⟨d0, d1, -, -, -⟩ := depth_spec (swell v.2)
      refine ⟨?_, norm_exp_ofReal_mul_I _⟩
      rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
  refine hG.continuousOn.congr fun v hv => ?_
  obtain ⟨t, r⟩ := v
  obtain ⟨ht, hr0, hr1⟩ := hv
  dsimp only
  split_ifs with hr
  · subst hr
    rw [boundaryMap_markedCircle]
    simp only [G, hs0, (depth_spec radius).2.2.1.2 le_rfl, sub_zero]
  · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
    set z := (r : ℂ) * exp (((π / 4 - 2 * π * t : ℝ) : ℂ) * I) with hz
    have hnz : ‖z‖ = r := by
      rw [hz, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr0]
    have hrot : AnalyticDiagramTest.rotation.symm ((r : ℂ) * exp ((turn t : ℂ) * I)) = z := by
      rw [AnalyticDiagramTest.rotation.symm_apply_eq]
      change _ = exp (((-(π / 4) : ℝ) : ℂ) * I) * z
      rw [hz, mul_left_comm, ← exp_add, turn]
      congr 2
      push_cast
      ring
    have hchart : solidTorus.endChart.symm ((r : ℂ) * exp ((turn t : ℂ) * I)) =
        AngleTorus.proj z := by
      change (AngleTorus.chart (AngleTorus.mk 1 1)).symm
        (AnalyticDiagramTest.rotation.symm ((r : ℂ) * exp ((turn t : ℂ) * I))) = _
      rw [hrot, AngleTorus.chart_symm_eq_proj]
      simp [AngleTorus.mk]
    have hl : lift (AngleTorus.proj z) = z :=
      lift_proj ((side_le_norm z).trans_lt (by rw [hnz]; linarith [Real.pi_gt_three]))
    rw [hchart, wallMap, hl, (blow_spec (norm_pos_iff.1 (hnz ▸ hrpos))).1, hnz]
    simp only [G]
    congr 1
    rw [blow, hnz, hz, ← mul_assoc, ← ofReal_mul, div_mul_cancel₀ _ hrpos.ne']

/-- The points no further from the core than the wall. -/
def innerPiece : Set SolidModel := {y | ‖(coe y).1‖ ≤ wall y}

/-- The orientation of the wall followed by a vector into the inner piece is positive. -/
theorem isCooriented_wallMap :
    solidTorus.IsCooriented orientation wallMap innerPiece := by
  intro x hx
  change AngleTorus at x
  obtain ⟨hint, -, hval, -⟩ := wallMap_regular hx
  obtain ⟨e1, e2, hge, hlt, -⟩ := wallMap_spec hx
  set w := (coe (wallMap x)).1 with hw
  set v := (coe (wallMap x)).2 with hv
  let γ : ℝ → SolidModel := fun t => point (((1 - t : ℝ) : ℂ) * w, v)
  have hγ0 : γ 0 = wallMap x := by
    simp only [γ, sub_zero, ofReal_one, one_mul]
    exact point_coe _
  have hev : ∀ᶠ t : ℝ in 𝓝 0, coe (γ t) = (((1 - t : ℝ) : ℂ) * w, v) := by
    have hc : Continuous fun t : ℝ => ‖((1 - t : ℝ) : ℂ) * w‖ := by fun_prop
    filter_upwards [hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds
      (show ‖((1 - (0 : ℝ) : ℝ) : ℂ) * w‖ < 1 by simpa using hlt))] with t ht
    exact coe_point ⟨(show ‖((1 - t : ℝ) : ℂ) * w‖ < 1 from ht).le, norm_snd _⟩
  have hsm : ContDiffAt ℝ ∞ (fun t : ℝ => (((1 - t : ℝ) : ℂ) * w, v)) 0 :=
    ((ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_id)).mul contDiff_const).prodMk
      contDiff_const |>.contDiffAt
  have hγs : ContMDiffAt 𝓘(ℝ) (𝓡∂ 3) ∞ γ 0 :=
    contMDiffAt_of_coe (hsm.contMDiffAt.congr_of_eventuallyEq hev)
  have hγd : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℂ × ℂ) coe (γ 0) (mfderiv 𝓘(ℝ) (𝓡∂ 3) γ 0 (1 : ℝ)) =
      (-w, 0) := by
    have h1 := ((hasMFDerivAt_coe (γ 0)).1.comp (0 : ℝ)
      (hγs.mdifferentiableAt (by simp)).hasMFDerivAt)
    have h2 : HasDerivAt (fun t : ℝ => coe (γ t)) (-w, (0 : ℂ)) 0 := by
      refine HasDerivAt.congr_of_eventuallyEq (HasDerivAt.prodMk ?_ (hasDerivAt_const 0 v)) hev
      simpa using (((hasDerivAt_id (0 : ℝ)).const_sub 1).ofReal_comp).mul_const w
    rw [(hasMFDerivAt_coe (γ 0)).1.mfderiv]
    let M : ℝ →L[ℝ] (EuclideanSpace ℝ (Fin 3)) := mfderiv 𝓘(ℝ) (𝓡∂ 3) γ 0
    let L : ℝ →L[ℝ] ℂ × ℂ :=
      (fderiv ℝ (param (centre (γ 0))) (coord (centre (γ 0)) (coe (γ 0)))).comp M
    have h3 : HasFDerivAt (fun t : ℝ => coe (γ t)) L 0 := hasMFDerivAt_iff_hasFDerivAt.1 h1
    exact h3.hasDerivAt.unique h2
  rw [hγ0] at hγd
  let u : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![(mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) wallMap x (1 : ℂ) :),
    (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) wallMap x Complex.I :), (mfderiv 𝓘(ℝ) (𝓡∂ 3) γ 0 (1 : ℝ) :)]
  let L : (EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 3)) := (tangentCoordsMap v).comp
    (fderiv ℝ (param (centre (wallMap x))) (coord (centre (wallMap x)) (coe
        (wallMap x)))).toLinearMap
  have hL : ∀ i, L (u i) = tangentCoords v (![fderiv ℝ graphMap (lift x) 1,
      fderiv ℝ graphMap (lift x) I, (-w, 0)] i) := fun i => by
    have hm := (hasMFDerivAt_coe (wallMap x)).1.mfderiv
    fin_cases i
    · exact congrArg (tangentCoords v) (by rw [← hval 1, hm]; rfl)
    · exact congrArg (tangentCoords v) (by rw [← hval I, hm]; rfl)
    · exact congrArg (tangentCoords v) (by rw [← hγd, hm]; rfl)
  have hpos := det_wall_pos hx
  have hli : LinearIndependent ℝ u := by
    refine LinearIndependent.of_comp L ?_
    rw [show L ∘ u = _ from funext hL]
    exact ((Basis.is_basis_iff_det (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis).2
        (isUnit_iff_ne_zero.2 hpos.ne')).1
  let B : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := basisOfLinearIndependentOfCardEqFinrank hli
    (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡∂ 3) (wallMap x)) :=
    B.reindex (finCongr finrank_euclideanSpace_fin.symm)
  have hb : ∀ i : Fin 3, (b (i.cast finrank_euclideanSpace_fin.symm) : EuclideanSpace ℝ
      (Fin 3)) = u i := fun i => by
    change B.reindex _ (finCongr finrank_euclideanSpace_fin.symm i) = _
    rw [Basis.reindex_apply, Equiv.symm_apply_apply, coe_basisOfLinearIndependentOfCardEqFinrank]
  refine ⟨γ, b, ?_⟩
  refine ⟨hγ0, ?_, hγs.mdifferentiableAt (by simp), hb 2, hb 0, hb 1,
    (orientation_eq_iff _ b).2 ?_⟩
  · have hpoint : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ innerPiece := fun t ht => by
      have hn : ‖((1 - t : ℝ) : ℂ) * w‖ = (1 - t) * ‖w‖ := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg (by linarith [ht.2])]
      have hle : ‖((1 - t : ℝ) : ℂ) * w‖ ≤ ‖w‖ := by
        rw [hn]
        exact mul_le_of_le_one_left (norm_nonneg w) (by linarith [ht.1])
      have hcoe : coe (γ t) = (((1 - t : ℝ) : ℂ) * w, v) :=
        coe_point ⟨hle.trans hlt.le, norm_snd _⟩
      have hd : angleDist (γ t) = angleDist (wallMap x) := by
        rw [angleDist, angleDist, hcoe, hn]
        simp only
        rw [← mul_assoc, ← ofReal_mul, mul_inv, mul_right_comm,
          inv_mul_cancel₀ (by linarith [ht.2] : (1 - t) ≠ 0), one_mul]
      show ‖(coe (γ t)).1‖ ≤ wall (γ t)
      rw [wall, hd, e2, ← e1, hcoe]
      exact hle
    exact eventually_of_mem (Ioo_mem_nhdsGT one_pos) hpoint
  · have e : (fun i : Fin 3 => tangentCoords (coe (wallMap x)).2
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℂ × ℂ) coe (wallMap x)
          (b (i.cast finrank_euclideanSpace_fin.symm)))) = fun i => L (u i) := funext fun i => by
      rw [(hasMFDerivAt_coe (wallMap x)).1.mfderiv, hb i]
      rfl
    rw [e, funext hL]
    exact hpos

end BorderedFloer.SolidModel
