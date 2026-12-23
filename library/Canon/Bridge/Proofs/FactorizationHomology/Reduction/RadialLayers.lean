/-
Radial embeddings by increasing maps of the depth, and layers between them.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.RadialPush

/-!
# Radial layers

An increasing map of the depth `-log ‖z‖` moves the points of the plane without its origin along
their rays. When the move extends smoothly to the origin it also embeds the plane, fixing the
origin. Let a set contain with every point the points nearer to the origin on its ray. Then the set
moved by one map and its complement moved by another stay apart when the first map keeps greater
depths greater than the second does.

* `FactorizationHomology.Bridge.radialScale`, `radialPunctured`, `planeRadial`: the embeddings.
* `FactorizationHomology.Bridge.innerRadial`: a map onto depths greater than `3`, extending to the
  origin.
* `FactorizationHomology.Bridge.IsInward`, `IsInward.radialScale_ne`: layers stay apart.
-/

universe u

open CategoryTheory Set Topology
open scoped unitInterval ContDiff Real

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface IncreasingMap

/-- The map which moves the depth by an increasing map, along rays. -/
def radialScale (a : IncreasingMap) (z : ℂ) : ℂ :=
  Real.exp (-(a (-Real.log ‖z‖) + Real.log ‖z‖)) • z

variable (a b : IncreasingMap)

@[simp]
theorem radialScale_zero : radialScale a 0 = 0 :=
  smul_zero _

theorem radialScale_ne_zero {z : ℂ} (hz : z ≠ 0) : radialScale a z ≠ 0 :=
  smul_ne_zero (Real.exp_ne_zero _) hz

theorem radialScale_eq_zero_iff {z : ℂ} : radialScale a z = 0 ↔ z = 0 :=
  ⟨fun h => by_contra fun hz => radialScale_ne_zero a hz h, fun h => h ▸ radialScale_zero a⟩

theorem norm_radialScale {z : ℂ} (hz : z ≠ 0) :
    ‖radialScale a z‖ = Real.exp (-a (-Real.log ‖z‖)) := by
  rw [radialScale, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), neg_add,
    Real.exp_add, mul_assoc, Real.exp_neg (Real.log ‖z‖), Real.exp_log (norm_pos_iff.2 hz),
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hz), mul_one]

theorem depth_radialScale {z : ℂ} (hz : z ≠ 0) :
    -Real.log ‖radialScale a z‖ = a (-Real.log ‖z‖) := by
  rw [norm_radialScale a hz, Real.log_exp, neg_neg]

@[simp]
theorem radialScale_id (z : ℂ) : radialScale IncreasingMap.id z = z := by
  simp [radialScale]

theorem radialScale_comp (z : ℂ) :
    radialScale (a.comp b) z = radialScale b (radialScale a z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [radialScale, radialScale, depth_radialScale a hz,
      show Real.log ‖radialScale a z‖ = -a (-Real.log ‖z‖) by
        rw [← depth_radialScale a hz, neg_neg], radialScale, smul_smul, ← Real.exp_add,
      IncreasingMap.comp_apply]
    congr 2
    ring

theorem injective_radialScale : Function.Injective (radialScale a) := fun z w h => by
  rcases eq_or_ne z 0 with rfl | hz
  · exact ((radialScale_eq_zero_iff a).1 (h.symm.trans (radialScale_zero a))).symm
  have hw : w ≠ 0 := fun e => radialScale_ne_zero a hz (h.trans (e ▸ radialScale_zero a))
  have hd := a.injective ((depth_radialScale a hz).symm.trans
    ((congrArg (fun v : ℂ => -Real.log ‖v‖) h).trans (depth_radialScale a hw)))
  rw [radialScale, radialScale, hd, neg_inj.1 hd] at h
  exact smul_right_injective ℂ (Real.exp_ne_zero _) h

theorem contDiffAt_radialScale {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ (radialScale a) z := by
  have hl := (contDiffAt_norm ℝ (n := ∞) hz).log (norm_ne_zero_iff.2 hz)
  exact ((Real.contDiff_exp.contDiffAt.comp z
    (((a.contDiff.contDiffAt.comp z hl.neg).add hl).neg))).smul contDiffAt_id

theorem det_fderiv_radialScale_pos {z : ℂ} (hz : z ≠ 0) :
    0 < LinearMap.det (fderiv ℝ (radialScale a) z : ℂ →ₗ[ℝ] ℂ) := by
  let f : ℂ → ℝ := fun w => Real.exp (-(a (-Real.log ‖w‖) + Real.log ‖w‖))
  have hl := (contDiffAt_norm ℝ (n := ∞) hz).log (norm_ne_zero_iff.2 hz)
  have hf : DifferentiableAt ℝ f z :=
    (Real.contDiff_exp.contDiffAt.comp z
      (((a.contDiff.contDiffAt.comp z hl.neg).add hl).neg)).differentiableAt (n := ∞) (by simp)
  rw [show radialScale a = fun w => f w • w from rfl, det_fderiv_smul_self hf]
  refine mul_pos (Real.exp_pos _) ?_
  have hf' : DifferentiableAt ℝ f ((1 : ℝ) • z) := by rwa [one_smul]
  have h1 := hf'.hasFDerivAt.comp_hasDerivAt (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).smul_const z)
  have hn := hasDerivAt_log_norm_smul hz one_pos
  have h2 := ((((a.hasDerivAt (-Real.log ‖(1 : ℝ) • z‖)).comp (1 : ℝ) hn.neg).add hn).neg).exp
  have e := h1.unique h2
  simp only [one_smul, Pi.add_apply, Pi.neg_apply, Function.comp_apply, inv_one] at e
  rw [e]
  have := mul_pos (Real.exp_pos (-(a (-Real.log ‖z‖) + Real.log ‖z‖)))
    (a.deriv_pos (-Real.log ‖z‖))
  simp only [f]
  linarith

/-- The embedding of the plane without its origin which moves the depth by an increasing map. -/
def radialPunctured : puncturedPlane.{u} ⟶ puncturedPlane :=
  (exists_puncturedHom (radialScale a) (fun _ hz => contDiffAt_radialScale a hz)
    (fun _ hz => radialScale_ne_zero a hz) (injective_radialScale a).injOn
    fun _ hz => det_fderiv_radialScale_pos a hz).choose

theorem puncturedCoord_radialPunctured (x : puncturedPlane.{u}) :
    puncturedCoord (Hom.toContinuousMap (radialPunctured a) x) =
      radialScale a (puncturedCoord x) :=
  (exists_puncturedHom (radialScale a) (fun _ hz => contDiffAt_radialScale a hz)
    (fun _ hz => radialScale_ne_zero a hz) (injective_radialScale a).injOn
    fun _ hz => det_fderiv_radialScale_pos a hz).choose_spec x

theorem radialPunctured_id : radialPunctured.{u} IncreasingMap.id = 𝟙 _ :=
  punctured_hom_ext fun x => (puncturedCoord_radialPunctured _ x).trans (radialScale_id _)

theorem radialPunctured_comp :
    radialPunctured.{u} (a.comp b) = radialPunctured a ≫ radialPunctured b :=
  punctured_hom_ext fun x => by
    rw [Hom.toContinuousMap_comp, ContinuousMap.comp_apply, puncturedCoord_radialPunctured,
      puncturedCoord_radialPunctured, puncturedCoord_radialPunctured, radialScale_comp]

theorem RadialDepth.hom_ofRadial (β : IncreasingMap) (hβ : β.FixesNonpos) :
    (RadialDepth.ofRadial β hβ).hom.{u} = radialPunctured β :=
  punctured_hom_ext fun x =>
    (RadialDepth.puncturedCoord_hom _ x).trans (puncturedCoord_radialPunctured β x).symm

theorem punctureChart_radialPush_ofRadial {S S' : Surface.{u} false}
    {e : Surface.plane.{u} false ⟶ S} {j : S' ⟶ S}
    (hr : range ((Surface.forget false).map j) =
      {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)
    (β : IncreasingMap) (hβ : β.FixesNonpos) :
    punctureChart hr ≫ radialPush hr (RadialDepth.ofRadial β hβ) =
      radialPunctured β ≫ punctureChart hr := by
  rw [punctureChart_radialPush, RadialDepth.hom_ofRadial]

theorem continuous_radialPunctured {T : Type*} [TopologicalSpace T] (a : T → IncreasingMap)
    (h : Continuous fun q : T × ℝ => a q.1 q.2) :
    Continuous fun t => radialPunctured.{u} (a t) := by
  refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
  have hx : Continuous fun q : T × puncturedPlane.{u} => puncturedCoord q.2 :=
    continuous_puncturedCoord.comp continuous_snd
  have hn := hx.norm.log fun q => norm_ne_zero_iff.2 (puncturedCoord_ne_zero q.2)
  have hc : Continuous fun q : T × puncturedPlane.{u} =>
      radialScale (a q.1) (puncturedCoord q.2) :=
    (Real.continuous_exp.comp ((h.comp (continuous_fst.prodMk hn.neg)).add hn).neg).smul hx
  refine (continuous_puncturedPoint _ hc fun q =>
    radialScale_ne_zero _ (puncturedCoord_ne_zero _)).congr fun q => ?_
  exact puncturedCoord_injective ((puncturedCoord_puncturedPoint _ _).trans
    (puncturedCoord_radialPunctured (a q.1) q.2).symm)

/-! ### Maps which extend to the origin -/

/-- The move of the depth extends smoothly to the origin. -/
def ExtendsToOrigin : Prop :=
  ∃ h : ℂ → ℝ, ContDiff ℝ ∞ h ∧ ∀ z, z ≠ 0 → h z = a (-Real.log ‖z‖) + Real.log ‖z‖

variable {a b}

theorem ExtendsToOrigin.exists_eq_smul (ha : ExtendsToOrigin a) :
    ∃ h : ℂ → ℝ, ContDiff ℝ ∞ h ∧ radialScale a = fun z => Real.exp (-h z) • z :=
  ha.imp fun h hh => ⟨hh.1, funext fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · rw [radialScale, hh.2 z hz]⟩

theorem ExtendsToOrigin.isPlaneEmbedding (ha : ExtendsToOrigin a) :
    IsPlaneEmbedding (radialScale a) := by
  obtain ⟨h, hc, e⟩ := ha.exists_eq_smul
  have hf : ContDiff ℝ ∞ fun z => Real.exp (-h z) := Real.contDiff_exp.comp hc.neg
  refine ⟨e ▸ hf.smul contDiff_id, injective_radialScale a, fun z => ?_⟩
  rcases eq_or_ne z 0 with rfl | hz
  · rw [e, det_fderiv_smul_self (hf.differentiable (by simp) 0), map_zero, add_zero]
    positivity
  · exact det_fderiv_radialScale_pos a hz

theorem extendsToOrigin_id : ExtendsToOrigin IncreasingMap.id :=
  ⟨fun _ => 0, contDiff_const, fun _ _ => (neg_add_cancel _).symm⟩

theorem ExtendsToOrigin.comp (ha : ExtendsToOrigin a) (hb : ExtendsToOrigin b) :
    ExtendsToOrigin (a.comp b) := by
  obtain ⟨h, hc, hh⟩ := id ha
  obtain ⟨h', hc', hh'⟩ := hb
  refine ⟨fun z => h' (radialScale a z) + h z, (hc'.comp ha.isPlaneEmbedding.contDiff).add hc,
    fun z hz => ?_⟩
  show h' (radialScale a z) + h z = _
  rw [hh' _ (radialScale_ne_zero a hz), hh z hz, depth_radialScale a hz,
    show Real.log ‖radialScale a z‖ = -a (-Real.log ‖z‖) by
      rw [← depth_radialScale a hz, neg_neg], IncreasingMap.comp_apply]
  ring

theorem ExtendsToOrigin.mix (ha : ExtendsToOrigin a) (hb : ExtendsToOrigin b) (t : I) :
    ExtendsToOrigin (IncreasingMap.mix t a b) := by
  obtain ⟨h, hc, hh⟩ := ha
  obtain ⟨h', hc', hh'⟩ := hb
  refine ⟨fun z => (1 - (t : ℝ)) * h z + t * h' z,
    (contDiff_const.mul hc).add (contDiff_const.mul hc'), fun z hz => ?_⟩
  show (1 - (t : ℝ)) * h z + t * h' z = _
  rw [hh z hz, hh' z hz, IncreasingMap.mix_apply]
  ring

/-- The embedding of the plane, fixing the origin, which moves the depth by a map which extends
to the origin. -/
def planeRadial (a : IncreasingMap) (ha : ExtendsToOrigin a) :
    Surface.plane.{u} false ⟶ Surface.plane.{u} false :=
  complexPlaneHom (radialScale a) ha.isPlaneEmbedding

theorem planeComplexMap_planeRadial (ha : ExtendsToOrigin a) :
    planeComplexMap (planeRadial.{u} a ha) = radialScale a :=
  planeComplexMap_complexPlaneHom _ _

theorem planeRadial_id : planeRadial.{u} IncreasingMap.id extendsToOrigin_id = 𝟙 _ :=
  planeComplexMap_injective (by
    rw [planeComplexMap_planeRadial, planeComplexMap_id]
    exact funext radialScale_id)

theorem planeRadial_comp (ha : ExtendsToOrigin a) (hb : ExtendsToOrigin b) :
    planeRadial.{u} (a.comp b) (ha.comp hb) = planeRadial a ha ≫ planeRadial b hb :=
  planeComplexMap_injective (by
    rw [planeComplexMap_comp, planeComplexMap_planeRadial, planeComplexMap_planeRadial,
      planeComplexMap_planeRadial]
    exact funext fun z => radialScale_comp a b z)

theorem toContinuousMap_planeRadial_zero (ha : ExtendsToOrigin a) :
    Hom.toContinuousMap (planeRadial.{u} a ha) (ModelDisk.ofPlane 0) = ModelDisk.ofPlane 0 := by
  have h := congrFun (planeComplexMap_planeRadial.{u} ha) 0
  rw [planeComplexMap, map_zero, radialScale_zero] at h
  exact (ModelDisk.ofPlane_toPlane _).symm.trans
    (congrArg ModelDisk.ofPlane (planeCoords.symm.map_eq_zero_iff.1 h))

theorem puncturedIncl_planeRadial (ha : ExtendsToOrigin a) :
    puncturedIncl ≫ planeRadial.{u} a ha = radialPunctured a ≫ puncturedIncl := by
  refine Subtype.ext (ContinuousMap.ext fun x => ?_)
  change Hom.toContinuousMap (puncturedIncl ≫ planeRadial a ha) x =
    Hom.toContinuousMap (radialPunctured a ≫ puncturedIncl) x
  rw [Hom.toContinuousMap_comp, Hom.toContinuousMap_comp, ContinuousMap.comp_apply,
    ContinuousMap.comp_apply]
  refine (ModelDisk.ofPlane_toPlane _).symm.trans ((congrArg ModelDisk.ofPlane
    (planeCoords.symm.injective ?_)).trans (ModelDisk.ofPlane_toPlane _))
  have h := congrFun (planeComplexMap_planeRadial.{u} ha) (puncturedCoord x)
  rw [planeComplexMap] at h
  refine Eq.trans ?_ (h.trans (puncturedCoord_radialPunctured a x).symm)
  rw [puncturedCoord, LinearIsometryEquiv.apply_symm_apply]
  exact congrArg (fun y : Surface.plane.{u} false => planeCoords.symm (ModelDisk.toPlane
    (Hom.toContinuousMap (planeRadial a ha) y))) (ModelDisk.ofPlane_toPlane _).symm

theorem continuous_planeRadial {T : Type*} [TopologicalSpace T] (a : T → IncreasingMap)
    (ha : ∀ t, ExtendsToOrigin (a t)) (h : T → ℂ → ℝ)
    (hc : Continuous fun q : T × ℂ => h q.1 q.2)
    (hh : ∀ t z, z ≠ 0 → h t z = a t (-Real.log ‖z‖) + Real.log ‖z‖) :
    Continuous fun t => planeRadial.{u} (a t) (ha t) :=
  continuous_complexPlaneHom (fun t => radialScale (a t)) _
    (((Real.continuous_exp.comp hc.neg).smul continuous_snd).congr fun q => by
      rcases eq_or_ne q.2 0 with e | e
      · simp [e]
      · rw [radialScale, ← hh q.1 q.2 e]
        rfl)

/-- The straight isotopy of a map which extends to the origin. -/
theorem continuous_planeRadial_mix {T : Type*} [TopologicalSpace T] (s : T → I)
    (hs : Continuous s) (a b : IncreasingMap) (ha : ExtendsToOrigin a) (hb : ExtendsToOrigin b) :
    Continuous fun t => planeRadial.{u} (IncreasingMap.mix (s t) a b) (ha.mix hb (s t)) := by
  obtain ⟨h, hc, hh⟩ := id ha
  obtain ⟨h', hc', hh'⟩ := id hb
  refine continuous_planeRadial _ _ (fun t z => (1 - (s t : ℝ)) * h z + s t * h' z) ?_
    fun t z hz => ?_
  · have := hc.continuous
    have := hc'.continuous
    fun_prop
  · simp only [hh z hz, hh' z hz, IncreasingMap.mix_apply]
    ring

/-- The move onto the depths greater than `3`. -/
def innerRadial : IncreasingMap :=
  ⟨fun x => 3 + Real.log (Real.exp (2 * x) + 1) / 2,
    contDiff_const.add (((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).add
      contDiff_const).log (fun _ => (add_pos (Real.exp_pos _) one_pos).ne') |>.div_const 2),
    fun x => by
    have h : HasDerivAt (fun x => 3 + Real.log (Real.exp (2 * x) + 1) / 2)
        (Real.exp (2 * x) * (2 * 1) / (Real.exp (2 * x) + 1) / 2) x :=
      ((((((hasDerivAt_id x).const_mul 2).exp).add_const 1).log
        (add_pos (Real.exp_pos _) one_pos).ne').div_const
        2).const_add 3
    rw [h.deriv]
    positivity⟩

theorem three_lt_innerRadial (x : ℝ) : 3 < innerRadial x := by
  have : 0 < Real.log (Real.exp (2 * x) + 1) :=
    Real.log_pos (lt_add_of_pos_left _ (Real.exp_pos _))
  change 3 < 3 + Real.log (Real.exp (2 * x) + 1) / 2
  linarith

theorem squeeze_lt_innerRadial (x y : ℝ) : IncreasingMap.squeeze y < innerRadial x :=
  (squeeze_lt y).trans ((by norm_num : (2 : ℝ) < 3).trans (three_lt_innerRadial x))

theorem extendsToOrigin_innerRadial : ExtendsToOrigin innerRadial := by
  refine ⟨fun z => 3 + Real.log (1 + Complex.normSq z) / 2, ?_, fun z hz => ?_⟩
  · have h : ContDiff ℝ ∞ Complex.normSq := by
      rw [show ⇑Complex.normSq = fun z : ℂ => ‖z‖ ^ 2 from funext Complex.normSq_eq_norm_sq]
      exact contDiff_norm_sq ℝ
    exact contDiff_const.add (((contDiff_const.add h).log fun z =>
      (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg z)).ne').div_const 2)
  · have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
    change _ = 3 + Real.log (Real.exp (2 * -Real.log ‖z‖) + 1) / 2 + Real.log ‖z‖
    have e : Real.exp (2 * -Real.log ‖z‖) + 1 = (1 + ‖z‖ ^ 2) / ‖z‖ ^ 2 := by
      rw [mul_neg, Real.exp_neg, mul_comm, Real.exp_mul, Real.exp_log hr, Real.rpow_two]
      field_simp
    show 3 + Real.log (1 + Complex.normSq z) / 2 = _
    rw [e, Real.log_div (by positivity) (by positivity), Real.log_pow, Complex.normSq_eq_norm_sq]
    push_cast
    ring

/-! ### Layers -/

/-- With every point the set contains the points nearer to the origin on its ray. -/
def IsInward (P : Set ℂ) : Prop :=
  ∀ z ∈ P, ∀ s : ℝ, 0 < s → s ≤ 1 → s • z ∈ P

/-- A set and its complement moved by two maps of which the first keeps greater depths greater
than the second does stay apart. -/
theorem IsInward.radialScale_ne {P : Set ℂ} (hP : IsInward P) {z w : ℂ} (hz : z ∈ P)
    (hw : w ∉ P) (hw0 : w ≠ 0) (h : ∀ x y, y < x → b y < a x) :
    radialScale a z ≠ radialScale b w := fun e => by
  have hz0 : z ≠ 0 := fun h0 =>
    radialScale_ne_zero b hw0 (e.symm.trans (h0 ▸ radialScale_zero a))
  have hd : a (-Real.log ‖z‖) = b (-Real.log ‖w‖) :=
    (depth_radialScale a hz0).symm.trans
      ((congrArg (fun v : ℂ => -Real.log ‖v‖) e).trans (depth_radialScale b hw0))
  obtain ⟨r, hr, hwz⟩ : ∃ r : ℝ, 0 < r ∧ w = r • z :=
    ⟨(Real.exp (-(b (-Real.log ‖w‖) + Real.log ‖w‖)))⁻¹ *
        Real.exp (-(a (-Real.log ‖z‖) + Real.log ‖z‖)), by positivity, by
      rw [mul_smul]
      exact (eq_inv_smul_iff₀ (Real.exp_ne_zero _)).2 e.symm⟩
  have hlt : 1 < r := not_le.1 fun hr1 => hw (hwz ▸ hP z hz r hr hr1)
  have : -Real.log ‖w‖ < -Real.log ‖z‖ := by
    rw [hwz, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact neg_lt_neg (Real.log_lt_log (norm_pos_iff.2 hz0)
      (lt_mul_of_one_lt_left (norm_pos_iff.2 hz0) hlt))
  exact (h _ _ this).ne hd.symm

/-- The straight isotopies to two maps with separated values keep greater depths greater. -/
theorem mix_id_lt (t : I) (h : ∀ x y, b y < a x) {x y : ℝ} (hxy : y < x) :
    IncreasingMap.mix t IncreasingMap.id b y < IncreasingMap.mix t IncreasingMap.id a x := by
  simp only [IncreasingMap.mix_apply, IncreasingMap.id_apply]
  rcases t.2.1.eq_or_lt with e | e
  · rw [← e]
    linarith
  · nlinarith [h x y, t.2.2]

end FactorizationHomology.Bridge

end
