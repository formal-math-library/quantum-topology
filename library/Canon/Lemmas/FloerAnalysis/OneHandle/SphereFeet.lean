/-
Maps from the sphere less one or two points to the torus of two angles.
-/
import Canon.HeegaardFloer.TwoHandleTriple
import Canon.Lemmas.FloerAnalysis.OneHandle.SphereAnnulus
import Canon.Lemmas.FloerAnalysis.SphereCircle.WaveDiagram
import Canon.Lemmas.Manifold.InverseDiffeomorph
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The feet of a handle on the sphere

The diagram of `S² × S¹` with two crossings has its circles in the band of second angles at most
one, whose complement is the sphere less two points.  Three more maps of the sphere less points to
the torus: the annulus reflected, which turns the orientation round; the annulus pushed a quarter
turn along the second angle, so that it runs over the circles; and the plane as a square.

## Main definitions

* `FloerAnalysis.OneHandleAnnulus.waveDiagram`: the diagram.
* `FloerAnalysis.OneHandleAnnulus.reflected`, `FloerAnalysis.OneHandleAnnulus.pushed`,
  `FloerAnalysis.OneHandleAnnulus.square`, `FloerAnalysis.OneHandleAnnulus.punctured`: the maps.
-/

open scoped Manifold ContDiff Real Topology
open Set Filter HeegaardFloer Canon.Models.RiemannSphereOnePoint

noncomputable section

namespace FloerAnalysis.OneHandleAnnulus

open SphereCircleWaves (curve half offWaves inclusion_comp_curve)

attribute [local instance] sphereChartedSpace SphereCircleModel.fact_finrank
  SphereCircleModel.chartedSpace SphereCircleModel.isManifold

/-! ### The circles -/

theorem curve_mem_band {w : ℂ} (hw : w.re = 0) (hw' : |w.im| ≤ 1) (k : Fin 1) (u : Circle) :
    curve w k u ∈ band := by
  refine mk_exp_mem_band _ (abs_le.1 ?_)
  rw [hw, zero_mul, zero_add, abs_neg, abs_mul]
  exact mul_le_one₀ hw' (abs_nonneg _) ((Complex.abs_im_le_norm _).trans (Circle.norm_coe u).le)

theorem curves_subset_band : range (curve 0 0) ∪ range (curve Complex.I 0) ⊆ band := by
  rintro _ (⟨u, rfl⟩ | ⟨u, rfl⟩)
  exacts [curve_mem_band (by simp) (by simp) 0 u, curve_mem_band (by simp) (by simp) 0 u]

/-- A point off the band is a basepoint. -/
theorem inclusion_mem_offWaves {z : AngleTorus} (hz : z ∉ band) :
    SphereCircleWaves.inclusion z ∈ offWaves 0 Complex.I := by
  have hi := SphereCircleWaves.isSurfaceComplexStructure.isEmbedding.injective
  refine ⟨SphereCircleWaves.isSurfaceComplexStructure.range_eq ▸ mem_range_self z, ?_⟩
  rintro (h | h) <;> obtain ⟨k, u, hu⟩ := Manifold3.mem_circleSet.1 h <;>
    rw [← inclusion_comp_curve] at hu <;>
    exact hz (hi hu ▸ curve_mem_band (by simp) (by simp) k u)

/-- The diagram of `S² × S¹` with two crossings and a basepoint off the band. -/
abbrev waveDiagram {z : AngleTorus} (hz : z ∉ band) :
    AnalyticDiagram SphereCircleModel.orientation :=
  SphereCircleWaves.diagram (inclusion_mem_offWaves hz)

/-- The two circles meet twice. -/
theorem ncard_curves : (range (curve 0 0) ∩ range (curve Complex.I 0)).ncard = 2 := by
  have h : range (curve 0 0) ∩ range (curve Complex.I 0) = {curve 0 0 1, curve 0 0 half} := by
    ext p
    constructor
    · rintro ⟨⟨s, rfl⟩, ⟨t, h⟩⟩
      have e := fun w u => congrFun (inclusion_comp_curve w 0) u
      obtain ⟨rfl, rfl | rfl⟩ := SphereCircleWaves.parameters_of_eq ((congrFun
        (congrFun SphereCircleWaves.wave_zero_and_I.1 0) s).symm.trans ((e 0 s).symm.trans
          ((congrArg SphereCircleWaves.inclusion h.symm).trans ((e Complex.I t).trans
            (congrFun (congrFun SphereCircleWaves.wave_zero_and_I.2 0) t)))))
      exacts [Or.inr rfl, Or.inl rfl]
    · rintro (rfl | rfl)
      · exact ⟨⟨1, rfl⟩, 1, by simp [curve]⟩
      · exact ⟨⟨half, rfl⟩, half, by simp [curve]⟩
  rw [h, ncard_pair]
  intro e
  have := congrArg (fun u : Circle => (u : ℂ)) (mul_right_cancel (congrArg Prod.fst e))
  rw [SphereCircleWaves.coe_half] at this
  norm_num at this

/-- The lower circle is moved to the upper one in the band. -/
theorem exists_homotopy {z : AngleTorus} (hz : z ∉ band) :
    ∃ F : unitInterval × Circle → AngleTorus, Continuous F ∧ (∀ u, F (0, u) = curve 0 0 u) ∧
      Function.Injective (fun u => F (1, u)) ∧
      range (fun u => F (1, u)) = range (curve Complex.I 0) ∧
      ∀ p, F p ∉ insert z (otherCircles (curve 0) ∅ 0 ∪ otherCircles (curve Complex.I) ∅ 0) := by
  refine ⟨fun p => curve ((p.1 : ℝ) * Complex.I) 0 p.2, ?_, fun u => ?_, fun u v h => ?_, ?_,
    fun p => ?_⟩
  · refine AngleTorus.continuous_mk (continuous_snd.mul continuous_const)
      (Circle.exp.continuous.comp ?_)
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
      zero_mul, sub_self, Complex.mul_im, Complex.I_im, mul_one, zero_add, add_zero]
    exact ((continuous_subtype_val.comp continuous_fst).mul (Complex.continuous_im.comp
      (continuous_subtype_val.comp continuous_snd))).neg
  · simp
  · exact mul_right_cancel (congrArg Prod.fst h)
  · simp
  · have he : ∀ w : ℂ, otherCircles (curve w) ∅ 0 = ∅ := fun w => by
      simp [otherCircles, Subsingleton.elim _ (0 : Fin 1)]
    rw [he, he, union_empty, insert_empty_eq, mem_singleton_iff]
    rintro rfl
    exact hz (curve_mem_band (by simp) (by simpa [abs_of_nonneg p.1.2.1] using p.1.2.2) 0 p.2)

/-- One circle on the torus and none on the sphere. -/
theorem range_circles {X S : Type*} (f : X → S) (c : Fin 0 → Circle → X) (c' : Fin 1 → Circle → S) :
    range (range ∘ c') = insert (range (c' 0)) (range fun i => range (f ∘ c i)) := by
  rw [range_eq_empty fun i => range (f ∘ c i), insert_empty_eq]
  exact range_unique

/-- With no circle the sphere is one region. -/
theorem mem_region (c c' : Fin 0 → Circle → OnePoint ℂ) (x z : OnePoint ℂ) :
    x ∈ connectedComponentIn (Manifold3.circleSet c ∪ Manifold3.circleSet c')ᶜ z := by
  have hu : (Manifold3.circleSet c ∪ Manifold3.circleSet c')ᶜ = univ := by
    simp [Manifold3.circleSet]
  rw [hu, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
  exact mem_univ x

/-! ### The maps -/

/-- A map that near a point of the plane is the projection of a smooth map of planes. -/
theorem smooth_of_lift {f : OnePoint ℂ → AngleTorus} {H : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {z : ℂ}
    (hf : ∀ᶠ x : ℂ in 𝓝 z, f x = AngleTorus.proj (H x)) (hH : ContDiffAt ℝ ∞ H z)
    (hL : HasFDerivAt H L z) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f (z : OnePoint ℂ) ∧
      HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (z : OnePoint ℂ) L := by
  have hz : f z = AngleTorus.proj (H z) := hf.self_of_nhds
  obtain ⟨c, hc⟩ := AngleTorus.eventually_chartAt_proj (f z) (H z)
    (hz ▸ mem_chart_source ℂ (f (z : OnePoint ℂ)))
  have hcont : ContinuousAt f (z : OnePoint ℂ) := by
    rw [OnePoint.continuousAt_coe]
    exact ((AngleTorus.continuous_proj.continuousAt).comp hH.continuousAt).congr
      (hf.mono fun _ h => h.symm)
  have hw : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((z : OnePoint ℂ)) f =ᶠ[𝓝 z]
      fun x => H x + c := by
    filter_upwards [hf, hH.continuousAt.eventually hc] with x hx hx'
    exact (congrArg (chartAt ℂ (f (z : OnePoint ℂ))) hx).trans hx'
  have hx : extChartAt 𝓘(ℝ, ℂ) ((z : OnePoint ℂ)) (z : OnePoint ℂ) = z := chartZero_coe z
  refine ⟨contMDiffAt_iff.2 ⟨hcont, ?_⟩, hcont, ?_⟩
  · rw [hx]
    exact ((hH.add contDiffAt_const).congr_of_eventuallyEq hw).contDiffWithinAt
  · rw [hx]
    exact ((hL.add_const c).congr_of_eventuallyEq hw).hasFDerivWithinAt

theorem bijective_of_det_ne_zero {L : ℂ →L[ℝ] ℂ} (h : L.det ≠ 0) : Function.Bijective L :=
  (LinearMap.equivOfDetNeZero (L : ℂ →ₗ[ℝ] ℂ) h).bijective

/-- The inverse of a smooth map with a derivative of non-zero determinant is smooth. -/
theorem contMDiffOn_symm (f : OpenPartialHomeomorph (OnePoint ℂ) AngleTorus)
    (hf : ∀ x ∈ f.source, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f x ∧
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x : ℂ →L[ℝ] ℂ).det ≠ 0) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f.symm f.target := fun y hy => by
  obtain ⟨h, hd⟩ := hf _ (f.map_target hy)
  exact (f.contMDiffAt_symm_of_bijective_mfderiv hy (by simp) h
    (bijective_of_det_ne_zero hd)).contMDiffWithinAt

/-- The annulus followed by a map of the torus that is affine on the plane. -/
theorem smooth_comp_annulus {T : AngleTorus → AngleTorus} {L : ℂ →L[ℝ] ℂ} {c : ℂ}
    (hT : ∀ w, T (AngleTorus.proj w) = AngleTorus.proj (L w + c)) {x : OnePoint ℂ}
    (hx : x ∈ annulus.source) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (T ∘ annulus) x ∧
      ∃ a > 0, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (T ∘ annulus) x : ℂ →L[ℝ] ℂ).det = L.det * a := by
  induction x using OnePoint.rec with
  | infty => exact absurd (mem_insert _ _) hx
  | coe z =>
    have hz : z ≠ 1 := fun h => hx (by simp [h])
    have h := smooth_of_lift (f := T ∘ annulus) (H := fun x => L (lifted (z - 1) x) + c)
      (L := L.comp (liftedDeriv z)) (z := z) (by
        filter_upwards [isOpen_ne.mem_nhds hz] with x hx
        rw [← hT, ← planeFun_eq_proj (sub_ne_zero.2 hz) hx]
        rfl)
      ((L.contDiff.contDiffAt.comp z (contDiffAt_lifted hz)).add contDiffAt_const)
      ((L.hasFDerivAt.comp z (hasFDerivAt_lifted hz)).add_const c)
    refine ⟨h.1, _, det_liftedDeriv_pos hz, ?_⟩
    rw [h.2.mfderiv]
    exact LinearMap.det_comp _ _

/-- The annulus followed by the reflection of the second angle. -/
def reflected : OpenPartialHomeomorph (OnePoint ℂ) AngleTorus :=
  annulus.transHomeomorph ((Homeomorph.refl Circle).prodCongr (Homeomorph.inv Circle))

/-- The annulus followed by a quarter turn of the second angle. -/
def pushed : OpenPartialHomeomorph (OnePoint ℂ) AngleTorus :=
  annulus.transHomeomorph ((Homeomorph.refl Circle).prodCongr
    (Homeomorph.mulRight (Circle.exp (π / 2))))

/-- The point opposite to the common points of the circles. -/
abbrev centre : AngleTorus := AngleTorus.mk half half

/-- The point a quarter turn further on. -/
abbrev pushedCentre : AngleTorus := AngleTorus.mk half (half * Circle.exp (π / 2))

theorem notMem_band {u : Circle} {t : ℝ} (ht : |t| < π - 1) :
    AngleTorus.mk u (half * Circle.exp t) ∉ band := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  refine (notMem_band_iff _).2 ?_
  rw [height]
  exact (congrArg _ (AngleTorus.angleChart_mul_exp half (by linarith) (by linarith))).trans_lt ht

theorem centre_notMem_band : centre ∉ band := by
  have := notMem_band (u := half) (t := 0) (by rw [abs_zero]; linarith [Real.pi_gt_three])
  rwa [Circle.exp_zero, mul_one] at this

theorem pushedCentre_notMem_band : pushedCentre ∉ band :=
  notMem_band (by rw [abs_of_pos (by positivity)]; linarith [Real.pi_gt_three])

theorem pushedCentre_ne_centre : pushedCentre ≠ centre := fun h => by
  have h' : Circle.exp (π / 2) = Circle.exp 0 :=
    (mul_eq_left.1 (congrArg Prod.snd h)).trans Circle.exp_zero.symm
  have hπ := Real.pi_gt_three
  have := SphereCirclePair.eq_of_exp_eq h' (by rw [abs_lt]; constructor <;> linarith)
  linarith

theorem zero_mem_source :
    ((0 : ℂ) : OnePoint ℂ) ∈ ({OnePoint.infty, ((1 : ℂ) : OnePoint ℂ)} : Set (OnePoint ℂ))ᶜ := by
  simp

theorem reflected_zero : reflected ((0 : ℂ) : OnePoint ℂ) = centre := by
  refine (congrArg (Prod.map id fun u : Circle => u⁻¹) annulus_zero).trans (Prod.ext rfl ?_)
  exact SphereCircleWaves.half_inv

theorem pushed_zero : pushed ((0 : ℂ) : OnePoint ℂ) = pushedCentre :=
  congrArg (Prod.map id fun u : Circle => u * Circle.exp (π / 2)) annulus_zero

/-- The reflected annulus fills the torus less the band. -/
theorem reflected_target : reflected.target = bandᶜ := by
  have h : ∀ p ∈ band, AngleTorus.mk p.1 p.2⁻¹ ∈ band := by
    rintro _ ⟨⟨u, t⟩, ⟨-, h1, h2⟩, rfl⟩
    refine ⟨(u, -t), ⟨mem_univ _, neg_le_neg h2, by linarith [show -1 ≤ t from h1]⟩, ?_⟩
    exact Prod.ext rfl (Circle.exp_neg t)
  ext p
  have e : AngleTorus.mk p.1 p.2⁻¹⁻¹ = p := Prod.ext rfl (inv_inv p.2)
  exact not_congr ⟨fun hp => e ▸ (h (AngleTorus.mk p.1 p.2⁻¹) hp), h p⟩

/-- The reflected annulus turns the orientation round. -/
theorem smooth_reflected {x : OnePoint ℂ} (hx : x ∈ reflected.source) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ reflected x ∧
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) reflected x : ℂ →L[ℝ] ℂ).det < 0 := by
  obtain ⟨h, a, ha, hd⟩ := smooth_comp_annulus (T := fun p => (p.1, p.2⁻¹))
    (L := Complex.conjCLE.toContinuousLinearMap) (c := 0) (fun w => by
      rw [add_zero]
      refine Prod.ext (congrArg Circle.exp (Complex.conj_re w).symm) ?_
      exact (Circle.exp_neg _).symm.trans (congrArg Circle.exp (Complex.conj_im w).symm)) hx
  refine ⟨h, hd.trans_lt ?_⟩
  rw [show Complex.conjCLE.toContinuousLinearMap.det = -1 from Complex.det_conjAe]
  linarith

/-- The pushed annulus leaves out a connected set, with no common point of the circles. -/
theorem exists_pushed_target : ∃ K, IsCompact K ∧ IsConnected K ∧ pushed.target = Kᶜ ∧
    AngleTorus.mk 1 1 ∉ K := by
  let e : AngleTorus ≃ₜ AngleTorus := (Homeomorph.refl Circle).prodCongr
    (Homeomorph.mulRight (Circle.exp (π / 2)))
  refine ⟨e '' band, isCompact_band.image e.continuous,
    isConnected_band.image _ e.continuous.continuousOn, ?_, ?_⟩
  · rw [e.image_eq_preimage_symm]
    rfl
  · rintro ⟨_, ⟨⟨u, t⟩, ⟨-, h1, h2⟩, rfl⟩, h⟩
    have h' : Circle.exp (t + π / 2) = Circle.exp 0 :=
      (Circle.exp_add _ _).trans ((congrArg Prod.snd h).trans Circle.exp_zero.symm)
    have hπ := Real.pi_gt_three
    dsimp only at h1 h2
    have := SphereCirclePair.eq_of_exp_eq h' (by rw [abs_lt]; constructor <;> linarith)
    linarith

/-- The pushed annulus is smooth and keeps the orientation. -/
theorem smooth_pushed {x : OnePoint ℂ} (hx : x ∈ pushed.source) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ pushed x ∧
      0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) pushed x : ℂ →L[ℝ] ℂ).det := by
  obtain ⟨h, a, ha, hd⟩ := smooth_comp_annulus (T := fun p => (p.1, p.2 * Circle.exp (π / 2)))
    (L := ContinuousLinearMap.id ℝ ℂ) (c := (π / 2 : ℝ) * Complex.I) (fun w => by
      refine Prod.ext (congrArg Circle.exp (by simp)) ?_
      exact (Circle.exp_add _ _).symm.trans (congrArg Circle.exp (by simp))) hx
  refine ⟨h, hd.symm ▸ ?_⟩
  simpa [ContinuousLinearMap.det] using ha

/-! ### The square -/

theorem cos_sin_arctan {x y : ℝ} (h : x * x + y * y = 1) (hx : x < 0) :
    Real.cos (Real.arctan (y / x)) = -x ∧ Real.sin (Real.arctan (y / x)) = -y := by
  have hs : √(1 + (y / x) ^ 2) = -x⁻¹ := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (neg_nonneg.2 (inv_nonpos.2 hx.le))]
    have := hx.ne
    field_simp
    linarith
  rw [Real.cos_arctan, Real.sin_arctan, hs]
  have := hx.ne
  constructor <;> field_simp

theorem re_im_half_mul_exp (t : ℝ) : ((half * Circle.exp t : Circle) : ℂ).re = -Real.cos t ∧
    ((half * Circle.exp t : Circle) : ℂ).im = -Real.sin t := by
  rw [Circle.coe_mul, SphereCircleWaves.coe_half, neg_one_mul, Circle.coe_exp, Complex.neg_re,
    Complex.neg_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  exact ⟨rfl, rfl⟩

/-- The plane as the square of angles less than a quarter turn from `π`. -/
def square : OpenPartialHomeomorph (OnePoint ℂ) AngleTorus where
  toFun x := x.elim (AngleTorus.mk 1 1) fun z => AngleTorus.mk
    (half * Circle.exp (Real.arctan z.re)) (half * Circle.exp (Real.arctan z.im))
  invFun p := ((((p.1 : ℂ).im / (p.1 : ℂ).re : ℝ) + ((p.2 : ℂ).im / (p.2 : ℂ).re : ℝ) * Complex.I :
    ℂ) : OnePoint ℂ)
  source := {OnePoint.infty}ᶜ
  target := {p | (p.1 : ℂ).re < 0 ∧ (p.2 : ℂ).re < 0}
  map_source' x hx := by
    induction x using OnePoint.rec with
    | infty => simp at hx
    | coe z =>
      exact ⟨(re_im_half_mul_exp _).1.trans_lt (neg_lt_zero.2 (Real.cos_arctan_pos _)),
        (re_im_half_mul_exp _).1.trans_lt (neg_lt_zero.2 (Real.cos_arctan_pos _))⟩
  map_target' p hp := OnePoint.coe_ne_infty _
  left_inv' x hx := by
    induction x using OnePoint.rec with
    | infty => simp at hx
    | coe z =>
      have h : ∀ t : ℝ, ((half * Circle.exp (Real.arctan t) : Circle) : ℂ).im /
          ((half * Circle.exp (Real.arctan t) : Circle) : ℂ).re = t := fun t => by
        rw [(re_im_half_mul_exp _).1, (re_im_half_mul_exp _).2, neg_div_neg_eq,
          ← Real.tan_eq_sin_div_cos, Real.tan_arctan]
      exact congrArg (fun w : ℂ => (w : OnePoint ℂ)) ((congrArg₂ (fun s t : ℝ =>
        (s + t * Complex.I : ℂ)) (h z.re) (h z.im)).trans (Complex.re_add_im z))
  right_inv' p hp := by
    have h : ∀ u : Circle, (u : ℂ).re < 0 →
        half * Circle.exp (Real.arctan ((u : ℂ).im / (u : ℂ).re)) = u := fun u hu => by
      have hn := Circle.normSq_coe u
      rw [Complex.normSq_apply] at hn
      obtain ⟨h1, h2⟩ := cos_sin_arctan hn hu
      refine Circle.ext (Complex.ext ?_ ?_)
      · rw [(re_im_half_mul_exp _).1, h1, neg_neg]
      · rw [(re_im_half_mul_exp _).2, h2, neg_neg]
    exact Prod.ext
      ((congrArg (fun t => half * Circle.exp (Real.arctan t)) (by simp)).trans (h p.1 hp.1))
      ((congrArg (fun t => half * Circle.exp (Real.arctan t)) (by simp)).trans (h p.2 hp.2))
  open_source := isClosed_singleton.isOpen_compl
  open_target := (isOpen_lt (Complex.continuous_re.comp (continuous_subtype_val.comp
    AngleTorus.continuous_fst)) continuous_const).inter (isOpen_lt (Complex.continuous_re.comp
      (continuous_subtype_val.comp AngleTorus.continuous_snd)) continuous_const)
  continuousOn_toFun x hx := by
    induction x using OnePoint.rec with
    | infty => simp at hx
    | coe z =>
      refine ContinuousAt.continuousWithinAt ?_
      rw [OnePoint.continuousAt_coe]
      exact (AngleTorus.continuous_mk (by fun_prop) (by fun_prop)).continuousAt
  continuousOn_invFun := by
    refine OnePoint.continuous_coe.comp_continuousOn ?_
    have h1 : Continuous fun p : AngleTorus => (p.1 : ℂ) :=
      continuous_subtype_val.comp AngleTorus.continuous_fst
    have h2 : Continuous fun p : AngleTorus => (p.2 : ℂ) :=
      continuous_subtype_val.comp AngleTorus.continuous_snd
    have hc : ∀ g : AngleTorus → ℂ, Continuous g →
        ContinuousOn (fun p => (((g p).im / (g p).re : ℝ) : ℂ)) {p | (g p).re < 0} := fun g hg =>
      Complex.continuous_ofReal.comp_continuousOn ((Complex.continuous_im.comp hg).continuousOn.div
        (Complex.continuous_re.comp hg).continuousOn fun p hp => ne_of_lt hp)
    exact ((hc _ h1).mono fun p hp => hp.1).add (((hc _ h2).mono fun p hp => hp.2).mul
      continuousOn_const)

theorem det_diagonal_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < (Complex.ofRealCLM.comp (a • Complex.reCLM) +
      Complex.I • Complex.ofRealCLM.comp (b • Complex.imCLM)).det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simpa [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr] using
    mul_pos ha hb

/-- The map is smooth and keeps the orientation. -/
theorem smooth_square {x : OnePoint ℂ} (hx : x ∈ square.source) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ square x ∧
      0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) square x : ℂ →L[ℝ] ℂ).det := by
  induction x using OnePoint.rec with
  | infty => simp [square] at hx
  | coe z =>
    have hA := ((Real.hasDerivAt_arctan z.re).comp_hasFDerivAt z
      Complex.reCLM.hasFDerivAt).const_add π
    have hB := ((Real.hasDerivAt_arctan z.im).comp_hasFDerivAt z
      Complex.imCLM.hasFDerivAt).const_add π
    have hd := (Complex.ofRealCLM.hasFDerivAt.comp z hA).add
      ((Complex.ofRealCLM.hasFDerivAt.comp z hB).mul_const Complex.I)
    have hc : ContDiff ℝ ∞ fun w : ℂ => ((π + Real.arctan w.re : ℝ) : ℂ) +
        ((π + Real.arctan w.im : ℝ) : ℂ) * Complex.I :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.add
        (Real.contDiff_arctan.comp Complex.reCLM.contDiff))).add
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.add
          (Real.contDiff_arctan.comp Complex.imCLM.contDiff))).mul contDiff_const)
    have h := smooth_of_lift (f := square) (z := z) (.of_forall fun x => by
      rw [AngleTorus.proj_ofReal_add, Circle.exp_add, Circle.exp_add]
      rfl) hc.contDiffAt hd
    refine ⟨h.1, ?_⟩
    rw [h.2.mfderiv]
    exact det_diagonal_pos (by positivity) (by positivity)

theorem isConnected_halfCircle : IsConnected {u : Circle | 0 ≤ (u : ℂ).re} := by
  have h : {u : Circle | 0 ≤ (u : ℂ).re} = Circle.exp '' Icc (-(π / 2)) (π / 2) := by
    ext u
    constructor
    · intro hu
      exact ⟨(u : ℂ).arg, abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 hu), Circle.exp_arg u⟩
    · rintro ⟨t, ht, rfl⟩
      show 0 ≤ ((Circle.exp t : Circle) : ℂ).re
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonneg_of_mem_Icc ht
  rw [h]
  exact (isConnected_Icc (by linarith [Real.pi_pos])).image _ Circle.exp.continuous.continuousOn

theorem square_zero : square ((0 : ℂ) : OnePoint ℂ) = centre := by
  show AngleTorus.mk _ _ = _
  simp

/-- The band lies off the square. -/
theorem band_subset_compl_square : band ⊆ square.targetᶜ := by
  rintro _ ⟨⟨u, t⟩, ⟨-, h1, h2⟩, rfl⟩ ⟨-, h⟩
  refine h.not_ge ?_
  show 0 ≤ ((Circle.exp t : Circle) : ℂ).re
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have := Real.pi_gt_three
  exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [show -1 ≤ t from h1])
    (by linarith [show t ≤ 1 from h2])

/-- The torus less the square is connected. -/
theorem isConnected_compl_square : IsConnected square.targetᶜ := by
  have hu : IsConnected (univ : Set Circle) :=
    ⟨univ_nonempty, Circle.exp_surjective.range_eq ▸ isPreconnected_range Circle.exp.continuous⟩
  have h : (square.targetᶜ : Set (Circle × Circle)) =
      {u : Circle | 0 ≤ (u : ℂ).re} ×ˢ univ ∪ univ ×ˢ {u : Circle | 0 ≤ (u : ℂ).re} := by
    ext p
    show ¬ ((p.1 : ℂ).re < 0 ∧ (p.2 : ℂ).re < 0) ↔ _
    rw [not_and_or, not_lt, not_lt, mem_union, mem_prod, mem_prod]
    exact or_congr (and_iff_left (mem_univ _)).symm (and_iff_right (mem_univ _)).symm
  have h1 : (1 : Circle) ∈ {u : Circle | 0 ≤ (u : ℂ).re} := by
    show 0 ≤ ((1 : Circle) : ℂ).re
    simp
  exact h ▸ (isConnected_halfCircle.prod hu).union ⟨(1, 1), ⟨h1, mem_univ _⟩, ⟨mem_univ _, h1⟩⟩
    (hu.prod isConnected_halfCircle)

/-- The plane less `1` as the square less a point. -/
def punctured : OpenPartialHomeomorph (OnePoint ℂ) AngleTorus :=
  square.restrOpen {((1 : ℂ) : OnePoint ℂ)}ᶜ isClosed_singleton.isOpen_compl

theorem punctured_source : punctured.source = {OnePoint.infty, ((1 : ℂ) : OnePoint ℂ)}ᶜ := by
  rw [insert_eq, compl_union]
  rfl

/-- The point left out is isolated from the rest. -/
theorem compl_punctured_target :
    punctured.targetᶜ = square.targetᶜ ∪ {square ((1 : ℂ) : OnePoint ℂ)} := by
  have h1 : ((1 : ℂ) : OnePoint ℂ) ∈ square.source := OnePoint.coe_ne_infty _
  ext p
  rw [mem_compl_iff, mem_union, mem_compl_iff, mem_singleton_iff]
  constructor
  · intro h
    refine or_iff_not_imp_left.2 fun hp => ?_
    rw [not_not] at hp
    by_contra hne
    exact h ⟨hp, fun e => hne ((square.right_inv hp).symm.trans (congrArg square e))⟩
  · rintro (h | rfl) hp
    · exact h hp.1
    · exact hp.2 (square.left_inv h1)

end FloerAnalysis.OneHandleAnnulus

end
