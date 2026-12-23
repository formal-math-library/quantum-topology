/-
The volume of the global frame of `S² × S¹` and the exact degree of the radial field.
-/
import Canon.Lemmas.HeegaardFloer.SphereCircleDegree
import Canon.Lemmas.Manifold.FrameVolumeImage
import Canon.Lemmas.Surface.EulerType
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The volume of the frame of `S² × S¹`

Punctured space covers `S² × S¹` by `y ↦ (y / |y|, exp (i log |y|))`; on the shell
`1 ≤ |y| < e^(2π)` the covering is a bijection, and there the frame is `|y| / 2` times the
coordinate fields.  So the volume of the frame is the integral of `8 / |y|³` over the shell,
`64 π²`.  With it the degree of the radial field and the `m`-th power of the projection to the
circle is exactly `m`: the sphere has Euler number two.

## Main results

* `FloerAnalysis.SpinAdmissible.frameVolume_univ_sphereCircle`: the volume is `64 π²`.
* `FloerAnalysis.SpinAdmissible.degree_circlePow_radialField`: the degree is `m`.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Metric Filter Module MeasureTheory Manifold

noncomputable section

namespace FloerAnalysis.SpinAdmissible

/-- The volume of a family of vector fields of a compact manifold through a parametrisation of
the manifold by a measurable set of the model space along which the family is known. -/
theorem frameVolume_univ_eq_lintegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] {ι : Type*} [Fintype ι]
    (e : ι → (x : M) → TangentSpace I x) {f : E → M} {s : Set E} (v : E → ι → E)
    (hs : MeasurableSet s) (hf : BijOn f s univ)
    (hd : ∀ t ∈ s, MDifferentiableAt 𝓘(ℝ, E) I f t)
    (himm : ∀ t ∈ s, Function.Injective (mfderiv 𝓘(ℝ, E) I f t))
    (he : ∀ t ∈ s, ∀ i, e i (f t) = mfderiv 𝓘(ℝ, E) I f t (v t i)) :
    frameVolume e univ = ∫⁻ t in s,
      ((finBasis ℝ E).addHaar (parallelepiped (v t)))⁻¹ ∂(finBasis ℝ E).addHaar := by
  classical
  obtain ⟨c, hc⟩ := isCompact_univ.elim_finite_subcover (fun x : M => (chartAt H x).source)
    (fun x => (chartAt H x).open_source) fun x _ => mem_iUnion.2 ⟨x, mem_chart_source H x⟩
  let x : Fin c.card → M := fun i => (c.equivFin.symm i : M)
  let V : Fin c.card → Set M := disjointed fun i : Fin c.card => (chartAt H (x i)).source
  have hVm : ∀ i, MeasurableSet (V i) := fun i =>
    disjointedRec (fun _ _ h => h.diff (chartAt H (x _)).open_source.measurableSet)
      (chartAt H (x i)).open_source.measurableSet
  have hVu : ⋃ i, V i = univ := by
    rw [iUnion_disjointed]
    refine eq_univ_iff_forall.2 fun p => ?_
    obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 (hc (mem_univ p))
    exact mem_iUnion.2 ⟨c.equivFin ⟨q, hq⟩, by simpa [x] using hpq⟩
  let W : Fin c.card → Set E := fun i => s ∩ f ⁻¹' V i
  have hcont : Continuous (s.domRestrict f) := continuousOn_iff_continuous_domRestrict.1
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hWm : ∀ i, MeasurableSet (W i) := fun i => by
    have := (MeasurableEmbedding.subtype_coe hs).measurableSet_image' (hcont.measurable (hVm i))
    convert this using 1
    ext t
    simp [W, and_comm]
  have himg : ∀ i, f '' W i = V i := fun i => by
    rw [image_inter_preimage, hf.image_eq, univ_inter]
  have hWu : s = ⋃ i, W i := by rw [← inter_iUnion, ← preimage_iUnion, hVu, preimage_univ,
    inter_univ]
  have hWd : Pairwise (Function.onFun Disjoint W) := fun i j hij =>
    ((disjoint_disjointed _ hij).preimage f).mono inter_subset_right inter_subset_right
  rw [← hVu, measure_iUnion (disjoint_disjointed _) hVm, hWu, lintegral_iUnion hWm hWd]
  refine tsum_congr fun i => ?_
  rw [show disjointed (fun i : Fin c.card => (chartAt H (x i)).source) i = f '' W i from
      (himg i).symm, frameVolume_image_eq_lintegral e (x i) (hWm i) (by rw [himg i]; exact hVm i)
    (hf.injOn.mono inter_subset_left)
    (by rw [himg i]; exact disjointed_subset _ i) fun t ht => hd t ht.1]
  refine setLIntegral_congr_fun (hWm i) fun t ht => ?_
  exact abs_det_mul_chartDensity_eq e (disjointed_subset (fun i : Fin c.card => (chartAt H (x i)).source) i ht.2) (hd t ht.1)
    (himm t ht.1) (v t) (he t ht.1)

open HeegaardFloer HeegaardFloer.SphereCircleModel

attribute [local instance] fact_finrank chartedSpace isManifold

/-- The point of `S² × S¹` under a point `y ≠ 0` of space. -/
def shellMap (y : EuclideanSpace ℝ (Fin 3)) : Space :=
  if h : y = 0 then SphereCircleModel.basepoint else
    (⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)])⟩,
      Circle.exp (Real.log ‖y‖))

/-- The shell `1 ≤ |y| < e^(2π)`. -/
def shell : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | 1 ≤ ‖y‖ ∧ ‖y‖ < Real.exp (2 * π)}

/-- The shell misses the origin. -/
theorem ne_zero_of_mem_shell {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ shell) : y ≠ 0 :=
  norm_pos_iff.1 (lt_of_lt_of_le one_pos hy.1)

/-- The shell is carried bijectively onto `S² × S¹`. -/
theorem bijOn_shellMap : BijOn shellMap shell univ := by
  refine ⟨mapsTo_univ _ _, fun y hy y' hy' h => ?_, fun p _ => ?_⟩
  · have hy0 := ne_zero_of_mem_shell hy
    have hy0' := ne_zero_of_mem_shell hy'
    simp only [shellMap, dif_neg hy0, dif_neg hy0', Prod.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h.2
    have hb : ∀ {y : EuclideanSpace ℝ (Fin 3)}, y ∈ shell →
        0 ≤ Real.log ‖y‖ ∧ Real.log ‖y‖ < 2 * π := fun {y} hy =>
      ⟨Real.log_nonneg hy.1,
        (Real.log_lt_iff_lt_exp (norm_pos_iff.2 (ne_zero_of_mem_shell hy))).2 hy.2⟩
    have hm0 : m = 0 := by
      have h1 : (m : ℝ) < 1 := by nlinarith [Real.pi_pos, hb hy, hb hy']
      have h2 : (-1 : ℝ) < m := by nlinarith [Real.pi_pos, hb hy, hb hy']
      have h1' : m < 1 := by exact_mod_cast h1
      have h2' : -1 < m := by exact_mod_cast h2
      omega
    rw [hm0, Int.cast_zero, zero_mul, add_zero] at hm
    have hn : ‖y‖ = ‖y'‖ := Real.log_injOn_pos (norm_pos_iff.2 hy0) (norm_pos_iff.2 hy0') hm
    have := congrArg (fun v => ‖y‖ • v) h.1
    simpa [hn, smul_smul, norm_ne_zero_iff.2 hy0'] using this
  · set t := toIcoMod Real.two_pi_pos 0 (Complex.arg (p.2 : ℂ)) with ht
    have htI := toIcoMod_mem_Ico Real.two_pi_pos 0 (Complex.arg (p.2 : ℂ))
    rw [← ht, zero_add] at htI
    have hp1 : ‖(p.1 : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.1 p.1.2
    have hn : ‖Real.exp t • (p.1 : EuclideanSpace ℝ (Fin 3))‖ = Real.exp t := by
      rw [norm_smul, hp1, mul_one, Real.norm_of_nonneg (Real.exp_nonneg _)]
    have hne : Real.exp t • (p.1 : EuclideanSpace ℝ (Fin 3)) ≠ 0 :=
      norm_pos_iff.1 (hn.symm ▸ Real.exp_pos t)
    refine ⟨Real.exp t • (p.1 : EuclideanSpace ℝ (Fin 3)), ⟨?_, ?_⟩, ?_⟩
    pick_goal 3
    · show shellMap (Real.exp t • (p.1 : EuclideanSpace ℝ (Fin 3))) = p
      simp only [shellMap, dif_neg hne, hn, Real.log_exp]
      refine Prod.ext (Subtype.ext ?_) ?_
      · simp [smul_smul, Real.exp_ne_zero]
      · refine Eq.trans ((Circle.exp_eq_exp (x := t) (y := Complex.arg (p.2 : ℂ))).2
          ⟨-toIcoDiv Real.two_pi_pos 0 (Complex.arg (p.2 : ℂ)), ?_⟩) (Circle.exp_arg p.2)
        rw [ht, toIcoMod, zsmul_eq_mul]
        push_cast
        ring
    · rw [hn]; exact Real.one_le_exp htI.1
    · rw [hn]; exact Real.exp_lt_exp.2 htI.2

/-- The map is smooth off the origin. -/
theorem contMDiffAt_shellMap {y : EuclideanSpace ℝ (Fin 3)} (hy : y ≠ 0) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ shellMap y := by
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  rw [show y = ((⟨y, hy⟩ : U) : EuclideanSpace ℝ (Fin 3)) from rfl, ← contMDiffAt_subtype_iff]
  have h : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ fun q : U => shellMap q := by
    have heq : (fun q : U => shellMap q) = fun q : U =>
        ((⟨‖(q : EuclideanSpace ℝ (Fin 3))‖⁻¹ • (q : EuclideanSpace ℝ (Fin 3)),
          mem_sphere_zero_iff_norm.2 (by
            rw [norm_smul, norm_inv, norm_norm,
              inv_mul_cancel₀ (norm_ne_zero_iff.2 q.2)])⟩ :
            sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
          Circle.exp (Real.log ‖(q : EuclideanSpace ℝ (Fin 3))‖)) := by
      funext q
      exact dif_neg q.2
    rw [heq]
    have hv : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (fun q : U => (q : EuclideanSpace ℝ (Fin 3))) := contMDiff_subtype_val
    refine contMDiff_ofProd.comp (ContMDiff.prodMk (ContMDiff.codRestrict_sphere (fun q => ?_) _)
      (contMDiff_circleExp.comp fun q => ?_))
    · exact (((contDiffAt_norm ℝ q.2).inv (norm_ne_zero_iff.2 q.2)).smul
        contDiffAt_id).comp_contMDiffAt (hv q)
    · exact ((Real.contDiffAt_log.2 (norm_ne_zero_iff.2 q.2)).comp _
        (contDiffAt_norm ℝ q.2)).comp_contMDiffAt (hv q)
  exact h _

/-- Near a point of punctured space the left inverse of the covering is a scaling. -/
theorem developing_shellMap_eventuallyEq {t : EuclideanSpace ℝ (Fin 3)} (ht : t ≠ 0) :
    developing (shellMap t) ∘ shellMap =ᶠ[𝓝 t] fun y => ‖t‖⁻¹ • y := by
  have ht' : 0 < ‖t‖ := norm_pos_iff.2 ht
  have hO : ∀ᶠ y in 𝓝 t, y ≠ 0 ∧ Real.log ‖y‖ - Real.log ‖t‖ ∈ Ioo (-π) π := by
    refine (eventually_ne_nhds ht).and ?_
    have hc : ContinuousAt (fun y : EuclideanSpace ℝ (Fin 3) => Real.log ‖y‖ - Real.log ‖t‖) t :=
      ((Real.continuousAt_log ht'.ne').comp (f := fun y : EuclideanSpace ℝ (Fin 3) => ‖y‖)
        continuous_norm.continuousAt).sub continuousAt_const
    exact hc.preimage_mem_nhds (Ioo_mem_nhds (by simp [Real.pi_pos]) (by simp [Real.pi_pos]))
  filter_upwards [hO] with y ⟨hy, hy1, hy2⟩
  have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy
  simp only [Function.comp_apply, developing, shellMap, dif_neg hy, dif_neg ht, Circle.coe_exp,
    ← Complex.exp_sub]
  rw [← sub_mul, ← Complex.ofReal_sub, Complex.log_exp (by simpa using hy1)
    (by simpa using hy2.le)]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_one, mul_zero, add_zero, Real.exp_sub, Real.exp_log hy', Real.exp_log ht', smul_smul]
  congr 1
  field_simp

/-- The covering is immersive and carries `|t| / 2` times the coordinate vectors to the frame. -/
theorem mfderiv_shellMap {t : EuclideanSpace ℝ (Fin 3)} (ht : t ≠ 0) :
    Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) shellMap t) ∧
      ∀ j, frame j (shellMap t) = mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) shellMap t
        ((‖t‖ / 2) • EuclideanSpace.single j (1 : ℝ)) := by
  have hD : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (developing (shellMap t))
      (shellMap t) := (contMDiffAt_developing _).mdifferentiableAt (by simp)
  have hcomp := (hD.hasMFDerivAt.comp t
    ((contMDiffAt_shellMap ht).mdifferentiableAt (by simp)).hasMFDerivAt).congr_of_eventuallyEq
      (developing_shellMap_eventuallyEq ht).symm
  have hL := (((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).hasFDerivAt (x := t)).const_smul
    ‖t‖⁻¹).hasMFDerivAt
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (developing (shellMap t)) (shellMap t)
  let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) shellMap t
  have hAB : ∀ w, A (B w) = ‖t‖⁻¹ • w := fun w => by
    have h := congrArg (fun T => T w) (hasMFDerivAt_unique hcomp hL)
    exact h
  have hn : ‖t‖ ≠ 0 := norm_ne_zero_iff.2 ht
  have hA : Function.Surjective A := fun w => ⟨B (‖t‖ • w), by
    rw [hAB, smul_smul, inv_mul_cancel₀ hn, one_smul]⟩
  have hAi : Function.Injective (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    LinearMap.injective_iff_surjective.2 hA
  refine ⟨fun (w w' : EuclideanSpace ℝ (Fin 3)) h => ?_, fun j => ?_⟩
  · have h' : A (B w) = A (B w') := congrArg A h
    rw [hAB, hAB] at h'
    exact smul_right_injective _ (inv_ne_zero hn) h'
  · refine hAi (?_ : A (frame j (shellMap t)) = A (B _))
    rw [hAB, smul_smul]
    refine (mfderiv_developing_frame j (shellMap t)).trans ?_
    congr 1
    field_simp

/-- The volume of the frame of `S² × S¹` is `64 π²`. -/
theorem frameVolume_univ_sphereCircle [MeasurableSpace Space] [BorelSpace Space] :
    frameVolume (I := 𝓡 3) frame (univ : Set Space) = ENNReal.ofReal (64 * π ^ 2) := by
  have hs : MeasurableSet shell :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  rw [frameVolume_univ_eq_lintegral frame
    (fun t j => (‖t‖ / 2) • EuclideanSpace.single j (1 : ℝ)) hs bijOn_shellMap
    (fun t ht => (contMDiffAt_shellMap (ne_zero_of_mem_shell ht)).mdifferentiableAt (by simp))
    (fun t ht => (mfderiv_shellMap (ne_zero_of_mem_shell ht)).1)
    fun t ht => (mfderiv_shellMap (ne_zero_of_mem_shell ht)).2]
  set μ := (finBasis ℝ (EuclideanSpace ℝ (Fin 3))).addHaar with hμ
  set κ := Measure.addHaarScalarFactor μ (volume : Measure (EuclideanSpace ℝ (Fin 3)))
  have hκ : μ = κ • (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
    Measure.isAddLeftInvariant_eq_smul _ _
  have hκ0 : (κ : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.2 (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _).ne'
  have hbox : ∀ a : ℝ, 0 < a →
      μ (parallelepiped fun j : Fin 3 => a • EuclideanSpace.single j (1 : ℝ)) =
        ENNReal.ofReal (a ^ 3) * κ := by
    intro a ha
    let T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      a • ContinuousLinearMap.id ℝ _
    have himg := image_parallelepiped (T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      fun j : Fin 3 => EuclideanSpace.single j (1 : ℝ)
    have hfun : (⇑(T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘
        fun j : Fin 3 => EuclideanSpace.single j (1 : ℝ)) =
        fun j : Fin 3 => a • EuclideanSpace.single j (1 : ℝ) := funext fun j => rfl
    rw [hfun, ContinuousLinearMap.coe_coe] at himg
    rw [← himg, Measure.addHaar_image_continuousLinearMap]
    have hdet : LinearMap.det (T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = a ^ 3 := by
      show LinearMap.det (a • LinearMap.id : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) = _
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
    have hone : μ (parallelepiped fun j : Fin 3 => EuclideanSpace.single j (1 : ℝ)) = κ := by
      rw [hκ, Measure.smul_apply]
      have := (EuclideanSpace.basisFun (Fin 3) ℝ).volume_parallelepiped
      rw [show (fun j : Fin 3 => EuclideanSpace.single j (1 : ℝ)) =
        ⇑(EuclideanSpace.basisFun (Fin 3) ℝ) from
          funext fun j => (EuclideanSpace.basisFun_apply _ _ _).symm, this]
      simp [ENNReal.smul_def]
    rw [hdet, hone, abs_of_pos (by positivity)]
  set G : ℝ → ℝ := (Ico 1 (Real.exp (2 * π))).indicator fun r => 8 / r ^ 3 with hG
  have hcongr : ∀ t ∈ shell,
      (μ (parallelepiped fun j : Fin 3 => (‖t‖ / 2) • EuclideanSpace.single j (1 : ℝ)))⁻¹ =
        (κ : ℝ≥0∞)⁻¹ * ENNReal.ofReal (G ‖t‖) := by
    intro t ht
    have hpos : 0 < ‖t‖ := lt_of_lt_of_le one_pos ht.1
    rw [hbox _ (by positivity), ENNReal.mul_inv (Or.inr ENNReal.coe_ne_top) (Or.inl
      ENNReal.ofReal_ne_top), mul_comm, ← ENNReal.ofReal_inv_of_pos (by positivity), hG,
      indicator_of_mem (show ‖t‖ ∈ Ico 1 (Real.exp (2 * π)) from ht)]
    congr 2
    field_simp
    ring
  rw [setLIntegral_congr_fun hs hcongr, hκ]
  have hGm : Measurable G := (measurable_const.div (measurable_id.pow_const 3)).indicator
    measurableSet_Ico
  rw [lintegral_const_mul _ (by fun_prop)]
  simp only [Measure.restrict_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
    ← mul_assoc, ENNReal.inv_mul_cancel hκ0 ENNReal.coe_ne_top, one_mul]
  have hsupp : ∀ t, t ∉ shell → ENNReal.ofReal (G ‖t‖) = 0 := fun t ht => by
    rw [hG, indicator_of_notMem (show ‖t‖ ∉ Ico 1 (Real.exp (2 * π)) from ht), ENNReal.ofReal_zero]
  rw [setLIntegral_eq_of_support_subset fun t ht => by_contra fun h => ht (hsupp t h)]
  have hnn : ∀ r, 0 ≤ G r := fun r => indicator_nonneg (fun r hr => by
    have : (0 : ℝ) < r := lt_of_lt_of_le one_pos hr.1
    positivity) r
  have hle : ∀ r, G r ≤ 8 := fun r => by
    rw [hG]
    refine indicator_apply_le' (fun hr => ?_) fun _ => by norm_num
    rw [div_le_iff₀ (by have : (0 : ℝ) < r := lt_of_lt_of_le one_pos hr.1; positivity)]
    nlinarith [one_le_pow₀ (n := 3) hr.1]
  have hint : Integrable (fun t : EuclideanSpace ℝ (Fin 3) => G ‖t‖) := by
    refine Integrable.mono' (g := (closedBall (0 : EuclideanSpace ℝ (Fin 3))
      (Real.exp (2 * π))).indicator fun _ => (8 : ℝ)) ?_ (hGm.comp measurable_norm).aestronglyMeasurable
        (Eventually.of_forall fun t => ?_)
    · exact (integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
        measurableSet_closedBall
    · rw [Real.norm_of_nonneg (hnn _)]
      by_cases h : t ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) (Real.exp (2 * π))
      · rw [indicator_of_mem h]; exact hle _
      · rw [indicator_of_notMem h, hG, indicator_of_notMem fun hm => h
          (mem_closedBall_zero_iff.2 hm.2.le)]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun t => hnn _),
    integral_fun_norm_addHaar]
  congr 1
  have hball : (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (ball 0 1) = 4 / 3 * π := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one, one_pow, one_mul,
      ENNReal.toReal_ofReal (by positivity)]
    ring
  have hrad : ∫ r in Ioi (0 : ℝ), r ^ (finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1) • G r =
      16 * π := by
    rw [finrank_euclideanSpace_fin]
    simp only [smul_eq_mul, hG, ← indicator_mul_right (Ico 1 (Real.exp (2 * π)))
      (fun r : ℝ => r ^ (3 - 1)) (fun r => 8 / r ^ 3)]
    rw [setIntegral_indicator measurableSet_Ico, inter_eq_self_of_subset_right
      (fun r hr => mem_Ioi.2 (lt_of_lt_of_le one_pos hr.1)),
      setIntegral_congr_fun measurableSet_Ico (g := fun r => 8 * r⁻¹) fun r hr => by
        have : (0 : ℝ) < r := lt_of_lt_of_le one_pos hr.1
        field_simp,
      integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le
        (Real.one_le_exp (by positivity)), intervalIntegral.integral_const_mul,
      integral_inv_of_pos one_pos (Real.exp_pos _), div_one, Real.log_exp]
    ring
  rw [hrad, hball, finrank_euclideanSpace_fin]
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  ring

/-- The degree of the radial field with the `m`-th power of the projection to the circle is `m`:
the two-sphere has Euler number two. -/
theorem degree_circlePow_radialField (m : ℤ) :
    SeibergWitten.IsTuraevClass.degree orientation isLocalFrameOn_frame (circlePow m)
      radialField = m := by
  borelize Space
  unfold SeibergWitten.IsTuraevClass.degree
  rw [SeibergWitten.integral_wedgeOne_angularForm_halfChernForm orientation isLocalFrameOn_frame
    (fun _ => rfl) (contMDiff_circlePow m) isLocalFrameOn_frame radialField contMDiff_radialField
    radialField_ne_zero, direction_radialField]
  have hint : ∀ p, ∑ k : Fin 3, angularForm (𝓡 3) (circlePow m) p (fun _ => frame k p) *
      SeibergWitten.areaComponent frame sphereCoords (k + 1) (k + 2) p = m * (16 * π)⁻¹ := by
    intro p
    simp only [angularForm_circlePow, areaComponent_sphereCoords]
    rw [show (∑ k : Fin 3, (m : ℝ) * sphereCoords p k / (4 * π) * (sphereCoords p k / 4)) =
      m * (16 * π)⁻¹ * ∑ k : Fin 3, sphereCoords p k ^ 2 from by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by field_simp; ring, sum_sq_sphereCoords, mul_one]
  simp only [hint, MeasureTheory.integral_const, smul_eq_mul, measureReal_def,
    frameVolume_univ_sphereCircle, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 64 * π ^ 2)]
  field_simp
  ring

end FloerAnalysis.SpinAdmissible
