/-
A punctured sphere inside a torus, off the two coordinate circles: the model of a stabilisation.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Canon.Lemmas.HeegaardFloer.AngleTorus

/-!
# The plane inside the torus of two angles

A stabilisation replaces a point of a pointed diagram by a torus with two circles that meet once.
For a diagram on the Riemann sphere whose point is at infinity, the plane is placed in the torus
of two angles by `x + i y ↦ (exp (2 i arctan x), exp (2 i arctan y))`, onto the complement of the
two coordinate circles at angle `π`, which are the new circles.

## Main definitions

* `FloerAnalysis.StabilisedSphere.squeeze`: the map `x + i y ↦ 2 arctan x + 2 i arctan y`.
* `FloerAnalysis.StabilisedSphere.planeMap`: the map of the plane into the torus.
* `FloerAnalysis.StabilisedSphere.firstCircle`, `secondCircle`: the two new circles.

## Main results

* `FloerAnalysis.StabilisedSphere.isPreconnected_compl_firstCircle`, `..._secondCircle`: for a
  bounded set `A` of the plane with connected complement, the torus without the image of `A` and
  without one new circle is connected; so a stabilised diagram keeps one basepoint in every
  component.
-/

open scoped Manifold ContDiff Real
open Set Filter Topology

noncomputable section

namespace FloerAnalysis.StabilisedSphere

open HeegaardFloer

/-- The map `x + i y ↦ 2 arctan x + 2 i arctan y` of the plane onto an open square. -/
def squeeze (z : ℂ) : ℂ :=
  ((2 * Real.arctan z.re : ℝ) : ℂ) + ((2 * Real.arctan z.im : ℝ) : ℂ) * Complex.I

@[simp] theorem squeeze_re (z : ℂ) : (squeeze z).re = 2 * Real.arctan z.re := by simp [squeeze]

@[simp] theorem squeeze_im (z : ℂ) : (squeeze z).im = 2 * Real.arctan z.im := by simp [squeeze]

/-- The plane goes into the torus of two angles by `squeeze` followed by the projection. -/
def planeMap (z : ℂ) : AngleTorus := AngleTorus.proj (squeeze z)

/-- The new circle of constant second angle `π`. -/
def firstCircle (u : Circle) : AngleTorus := AngleTorus.mk u (Circle.exp π)

/-- The new circle of constant first angle `π`. -/
def secondCircle (u : Circle) : AngleTorus := AngleTorus.mk (Circle.exp π) u

/-- Squeezing is smooth. -/
theorem contDiff_squeeze : ContDiff ℝ ∞ squeeze := by
  unfold squeeze
  exact (Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul (Real.contDiff_arctan.comp Complex.reCLM.contDiff))).add
    ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (Real.contDiff_arctan.comp Complex.imCLM.contDiff))).mul contDiff_const)

/-- The derivative of `squeeze` scales the two coordinates by positive factors. -/
theorem hasFDerivAt_squeeze (z : ℂ) :
    HasFDerivAt squeeze
      (Complex.ofRealCLM.comp ((2 / (1 + z.re ^ 2)) • Complex.reCLM) +
        Complex.I • Complex.ofRealCLM.comp ((2 / (1 + z.im ^ 2)) • Complex.imCLM)) z := by
  have h₁ := Complex.ofRealCLM.hasFDerivAt.comp z
    (((Real.hasDerivAt_arctan z.re).const_mul 2).comp_hasFDerivAt z Complex.reCLM.hasFDerivAt)
  have h₂ := (Complex.ofRealCLM.hasFDerivAt.comp z
    (((Real.hasDerivAt_arctan z.im).const_mul 2).comp_hasFDerivAt z
      Complex.imCLM.hasFDerivAt)).const_smul Complex.I
  have h := h₁.add h₂
  have hf : squeeze = fun w : ℂ => ((2 * Real.arctan w.re : ℝ) : ℂ) +
      Complex.I • ((2 * Real.arctan w.im : ℝ) : ℂ) := by
    funext w
    rw [squeeze, smul_eq_mul, mul_comm Complex.I]
  rw [hf]
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp [smul_eq_mul, div_eq_mul_inv]

/-- The derivative of `squeeze` keeps the orientation of the plane. -/
theorem det_fderiv_squeeze_pos (z : ℂ) : 0 < (fderiv ℝ squeeze z).det := by
  rw [(hasFDerivAt_squeeze z).fderiv]
  have ha : 0 < 2 / (1 + z.re ^ 2) := by positivity
  have hb : 0 < 2 / (1 + z.im ^ 2) := by positivity
  generalize 2 / (1 + z.re ^ 2) = a at ha ⊢
  generalize 2 / (1 + z.im ^ 2) = b at hb ⊢
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr, ha, hb]

/-- Twice an arctangent lies in `(-π, π)`. -/
theorem two_mul_arctan_mem (x : ℝ) : 2 * Real.arctan x ∈ Ioo (-π) π :=
  ⟨by linarith [Real.neg_pi_div_two_lt_arctan x], by linarith [Real.arctan_lt_pi_div_two x]⟩

/-- The angle of `exp (2 i arctan x)` is `2 arctan x`. -/
theorem arg_exp_two_mul_arctan (x : ℝ) :
    ((Circle.exp (2 * Real.arctan x) : Circle) : ℂ).arg = 2 * Real.arctan x :=
  Circle.arg_exp (two_mul_arctan_mem x).1 (two_mul_arctan_mem x).2.le

/-- The coordinate `exp (2 i arctan x)` never takes the value `-1`. -/
theorem exp_two_mul_arctan_ne (x : ℝ) : Circle.exp (2 * Real.arctan x) ≠ Circle.exp π := fun e => by
  have e' := congrArg (fun u : Circle => (u : ℂ).arg) e
  simp only [arg_exp_two_mul_arctan,
    Circle.arg_exp (by linarith [Real.pi_pos] : -π < π) le_rfl] at e'
  exact (two_mul_arctan_mem x).2.ne e'

/-- The plane map is injective. -/
theorem injective_planeMap : Function.Injective planeMap := by
  intro z z' h
  have key : ∀ x y : ℝ, Circle.exp (2 * Real.arctan x) = Circle.exp (2 * Real.arctan y) → x = y := by
    intro x y e
    have e' := congrArg (fun u : Circle => (u : ℂ).arg) e
    simp only [arg_exp_two_mul_arctan] at e'
    exact Real.arctan_injective (by linarith)
  exact Complex.ext
    (key _ _ (by simpa [planeMap, AngleTorus.proj, AngleTorus.mk] using congrArg Prod.fst h))
    (key _ _ (by simpa [planeMap, AngleTorus.proj, AngleTorus.mk] using congrArg Prod.snd h))

/-- The image of the plane misses the new circles. -/
theorem planeMap_notMem (z : ℂ) : planeMap z ∉ range firstCircle ∪ range secondCircle := by
  rintro (⟨u, hu⟩ | ⟨u, hu⟩)
  · refine exp_two_mul_arctan_ne z.im ?_
    simpa [planeMap, firstCircle, AngleTorus.proj, AngleTorus.mk] using (congrArg Prod.snd hu).symm
  · refine exp_two_mul_arctan_ne z.re ?_
    simpa [planeMap, secondCircle, AngleTorus.proj, AngleTorus.mk] using (congrArg Prod.fst hu).symm

/-- The two new circles meet exactly once. -/
theorem range_firstCircle_inter : range firstCircle ∩ range secondCircle =
    {AngleTorus.mk (Circle.exp π) (Circle.exp π)} := by
  ext p
  constructor
  · rintro ⟨⟨u, rfl⟩, ⟨v, hv⟩⟩
    have : Circle.exp π = u := by
      simpa [firstCircle, secondCircle, AngleTorus.mk] using congrArg Prod.fst hv
    simp [firstCircle, this]
  · rintro rfl
    exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- A point of the circle other than `-1` is `exp (2 i arctan x)` for some `x`. -/
theorem exists_two_mul_arctan {u : Circle} (hu : u ≠ Circle.exp π) :
    ∃ x : ℝ, Circle.exp (2 * Real.arctan x) = u := by
  have h : (u : ℂ).arg ≠ π := fun h => hu (by rw [← h, Circle.exp_arg])
  have h₁ := Complex.neg_pi_lt_arg (u : ℂ)
  have h₂ := lt_of_le_of_ne (Complex.arg_le_pi (u : ℂ)) h
  refine ⟨Real.tan ((u : ℂ).arg / 2), ?_⟩
  rw [Real.arctan_tan (by linarith) (by linarith), mul_div_cancel₀ _ two_ne_zero, Circle.exp_arg]

/-- The image of the plane is exactly the complement of the two new circles. -/
theorem range_planeMap : range planeMap = (range firstCircle ∪ range secondCircle)ᶜ := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    exact planeMap_notMem z
  · intro hp
    obtain ⟨x, hx⟩ := exists_two_mul_arctan (u := p.1) fun h =>
      hp (Or.inr ⟨p.2, show AngleTorus.mk (Circle.exp π) p.2 = p by rw [← h]; rfl⟩)
    obtain ⟨y, hy⟩ := exists_two_mul_arctan (u := p.2) fun h =>
      hp (Or.inl ⟨p.1, show AngleTorus.mk p.1 (Circle.exp π) = p by rw [← h]; rfl⟩)
    refine ⟨⟨x, y⟩, ?_⟩
    simp [planeMap, AngleTorus.proj, hx, hy]
    rfl

/-- The image of the plane is open. -/
theorem isOpen_range_planeMap : IsOpen (range planeMap) := by
  rw [range_planeMap, isOpen_compl_iff]
  exact ((isCompact_range (AngleTorus.continuous_mk continuous_id continuous_const)).union
    (isCompact_range (AngleTorus.continuous_mk continuous_const continuous_id))).isClosed

/-- The plane map is smooth, and at every point its chart expression differs from `squeeze` by a
translation, so that it keeps the orientation. -/
theorem eventually_chartAt_planeMap (z₀ : ℂ) :
    ∃ c : ℂ, ∀ᶠ z in 𝓝 z₀, chartAt ℂ (planeMap z₀) (planeMap z) = squeeze z + c := by
  obtain ⟨c, hc⟩ := AngleTorus.eventually_chartAt_proj (planeMap z₀) (squeeze z₀)
    (mem_chart_source ℂ (planeMap z₀))
  exact ⟨c, contDiff_squeeze.continuous.continuousAt.eventually hc⟩

/-- The plane map is smooth. -/
theorem contMDiff_planeMap : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ planeMap := by
  intro z₀
  rw [contMDiffAt_iff]
  refine ⟨(AngleTorus.continuous_proj.comp contDiff_squeeze.continuous).continuousAt, ?_⟩
  obtain ⟨c, hc⟩ := eventually_chartAt_planeMap z₀
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    Function.comp_id, modelWithCornersSelf_coe, range_id, id]
  refine ContDiffAt.contDiffWithinAt
    ((contDiff_squeeze.contDiffAt.add (contDiffAt_const (c := c))).congr_of_eventuallyEq ?_)
  filter_upwards [hc] with z hz
  exact hz

/-- In the chart at a point of the image the derivative of the plane map has positive
determinant. -/
theorem det_fderiv_chartAt_planeMap_pos (z₀ : ℂ) :
    0 < (fderiv ℝ (fun z => chartAt ℂ (planeMap z₀) (planeMap z)) z₀).det := by
  obtain ⟨c, hc⟩ := eventually_chartAt_planeMap z₀
  rw [Filter.EventuallyEq.fderiv_eq hc, fderiv_add_const]
  exact det_fderiv_squeeze_pos z₀

/-- The torus without the image of the plane and without the first new circle is connected: it
is the second new circle without its meeting point. -/
theorem isPreconnected_frame :
    IsPreconnected (range planeMap ∪ range firstCircle)ᶜ := by
  have hc : Continuous fun y : ℝ => secondCircle (Circle.exp y) :=
    AngleTorus.continuous_mk continuous_const Circle.exp.continuous
  convert (isPreconnected_Ioo (a := -π) (b := π)).image _ hc.continuousOn using 1
  ext p
  rw [range_planeMap]
  constructor
  · intro hp
    have hnot : p ∉ range firstCircle := fun h => hp (Or.inr h)
    obtain ⟨u, rfl⟩ : p ∈ range secondCircle :=
      (not_not.1 fun h => hp (Or.inl h)).resolve_left hnot
    have h : (u : ℂ).arg ≠ π := fun h =>
      hnot ⟨Circle.exp π, by rw [firstCircle, secondCircle, ← Circle.exp_arg u, h]⟩
    exact ⟨(u : ℂ).arg, ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) h⟩,
      by simp [Circle.exp_arg]⟩
  · rintro ⟨y, hy, rfl⟩ (h | ⟨u, hu⟩)
    · exact h (Or.inr ⟨_, rfl⟩)
    · have e : Circle.exp π = Circle.exp y := by
        simpa [firstCircle, secondCircle, AngleTorus.mk] using congrArg Prod.snd hu
      have e' := congrArg (fun u : Circle => (u : ℂ).arg) e
      simp only [Circle.arg_exp hy.1 hy.2.le,
        Circle.arg_exp (by linarith [Real.pi_pos] : -π < π) le_rfl] at e'
      linarith [hy.2]

/-- For a bounded set `A` of the plane with connected complement, the torus without the image of
`A` and without the first new circle is connected. -/
theorem isPreconnected_compl_firstCircle {A : Set ℂ} {r : ℝ} (hr : A ⊆ Metric.closedBall 0 r)
    (hA : IsPreconnected Aᶜ) : IsPreconnected (planeMap '' A ∪ range firstCircle)ᶜ := by
  have hcont : Continuous planeMap := contMDiff_planeMap.continuous
  set q : AngleTorus := secondCircle 1
  have hne : (1 : Circle) ≠ Circle.exp π := fun h => by
    have c := congrArg (fun u : Circle => (u : ℂ).re) h
    simp [Circle.coe_exp, Complex.exp_pi_mul_I] at c
    norm_num at c
  have hq : q ∈ (range planeMap ∪ range firstCircle)ᶜ := by
    rintro (h | ⟨u, hu⟩)
    · rw [range_planeMap] at h
      exact h (Or.inr ⟨1, rfl⟩)
    · exact hne (by
        simpa [q, firstCircle, secondCircle, AngleTorus.mk] using (congrArg Prod.snd hu).symm)
  have hcl : q ∈ closure (planeMap '' Aᶜ) := by
    have hlim : Tendsto (fun t : ℝ => planeMap t) atTop (𝓝 q) := by
      have h : Tendsto (fun t : ℝ => ((2 * Real.arctan t : ℝ) : ℂ)) atTop (𝓝 ((π : ℝ) : ℂ)) := by
        refine (Complex.continuous_ofReal.tendsto _).comp ?_
        have := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).const_mul (2 : ℝ)
        rwa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at this
      have hv : AngleTorus.proj (π : ℂ) = q := by
        simp [q, AngleTorus.proj, secondCircle]
      rw [← hv]
      refine (AngleTorus.continuous_proj.tendsto _).comp (h.congr fun t => ?_)
      simp [squeeze]
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [eventually_gt_atTop r, eventually_ge_atTop 0] with t ht ht'
    refine mem_image_of_mem _ fun h => ?_
    have := hr h
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht'] at this
    linarith
  have hB : IsPreconnected (insert q (planeMap '' Aᶜ)) :=
    (hA.image _ hcont.continuousOn).subset_closure (subset_insert _ _)
      (insert_subset hcl subset_closure)
  convert IsPreconnected.union q (mem_insert q _) hq hB isPreconnected_frame using 1
  ext p
  simp only [mem_compl_iff, mem_union, mem_insert_iff, not_or]
  constructor
  · rintro ⟨hpA, hp₁⟩
    by_cases hp : p ∈ range planeMap
    · obtain ⟨z, rfl⟩ := hp
      exact Or.inl (Or.inr ⟨z, fun hz => hpA (mem_image_of_mem _ hz), rfl⟩)
    · exact Or.inr ⟨hp, hp₁⟩
  · rintro ((rfl | ⟨z, hz, rfl⟩) | ⟨hp, hp₁⟩)
    · exact ⟨fun h => hq (Or.inl (image_subset_range _ _ h)), fun h => hq (Or.inr h)⟩
    · exact ⟨fun h => hz (by rwa [injective_planeMap.mem_set_image] at h),
        fun h => planeMap_notMem z (Or.inl h)⟩
    · exact ⟨fun h => hp (image_subset_range _ _ h), hp₁⟩

/-- Exchanging the two angles carries the plane map at `y + i x` to the one at `x + i y`. -/
theorem swap_planeMap (z : ℂ) :
    AngleTorus.mk (planeMap z).2 (planeMap z).1 = planeMap ⟨z.im, z.re⟩ := by
  simp [planeMap, AngleTorus.proj, AngleTorus.mk]
  rfl

/-- The same with the second new circle. -/
theorem isPreconnected_compl_secondCircle {A : Set ℂ} {r : ℝ} (hr : A ⊆ Metric.closedBall 0 r)
    (hA : IsPreconnected Aᶜ) : IsPreconnected (planeMap '' A ∪ range secondCircle)ᶜ := by
  set σ : AngleTorus → AngleTorus := fun p => AngleTorus.mk p.2 p.1
  set s : ℂ → ℂ := fun z => ⟨z.im, z.re⟩
  have hs : Function.Involutive s := fun z => by simp [s]
  have hσ : Function.Involutive σ := fun p => rfl
  have hnorm : ∀ z : ℂ, ‖s z‖ = ‖z‖ := fun z => by
    simp [s, Complex.norm_def, Complex.normSq_apply, add_comm]
  have hsc : Continuous s := by
    have : s = fun z : ℂ => (z.im : ℂ) + (z.re : ℂ) * Complex.I := by
      funext z; simp [s, Complex.ext_iff]
    rw [this]; fun_prop
  have hr' : s '' A ⊆ Metric.closedBall 0 r := by
    rintro _ ⟨z, hz, rfl⟩
    simpa [hnorm] using hr hz
  have hA' : IsPreconnected (s '' A)ᶜ := by
    rw [← image_compl_eq hs.bijective]
    exact hA.image _ hsc.continuousOn
  have h := (isPreconnected_compl_firstCircle hr' hA').image σ
    (AngleTorus.continuous_mk AngleTorus.continuous_snd AngleTorus.continuous_fst).continuousOn
  convert h using 1
  rw [image_compl_eq hσ.bijective, image_union, ← range_comp, image_image, image_image]
  congr 2
  refine image_congr fun z _ => ?_
  simp [σ, s, swap_planeMap]

end FloerAnalysis.StabilisedSphere
