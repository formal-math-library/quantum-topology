/-
Tests for the resolved conifold as a symplectic manifold.
-/
import Canon.Geometry.Conifold.ResolvedConifold.Sanity
import Canon.Homfly.FramedAnnulus.SkeinCount.Conifold
import Canon.Lemmas.Geometry.Conifold.Transition
import Canon.Lemmas.Manifold.ImmersionRetraction
import Canon.Lemmas.FurtherProofs.SkeinCount.ConifoldStructures
import Canon.Lemmas.FurtherProofs.SkeinCount.DoubledForm
import Canon.Lemmas.FurtherProofs.SkeinCount.MixedForm
import Canon.Lemmas.StatementNotions.CurveArea.UniformTame

/-!
# Tests for the resolved conifold as a manifold

The product of the sphere and the quaternions is the resolved conifold, with zero sections of all
positive areas.  Every resolved conifold has dimension six, collapses onto the quadric cone, and is
the cotangent bundle of the three-sphere off the zero sections of both.  Its end is that of the
cone, its Kähler metric is complete, and its holomorphic volume form has no zeros.
-/

namespace SkeinCount.ConifoldSanity

open Set Function Filter ConifoldTransition ConifoldTransition.ResolvedConifoldTest
open StatementNotions.CurveArea
open scoped Manifold ContDiff Topology

variable {η : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ}

/-- **An example**: the product of the sphere and the quaternions, for every Kähler form that is
asymptotic to that of the cone. -/
theorem exists_isResolvedConifold (hη : IsKahlerForm η) (h : IsAsymptoticToConeForm η) :
    ∃ σ : SymplecticForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℂ)) ConifoldProduct,
      IsResolvedConifold η ConifoldProduct.embed σ := by
  obtain ⟨σ, hσ⟩ := exists_symplecticForm_apply ConifoldProduct.isSmoothEmbedding_embed
    ConifoldProduct.range_embed hη
  exact ⟨σ, hη, h, ConifoldProduct.isSmoothEmbedding_embed, ConifoldProduct.range_embed, hσ⟩

/-- For every `t > 0` there is a resolved conifold whose zero section has area `t`. -/
theorem exists_isResolvedConifold_of_area {t : ℝ} (ht : 0 < t) :
    ∃ (η : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ)
      (σ : SymplecticForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℂ)) ConifoldProduct),
      IsResolvedConifold η ConifoldProduct.embed σ ∧ zeroSectionArea η = t := by
  obtain ⟨η, hη, ha, h⟩ := exists_kahler_of_area t ht
  obtain ⟨σ, hσ⟩ := exists_isResolvedConifold hη h
  exact ⟨η, σ, hσ, ha⟩

/-- Two forms that restrict to the same symplectic form agree on tangent vectors. -/
theorem eq_of_restrict {η' : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ}
    {σ : SymplecticForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℂ)) ConifoldProduct}
    (h : IsResolvedConifold η' ConifoldProduct.embed σ)
    (hσ : ∀ x, σ.toFun x = (η (ConifoldProduct.embed x)).compContinuousLinearMap (mfderiv
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℂ)) 𝓘(ℝ, Coord) ConifoldProduct.embed x))
    {y : Coord} : ∀ v ∈ resolvedConifoldTangent y, ∀ w ∈ resolvedConifoldTangent y,
      η' y ![v, w] = η y ![v, w] := fun v hv w hw => by
  have hr := range_mfderiv_eq h.isSmoothEmbedding h.range_eq
  obtain ⟨x, rfl⟩ := h.range_eq.ge hv.1
  obtain ⟨a, rfl⟩ := (hr x).ge hv
  obtain ⟨b, rfl⟩ := (hr x).ge hw
  refine (h.form_apply x a b).symm.trans ((congrArg (fun β => β ![a, b]) (hσ x)).trans ?_)
  exact congrArg (η (ConifoldProduct.embed x)) (funext fun i => by fin_cases i <;> rfl)

/-- A closed form that is positive on complex lines restricts to a symplectic form. -/
theorem exists_restrict (hη : ContDiff ℝ ∞ η)
    (hd : ∀ y, ∀ u ∈ resolvedConifoldTangent y, ∀ v ∈ resolvedConifoldTangent y,
      ∀ w ∈ resolvedConifoldTangent y, extDeriv η y ![u, v, w] = 0)
    (hp : ∀ y, ∀ v ∈ resolvedConifoldTangent y, v ≠ 0 → 0 < η y ![v, complexStructure y v]) :
    ∃ σ : SymplecticForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℂ)) ConifoldProduct,
      ∀ x, σ.toFun x = (η (ConifoldProduct.embed x)).compContinuousLinearMap (mfderiv
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℂ)) 𝓘(ℝ, Coord) ConifoldProduct.embed x) := by
  have he := ConifoldProduct.isSmoothEmbedding_embed
  have hr := range_mfderiv_eq he ConifoldProduct.range_embed
  have hηs := (Manifold.isSmoothForm_self_iff η).2 hη
  obtain ⟨σ, hσ⟩ := Manifold.exists_symplecticForm (hηs.pullback he.contMDiff) (by
    rw [Manifold.extDeriv_pullback hηs he.contMDiff, Manifold.extDeriv_self]
    refine funext fun x => ContinuousAlternatingMap.ext fun v => ?_
    have hv i := (hr x).le (LinearMap.mem_range_self _ (v i))
    refine Eq.trans ?_ (hd (ConifoldProduct.embed x) _ (hv 0) _ (hv 1) _ (hv 2))
    exact congrArg (extDeriv η (ConifoldProduct.embed x)) (funext fun i => by fin_cases i <;> rfl))
    fun x v hv => by
      have hv' := (hr x).le (LinearMap.mem_range_self _ v)
      obtain ⟨w, hw⟩ := (hr x).ge (complexStructure_mem_tangent hv')
      refine he.isImmersion.injective_mfderiv (by simp) x (.trans ?_ (map_zero _).symm)
      by_contra h0
      refine (hp (ConifoldProduct.embed x) _ hv' h0).ne' (.trans ?_ (hv w))
      exact congrArg (η (ConifoldProduct.embed x)) (funext fun i => by
        fin_cases i; exacts [rfl, hw.symm])
  exact ⟨σ, fun x => by rw [hσ]; rfl⟩

/-- **A counterexample**: twice the standard form is a Kähler form, but with it the product of the
sphere and the quaternions is no resolved conifold, as its end is not that of the cone. -/
theorem exists_isKahlerForm_not_isResolvedConifold :
    ∃ η : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ, IsKahlerForm η ∧
      ∃ σ : SymplecticForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℂ)) ConifoldProduct,
        (∀ x, σ.toFun x = (η (ConifoldProduct.embed x)).compContinuousLinearMap (mfderiv
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℂ)) 𝓘(ℝ, Coord) ConifoldProduct.embed x)) ∧
        ∀ η', ¬ IsResolvedConifold η' ConifoldProduct.embed σ := by
  have hη : IsKahlerForm fun y => (2 : ℝ) • standardForm 1 y := by
    simpa using isKahlerForm_coneForm_add (standardForm_isKahlerForm 1 one_pos) le_rfl two_pos
  obtain ⟨σ, hσ⟩ := exists_restrict hη.1 (fun y u hu => (hη.2 y hu.1).1 u hu)
    fun y v hv => (hη.2 y hv.1).2.2 v hv
  exact ⟨_, hη, σ, hσ, fun η' h => not_isAsymptoticToConeForm_of_twice (c := 1)
    (fun y => eq_of_restrict (η := fun y => (2 : ℝ) • standardForm 1 y) h hσ)
    h.isAsymptoticToConeForm⟩

/-- **A counterexample**: a form that is asymptotic to that of the cone need not be a Kähler form,
even if it is closed and positive on complex lines. -/
theorem exists_isAsymptoticToConeForm_not_isResolvedConifold :
    ∃ η : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ, IsAsymptoticToConeForm η ∧
      ∃ σ : SymplecticForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℂ)) ConifoldProduct,
        (∀ x, σ.toFun x = (η (ConifoldProduct.embed x)).compContinuousLinearMap (mfderiv
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℂ)) 𝓘(ℝ, Coord) ConifoldProduct.embed x)) ∧
        ∀ η', ¬ IsResolvedConifold η' ConifoldProduct.embed σ := by
  obtain ⟨σ, hσ⟩ := exists_restrict ((contDiff_standardForm 2).add contDiff_const)
    (fun y u hu v hv w hw => extDeriv_mixedForm two_pos hu hv hw) fun y v => pos_of_mixedForm
  exact ⟨_, isAsymptoticToConeForm_mixedForm 2, σ, hσ, fun η' h =>
    not_isKahlerForm_of_mixedForm two_pos
      (fun y => eq_of_restrict (η := fun y => standardForm 2 y + mixedForm) h hσ) h.isKahlerForm⟩

/-- The form of the cone in the coordinates of the quadric. -/
theorem coneForm_eq_sum (v w : Coord) : coneForm ![v, w] = ∑ k,
    ((quadricPoint v.2 k).re * (quadricPoint w.2 k).im -
      (quadricPoint w.2 k).re * (quadricPoint v.2 k).im) := by
  rw [coneForm_apply]
  simp [quadricPoint, Fin.sum_univ_two, Fin.sum_univ_four]
  ring

/-- Along the radial flow a form that is asymptotic to that of the cone tends to it. -/
theorem tendsto_flow (hη : IsAsymptoticToConeForm η) {y v w : Coord} (h0 : y.2 ≠ 0)
    (hv : v ∈ resolvedConifoldTangent y) (hw : w ∈ resolvedConifoldTangent y) :
    Tendsto (fun s => Real.exp (-s) *
      η (conifoldFlow s y) ![conifoldFlow s v, conifoldFlow s w]) atTop (𝓝 (coneForm ![v, w])) := by
  obtain ⟨ε, hε, C, -, hC⟩ := exists_abs_sub_le_two hη
  have hl : 0 < level y := by
    have h1 := norm_snd_sq_le y
    have h2 := norm_pos_iff.2 h0
    nlinarith
  obtain ⟨t, ht⟩ : ∃ t, Real.exp t * level y = 2 :=
    ⟨Real.log (2 / level y), by rw [Real.exp_log (by positivity), div_mul_cancel₀ _ hl.ne']⟩
  have hlim : Tendsto (fun s => Real.exp (-t) * C * (‖conifoldFlow t v‖ * ‖conifoldFlow t w‖) *
      Real.exp (-(ε * (s - t)))) atTop (𝓝 0) := by
    have h1 := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_atTop_add_const_right atTop (-t) tendsto_id).const_mul_atTop hε)
    simpa [sub_eq_add_neg] using h1.const_mul
      (Real.exp (-t) * C * (‖conifoldFlow t v‖ * ‖conifoldFlow t w‖))
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (Eventually.of_forall fun s => norm_nonneg _) ?_ hlim)
  filter_upwards [eventually_ge_atTop t] with s hs
  have h1 := hC _ (flow_mem hv.1 t) (by rw [level_flow, ht]) _ (flow_mem_tangent hv t) _
    (flow_mem_tangent hw t) (s - t) (sub_nonneg.2 hs)
  rw [coneForm_flow, flow_flow, flow_flow, flow_flow, sub_add_cancel, ← mul_assoc, ← Real.exp_add,
    sub_add_cancel] at h1
  generalize η (conifoldFlow s y) ![conifoldFlow s v, conifoldFlow s w] = a at h1 ⊢
  rw [show Real.exp (-s) * a - coneForm ![v, w] =
      Real.exp (-s) * (a - Real.exp s * coneForm ![v, w]) by
    rw [mul_sub, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul],
    Real.norm_eq_abs, abs_mul, Real.abs_exp]
  refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans_eq ?_
  rw [show (1 - ε) * (s - t) = s + (-t + -(ε * (s - t))) by ring, Real.exp_add, Real.exp_add,
    Real.exp_neg s]
  field

/-- The complex structure of the resolved conifold at most halves lengths. -/
theorem norm_le_two_mul {y v : Coord} (hv : v ∈ resolvedConifoldTangent y) :
    ‖v‖ ≤ 2 * ‖complexStructure y v‖ := by
  have h1 : ‖complexStructure y (complexStructure y v)‖ ≤ 2 * ‖complexStructure y v‖ := by
    generalize complexStructure y v = u
    have hn := norm_fst_le_one hv.1
    have h1 (i j : Fin 3) : |y.1 i * u.1 j| ≤ ‖u‖ := by
      rw [abs_mul]
      exact (mul_le_mul ((norm_le_pi_norm y.1 i).trans hn) ((norm_le_pi_norm u.1 j).trans
        (norm_fst_le u)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    refine max_le ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_) ?_
    · have h2 (a b : ℝ) (ha : |a| ≤ ‖u‖) (hb : |b| ≤ ‖u‖) : ‖a - b‖ ≤ 2 * ‖u‖ :=
        (abs_sub a b).trans (by linarith)
      fin_cases i
      · exact h2 _ _ (h1 1 2) (h1 2 1)
      · exact h2 _ _ (h1 2 0) (h1 0 2)
      · exact h2 _ _ (h1 0 1) (h1 1 0)
    · rw [complexStructure, norm_smul, Complex.norm_I, one_mul]
      linarith [norm_snd_le u, norm_nonneg u]
  rwa [← complexLinear_apply, ← complexLinear_apply, complexLinear_complexLinear hv, norm_neg] at h1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {e : X → Coord} {σ σ' : SymplecticForm 𝓘(ℝ, E) X}

/-- **The collapse onto the cone** `{∑ zᵢ² = 0}` in `ℂ⁴`: it is onto, injective off the zero
section, and contracts exactly the zero section to the vertex. -/
theorem collapse (h : IsResolvedConifold η e σ) :
    range (fun x => quadricPoint (e x).2) = {z | ∑ k, z k ^ 2 = 0} ∧
      InjOn (fun x => quadricPoint (e x).2) (e ⁻¹' zeroSection)ᶜ ∧
      ∀ x, quadricPoint (e x).2 = 0 ↔ e x ∈ zeroSection := by
  have he : ∀ x, e x ∈ resolvedConifold := fun x => h.range_eq.le (mem_range_self x)
  refine ⟨?_, fun x hx y hy hxy => h.isSmoothEmbedding.isEmbedding.injective
    (collapse_injOn ⟨he x, hx⟩ ⟨he y, hy⟩ hxy), fun x => collapse_eq_zero_iff (he x)⟩
  rw [← collapse_image, ← h.range_eq, ← range_comp]
  rfl

/-- Off the zero section it is the cotangent bundle of the three-sphere without its zero section,
by the conifold transition. -/
theorem existsUnique_conifoldMap (h : IsResolvedConifold η e σ) {x : X} (hx : e x ∉ zeroSection) :
    ∃! a, (a ∈ cotangentSphere ∧ a.2 ≠ 0) ∧ conifoldMap a = e x := by
  obtain ⟨a, ha, hax⟩ := conifoldMap_bijOn.1.surjOn ⟨h.range_eq.le (mem_range_self x), hx⟩
  exact ⟨a, ⟨ha, hax⟩, fun b hb => conifoldMap_bijOn.1.injOn hb.1 ha (hb.2.trans hax.symm)⟩

/-- The symplectic form is determined by the Kähler form and the embedding. -/
theorem form_unique (h : IsResolvedConifold η e σ) (h' : IsResolvedConifold η e σ') : σ = σ' := by
  have : σ.toFun = σ'.toFun := funext fun x => ContinuousAlternatingMap.ext fun v => by
    rw [show v = ![v 0, v 1] from funext fun i => by fin_cases i <;> rfl, h.form_apply,
      h'.form_apply]
  cases σ
  cases σ'
  congr

section

variable [FiniteDimensional ℝ E] {X' : Type*} [TopologicalSpace X'] [ChartedSpace E X']
  [IsManifold 𝓘(ℝ, E) ∞ X'] {e' : X' → Coord} {τ : SymplecticForm 𝓘(ℝ, E) X'}

/-- Two manifolds that are the resolved conifold with the same Kähler form are symplectomorphic. -/
theorem exists_symplectomorphism (h : IsResolvedConifold η e σ) (h' : IsResolvedConifold η e' τ) :
    ∃ φ : X ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ X', (∀ x, e' (φ x) = e x) ∧ ∀ x v w,
      τ.toFun (φ x) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x w] =
        σ.toFun x ![v, w] := by
  obtain ⟨φ, hφ⟩ := Manifold.exists_diffeomorph_of_range_eq h.isSmoothEmbedding.contMDiff
    h'.isSmoothEmbedding.contMDiff h.isSmoothEmbedding.isEmbedding h'.isSmoothEmbedding.isEmbedding
    (h.isSmoothEmbedding.isImmersion.injective_mfderiv (by simp))
    (h'.isSmoothEmbedding.isImmersion.injective_mfderiv (by simp))
    (h.range_eq.trans h'.range_eq.symm)
  refine ⟨φ, hφ, fun x v w => ?_⟩
  have hd : ∀ v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e' (φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x v) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v := fun v => by
    have hc := mfderiv_comp x ((h'.isSmoothEmbedding.contMDiff (φ x)).mdifferentiableAt (by simp))
      ((φ.contMDiff x).mdifferentiableAt (by simp))
    rw [show e' ∘ φ = e from funext hφ] at hc
    exact (congrArg (fun L => L v) hc).symm
  rw [h'.form_apply, h.form_apply, hφ]
  exact congrArg₂ (fun a b => η (e x) ![a, b]) (hd v) (hd w)

/-- The resolved conifold has real dimension six. -/
theorem finrank_eq_six (h : IsResolvedConifold η e σ) : Module.finrank ℝ E = 6 := by
  obtain ⟨x, -⟩ := h.range_eq.ge (north_mem 0)
  obtain ⟨p, hp⟩ : e x ∈ range ConifoldProduct.embed :=
    ConifoldProduct.range_embed ▸ h.range_eq ▸ mem_range_self x
  let A : E →L[ℝ] Coord := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x
  let B : EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℂ) →L[ℝ] Coord :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℂ)) 𝓘(ℝ, Coord) ConifoldProduct.embed p
  have hA : Injective A := h.isSmoothEmbedding.isImmersion.injective_mfderiv (by simp) x
  have hB : Injective B := ConifoldProduct.injective_mfderiv_embed p
  have hr : LinearMap.range A.toLinearMap = LinearMap.range B.toLinearMap := by
    refine SetLike.coe_injective ((range_mfderiv_eq h.isSmoothEmbedding h.range_eq x).trans ?_)
    rw [← hp]
    exact (range_mfderiv_eq ConifoldProduct.isSmoothEmbedding_embed ConifoldProduct.range_embed
      p).symm
  have h6 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℂ)) = 6 := by
    simp [Module.finrank_prod, Module.finrank_pi_fintype, Complex.finrank_real_complex]
  rw [← LinearMap.finrank_range_of_inj (f := A.toLinearMap) hA, hr,
    LinearMap.finrank_range_of_inj (f := B.toLinearMap) hB, h6]

omit [FiniteDimensional ℝ E] in
/-- There are points outside every compact set. -/
theorem exists_notMem (h : IsResolvedConifold η e σ) {K : Set X} (hK : IsCompact K) :
    ∃ x ∉ K, e x ∉ zeroSection := by
  obtain ⟨r, hr⟩ :=
    (hK.image h.isSmoothEmbedding.isEmbedding.continuous).isBounded.subset_closedBall 0
  have h1 : (![![1, 0], ![0, 0]] : Fin 2 → Fin 2 → ℂ) ≠ 0 := fun h1 =>
    one_ne_zero (congrFun (congrFun h1 0) 0)
  obtain ⟨s, hs, hs'⟩ := exists_flow_notMem (y := (![0, 0, 1], ![![1, 0], ![0, 0]])) h1 r
  obtain ⟨x, hx⟩ := h.range_eq.ge (flow_mem (north_mem 1) s)
  refine ⟨x, fun hxK => hs' (hx ▸ hr (mem_image_of_mem e hxK)), fun h0 => h1 ?_⟩
  exact (smul_eq_zero.1 ((congrArg Prod.snd hx).symm.trans h0.2)).resolve_left (Real.exp_pos _).ne'

omit [FiniteDimensional ℝ E] in
/-- The resolved conifold is not compact. -/
theorem not_compactSpace (h : IsResolvedConifold η e σ) : ¬ CompactSpace X := fun _ => by
  obtain ⟨x, hx, -⟩ := exists_notMem h isCompact_univ
  exact hx (mem_univ x)

/-- The symplectic area of the zero section, parametrised by polar angle and azimuth, is the area
that the Kähler form gives it. -/
theorem integral_zeroSection (h : IsResolvedConifold η e σ) {g : ℝ → ℝ → X}
    (hg : ∀ θ φ, e (g θ φ) = (sphericalPoint θ φ, 0)) :
    ∫ θ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), σ.toFun (g θ φ)
      ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t => g t φ) θ (1 : ℝ),
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t => g θ t) φ (1 : ℝ)] = zeroSectionArea η := by
  have key : ∀ {f : ℝ → X} {t : ℝ}, ContDiff ℝ ∞ (fun r => e (f r)) →
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e (f t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) f t (1 : ℝ)) =
        deriv (fun r => e (f r)) t := fun {f t} hf => by
    have hs := h.isSmoothEmbedding.contMDiff
    have hft : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ f t := Manifold.contMDiffAt_of_immersion_comp hs
      h.isSmoothEmbedding.isEmbedding.isInducing
      (h.isSmoothEmbedding.isImmersion.injective_mfderiv (by simp) _) hf.contMDiff.contMDiffAt
    have hc := mfderiv_comp t ((hs (f t)).mdifferentiableAt (by simp))
      (hft.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hc
    exact (congrArg (fun L => L (1 : ℝ)) hc).symm.trans
      (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := e ∘ f) (x := t))
  have h1 : ∀ φ, ContDiff ℝ ∞ fun t => e (g t φ) := fun φ => by
    simp only [hg, sphericalPoint]
    refine ContDiff.prodMk (contDiff_pi.2 fun i => ?_) contDiff_const
    fin_cases i <;> simp <;> fun_prop
  have h2 : ∀ θ, ContDiff ℝ ∞ fun t => e (g θ t) := fun θ => by
    simp only [hg, sphericalPoint]
    refine ContDiff.prodMk (contDiff_pi.2 fun i => ?_) contDiff_const
    fin_cases i <;> simp <;> fun_prop
  rw [zeroSectionArea, sphereIntegral]
  refine congrArg (fun F : ℝ → ℝ → ℝ => ∫ θ in (0 : ℝ)..Real.pi,
    ∫ φ in (0 : ℝ)..(2 * Real.pi), F θ φ) (funext fun θ => funext fun φ => ?_)
  rw [h.form_apply, key (h1 φ), key (h2 θ)]
  simp only [hg]

/-- **The conical end**: along the radial flow the symplectic form grows like `e ^ s`, and it tends
to the flat form `∑ dxᵢ ∧ dyᵢ` of the quadric cone. -/
theorem exists_tendsto_flow (h : IsResolvedConifold η e σ) {x : X} (hx : e x ∉ zeroSection)
    (v w : TangentSpace 𝓘(ℝ, E) x) :
    ∃ (y : ℝ → X) (v' w' : ∀ s, TangentSpace 𝓘(ℝ, E) (y s)),
      (∀ s, e (y s) = conifoldFlow s (e x) ∧
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e (y s) (v' s) =
          conifoldFlow s (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v) ∧
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e (y s) (w' s) =
          conifoldFlow s (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x w)) ∧
      Tendsto (fun s => Real.exp (-s) * σ.toFun (y s) ![v' s, w' s]) atTop (𝓝 (∑ k,
        ((quadricPoint (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v).2 k).re *
          (quadricPoint (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x w).2 k).im -
        (quadricPoint (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x w).2 k).re *
          (quadricPoint (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v).2 k).im))) := by
  choose y hy hv using exists_flow h x
  choose v' hv' using fun s => hv s v
  choose w' hw' using fun s => hv s w
  have hm (v : TangentSpace 𝓘(ℝ, E) x) :=
    (range_mfderiv_eq h.isSmoothEmbedding h.range_eq x).le (mem_range_self v)
  have hex := h.range_eq.le (mem_range_self x)
  refine ⟨y, v', w', fun s => ⟨hy s, hv' s, hw' s⟩, ?_⟩
  refine Tendsto.congr (fun s => ?_) ((tendsto_flow h.isAsymptoticToConeForm
    (fun h0 => hx ⟨hex, h0⟩) (hm v) (hm w)).trans (congrArg 𝓝 (coneForm_eq_sum _ _)).le)
  rw [h.form_apply, hv', hw', hy]

/-- **The Calabi–Yau condition**: the holomorphic volume form has no zeros. -/
theorem exists_holomorphicVolume_ne_zero (h : IsResolvedConifold η e σ) (x : X) :
    ∃ v : Fin 3 → TangentSpace 𝓘(ℝ, E) x,
      holomorphicVolume (e x) (fun i => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x (v i)) ≠ 0 := by
  obtain ⟨w, hw, h0⟩ := holomorphicVolume_nowhere_zero (e x) (h.range_eq.le (mem_range_self x))
  choose v hv using fun i => (range_mfderiv_eq h.isSmoothEmbedding h.range_eq x).ge (hw i)
  exact ⟨v, by simpa only [hv] using h0⟩

variable {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- The symplectic form tames the complex structure of the resolved conifold. -/
theorem exists_isTamed (h : IsResolvedConifold η e σ) :
    ∃ J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x,
      IsAlmostComplexStructure J ∧ σ.IsTamed J ∧ ∀ x v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x (J x v) =
        complexStructure (e x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v) := by
  obtain ⟨J, hJ, ht, -, hA⟩ := exists_complexStructure h.isSmoothEmbedding h.range_eq
    h.isKahlerForm h.form_apply
  exact ⟨J, hJ, ht, hA⟩

omit [FiniteDimensional ℝ E] in
/-- A compatible almost complex structure is admissible if it is the complex structure of the
resolved conifold outside a compact set. -/
theorem isConifoldStructure_of_eq (h : IsResolvedConifold η e σ)
    (hJ : IsAlmostComplexStructure J) (ht : σ.IsTamed J)
    (hc : ∀ x v w, σ.toFun x ![J x v, J x w] = σ.toFun x ![v, w]) {K : Set X}
    (hK : IsCompact K) (hJK : ∀ x ∉ K, ∀ v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x (J x v) =
      complexStructure (e x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v)) : IsConifoldStructure e σ J :=
  ⟨hJ, ⟨η, h⟩, ht, hc, exists_isCompact_of h.isSmoothEmbedding h.range_eq (A := complexLinear)
    hK hJK (r := 0) fun y _ _ s _ v => complexLinear_flow s y v⟩

/-- **An example**: the complex structure of the resolved conifold. -/
theorem exists_isConifoldStructure (h : IsResolvedConifold η e σ) :
    ∃ J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x,
      IsConifoldStructure e σ J ∧ ∀ x v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x (J x v) =
        complexStructure (e x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v) := by
  obtain ⟨J, hJ, ht, hc, hA⟩ := exists_complexStructure h.isSmoothEmbedding h.range_eq
    h.isKahlerForm h.form_apply
  exact ⟨J, isConifoldStructure_of_eq h hJ ht hc isCompact_empty fun x _ => hA x, hA⟩

/-- **Completeness**: for the Kähler metric a curve of finite length stays in a compact set. -/
theorem exists_isCompact_of_length_le (h : IsResolvedConifold η e σ) :
    ∃ J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x,
      (∀ x v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x (J x v) =
        complexStructure (e x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v)) ∧
      ∀ γ : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ → ∀ l : ℝ, (∀ t ≥ 0, ∫ s in (0 : ℝ)..t,
        √(σ.toFun (γ s) ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ s (1 : ℝ),
          J (γ s) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ s (1 : ℝ))]) ≤ l) →
        ∃ K, IsCompact K ∧ ∀ t ≥ 0, γ t ∈ K := by
  obtain ⟨J, hJ, hA⟩ := exists_isConifoldStructure h
  refine ⟨J, hA, fun γ hγ l hl => ?_⟩
  obtain ⟨c, hc, hcJ⟩ := StatementNotions.exists_uniform_tame h.isAsymptoticToConeForm h hJ
  have hf : ContDiff ℝ 1 fun t => e (γ t) := ((h.isSmoothEmbedding.contMDiff.of_le (by simp)).comp
    hγ).contDiff
  have hd (t : ℝ) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e (γ t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ)) =
      deriv (fun t => e (γ t)) t := by
    have h1 := mfderiv_comp t ((h.isSmoothEmbedding.contMDiff (γ t)).mdifferentiableAt (by simp))
      ((hγ t).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h1
    exact (congrArg (fun L => L (1 : ℝ)) h1).symm.trans
      (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := e ∘ γ) (x := t))
  have hval (t : ℝ) : σ.toFun (γ t) ![mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ),
      J (γ t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ))] =
      pairing η (e (γ t)) (deriv (fun t => e (γ t)) t)
        (complexLinear (e (γ t)) (deriv (fun t => e (γ t)) t)) := by
    rw [h.form_apply, hA, hd, pairing_apply, complexLinear_apply]
  simp only [hval] at hl
  have hd1 := hf.continuous_deriv le_rfl
  have hcont := ((((contDiff_pairing h.isKahlerForm.1).continuous.comp hf.continuous).clm_apply
    hd1).clm_apply ((contDiff_complexLinear.continuous.comp hf.continuous).clm_apply hd1)).sqrt
  have hle (t : ℝ) : ‖deriv (fun t => e (γ t)) t‖ ≤ √(2 / c) * √(pairing η (e (γ t))
      (deriv (fun t => e (γ t)) t) (complexLinear (e (γ t)) (deriv (fun t => e (γ t)) t))) := by
    have h1 := hcJ (γ t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ))
    rw [hval, hA, hd] at h1
    have h2 := norm_le_two_mul (hd t ▸
      (range_mfderiv_eq h.isSmoothEmbedding h.range_eq (γ t)).le (mem_range_self _))
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    have h3 := mul_le_mul_of_nonneg_left h2
      (mul_nonneg hc.le (norm_nonneg (deriv (fun t => e (γ t)) t)))
    linarith
  refine ⟨e ⁻¹' Metric.closedBall 0 (‖e (γ 0)‖ + √(2 / c) * l),
    isCompact_preimage_closedBall h.isSmoothEmbedding h.range_eq _, fun t ht => ?_⟩
  have h1 := intervalIntegral.integral_deriv_eq_sub (a := 0) (b := t)
    (fun s _ => (hf.differentiable one_ne_zero) s) (hd1.intervalIntegrable _ _)
  have h2 : ‖e (γ t) - e (γ 0)‖ ≤ √(2 / c) * l := by
    rw [← h1]
    refine (intervalIntegral.norm_integral_le_integral_norm ht).trans
      ((intervalIntegral.integral_mono ht (hd1.norm.intervalIntegrable _ _)
        ((hcont.const_mul _).intervalIntegrable _ _) hle).trans ?_)
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hl t ht) (Real.sqrt_nonneg _)
  rw [mem_preimage, mem_closedBall_zero_iff]
  linarith [norm_le_norm_add_norm_sub' (e (γ t)) (e (γ 0))]

omit [FiniteDimensional ℝ E] in
/-- Two-forms are linear and alternating. -/
theorem apply_neg_right (ξ : E [⋀^Fin 2]→L[ℝ] ℝ) (v w : E) :
    ξ ![v, -w] = -ξ ![v, w] ∧ ξ ![v, -w] = ξ ![w, v] := by
  have h : ∀ v w, pullbackBilinear (ContinuousLinearMap.id ℝ E) ξ v w = ξ ![v, w] :=
    pullbackBilinear_apply _ ξ
  rw [← h, ← h, ← h, map_neg, pullbackBilinear_antisymm _ _ w v]
  exact ⟨rfl, neg_neg _⟩

omit [FiniteDimensional ℝ E] in
/-- The symplectic form and an admissible structure give a Riemannian metric. -/
theorem isConifoldStructure_metric (hJ : IsConifoldStructure e σ J) (x : X)
    (v w : TangentSpace 𝓘(ℝ, E) x) : σ.toFun x ![v, J x w] = σ.toFun x ![w, J x v] ∧
      (v ≠ 0 → 0 < σ.toFun x ![v, J x v]) := by
  refine ⟨?_, hJ.isTamed x v⟩
  have h : J x (J x w) = -w := congrArg (fun L => L w) (hJ.comp_self x)
  rw [← hJ.form_apply x v (J x w), h]
  exact (apply_neg_right (E := E) (σ.toFun x) (J x v) w).2

/-- The opposite of an admissible structure is not admissible. -/
theorem not_isConifoldStructure_neg (hJ : IsConifoldStructure e σ J) :
    ¬ IsConifoldStructure e σ fun x => -J x := fun hJ' => by
  obtain ⟨η, h⟩ := hJ.exists_isResolvedConifold
  obtain ⟨x, v, hv⟩ := exists_ne_zero h.isSmoothEmbedding h.range_eq
  have h1 := hJ.isTamed x v hv
  have h2 := hJ'.isTamed x v hv
  rw [show σ.toFun x ![v, (-J x) v] = -σ.toFun x ![v, J x v] from
    (apply_neg_right (E := E) (σ.toFun x) v (J x v)).1] at h2
  linarith

/-- An admissible structure need not be the complex structure at a given point off the zero
section. -/
theorem exists_ne_complexStructure (h : IsResolvedConifold η e σ) {x₀ : X}
    (h0 : e x₀ ∉ zeroSection) :
    ∃ J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x,
      IsConifoldStructure e σ J ∧ ∃ v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x₀ (J x₀ v) ≠
        complexStructure (e x₀) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x₀ v) := by
  obtain ⟨J, hJ, ht, hc, hA⟩ := exists_stretched h.isSmoothEmbedding h.range_eq h.isKahlerForm
    h.form_apply (ψ := bump (e x₀)) (fun y _ => (bump _).contDiff.contDiffAt) fun y _ =>
      (bump _).nonneg
  have hm := h.range_eq.le (mem_range_self x₀)
  obtain ⟨v, hv⟩ := (range_mfderiv_eq h.isSmoothEmbedding h.range_eq x₀).ge (radial_mem_tangent hm)
  refine ⟨J, isConifoldStructure_of_eq h hJ ht hc (isCompact_preimage_closedBall
    h.isSmoothEmbedding h.range_eq (‖e x₀‖ + 2)) fun x hx v =>
      (hA x v).trans (stretched_of_eq_zero (bump_eq_zero hx) _), v, fun hv' =>
        stretched_ne (ψ := bump (e x₀)) h.isKahlerForm (bump_pos _) hm h0 ?_⟩
  exact (congrArg (stretched η (bump (e x₀)) (e x₀)) hv).symm.trans ((hA x₀ v).symm.trans
    (hv'.trans (congrArg (complexStructure (e x₀)) hv)))

/-- An admissible structure need not be the complex structure near infinity. -/
theorem exists_ne_complexStructure_infinity {c : ℝ} (h : IsResolvedConifold (standardForm c) e σ) :
    ∃ J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x,
      IsConifoldStructure e σ J ∧ ∀ K, IsCompact K → ∃ x ∉ K, ∃ v,
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x (J x v) ≠
          complexStructure (e x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v) := by
  obtain ⟨J, hJ, ht, hc, hA⟩ := exists_stretched h.isSmoothEmbedding h.range_eq h.isKahlerForm
    h.form_apply (fun y _ => contDiff_outerFactor.contDiffAt) fun y _ => outerFactor_nonneg y
  refine ⟨J, ⟨hJ, ⟨_, h⟩, ht, hc,
    exists_isCompact_of h.isSmoothEmbedding h.range_eq isCompact_empty (fun x _ => hA x) (r := 2)
      fun y hy hy2 s hs v => stretched_flow c (outerFactor_flow hs (two_le_level hy hy2)) v⟩,
    fun K hK => ?_⟩
  obtain ⟨x, hx, h0⟩ := exists_notMem h
    (hK.union (isCompact_preimage_closedBall h.isSmoothEmbedding h.range_eq 2))
  have hm := h.range_eq.le (mem_range_self x)
  obtain ⟨v, hv⟩ := (range_mfderiv_eq h.isSmoothEmbedding h.range_eq x).ge (radial_mem_tangent hm)
  refine ⟨x, fun h1 => hx (Or.inl h1), v, fun hv' =>
    stretched_ne (ψ := outerFactor) h.isKahlerForm ?_ hm h0 ?_⟩
  · have h2 := two_le_level hm fun h1 => hx (Or.inr h1)
    rw [outerFactor, Real.smoothTransition.one_of_one_le (by linarith)]
    positivity
  · exact (congrArg (stretched _ outerFactor (e x)) hv).symm.trans ((hA x v).symm.trans (hv'.trans
      (congrArg (complexStructure (e x)) hv)))

/-- A compatible almost complex structure need not be admissible, as it need not be cylindrical. -/
theorem exists_compatible_not_isConifoldStructure {c : ℝ}
    (h : IsResolvedConifold (standardForm c) e σ) :
    ∃ J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x,
      IsAlmostComplexStructure J ∧ σ.IsTamed J ∧
        (∀ x v w, σ.toFun x ![J x v, J x w] = σ.toFun x ![v, w]) ∧ ¬ IsConifoldStructure e σ J := by
  obtain ⟨J, hJ, ht, hc, hA⟩ := exists_stretched h.isSmoothEmbedding h.range_eq h.isKahlerForm
    h.form_apply (ψ := 1) (fun y _ => contDiffAt_const) fun y _ => zero_le_one
  refine ⟨J, hJ, ht, hc, fun hJ' => ?_⟩
  obtain ⟨K, hK, hflow⟩ := hJ'.exists_isCompact
  obtain ⟨x, hx, h0⟩ := exists_notMem h hK
  have hm := h.range_eq.le (mem_range_self x)
  obtain ⟨y, hy⟩ := h.range_eq.ge (flow_mem hm 1)
  have hm' := h.range_eq.le (mem_range_self y)
  obtain ⟨v, hv⟩ := (range_mfderiv_eq h.isSmoothEmbedding h.range_eq x).ge (radial_mem_tangent hm)
  obtain ⟨w, hw⟩ := (range_mfderiv_eq h.isSmoothEmbedding h.range_eq y).ge (radial_mem_tangent hm')
  have h1 := hflow x hx 1 zero_le_one y hy v w (hw.trans ((congrArg radial hy).trans
    (congrArg (conifoldFlow 1) hv).symm))
  refine stretched_one_flow_ne h.isKahlerForm hm h0 one_pos ?_
  refine Eq.trans ?_ ((hA y w).symm.trans (h1.trans (congrArg (conifoldFlow 1) ((hA x v).trans
    (congrArg (stretched (standardForm c) 1 (e x)) hv)))))
  exact (congrArg₂ (fun a => stretched (standardForm c) 1 a) hy
    (hw.trans (congrArg radial hy))).symm

/-- A tame almost complex structure need not be admissible, even if it is the complex structure
outside a compact set. -/
theorem exists_isTamed_not_isConifoldStructure {c : ℝ}
    (h : IsResolvedConifold (standardForm c) e σ) :
    ∃ J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x,
      IsAlmostComplexStructure J ∧ σ.IsTamed J ∧ (∃ K, IsCompact K ∧ ∀ x ∉ K, ∀ v,
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x (J x v) =
          complexStructure (e x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v)) ∧
        ¬ IsConifoldStructure e σ J := by
  have hy := north_mem 1
  obtain ⟨x₀, hx₀⟩ := h.range_eq.ge hy
  obtain ⟨J, hJ, ht, hA⟩ := exists_sheared h.isSmoothEmbedding h.range_eq h.isKahlerForm
    h.form_apply (ψ := bump (e x₀)) (fun y _ => (bump _).contDiff.contDiffAt)
    (fun y _ => (bump _).nonneg) fun y _ => (bump _).le_one
  refine ⟨J, hJ, ht, ⟨_, isCompact_preimage_closedBall h.isSmoothEmbedding h.range_eq (‖e x₀‖ + 2),
    fun x hx v => (hA x v).trans (sheared_of_eq_zero (bump_eq_zero hx) _)⟩, fun hJ' => ?_⟩
  obtain ⟨v, hv⟩ := (range_mfderiv_eq h.isSmoothEmbedding h.range_eq x₀).ge
    (radial_mem_tangent (hx₀ ▸ hy))
  obtain ⟨w, hw⟩ := (range_mfderiv_eq h.isSmoothEmbedding h.range_eq x₀).ge
    (normal_mem_tangent _ (hx₀ ▸ hy))
  have h1 := hJ'.form_apply x₀ v w
  rw [h.form_apply, h.form_apply] at h1
  refine pairing_sheared_ne (ψ := bump (e x₀)) h.isKahlerForm (bump_pos _) (hx₀ ▸ hy)
    (hx₀ ▸ radial_ne_zero hy (north_notMem_zeroSection one_ne_zero))
    (hx₀ ▸ normal_ne_zero h.isKahlerForm) ?_
  rw [pairing_apply, pairing_apply]
  have hv' := (hA x₀ v).trans (congrArg (sheared _ (bump (e x₀)) (e x₀)) hv)
  have hw' := (hA x₀ w).trans (congrArg (sheared _ (bump (e x₀)) (e x₀)) hw)
  exact (congrArg₂ (fun a b => standardForm c (e x₀) ![a, b]) hv' hw').symm.trans
    (h1.trans (congrArg₂ (fun a b => standardForm c (e x₀) ![a, b]) hv hw))

/-- Only manifolds of dimension six that are not compact have admissible structures. -/
theorem finrank_eq_six_of_isConifoldStructure (hJ : IsConifoldStructure e σ J) :
    Module.finrank ℝ E = 6 ∧ ¬ CompactSpace X := by
  obtain ⟨η, h⟩ := hJ.exists_isResolvedConifold
  exact ⟨finrank_eq_six h, not_compactSpace h⟩

end

end SkeinCount.ConifoldSanity

namespace Supplements.ConifoldSanity

open Set ConifoldTransition ConifoldTransition.ResolvedConifoldTest SkeinCount
open SkeinCount.ConifoldSanity Real
open scoped Manifold ContDiff

variable {η : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ}

theorem mem_zeroSection_tangent {n u : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (hu : n ⬝ᵥ u = 0) :
    ((u, 0) : Coord) ∈ resolvedConifoldTangent (n, 0) :=
  ⟨⟨hn, by ext i j; simp⟩, hu, by ext i j; simp⟩

/-- The value of a form on the coordinate vectors of the sphere. -/
noncomputable def polarValue (η : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ) (θ φ : ℝ) : ℝ :=
  η (sphericalPoint θ φ, 0) ![(![cos θ * cos φ, cos θ * sin φ, -sin θ], 0),
    (![-(sin θ * sin φ), sin θ * cos φ, 0], 0)]

theorem zeroSectionArea_eq :
    zeroSectionArea η = ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π), polarValue η θ φ := by
  rw [zeroSectionArea, sphereIntegral]
  refine intervalIntegral.integral_congr fun θ _ => intervalIntegral.integral_congr fun φ _ => ?_
  rw [((hasDerivAt_sphericalPoint_polar θ φ).prodMk (hasDerivAt_const θ _)).deriv,
    ((hasDerivAt_sphericalPoint_azimuth θ φ).prodMk (hasDerivAt_const φ _)).deriv]
  rfl

theorem continuous_polarValue (hη : ContDiff ℝ ∞ η) :
    Continuous fun p : ℝ × ℝ => polarValue η p.1 p.2 := by
  have h3 : ∀ {f g h : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ContDiff ℝ ∞ h →
      ContDiff ℝ ∞ fun p => ((![f p, g p, h p], 0) : Coord) := fun hf hg hh => by
    refine ContDiff.prodMk (contDiff_pi.2 fun i => ?_) contDiff_const
    fin_cases i
    exacts [hf, hg, hh]
  refine (contDiff_twoForm_apply (hη.comp (h3 ?_ ?_ ?_)) (h3 ?_ ?_ ?_) (h3 ?_ ?_ ?_)).continuous
  all_goals fun_prop

theorem polar_mem_tangent (θ φ : ℝ) : ((![cos θ * cos φ, cos θ * sin φ, -sin θ], 0) : Coord) ∈
    resolvedConifoldTangent (sphericalPoint θ φ, 0) := by
  refine mem_zeroSection_tangent (sphericalPoint_unit θ φ) ?_
  simp only [sphericalPoint, dotProduct, Fin.sum_univ_three, Matrix.cons_val]
  linear_combination sin θ * cos θ * sin_sq_add_cos_sq φ

theorem azimuth_mem_tangent (θ φ : ℝ) : ((![-(sin θ * sin φ), sin θ * cos φ, 0], 0) : Coord) ∈
    resolvedConifoldTangent (sphericalPoint θ φ, 0) := by
  refine mem_zeroSection_tangent (sphericalPoint_unit θ φ) ?_
  simp only [sphericalPoint, dotProduct, Fin.sum_univ_three, Matrix.cons_val]
  ring

theorem polarValue_pos (hη : IsKahlerForm η) {θ : ℝ} (hθ : 0 < sin θ) (φ : ℝ) :
    0 < polarValue η θ φ := by
  have h1 := sin_sq_add_cos_sq θ
  have hv := polar_mem_tangent θ φ
  have hJ : ((![-(sin θ * sin φ), sin θ * cos φ, 0], 0) : Coord) = sin θ •
      complexStructure (sphericalPoint θ φ, 0) (![cos θ * cos φ, cos θ * sin φ, -sin θ], 0) := by
    refine Prod.ext (funext fun i => ?_) (by simp [complexStructure])
    fin_cases i <;> simp [complexStructure, sphericalPoint, cross_apply]
    · linear_combination sin θ * sin φ * h1
    · exact Or.inl (by linear_combination -cos φ * h1)
    · ring_nf
      simp
  have hs : ∀ (β : Coord [⋀^Fin 2]→L[ℝ] ℝ) (c : ℝ) v w, β ![v, c • w] = c * β ![v, w] :=
    fun β c v w => (β.curryLeft v).toMultilinearMap.cons_smul ![] c w
  rw [polarValue, hJ, hs]
  refine mul_pos hθ ((hη.2 _ hv.1).2.2 _ hv fun h => hθ.ne' ?_)
  simpa using congrFun (congrArg Prod.fst h) 2

/-- The line has positive area for every Kähler form. -/
theorem zeroSectionArea_pos (hη : IsKahlerForm η) : 0 < zeroSectionArea η := by
  have hc := continuous_polarValue hη.1
  rw [zeroSectionArea_eq]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc _ _
      |>.intervalIntegrable _ _) (fun θ hθ => ?_) pi_pos
  exact intervalIntegral.intervalIntegral_pos_of_pos_on
    ((hc.comp (Continuous.prodMk_right θ)).intervalIntegrable _ _)
    (fun φ _ => polarValue_pos hη (sin_pos_of_mem_Ioo hθ) φ) two_pi_pos

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {e : X → Coord}
  {σ : SymplecticForm 𝓘(ℝ, E) X}

/-- **The symplectic form has no primitive**, unlike that of a cotangent bundle: on no neighbourhood
of the resolved conifold in the space of its coordinates is there a one-form `l` such that `σ` is
the restriction of `dl`. -/
theorem not_exact (h : IsResolvedConifold η e σ) {O : Set Coord} (hO : IsOpen O)
    (hXO : resolvedConifold ⊆ O) {l : Coord → Coord [⋀^Fin 1]→L[ℝ] ℝ} (hl : ContDiffOn ℝ ∞ l O) :
    ∃ x v w, σ.toFun x ![v, w] ≠
      extDeriv l (e x) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x w] := by
  by_contra! hσ
  have hmem (θ φ : ℝ) : ((sphericalPoint θ φ, 0) : Coord) ∈ resolvedConifold :=
    (mem_zeroSection_tangent (sphericalPoint_unit θ φ) (u := 0) (by simp)).1
  have hpolar (θ φ : ℝ) := (hasDerivAt_sphericalPoint_polar θ φ).prodMk
    (hasDerivAt_const θ (0 : Fin 2 → Fin 2 → ℂ))
  have hazimuth (θ φ : ℝ) := (hasDerivAt_sphericalPoint_azimuth θ φ).prodMk
    (hasDerivAt_const φ (0 : Fin 2 → Fin 2 → ℂ))
  have hG : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((sphericalPoint p.1 p.2, 0) : Coord) := by
    refine ContDiff.prodMk (contDiff_pi.2 fun i => ?_) contDiff_const
    fin_cases i <;> simp [sphericalPoint] <;> fun_prop
  have h0 : sphereIntegral (extDeriv l) (fun θ φ => (sphericalPoint θ φ, 0)) = 0 := by
    refine sphereIntegral_extDeriv hO hl hG (fun p => hXO (hmem _ _)) (fun φ => ?_) fun θ => ?_
    · rw [← (deriv_partial (hG.differentiable (by simp)) 0 φ).2,
        ← (deriv_partial (hG.differentiable (by simp)) π φ).2, (hazimuth 0 φ).deriv,
        (hazimuth π φ).deriv]
      simp
    · simp [sphericalPoint]
  refine (zeroSectionArea_pos h.isKahlerForm).ne' (Eq.trans ?_ h0)
  rw [zeroSectionArea, sphereIntegral, sphereIntegral]
  refine intervalIntegral.integral_congr fun θ _ => intervalIntegral.integral_congr fun φ _ => ?_
  rw [(hpolar θ φ).deriv, (hazimuth θ φ).deriv]
  have hr := range_mfderiv_eq h.isSmoothEmbedding h.range_eq
  obtain ⟨x, hx⟩ := h.range_eq.ge (hmem θ φ)
  obtain ⟨v, hv⟩ := (hr x).ge (hx ▸ polar_mem_tangent θ φ)
  obtain ⟨w, hw⟩ := (hr x).ge (hx ▸ azimuth_mem_tangent θ φ)
  have h1 := (h.form_apply x v w).symm.trans (hσ x v w)
  rwa [hv, hw, hx] at h1

end Supplements.ConifoldSanity
