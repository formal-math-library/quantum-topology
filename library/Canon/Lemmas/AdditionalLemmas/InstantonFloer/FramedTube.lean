import Canon.Lemmas.AdditionalLemmas.InstantonFloer.ArcChart
import Canon.Lemmas.AdditionalLemmas.InstantonFloer.StraightTube
import Canon.Lemmas.InstantonFloer.MeridianExists

/-!
# Tubes along the arc of a cobordism of based links, in coordinates

In coordinates near the arc a tube is a family of round discs, and the map of the plane onto each
disc is a radial squeeze.

## Main definition

* `AdditionalLemmas.IsFramedTube`: tubes that have this form in given coordinates.

## Main results

* `AdditionalLemmas.IsArcFrame.exists_tube`: such a tube exists.
* `AdditionalLemmas.IsFramedTube.isEmbedding`, `AdditionalLemmas.IsFramedTube.isStraightTube`: it is embedded
  and in straight position.
-/

open Set Topology Filter InstantonFloer SingularInstanton AdditionalLemmas.ArcTube
open scoped Manifold ContDiff

noncomputable section

namespace AdditionalLemmas

namespace ArcTube

/-- The radial squeezes of a continuous family of planes into discs form an embedding. -/
theorem isEmbedding_radialSqueeze_family {T : Type} [TopologicalSpace T] {m : T → ℝ}
    (hm : Continuous m) (hm0 : ∀ t, 0 < m t) :
    IsEmbedding fun p : T × ℂ => (p.1, radialSqueeze (m p.1) p.2) := by
  let S : T × ℂ ≃ₜ T × ℂ :=
    { toFun p := (p.1, m p.1 • p.2)
      invFun p := (p.1, (m p.1)⁻¹ • p.2)
      left_inv p := by simp [(hm0 p.1).ne']
      right_inv p := by simp [(hm0 p.1).ne']
      continuous_toFun := by fun_prop
      continuous_invFun := continuous_fst.prodMk
        (((hm.comp continuous_fst).inv₀ fun p => (hm0 p.1).ne').smul continuous_snd) }
  have h : (fun p : T × ℂ => (p.1, radialSqueeze (m p.1) p.2)) =
      S.symm ∘ Prod.map id (OpenPartialHomeomorph.univUnitBall (E := ℂ)) ∘ S := by
    funext p
    refine Prod.ext rfl ?_
    show radialSqueeze (m p.1) p.2 =
      (m p.1)⁻¹ • OpenPartialHomeomorph.univUnitBall (E := ℂ) (m p.1 • p.2)
    rw [radialSqueeze, OpenPartialHomeomorph.univUnitBall_apply, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, smul_comm, inv_smul_smul₀ (hm0 p.1).ne']
  rw [h]
  exact S.symm.isEmbedding.comp ((IsEmbedding.id.prodMap
    (OpenPartialHomeomorph.univUnitBall.isOpenEmbedding rfl).isEmbedding).comp S.isEmbedding)

/-- The squared norm of a complex number. -/
theorem sq_norm_eq (q : ℂ) : ‖q‖ ^ 2 = q.re ^ 2 + q.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

end ArcTube

variable {X₁ X₀ : BasedLink} {c : BasedLinkCobordism X₁ X₀} {δ₁ : ℂ → X₁.Y} {δ₀ : ℂ → X₀.Y}
  {m₁ m₀ r₁ r₀ : ℝ} {f : c.W → EuclideanSpace ℝ (Fin (3 + 1))}

/-- The map `D` is a tube along the arc which in the coordinates `f`, on the open set `O`, consists
of the discs of radius `(μ v)⁻¹` round the points `v` of an interval. -/
structure IsFramedTube (c : BasedLinkCobordism X₁ X₀) (f : c.W → EuclideanSpace ℝ (Fin (3 + 1)))
    (μ : ℝ → ℝ) (O : Set c.W) (D : unitInterval × ℂ → c.W) : Prop where
  isOpen : IsOpen O
  contMDiffAt : ∀ y ∈ O, ContMDiffAt (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) ∞ f y
  injective_mfderiv : ∀ y ∈ O, Function.Injective (mfderiv (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) f y)
  injOn : InjOn f O
  mem_surface_iff : ∀ y ∈ O, y ∈ c.surface ↔ f y 2 = 0 ∧ f y 3 = 0
  mem_range_incl_iff : ∀ y ∈ O, |f y 0| ≤ 1 ∧ (|f y 0| = 1 ↔ y ∈ range c.incl)
  continuous : Continuous D
  contMDiff : ∀ t, ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ (3 + 1)) ∞ fun z => D (t, z)
  mem : ∀ p, D p ∈ O
  apply : ∀ p, f (D p) = !₂[f (c.arc p.1) 0, 0,
    (radialSqueeze (μ (f (c.arc p.1) 0)) p.2).re, (radialSqueeze (μ (f (c.arc p.1) 0)) p.2).im]

namespace IsArcFrame

/-- The first coordinate is continuous along the arc and lies between `-1` and `1`. -/
theorem continuous_arc (hf : IsArcFrame c δ₁ δ₀ r₁ r₀ f) :
    (Continuous fun t => f (c.arc t) 0) ∧ ∀ t, |f (c.arc t) 0| ≤ 1 :=
  ⟨continuous_iff_continuousAt.2 fun t =>
    (EuclideanSpace.proj (0 : Fin (3 + 1))).continuous.continuousAt.comp
      ((hf.contMDiffAt.self_of_nhdsSet _ (arc_mem_arcSkeleton t)).continuousAt.comp
        c.arc.continuous.continuousAt),
    fun t => (hf.mem_range_incl_iff.self_of_nhdsSet _ (arc_mem_arcSkeleton t)).1⟩

/-- **The tube** along the arc exists in every neighbourhood of the arc and the discs. -/
theorem exists_tube (hf : IsArcFrame c δ₁ δ₀ m₁⁻¹ m₀⁻¹ f) (hm₁ : 0 < m₁) (hm₀ : 0 < m₀)
    (hδ₁ : ContinuousOn δ₁ (Metric.closedBall 0 m₁⁻¹))
    (hδ₀ : ContinuousOn δ₀ (Metric.closedBall 0 m₀⁻¹)) {U : Set c.W}
    (hU : U ∈ 𝓝ˢ (arcSkeleton c δ₁ δ₀ m₁⁻¹ m₀⁻¹)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∃ D O, O ⊆ U ∧ arcSkeleton c δ₁ δ₀ m₁⁻¹ m₀⁻¹ ⊆ O ∧
      IsFramedTube c f (width m₁ m₀ L) O D := by
  have hU := inter_mem hU (inter_mem hf.mem_surface_iff hf.mem_range_incl_iff)
  have hr₁ : 0 ≤ m₁⁻¹ := (inv_pos.2 hm₁).le
  have hr₀ : 0 ≤ m₀⁻¹ := (inv_pos.2 hm₀).le
  obtain ⟨φ, hφ, hKφ, hφU, hφf⟩ := hf.exists_chart hr₁ hr₀ hδ₁ hδ₀ hU
  obtain ⟨hv, hv1⟩ := hf.continuous_arc
  let v (t : unitInterval) : ℝ := f (c.arc t) 0
  let P (p : unitInterval × ℂ) : EuclideanHalfSpace (3 + 1) :=
    ⟨!₂[1 - v p.1 ^ 2, v p.1, p.2.re, p.2.im], by
      have h := hv1 p.1
      show 0 ≤ 1 - v p.1 ^ 2
      nlinarith [(abs_le.1 h).1, (abs_le.1 h).2]⟩
  have hP : Continuous P := by
    refine Continuous.subtype_mk ?_ _
    have : Continuous v := hv
    fun_prop
  have hbend (a : ℝ) (q : ℂ) : bend !₂[a, 0, q.re, q.im] = !₂[1 - a ^ 2, a, q.re, q.im] := by
    ext i
    fin_cases i <;> simp [bend]
  have hmem {y : c.W} (hy : y ∈ arcSkeleton c δ₁ δ₀ m₁⁻¹ m₀⁻¹) {t : unitInterval} {q : ℂ}
      (h : f y = !₂[v t, 0, q.re, q.im]) : (t, q) ∈ P ⁻¹' φ.target := by
    have h1 : φ y = P (t, q) := Subtype.ext ((hφf y (hKφ hy)).2.2.2.trans (by rw [h, hbend]))
    rw [mem_preimage, ← h1]
    exact φ.map_source (hKφ hy)
  have h1 (t : unitInterval) (q : ℂ) (ht : v t = -1) (hq : m₁ * ‖q‖ ≤ 1) :
      (t, q) ∈ P ⁻¹' φ.target := by
    have hq : ‖q‖ ≤ m₁⁻¹ := by rwa [← one_div, le_div_iff₀' hm₁]
    exact hmem (.inr (.inl ⟨q, by simpa using hq, rfl⟩)) (by rw [hf.bottom q hq, ht])
  have h2 (t : unitInterval) (q : ℂ) (ht : v t = 1) (hq : m₀ * ‖q‖ ≤ 1) :
      (t, q) ∈ P ⁻¹' φ.target := by
    have hq : ‖q‖ ≤ m₀⁻¹ := by rwa [← one_div, le_div_iff₀' hm₀]
    have hq' : ‖starRingEnd ℂ q‖ ≤ m₀⁻¹ := by rwa [RCLike.norm_conj]
    rcases hf.top with h | h
    · exact hmem (.inr (.inr ⟨q, by simpa using hq, rfl⟩)) (by rw [h q hq, ht])
    · refine hmem (.inr (.inr ⟨starRingEnd ℂ q, by simpa using hq, rfl⟩)) ?_
      rw [h _ hq', ht, Complex.conj_re, Complex.conj_im, neg_neg]
  obtain ⟨L, hL, hLG⟩ := exists_width hv hv1 hm₁ hm₀ (φ.open_target.preimage hP)
    (fun t => hmem (arc_mem_arcSkeleton t) (by simpa using hf.apply_arc t)) h1 h2
  let m (t : unitInterval) : ℝ := width m₁ m₀ L (v t)
  have hm (t) : 0 < m t := width_pos hm₁ hm₀ hL (hv1 t)
  have hmc : Continuous m := by
    have : Continuous v := hv
    unfold m width
    fun_prop
  let Q (p : unitInterval × ℂ) : unitInterval × ℂ := (p.1, radialSqueeze (m p.1) p.2)
  have hQ : Continuous Q := by
    have h3 : Continuous fun p : unitInterval × ℂ => (√(1 + m p.1 ^ 2 * ‖p.2‖ ^ 2))⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun p => by positivity
    exact continuous_fst.prodMk (h3.smul continuous_snd)
  have hQφ (p) : P (Q p) ∈ φ.target := by
    refine hLG _ _ ?_
    have h := (norm_radialSqueeze_lt (hm p.1) p.2).le
    rw [← one_div, le_div_iff₀' (hm p.1)] at h
    exact h
  refine ⟨L, hL, fun p => φ.symm (P (Q p)), φ.source, hφU.trans inter_subset_left, hKφ,
    { isOpen := φ.open_source
      contMDiffAt := fun y hy => (hφf y hy).1
      injective_mfderiv := fun y hy => (hφf y hy).2.1
      injOn := fun x hx y hy h => φ.injOn hx hy (Subtype.ext ?_)
      mem_surface_iff := fun y hy => (hφU hy).2.1
      mem_range_incl_iff := fun y hy => (hφU hy).2.2
      continuous := φ.continuousOn_symm.comp_continuous (hP.comp hQ) hQφ
      contMDiff := fun t => ?_
      mem := fun p => φ.map_target (hQφ p)
      apply := fun p => ?_ }⟩
  · rw [(hφf x hx).2.2.2, (hφf y hy).2.2.2, h]
  · have h3 : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ (3 + 1)) ∞ fun z => P (Q (t, z)) := by
      refine contMDiffOn_univ.1 (Manifold.contMDiffOn_of_model_comp (I := 𝓡∂ (3 + 1))
        (ContDiff.contMDiff ?_).contMDiffOn)
      have h4 := contDiff_radialSqueeze (m t)
      refine contDiff_piLp' 2 fun i => ?_
      fin_cases i
      · exact contDiff_const (c := 1 - v t ^ 2)
      · exact contDiff_const (c := v t)
      · exact Complex.reCLM.contDiff.comp h4
      · exact Complex.imCLM.contDiff.comp h4
    exact contMDiffOn_univ.1 ((contMDiffOn_symm_of_mem_maximalAtlas hφ).comp h3.contMDiffOn
      fun z _ => hQφ (t, z))
  · have h3 := hφf _ (φ.map_target (hQφ p))
    refine eq_of_bend_eq h3.2.2.1 (h3.2.2.2.symm.trans ?_)
    rw [φ.right_inv (hQφ p)]

end IsArcFrame

variable {μ : ℝ → ℝ} {O : Set c.W} {D : unitInterval × ℂ → c.W}

namespace IsFramedTube

/-- The coordinates of the centres. -/
theorem apply_zero (h : IsFramedTube c f μ O D) (hf : IsArcFrame c δ₁ δ₀ r₁ r₀ f)
    (hO : arcSkeleton c δ₁ δ₀ r₁ r₀ ⊆ O) (t : unitInterval) : D (t, 0) = c.arc t := by
  refine h.injOn (h.mem _) (hO (arc_mem_arcSkeleton t)) ?_
  rw [h.apply, radialSqueeze_zero, hf.apply_arc t]
  rfl

/-- The tube is embedded. -/
theorem isEmbedding (h : IsFramedTube c f μ O D) (hf : IsArcFrame c δ₁ δ₀ r₁ r₀ f)
    (hμ : Continuous μ) (hμ0 : ∀ v, |v| ≤ 1 → 0 < μ v) : IsEmbedding D := by
  obtain ⟨hv, hv1⟩ := hf.continuous_arc
  have hfO : ContinuousOn f O := fun y hy => (h.contMDiffAt y hy).continuousAt.continuousWithinAt
  let g (y : O) : ℝ × ℂ := (f y 0, ⟨f y 2, f y 3⟩)
  have hg : Continuous g := by
    have h1 : Continuous fun y : O => f y := continuousOn_iff_continuous_domRestrict.1 hfO
    have h2 (i) : Continuous fun y : O => f y i :=
      (EuclideanSpace.proj (i : Fin (3 + 1))).continuous.comp h1
    exact (h2 0).prodMk (Complex.equivRealProdCLM.symm.continuous.comp ((h2 2).prodMk (h2 3)))
  have h1 : g ∘ (fun p => ⟨D p, h.mem p⟩) = Prod.map (fun t => f (c.arc t) 0) id ∘
      fun p : unitInterval × ℂ => (p.1, radialSqueeze (μ (f (c.arc p.1) 0)) p.2) := by
    funext p
    show (f (D p) 0, (⟨f (D p) 2, f (D p) 3⟩ : ℂ)) = _
    rw [h.apply p]
    rfl
  have h2 : IsEmbedding fun p => (⟨D p, h.mem p⟩ : O) := by
    refine IsEmbedding.of_comp (h.continuous.subtype_mk _) hg ?_
    rw [h1]
    exact ((hv.isClosedEmbedding hf.injective_arc).isEmbedding.prodMap IsEmbedding.id).comp
      (isEmbedding_radialSqueeze_family (hμ.comp hv) fun t => hμ0 _ (hv1 t))
  exact IsEmbedding.subtypeVal.comp h2

/-- The discs are normal to the arc and the surface in the coordinates. -/
theorem mfderiv_disc (h : IsFramedTube c f μ O D) (t : unitInterval) (w : ℂ) :
    (mfderiv (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) f (D (t, 0))
      (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ (3 + 1)) (fun z => D (t, z)) 0 w) : EuclideanSpace ℝ (Fin (3 + 1))) =
      !₂[0, 0, w.re, w.im] := by
  let m := μ (f (c.arc t) 0)
  let B : ℂ →L[ℝ] EuclideanSpace ℝ (Fin (3 + 1)) :=
    (mfderiv (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) f (D (t, 0))).comp
      (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ (3 + 1)) (fun z => D (t, z)) 0)
  have h1 : HasFDerivAt (fun z => f (D (t, z))) B 0 := hasMFDerivAt_iff_hasFDerivAt.1
    (HasMFDerivAt.comp (f := fun z => D (t, z)) 0
      ((h.contMDiffAt _ (h.mem (t, 0))).mdifferentiableAt (by simp)).hasMFDerivAt
      ((h.contMDiff t).mdifferentiable (by simp) 0).hasMFDerivAt)
  have h2 (i : Fin (3 + 1)) : HasFDerivAt (fun z => f (D (t, z)) i)
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (3 + 1)) →L[ℝ] ℝ).comp B) 0 :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin (3 + 1)) →L[ℝ] ℝ).hasFDerivAt.comp 0 h1
  have h3 : HasFDerivAt (radialSqueeze m) (ContinuousLinearMap.id ℝ ℂ) 0 := by
    rw [← fderiv_radialSqueeze_zero m]
    exact ((contDiff_radialSqueeze m).differentiable (by simp) 0).hasFDerivAt
  have h4 (z : ℂ) : f (D (t, z)) = !₂[f (c.arc t) 0, 0, (radialSqueeze m z).re,
    (radialSqueeze m z).im] := h.apply (t, z)
  have h5 (i : Fin (3 + 1)) {g : ℂ → ℝ} {A : ℂ →L[ℝ] ℝ} (hg : HasFDerivAt g A 0)
      (hgf : ∀ z, f (D (t, z)) i = g z) : B w i = A w :=
    DFunLike.congr_fun ((h2 i).unique (by rwa [funext hgf])) w
  show B w = _
  ext i
  fin_cases i
  · exact h5 0 (hasFDerivAt_const (f (c.arc t) 0) 0) fun z => by rw [h4]; rfl
  · exact h5 1 (hasFDerivAt_const 0 0) fun z => by rw [h4]; rfl
  · exact h5 2 (Complex.reCLM.hasFDerivAt.comp 0 h3) fun z => by rw [h4]; rfl
  · exact h5 3 (Complex.imCLM.hasFDerivAt.comp 0 h3) fun z => by rw [h4]; rfl

/-- A point of `O` lies in the discs over `Z` exactly if its coordinates say so. -/
theorem mem_image_iff (h : IsFramedTube c f μ O D) (hf : IsArcFrame c δ₁ δ₀ r₁ r₀ f) (hr₁ : 0 ≤ r₁)
    (hr₀ : 0 ≤ r₀) {σ τ : ℝ} (hσ : σ ^ 2 = 1) {y : c.W} (hy : y ∈ O)
    (hyμ : μ (f y 0) ^ 2 * (f y 2 ^ 2 + f y 3 ^ 2) < 1) (Z : Set ℂ) :
    y ∈ D '' (univ ×ˢ Z) ↔ widen σ τ μ (f y) 1 = 0 ∧
      (⟨widen σ τ μ (f y) 2, widen σ τ μ (f y) 3⟩ : ℂ) ∈ Z := by
  constructor
  · rintro ⟨⟨t, z⟩, ⟨-, hz⟩, rfl⟩
    refine ⟨congrArg (· 1) (h.apply (t, z)), ?_⟩
    have h1 := radialSqueeze_leftInverse (μ (f (c.arc t) 0)) z
    rw [sq_norm_eq] at h1
    rw [h.apply (t, z)]
    refine Eq.mpr (congrArg (· ∈ Z) (Eq.trans ?_ h1)) hz
    refine Complex.ext ?_ ?_
    · rw [Complex.smul_re, smul_eq_mul]
      rfl
    · rw [Complex.smul_im, smul_eq_mul]
      rfl
  · rintro ⟨h1, h2⟩
    obtain ⟨hv, -⟩ := hf.continuous_arc
    obtain ⟨t, ht⟩ : f y 0 ∈ range fun t => f (c.arc t) 0 := by
      have h3 := abs_le.1 (h.mem_range_incl_iff y hy).1
      refine (intermediate_value_univ 0 1 hv) ?_
      rw [hf.apply_source hr₁, hf.apply_target hr₀]
      exact h3
    refine ⟨(t, _), ⟨mem_univ _, h2⟩, h.injOn (h.mem _) hy ?_⟩
    have h4 : σ * (σ * f y 0 + τ - τ) = f y 0 := by linear_combination f y 0 * hσ
    refine ((h.apply _).trans ?_).trans (narrow_widen (τ := τ) hσ hyμ)
    simp only [ht]
    ext i
    fin_cases i
    · exact h4.symm
    · exact h1.symm
    · show (radialSqueeze _ _).re = (√(1 + μ (σ * (σ * f y 0 + τ - τ)) ^ 2 *
        (widen σ τ μ (f y) 2 ^ 2 + widen σ τ μ (f y) 3 ^ 2)))⁻¹ * widen σ τ μ (f y) 2
      rw [h4, radialSqueeze, Complex.smul_re, smul_eq_mul, sq_norm_eq]
    · show (radialSqueeze _ _).im = (√(1 + μ (σ * (σ * f y 0 + τ - τ)) ^ 2 *
        (widen σ τ μ (f y) 2 ^ 2 + widen σ τ μ (f y) 3 ^ 2)))⁻¹ * widen σ τ μ (f y) 3
      rw [h4, radialSqueeze, Complex.smul_im, smul_eq_mul, sq_norm_eq]

/-- The tube is in straight position. -/
theorem isStraightTube (h : IsFramedTube c f μ O D) (hf : IsArcFrame c δ₁ δ₀ r₁ r₀ f) (hr₁ : 0 ≤ r₁)
    (hr₀ : 0 ≤ r₀) (hμ : ContDiff ℝ ∞ μ) : IsStraightTube c.surface
      (D '' (univ ×ˢ Metric.sphere 0 1)) (D '' (univ ×ˢ (Complex.ofReal '' Icc 0 1))) := by
  intro x hx
  obtain ⟨p, rfl⟩ : x ∈ range D := by
    rcases hx with ⟨p, -, rfl⟩ | ⟨p, -, rfl⟩ <;> exact mem_range_self p
  set x := D p with hxp
  have hxO : x ∈ O := h.mem p
  have hfx : ContinuousAt f x := (h.contMDiffAt x hxO).continuousAt
  have hfi (i) : ContinuousAt (fun y => f y i) x :=
    (EuclideanSpace.proj (i : Fin (3 + 1))).continuous.continuousAt.comp hfx
  have hO := h.isOpen.mem_nhds hxO
  obtain ⟨σ, τ, hσ, hστ⟩ : ∃ σ τ : ℝ, σ ^ 2 = 1 ∧ ∀ᶠ y in 𝓝 x, 0 ≤ σ * f y 0 + τ ∧
      (y ∈ (𝓡∂ (3 + 1)).boundary c.W → σ * f y 0 + τ = 0) := by
    rw [← c.range_incl]
    have h1 := abs_le.1 (h.mem_range_incl_iff x hxO).1
    rcases h1.1.lt_or_eq with h2 | h2
    · rcases h1.2.lt_or_eq with h3 | h3
      · refine ⟨1, 2, one_pow 2, ?_⟩
        filter_upwards [hO, (hfi 0).abs.eventually_lt_const (abs_lt.2 ⟨h2, h3⟩)] with y hy h4
        refine ⟨by linarith [(abs_lt.1 h4).1], fun h5 => ?_⟩
        exact absurd ((h.mem_range_incl_iff y hy).2.2 h5) h4.ne
      · refine ⟨-1, 1, by norm_num, ?_⟩
        filter_upwards [hO, (hfi 0).eventually_const_lt (h3 ▸ one_pos)] with y hy h4
        have h5 := h.mem_range_incl_iff y hy
        rw [abs_of_pos h4] at h5
        exact ⟨by linarith [h5.1], fun h6 => by linarith [h5.2.2 h6]⟩
    · refine ⟨1, 1, one_pow 2, ?_⟩
      filter_upwards [hO, (hfi 0).eventually_lt_const (h2 ▸ neg_one_lt_zero)] with y hy h4
      have h5 := h.mem_range_incl_iff y hy
      rw [abs_of_neg h4] at h5
      exact ⟨by linarith [h5.1], fun h6 => by linarith [h5.2.2 h6]⟩
  have hμx : ∀ᶠ y in 𝓝 x, μ (f y 0) ^ 2 * (f y 2 ^ 2 + f y 3 ^ 2) < 1 := by
    refine (((hμ.continuous.continuousAt.comp (hfi 0)).pow 2).mul
      (((hfi 2).pow 2).add ((hfi 3).pow 2))).eventually_lt_const ?_
    have h1 := sq_norm_radialSqueeze (μ (f (c.arc p.1) 0)) p.2
    rw [sq_norm_eq] at h1
    show μ (f (D p) 0) ^ 2 * (f (D p) 2 ^ 2 + f (D p) 3 ^ 2) < 1
    rw [h.apply p]
    show μ (f (c.arc p.1) 0) ^ 2 * ((radialSqueeze (μ (f (c.arc p.1) 0)) p.2).re ^ 2 +
      (radialSqueeze (μ (f (c.arc p.1) 0)) p.2).im ^ 2) < 1
    rw [h1, ← mul_div_assoc, div_lt_one (by positivity)]
    linarith
  obtain ⟨V, hVO, hV, hxV⟩ := mem_nhds_iff.1 (inter_mem hO hμx)
  have h1 : ∀ y ∈ V, ContMDiffAt (𝓡∂ (3 + 1)) (𝓡 (3 + 1)) ∞ (widen σ τ μ ∘ f) y := fun y hy =>
    (contDiffAt_widen hμ (hVO hy).2).contMDiffAt.comp y (h.contMDiffAt y (hVO hy).1)
  obtain ⟨φ, hφ, hxφ, hφf⟩ := exists_chart_eq_of_isCompact (f := widen σ τ μ ∘ f) (K := {x})
    isCompact_singleton (singleton_nonempty x)
    (by rw [nhdsSet_singleton]; exact eventually_of_mem (hV.mem_nhds hxV) h1)
    (by
      rintro _ rfl
      rw [mfderiv_comp _ ((contDiffAt_widen hμ (hVO hxV).2).contMDiffAt.mdifferentiableAt (by simp))
        ((h.contMDiffAt x hxO).mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
      exact (injective_fderiv_widen hσ hμ (hVO hxV).2).comp (h.injective_mfderiv x hxO))
    (injOn_singleton _ _) (by rw [nhdsSet_singleton]; exact hστ)
  refine ⟨φ.restr V, restr_mem_maximalAtlas _ hφ hV, ?_, fun y hy => ?_⟩ <;>
    rw [OpenPartialHomeomorph.restr_source, hV.interior_eq] at *
  · exact ⟨hxφ rfl, hxV⟩
  have hyO := hVO hy.2
  have hs : (√(1 - μ (f y 0) ^ 2 * (f y 2 ^ 2 + f y 3 ^ 2)))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.2 (sub_pos.2 hyO.2)).ne'
  have h2 : (φ.restr V y).1 = widen σ τ μ (f y) := hφf y hy.1
  rw [h2, h.mem_surface_iff y hyO.1, h.mem_image_iff hf hr₁ hr₀ hσ hyO.1 hyO.2,
    h.mem_image_iff hf hr₁ hr₀ hσ hyO.1 hyO.2]
  refine ⟨?_, and_congr_right fun _ => ?_, and_congr_right fun _ => ?_⟩
  · show _ ↔ (√_)⁻¹ * _ = 0 ∧ (√_)⁻¹ * _ = 0
    rw [mul_eq_zero_iff_left hs, mul_eq_zero_iff_left hs]
  · rw [mem_sphere_zero_iff_norm, ← sq_norm_eq ⟨_, _⟩,
      pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
  · constructor
    · rintro ⟨r, hr, h3⟩
      have h4 : r = widen σ τ μ (f y) 2 := congrArg Complex.re h3
      exact ⟨(congrArg Complex.im h3).symm, h4 ▸ hr.1, h4 ▸ hr.2⟩
    · rintro ⟨h3, h4⟩
      exact ⟨_, h4, Complex.ext rfl h3.symm⟩

end IsFramedTube

end AdditionalLemmas
