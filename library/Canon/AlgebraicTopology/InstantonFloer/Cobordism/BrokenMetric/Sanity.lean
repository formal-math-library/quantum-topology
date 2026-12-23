import Canon.AlgebraicTopology.InstantonFloer.Cobordism.BrokenMetric
import Canon.Lemmas.ComplementaryLemmas.InstantonFloer.KnottedSphere
import Canon.Lemmas.Manifold.ConeAnglePiMetric.Singular
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Tests for broken metrics

The example is the cylinder `ℝ × S³` with the surface `ℝ × K` over a knot `K`, cut along the slice
at the time `0`.  For an orbifold metric `a` of the 3-sphere with cone angle `π` along `K` the
metric `h(t) dt² + a` is broken there if `h(t) = 1 / t²` near `t = 0`.  For a smooth metric `a` it
is not, and neither is the product metric `dt² + a`, which is broken nowhere.

The perturbation on a neck depends continuously
on the distances to its sides, up to infinity, and away from the sides only the primary perturbation
is left.
-/

namespace ComplementaryLemmas

open Set Filter Topology Manifold InstantonFloer InstantonFloer.Cobordism InstantonFloer.CubeExample
open MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {H : Type}
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace H Y] [IsManifold I ∞ Y] [BoundarylessManifold I Y] [T2Space Y] {K K' : Set Y}
  (hK : IsClosed K) {k : ℕ} {a : ∀ y : Y, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}

/-- The condition that a metric on the cylinder over `Y`, off the surface `ℝ × K`, has two
cylindrical ends over `Y` with the metric `a` and is broken along the slice at the time `0` (for
`B = univ`) or nowhere (for `B = ∅`). -/
def IsBrokenAtZero (ha : IsConeAnglePiMetric k I K' a) (hK' : K' ⊆ K) (B : Set (Fin 1))
    (b : offCylinder hK → ℝ × F →L[ℝ] ℝ × F →L[ℝ] ℝ) : Prop :=
  IsBrokenMetric (𝓘(ℝ, ℝ).prod I) I I I (fun _ : Fin 1 => cylinderShift hK 0)
    (fun _ => sliceMetric hK ha hK') (sliceMetric hK ha hK') (sliceMetric hK ha hK')
    (cylinderShift hK (-1)) (cylinderShift hK 1) (Subtype.val : offCylinder hK → ℝ × Y) B
    fun x => (b x :)

omit [FiniteDimensional ℝ F] [IsManifold I ∞ Y] [BoundarylessManifold I Y] [T2Space Y] in
/-- The surface is the cylinder over `K`. -/
theorem compl_range_val :
    (range (Subtype.val : offCylinder hK → ℝ × Y))ᶜ = univ ×ˢ K := by
  rw [Subtype.range_coe]
  exact compl_compl _

/-- If `dt² + a` has cone angle `π` along `ℝ × K`, then `h(t) dt² + a` is broken along the slice at
the time `0` or nowhere, for suitable factors `h`. -/
theorem isBrokenAtZero_offForm [CompactSpace Y] (ha : IsConeAnglePiMetric k I K a)
    (hprod : IsConeAnglePiMetric 2 (𝓘(ℝ, ℝ).prod I) (univ ×ˢ K)
      fun x : ℝ × Y => (lineForm (fun _ => 1) a x :)) (B : Set (Fin 1)) {h : ℝ → ℝ}
    (hfar : ∀ t, 1 ≤ |t| → h t = 1) (hnear : 0 ∈ B → ∀ t, |t| < 1 / 2 → h t = (t ^ 2)⁻¹)
    (hs : ∀ t, (0 ∈ B → t ≠ 0) → ∃ f, ContDiff ℝ ∞ f ∧ (∀ t, 1 ≤ f t) ∧ f =ᶠ[𝓝 t] h) :
    IsBrokenAtZero hK ha subset_rfl B (offForm hK h a) := by
  refine ⟨(offCylinder hK).isOpenEmbedding', isLocalDiffeomorph_subtype_val _, fun p hp => ?_,
    fun _ _ => isLocalDiffeomorph_cylinderShift hK 0, fun _ _ => injective_cylinderShift hK 0,
    fun i _ j _ hij => (hij (Subsingleton.elim i j)).elim, ⟨1 / 2, by norm_num, ?_⟩,
    (injective_cylinderShift hK _).injOn, (injective_cylinderShift hK _).injOn,
    (isLocalDiffeomorph_cylinderShift (I := I) hK _).isOpenMap _ (isOpen_Iio.prod isOpen_univ),
    (isLocalDiffeomorph_cylinderShift (I := I) hK _).isOpenMap _ (isOpen_Ioi.prod isOpen_univ), ?_,
    fun t ht y v w => ?_, fun t ht y v w => ?_, fun T _ => exists_isCompact_cylinder hK B T⟩
  · obtain ⟨f, hf, hf1, hfe⟩ := hs p.1 fun hB h0 =>
      hp (mem_closure_zeroSlice hK B (dense_compl_of_isConeAnglePiMetric ha) h0 hB)
    refine ⟨fun x : ℝ × Y => (lineForm f a x :), ?_, ?_⟩
    · rw [compl_range_val hK]
      exact isConeAnglePiMetric_lineForm hprod hf hf1
    · filter_upwards [((continuous_fst.tendsto p).comp tendsto_comap).eventually hfe] with x hx v w
      exact congrArg (· * _ + _) hx.symm
  · intro i hi t y ht0 ht v w
    refine (offForm_cylinderShift hK 0 h a t y v w).trans ?_
    rw [add_zero, hnear (Subsingleton.elim i 0 ▸ hi) t ht, inv_mul_eq_div]
    rfl
  · rw [image_cylinderShift, image_cylinderShift]
    exact disjoint_left.2 fun x h1 h2 => by
      have h1' : x.1.1 - -1 ≤ 0 := h1
      have h2' : 0 ≤ x.1.1 - 1 := h2
      linarith
  · refine (offForm_cylinderShift hK (-1) h a t y v w).trans ?_
    rw [hfar _ (le_abs.2 (Or.inr (by linarith))), one_mul]
    rfl
  · refine (offForm_cylinderShift hK 1 h a t y v w).trans ?_
    rw [hfar _ (le_abs.2 (Or.inl (by linarith))), one_mul]
    rfl

/-- **The example.**  On `ℝ × S³` with the surface `ℝ × K` over a knot `K` the metric `h(t) dt² + a`
with `h(t) = 1 / t²` near `t = 0` is broken along the slice at the time `0`. -/
theorem isBrokenMetric_sphere (j : ZMod 3) :
    IsBrokenMetric (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) (𝓡 3) (𝓡 3)
      (fun _ : Fin 1 => cylinderShift (isClosed_exampleKnot j) 0) (fun _ => knotMetric j)
      (knotMetric j) (knotMetric j) (cylinderShift (isClosed_exampleKnot j) (-1))
      (cylinderShift (isClosed_exampleKnot j) 1)
      (Subtype.val : offCylinder (isClosed_exampleKnot j) → ℝ × S₃) univ
      fun x => (offForm (isClosed_exampleKnot j) breakFactor (sphereVertexForm j) x :) :=
  isBrokenAtZero_offForm _ _ (isConeAnglePiMetric_lineForm_sphere j) _
    (fun _ => breakFactor_of_one_le) (fun _ _ => breakFactor_of_abs_lt)
    fun _ h => exists_eventuallyEq_breakFactor (h trivial)

/-- The product metric `dt² + a` has cylindrical ends and is broken nowhere. -/
theorem isBrokenAtZero_product_empty (j : ZMod 3) :
    IsBrokenAtZero (isClosed_exampleKnot j) (isConeAnglePiMetric_sphereVertexForm j) subset_rfl ∅
      (offForm (isClosed_exampleKnot j) (fun _ => 1) (sphereVertexForm j)) :=
  isBrokenAtZero_offForm _ _ (isConeAnglePiMetric_lineForm_sphere j) _ (fun _ _ => rfl)
    (fun h => h.elim) fun _ _ => ⟨fun _ => 1, contDiff_const, fun _ => le_rfl, EventuallyEq.rfl⟩

/-- The product metric `dt² + a` is not broken along the slice at the time `0`. -/
theorem not_isBrokenAtZero_product (ha : IsConeAnglePiMetric k I K' a) (hK' : K' ⊆ K)
    (hne : (Kᶜ).Nonempty) : ¬ IsBrokenAtZero hK ha hK' univ (offForm hK (fun _ => 1) a) := by
  intro h
  obtain ⟨y, hy⟩ := hne
  obtain ⟨ε, hε, h⟩ := h.collar
  have ht : 0 < min (ε / 2) (1 / 2) := by positivity
  have h2 := (offForm_cylinderShift hK 0 (fun _ => 1) a _ ⟨y, hy⟩ (1, 0) (1, 0)).symm.trans
    (h 0 trivial (min (ε / 2) (1 / 2)) ⟨y, hy⟩ ht.ne' (by
      rw [abs_of_pos ht]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)) (1, 0) (1, 0))
  have h3 := add_right_cancel h2
  rw [eq_div_iff (by positivity)] at h3
  nlinarith [min_le_right (ε / 2) (1 / 2)]

/-- **Smooth metrics are not broken metrics**, if there is a surface: the cone angle along the
surface must be `π`. -/
theorem not_isBrokenAtZero_smooth (ha : IsConeAnglePiMetric k I ∅ a) (hne : K.Nonempty) :
    ¬ IsBrokenAtZero hK ha (empty_subset K) univ (offForm hK breakFactor a) := by
  intro h
  obtain ⟨y, hy⟩ := hne
  obtain ⟨g, hg, he⟩ := h.isConeAnglePiMetric (1, y) fun hm =>
    one_ne_zero (of_mem_closure_zeroSlice hK univ hm).1
  rw [compl_range_val hK] at hg
  obtain ⟨f, hf, hf1, hfe⟩ := exists_eventuallyEq_breakFactor one_ne_zero
  classical
  have hg' := isConeAnglePiMetric_congr (g' := fun x : ℝ × Y =>
    (if x ∈ (univ : Set ℝ) ×ˢ K then lineForm f a x else g x :)) hg fun x hx => if_neg hx
  have hm := hg'.mem_closure_of_eventuallyEq (isConeAnglePiMetric_empty_lineForm 2 ha hf fun t =>
    one_pos.trans_le (hf1 t)) (p := ((1 : ℝ), y)) ⟨trivial, hy⟩ ?_
  · rwa [closure_empty] at hm
  filter_upwards [(continuous_fst.tendsto ((1 : ℝ), y)).eventually hfe,
    eventually_comap.1 he] with x hx hx'
  by_cases hxK : x ∈ (univ : Set ℝ) ×ˢ K
  · exact if_pos hxK
  refine (if_neg hxK).trans (ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_)
  have hs := ((isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, ℝ).prod I) (n := ∞)
    (offCylinder hK)).mfderivToContinuousLinearEquiv (by simp) ⟨x, hxK⟩).surjective
  obtain ⟨v, rfl⟩ := hs v
  obtain ⟨w, rfl⟩ := hs w
  exact (hx' ⟨x, hxK⟩ rfl v w).symm.trans (congrArg (· * _ + _) hx.symm)

/-- **The round metric of the 3-sphere** gives no broken metric on `ℝ × S³` with the surface
`ℝ × K` over a knot `K`. -/
theorem not_isBrokenMetric_round (j : ZMod 3) :
    ¬ IsBrokenMetric (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) (𝓡 3) (𝓡 3)
      (fun _ : Fin 1 => cylinderShift (isClosed_exampleKnot j) 0) (fun _ => roundMetric j)
      (roundMetric j) (roundMetric j) (cylinderShift (isClosed_exampleKnot j) (-1))
      (cylinderShift (isClosed_exampleKnot j) 1)
      (Subtype.val : offCylinder (isClosed_exampleKnot j) → ℝ × S₃) univ
      fun x => (offForm (isClosed_exampleKnot j) breakFactor roundForm x :) :=
  not_isBrokenAtZero_smooth _ (isConeAnglePiMetric_roundForm 1) (nonempty_exampleKnot j)

/-- The cylinder over `Y` without the far parts of the surface `ℝ × K`. -/
def partialCylinder : TopologicalSpace.Opens (ℝ × Y) :=
  ⟨({t | 2 ≤ |t|} ×ˢ K)ᶜ, ((isClosed_le continuous_const continuous_abs).prod hK).isOpen_compl⟩

/-- **Broken metrics are complete**: if the far parts of the surface are missing, then no metric is
a metric with cylindrical ends over `Y`. -/
theorem not_isBrokenMetric_partialCylinder (ha : IsConeAnglePiMetric k I K a) (hne : K.Nonempty)
    (B : Set (Fin 1)) (b : offCylinder hK → ℝ × F →L[ℝ] ℝ × F →L[ℝ] ℝ) :
    ¬ IsBrokenMetric (𝓘(ℝ, ℝ).prod I) I I I (fun _ : Fin 1 => cylinderShift hK 0)
      (fun _ => sliceMetric hK ha subset_rfl) (sliceMetric hK ha subset_rfl)
      (sliceMetric hK ha subset_rfl) (cylinderShift hK (-1)) (cylinderShift hK 1)
      (fun x : offCylinder hK => (⟨x.1, fun h => x.2 ⟨trivial, h.2⟩⟩ : partialCylinder hK)) B
      fun x => (b x :) := by
  intro h
  obtain ⟨y, hy⟩ := hne
  obtain ⟨C, hC, -, hCs⟩ := h.compact 2 zero_le_two
  have h1 : {5 / 2} ×ˢ Kᶜ ⊆ Subtype.val '' C := fun x hx => by
    refine ⟨_, hCs ⟨⟨x, fun h => hx.2 h.2⟩, ?_, rfl⟩, rfl⟩
    have hx1 : x.1 = 5 / 2 := hx.1
    have he : Real.exp (-2) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    rintro ((hm | hm) | hm)
    · rw [image_cylinderShift] at hm
      have hm' : x.1 - -1 < -2 := hm
      linarith
    · rw [image_cylinderShift] at hm
      have hm' : 2 < x.1 - 1 := hm
      linarith
    · obtain ⟨i, -, hm⟩ := mem_iUnion₂.1 hm
      rw [image_cylinderShift] at hm
      have hm' : |x.1 - 0| < Real.exp (-2) := hm
      linarith [le_abs_self (x.1 - 0)]
  have h2 : ((5 / 2 : ℝ), y) ∈ Subtype.val '' C := by
    refine (hC.image continuous_subtype_val).isClosed.closure_subset (closure_mono h1 ?_)
    rw [closure_prod_eq, closure_singleton, (dense_compl_of_isConeAnglePiMetric ha).closure_eq]
    exact ⟨rfl, trivial⟩
  obtain ⟨x, -, hx⟩ := h2
  exact x.2 (by rw [hx]; exact ⟨by norm_num [abs_of_pos], hy⟩)

/-! ### The perturbations on the necks -/

section NeckTerm

variable {U : Type} [AddCommGroup U] [Module ℝ U] (c : EndCutoffs)

/-- On the outgoing end `r < 0` of a broken metric the perturbation is the one of equation (17). -/
theorem neckTerm_outgoing {t : ℝ} (ht : 0 ≤ t) (V Vm Vp : ℝ → U) :
    neckTerm c (ENNReal.ofReal t) ⊤ (V t) (Vm t) (Vp t) = c.endTerm 1 V Vm t := by
  simp [neckTerm, EndCutoffs.endTerm, ENNReal.toReal_ofReal ht]

/-- On the incoming end `0 < r` of a broken metric the perturbation is the one of equation (17). -/
theorem neckTerm_incoming {t : ℝ} (ht : t ≤ 0) (V Vm Vp : ℝ → U) :
    neckTerm c ⊤ (ENNReal.ofReal (-t)) (V t) (Vm t) (Vp t) = c.endTerm (-1) V Vp t := by
  simp [neckTerm, EndCutoffs.endTerm, ENNReal.toReal_ofReal (neg_nonneg.2 ht)]

/-- Away from the sides of a neck only the primary perturbation is left. -/
theorem neckTerm_middle {l l' : ℝ≥0∞} (hl : 1 < l) (hl' : 1 < l') (V Vm Vp : U) :
    neckTerm c l l' V Vm Vp = V := by
  have hφ : ∀ x : ℝ≥0∞, 1 < x → (if x = ⊤ then (1 : ℝ) else c.φ x.toReal) = 1 := fun x hx => by
    split_ifs with h
    · rfl
    · exact c.φ_eq_one _ (by simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top h).2 hx |>.le)
  have hψ : ∀ x : ℝ≥0∞, 1 < x → (if x = ⊤ then (0 : ℝ) else c.ψ x.toReal) = 0 := fun x hx => by
    split_ifs with h
    · rfl
    · by_contra h0
      exact not_lt.2 (c.support_ψ h0).2
        (by simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top h).2 hx)
  simp only [neckTerm, hφ l hl, hφ l' hl', hψ l hl, hψ l' hl']
  simp

/-- A cutoff that is constant from `1` on is continuous up to infinity. -/
theorem continuous_cutoff {f : ℝ → ℝ} (hf : Continuous f) {a : ℝ} (ha : ∀ t, 1 < t → f t = a) :
    Continuous fun x : ℝ≥0∞ => if x = ⊤ then a else f x.toReal := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases eq_or_ne x ⊤ with rfl | hx
  · refine (continuousAt_const (y := a)).congr ?_
    filter_upwards [lt_mem_nhds ENNReal.one_lt_top] with y hy
    split_ifs with h
    · rfl
    · exact (ha _ (by simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top h).2 hy)).symm
  · refine (hf.continuousAt.comp (ENNReal.tendsto_toReal hx)).congr ?_
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    rw [if_neg hy]
    rfl

/-- The perturbation on a neck depends continuously on the distances to its sides, up to infinity. -/
theorem continuous_neckTerm [TopologicalSpace U] [ContinuousAdd U] [ContinuousSMul ℝ U]
    (V Vm Vp : U) : Continuous fun l : ℝ≥0∞ × ℝ≥0∞ => neckTerm c l.1 l.2 V Vm Vp := by
  have hφ := continuous_cutoff c.contDiff_φ.continuous fun t ht => c.φ_eq_one t ht.le
  have hψ := continuous_cutoff c.contDiff_ψ.continuous (a := 0) fun t ht => by
    by_contra h0
    exact not_lt.2 (c.support_ψ h0).2 ht
  exact ((((hφ.comp continuous_fst).mul (hφ.comp continuous_snd)).smul continuous_const).add
    ((hψ.comp continuous_fst).smul continuous_const)).add ((hψ.comp continuous_snd).smul
      continuous_const)

end NeckTerm

/-! ### The unsmoothed factor of a neck -/

/-- The unsmoothed factor of a neck is at least `1` in the collar. -/
theorem one_le_neckModel (s : ℝ≥0∞) {r : ℝ} (h : s ≠ ⊤ ∨ r ≠ 0) (hr : |r| ≤ 1) :
    1 ≤ neckModel s r := by
  have h1 : r ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg r]
  unfold neckModel
  split_ifs with hs
  · have h0 : 0 < r ^ 2 := by
      have := h.resolve_left (fun h => h hs)
      positivity
    rwa [one_div, one_le_inv₀ h0]
  · rw [one_le_div (by positivity)]
    nlinarith [sq_nonneg s.toReal]

/-! ### The length of the necks

The statements are about plain functions instead of `NeckFactor`, with the properties that they
need as hypotheses.  In particular `exampleFactor` is only a function here, not an example of a
`NeckFactor`. -/

/-- The length of a part of a neck with the metric `f(r) dr² + a`. -/
noncomputable def factorLength (f : ℝ → ℝ) (a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ r in Icc a b, ENNReal.ofReal √(f r)

/-- A part of the neck is at least as long as a smaller one. -/
theorem factorLength_mono (f : ℝ → ℝ) {a b a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) :
    factorLength f a' b' ≤ factorLength f a b :=
  lintegral_mono_set (Icc_subset_Icc ha hb)

/-- The length of a part of the neck off the cut tends to its length in the broken metric. -/
theorem tendsto_length_off {f : ℝ≥0 → ℝ → ℝ} {g : ℝ → ℝ} (hf : ∀ s, Continuous (f s))
    (hg : ContinuousOn g {0}ᶜ) (hfg : TendstoLocallyUniformlyOn f g atTop {0}ᶜ) {a b : ℝ}
    (h : (0 : ℝ) ∉ Icc a b) :
    Tendsto (fun s : ℝ≥0 => factorLength (f s) a b) atTop (𝓝 (factorLength g a b)) := by
  have hsub : Icc a b ⊆ {0}ᶜ := fun r hr h0 => h (h0 ▸ hr)
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).1
    (hfg.mono hsub)
  have hc : ContinuousOn g (Icc a b) := hg.mono hsub
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hc
  have hC' : ∀ r ∈ Icc a b, g r ≤ C := fun r hr => hC (mem_image_of_mem _ hr)
  refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => ENNReal.ofReal √(C + 1))
    (Eventually.of_forall fun s => ?_) ?_ ?_ ?_
  · exact (hf s).sqrt.measurable.ennreal_ofReal
  · filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu 1 one_pos] with s hs
    refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun r hr => ?_)
    refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
    have h1 := hs r hr
    rw [Real.dist_eq] at h1
    linarith [neg_abs_le (g r - f s r), hC' r hr]
  · simp [Real.volume_Icc, ENNReal.mul_eq_top]
  · refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun r hr => ?_)
    exact ENNReal.tendsto_ofReal ((hu.tendsto_at hr).sqrt)

/-- In the broken metric the cut is infinitely far away. -/
theorem tendsto_length_cut {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hF : ∀ r, |r| ≤ δ → f r = neckModel ⊤ r) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun r => factorLength f (-b) (-r)) (𝓝[>] 0) (𝓝 ⊤) ∧
      Tendsto (fun r => factorLength f r b) (𝓝[>] 0) (𝓝 ⊤) := by
  set c := min δ b
  have hc : 0 < c := lt_min hδ hb
  have hlog : Tendsto (fun r => ENNReal.ofReal (Real.log c - Real.log r)) (𝓝[>] 0) (𝓝 ⊤) :=
    ENNReal.tendsto_ofReal_atTop.comp (tendsto_atTop_add_const_left _ _
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero))
  have hI : ∀ r ∈ Ioo 0 c, ∫⁻ x in Icc r c, ENNReal.ofReal x⁻¹ =
      ENNReal.ofReal (Real.log c - Real.log r) := fun r hr => by
    have hi : IntegrableOn (fun x : ℝ => x⁻¹) (Icc r c) :=
      (continuousOn_inv₀.mono fun x hx => (hr.1.trans_le hx.1).ne').integrableOn_Icc
    rw [← ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_iff' measurableSet_Icc).2
      (Eventually.of_forall fun x hx => (inv_pos.2 (hr.1.trans_le hx.1)).le)),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr.2.le,
      integral_inv_of_pos hr.1 hc, Real.log_div hc.ne' hr.1.ne']
  have hf : ∀ x, x ≠ 0 → |x| ≤ c → √(f x) = |x|⁻¹ := fun x hx hxc => by
    rw [hF _ (hxc.trans (min_le_left _ _)), neckModel, if_pos rfl, one_div, Real.sqrt_inv,
      Real.sqrt_sq_eq_abs]
  refine ⟨tendsto_nhds_top_mono hlog ?_, tendsto_nhds_top_mono hlog ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hc] with r hr
    rw [← hI r hr]
    refine le_trans ?_ (factorLength_mono f (neg_le_neg (min_le_right δ b)) le_rfl)
    rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding, neg_preimage, neg_Icc]
    refine (setLIntegral_congr_fun measurableSet_Icc fun x hx => ?_).le
    have hx0 : x < 0 := hx.2.trans_lt (neg_neg_of_pos hr.1)
    rw [hf x hx0.ne (by rw [abs_of_neg hx0]; exact neg_le.1 hx.1), abs_of_neg hx0]
  · filter_upwards [Ioo_mem_nhdsGT hc] with r hr
    rw [← hI r hr]
    refine le_trans ?_ (factorLength_mono f le_rfl (min_le_right δ b))
    refine (setLIntegral_congr_fun measurableSet_Icc fun x hx => ?_).le
    have hx0 : 0 < x := hr.1.trans_le hx.1
    rw [hf x hx0.ne' (by rw [abs_of_pos hx0]; exact hx.2), abs_of_pos hx0]

/-- A part of the neck that crosses the cut is infinitely long in the broken metric. -/
theorem length_top_of_cross {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hF : ∀ r, |r| ≤ δ → f r = neckModel ⊤ r) {a b : ℝ} (ha : a ≤ 0) (hb : 0 < b) :
    factorLength f a b = ⊤ :=
  top_le_iff.1 (le_of_tendsto (tendsto_length_cut hδ hF hb).2 (by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact factorLength_mono f (ha.trans (le_of_lt hr)) le_rfl))

/-- A factor for the stretching of a neck, which is `breakFactor` at `s = ∞`. -/
noncomputable def exampleFactor (s : ℝ≥0∞) (r : ℝ) : ℝ :=
  1 + Real.smoothTransition (3 - 4 * r ^ 2) * (neckModel s r - 1)

/-- Off the cut the factor of the broken metric is continuous. -/
theorem continuousOn_factor_top : ContinuousOn (exampleFactor ⊤) {0}ᶜ := by
  have hχ : ContDiff ℝ ∞ fun r : ℝ => Real.smoothTransition (3 - 4 * r ^ 2) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have h : ContDiffOn ℝ ∞ (fun r : ℝ => 1 + Real.smoothTransition (3 - 4 * r ^ 2) *
      (1 / r ^ 2 - 1)) {0}ᶜ :=
    contDiffOn_const.add (hχ.contDiffOn.mul ((contDiffOn_const.div (by fun_prop)
      fun r hr => pow_ne_zero 2 hr).sub contDiffOn_const))
  exact h.continuousOn.congr fun r _ => by simp [exampleFactor, neckModel]

/-- The factor of the example is at least `1`. -/
theorem one_le_exampleFactor {s : ℝ≥0∞} (hs : s ≠ ⊤) (r : ℝ) : 1 ≤ exampleFactor s r := by
  unfold exampleFactor
  rcases le_total |r| 1 with hr | hr
  · exact le_add_of_nonneg_right (mul_nonneg (Real.smoothTransition.nonneg _)
      (sub_nonneg.2 (one_le_neckModel s (Or.inl hs) hr)))
  · have h1 : 1 ≤ r ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg r]
    have h0 : Real.smoothTransition (3 - 4 * r ^ 2) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    exact le_of_eq (by rw [h0, zero_mul, add_zero])

/-- At `s = ∞` the factor of the example is `breakFactor`. -/
theorem exampleFactor_top : exampleFactor ⊤ = breakFactor := funext fun r => by
  simp [exampleFactor, neckModel, breakFactor]

/-! ### Metrics that are broken nowhere -/

section BrokenNowhere

variable {E H W E₁ H₁ Y₁ E₀ H₀ Y₀ Ec Hc Ec' Hc' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace W] [ChartedSpace H W] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁] [TopologicalSpace Y₁]
  [ChartedSpace H₁ Y₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [TopologicalSpace H₀] [TopologicalSpace Y₀] [ChartedSpace H₀ Y₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  [NormedAddCommGroup Ec] [NormedSpace ℝ Ec] [TopologicalSpace Hc] {Ic : ModelWithCorners ℝ Ec Hc}
  [NormedAddCommGroup Ec'] [NormedSpace ℝ Ec'] [TopologicalSpace Hc']
  {Ic' : ModelWithCorners ℝ Ec' Hc'}
  [IsManifold I ∞ W] [IsManifold I₁ ∞ Y₁] [IsManifold I₀ ∞ Y₀]
  {g₁ : Bundle.ContMDiffRiemannianMetric I₁ ∞ E₁ (fun y : Y₁ => TangentSpace I₁ y)}
  {g₀ : Bundle.ContMDiffRiemannianMetric I₀ ∞ E₀ (fun y : Y₀ => TangentSpace I₀ y)}
  {j₁ : ℝ × Y₁ → W} {j₀ : ℝ × Y₀ → W} {Wc : Type} [TopologicalSpace Wc] {ι : W → Wc}
  [ChartedSpace H Wc] [IsManifold I ∞ Wc] [BoundarylessManifold I Wc] [T2Space Wc]
  {b : ∀ x : W, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}

omit [IsManifold I ∞ W] in
/-- If a metric is broken nowhere, then it does not matter along which cut. -/
theorem isBrokenMetric_empty {N N' : ℕ} {Yc : Fin N → Type} [∀ i, TopologicalSpace (Yc i)]
    [∀ i, ChartedSpace Hc (Yc i)] [∀ i, IsManifold Ic ∞ (Yc i)] {σ : ∀ i, ℝ × Yc i → W}
    {gc : ∀ i, Bundle.ContMDiffRiemannianMetric Ic ∞ Ec (fun y : Yc i => TangentSpace Ic y)}
    {Yc' : Fin N' → Type} [∀ i, TopologicalSpace (Yc' i)]
    [∀ i, ChartedSpace Hc' (Yc' i)] [∀ i, IsManifold Ic' ∞ (Yc' i)] {σ' : ∀ i, ℝ × Yc' i → W}
    {gc' : ∀ i, Bundle.ContMDiffRiemannianMetric Ic' ∞ Ec' (fun y : Yc' i => TangentSpace Ic' y)}
    (h : IsBrokenMetric I I₁ I₀ Ic σ gc g₁ g₀ j₁ j₀ ι ∅ b) :
    IsBrokenMetric I I₁ I₀ Ic' σ' gc' g₁ g₀ j₁ j₀ ι ∅ b where
  isOpenEmbedding := h.isOpenEmbedding
  isLocalDiffeomorph := h.isLocalDiffeomorph
  isConeAnglePiMetric p _ := h.isConeAnglePiMetric p (by simp [cutSet])
  isLocalDiffeomorph_collar _ hi := hi.elim
  injective_collar _ hi := hi.elim
  disjoint_collar _ hi := hi.elim
  collar := ⟨1, one_pos, fun _ hi => hi.elim⟩
  injOn₁ := h.injOn₁
  injOn₀ := h.injOn₀
  isOpen₁ := h.isOpen₁
  isOpen₀ := h.isOpen₀
  disjoint := h.disjoint
  end₁ := h.end₁
  end₀ := h.end₀
  compact T hT := by
    obtain ⟨C, hC, -, hs⟩ := h.compact T hT
    exact ⟨C, hC, by simp [cutSet], by simpa using hs⟩

end BrokenNowhere

/-- The product metric of the cylinder over the 3-sphere, off the surface `ℝ × K`. -/
noncomputable def productMetric (j : ZMod 3) :
    Bundle.ContMDiffRiemannianMetric (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (ℝ × E₃)
      (fun x : offCylinder (isClosed_exampleKnot j) => TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) x) :=
  sliceMetric (isClosed_univ.prod (isClosed_exampleKnot j)) (isConeAnglePiMetric_lineForm_sphere j)
    subset_rfl

end ComplementaryLemmas
