/-
The space of admissible structures and its families in given directions of perturbation.
-/
import Canon.BorderedFloer.HolomorphicCurves
import Canon.Lemmas.BorderedFloer.CurveArea
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Taming
import Canon.Lemmas.FloerAnalysis.TR.Perturbation
import Canon.Lemmas.FloerAnalysis.TR.GenericRegular

/-!
# Admissible structures as parameters

The admissible structures split over `V` are an open part of the smooth paths of endomorphisms
with square `-1` that are `i` over `V`, so they form a Baire space.  A direction of perturbation is
a smooth path of endomorphisms vanishing over `V`; finitely many of them give, through every
admissible structure, a family of conjugates whose derivative is the commutator.  Hence a property
implied by the regularity of all solutions in countably many compact pieces holds on a dense
`G_δ` set of the structures split over `V`.

## Main definitions

* `BorderedFloer.Strips.DirectionOf`: the directions of perturbation.
* `BorderedFloer.Strips.directionFamily`: the family through a structure in given directions.

## Main results

* `BorderedFloer.Strips.baireSpace_structuresSplitOver`: the Baire property.
* `BorderedFloer.Strips.directionFamily_spec`: the family and its derivative.
* `BorderedFloer.Strips.exists_isGδ_dense_regular_structures`: genericity from pieces.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Complex HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips

/-- A complex structure of the plane induces the orientation as soon as it turns `1` upwards. -/
theorem forall_im_pos_iff {L : ℂ →L[ℝ] ℂ} (hL : ∀ v, L (L v) = -v) :
    (∀ v : ℂ, v ≠ 0 → 0 < (conj v * L v).im) ↔ 0 < (L 1).im := by
  refine ⟨fun h => by simpa using h 1 one_ne_zero, fun hb v hv => ?_⟩
  set a := (L 1).re
  set b := (L 1).im
  have hI : L I = ((-(1 + a ^ 2) / b : ℝ) : ℂ) + ((-a : ℝ) : ℂ) * I := by
    have h1 := hL 1
    rw [show L (1 : ℂ) = a • (1 : ℂ) + b • I from by
      simp [Complex.real_smul, a, b, Complex.re_add_im]] at h1
    rw [map_add, map_smul, map_smul, show L (1 : ℂ) = (a : ℂ) + (b : ℂ) * I from
      (Complex.re_add_im _).symm] at h1
    have h2 : (b : ℂ) * L I = -1 - (a : ℂ) * ((a : ℂ) + (b : ℂ) * I) := by
      simp only [Complex.real_smul] at h1
      linear_combination h1
    have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    refine mul_left_cancel₀ hb0 (h2.trans ?_)
    push_cast
    field_simp
    ring
  have hLv : L v = v.re • L 1 + v.im • L I := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp [Complex.real_smul, Complex.re_add_im]
  have hval : (conj v * L v).im * b = (v.re * b - v.im * a) ^ 2 + v.im ^ 2 := by
    rw [hLv, hI]
    simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re,
      Complex.add_im, Complex.smul_re, Complex.smul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, smul_eq_mul]
    change (v.re * (v.re * b + v.im * (0 + ((-a) * 1 + 0 * 0))) +
      -v.im * (v.re * a + v.im * (-(1 + a ^ 2) / b + ((-a) * 0 - 0 * 1)))) * b = _
    field_simp
    ring
  have hpos : 0 < (conj v * L v).im * b := by
    rw [hval]
    by_cases him : v.im = 0
    · have hre : v.re ≠ 0 := fun h => hv (Complex.ext h him)
      have : v.re * b ≠ 0 := mul_ne_zero hre hb.ne'
      simp only [him, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero]
      positivity
    · positivity
  exact (pos_iff_pos_of_mul_pos hpos).2 hb

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {V : Set H.Surface}

/-- In a chart positivity of a structure at a point is positivity of its coefficient on `1`. -/
theorem positive_iff_coefficients {J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {x₀ a : H.Surface}
    {s : ℝ} (ha : a ∈ (chartAt ℂ x₀).source) (hJ : ∀ v : ℂ, J s a (J s a v) = -v) :
    (∀ v : ℂ, v ≠ 0 → let w : ℂ := J s a v; 0 < (conj v * w).im) ↔
      0 < (coefficients J x₀ (s, extChartAt 𝓘(ℝ, ℂ) x₀ a) 1).im := by
  obtain ⟨τ, hτ, hD⟩ := CurveArea.exists_mfderiv_chart_eq_mul ha
  set φ := extChartAt 𝓘(ℝ, ℂ) x₀
  have has : a ∈ φ.source := by rwa [extChartAt_source]
  have hφ : ⇑φ = ⇑(chartAt ℂ x₀) := by simp [φ]
  set M : ℂ →L[ℝ] ℂ := J s a
  have hcoef : ∀ v, coefficients J x₀ (s, φ a) (τ * v) = τ * M v := fun v => by
    have h1 := mfderiv_extChartAt_symm_comp (x₀ := x₀) (x := a) ha
    show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (φ.symm (φ a)) (J s (φ.symm (φ a))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (φ a) (τ * v))) = τ * M v
    have key : ∀ b : H.Surface, b = a → ∀ w : ℂ, w = v →
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ b (J s b w) : ℂ) = τ * M v := by
      rintro b rfl w rfl
      rw [hφ]
      exact hD _
    refine key _ (φ.left_inv has) _ ?_
    rw [← hD v, ← hφ]
    exact DFunLike.congr_fun h1 v
  have hsq : ∀ v, coefficients J x₀ (s, φ a) (coefficients J x₀ (s, φ a) v) = -v := fun v => by
    obtain ⟨w, rfl⟩ : ∃ w, v = τ * w := ⟨τ⁻¹ * v, by field_simp⟩
    rw [hcoef, hcoef, show M (M w) = -w from hJ w, mul_neg]
  rw [← forall_im_pos_iff hsq]
  refine ⟨fun h v hv => ?_, fun h v hv => ?_⟩
  · obtain ⟨w, rfl⟩ : ∃ w, v = τ * w := ⟨τ⁻¹ * v, by field_simp⟩
    rw [hcoef, map_mul, show conj τ * conj w * (τ * M w) = (normSq τ : ℂ) * (conj w * M w) from by
      rw [Complex.normSq_eq_conj_mul_self]; ring, Complex.im_ofReal_mul]
    exact mul_pos (Complex.normSq_pos.2 hτ) (h w fun h0 => hv (by rw [h0, mul_zero]))
  · have h' := h (τ * v) (mul_ne_zero hτ hv)
    rw [hcoef, map_mul, show conj τ * conj v * (τ * M v) = (normSq τ : ℂ) * (conj v * M v) from by
      rw [Complex.normSq_eq_conj_mul_self]; ring, Complex.im_ofReal_mul] at h'
    exact (pos_iff_pos_of_mul_pos h').1 (Complex.normSq_pos.2 hτ)

variable (H V) in
/-- The admitted values of a structure at a point: square `-1`, and `i` on `V`. -/
def structureValues : ℝ → H.Surface → Set (ℂ →L[ℝ] ℂ) :=
  fun _ a => {L | ∀ v, L (L v) = -v ∧ (a ∈ V → L v = I * v)}

/-- The admitted values form closed sets. -/
theorem isClosed_structureValues (s : ℝ) (a : H.Surface) :
    IsClosed (structureValues H V s a) := by
  have hev : ∀ v : ℂ, Continuous fun L : ℂ →L[ℝ] ℂ => L v :=
    fun v => (ContinuousLinearMap.apply ℝ ℂ v).continuous
  have h : structureValues H V s a =
      ⋂ v : ℂ, {L | L (L v) = -v} ∩ {L | a ∈ V → L v = I * v} := by
    ext L
    simp [structureValues, forall_and]
  rw [h]
  refine isClosed_iInter fun v => (isClosed_eq (continuous_id.clm_apply (hev v))
    continuous_const).inter ?_
  by_cases ha : a ∈ V
  · simpa [ha] using isClosed_eq (hev v) (continuous_const (y := I * v))
  · simp [ha]

/-- The admissible structures are the smooth paths with admitted values that induce the
orientation. -/
theorem mem_structuresSplitOver_iff {J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} :
    J ∈ H.structuresSplitOver V ↔ J ∈ PathSpace.smoothPaths ℂ (structureValues H V) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ (a : H.Surface) (v : ℂ), v ≠ 0 →
        let w : ℂ := J s a v
        0 < (conj v * w).im := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨h1, h2⟩ := isAlmostComplexPath_iff_contDiffOn_coefficients.1 h.1
    exact ⟨⟨h2, fun s hs a v => ⟨h1 s hs a v, fun ha => (h.2 s hs).2 a ha v⟩⟩,
      fun s hs => (h.2 s hs).1⟩
  · exact ⟨isAlmostComplexPath_iff_contDiffOn_coefficients.2
      ⟨fun s hs a v => (h.1.2 s hs a v).1, h.1.1⟩,
      fun s hs => ⟨h.2 s hs, fun a ha v => (h.1.2 s hs a v).2 ha⟩⟩

/-- Near an admissible structure the paths with admitted values are admissible. -/
theorem eventually_mem_structuresSplitOver {J₀ : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface}
    (hJ₀ : J₀ ∈ H.structuresSplitOver V) :
    Filter.Eventually (fun J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface => J ∈ H.structuresSplitOver V)
      (𝓝[PathSpace.smoothPaths ℂ (structureValues H V)] J₀) := by
  obtain ⟨hQ, hpos⟩ := mem_structuresSplitOver_iff.1 hJ₀
  choose r hr hball using fun c : H.Surface => Metric.nhds_basis_closedBall.mem_iff.1
    ((isOpen_extChartAt_target (I := 𝓘(ℝ, ℂ)) c).mem_nhds (mem_extChartAt_target c))
  have hcover : ∀ c : H.Surface, (extChartAt 𝓘(ℝ, ℂ) c).source ∩
      extChartAt 𝓘(ℝ, ℂ) c ⁻¹' Metric.ball (extChartAt 𝓘(ℝ, ℂ) c c) (r c) ∈ 𝓝 c := fun c =>
    inter_mem (extChartAt_source_mem_nhds c) ((continuousAt_extChartAt c).preimage_mem_nhds
      (Metric.ball_mem_nhds _ (hr c)))
  obtain ⟨T, -, hT⟩ := isCompact_univ.elim_nhds_subcover _ fun c _ => hcover c
  have hmain : ∀ c ∈ T, Filter.Eventually (fun J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface =>
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (extChartAt 𝓘(ℝ, ℂ) c c) (r c),
        0 < (coefficients J c z 1).im)
      (𝓝[PathSpace.smoothPaths ℂ (structureValues H V)] J₀) := by
    intro c _
    set K := Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (extChartAt 𝓘(ℝ, ℂ) c c) (r c)
    have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
    have hKs : K ⊆ PathSpace.chartDomain ℂ c := prod_mono Subset.rfl (hball c)
    have hcont : ContinuousOn (fun z => (coefficients J₀ c z 1).im) K :=
      Complex.continuous_im.comp_continuousOn
        (((hQ.1 c).continuousOn.mono hKs).clm_apply continuousOn_const)
    have hp : ∀ z ∈ K, 0 < (coefficients J₀ c z 1).im := fun z hz => by
      have hz2 := (hKs hz).2
      have has := (extChartAt 𝓘(ℝ, ℂ) c).map_target hz2
      rw [extChartAt_source] at has
      have := (positive_iff_coefficients (J := J₀) has fun v => (hQ.2 z.1 hz.1 _ v).1).1
        (hpos z.1 hz.1 _)
      rwa [(extChartAt 𝓘(ℝ, ℂ) c).right_inv hz2] at this
    have hne : K.Nonempty := ⟨(0, _), by simp, Metric.mem_closedBall_self (hr c).le⟩
    obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hne hcont
    have hu := PathSpace.tendsto_nhds_iff.1
      (tendsto_id (x := 𝓝[PathSpace.smoothPaths ℂ (structureValues H V)] J₀) |>.mono_right
        nhdsWithin_le_nhds) c 0 K hK hKs
    have hu' : TendstoUniformlyOn (fun J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface => coefficients J c)
        (coefficients J₀ c) (𝓝[PathSpace.smoothPaths ℂ (structureValues H V)] J₀) K := by
      have := (continuousMultilinearCurryFin0 ℝ (ℝ × ℂ) (ℂ →L[ℝ] ℂ)).isometry
        |>.uniformContinuous.comp_tendstoUniformlyOn hu
      simpa [Function.comp_def] using this
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu' _ (hp z₀ hz₀)] with J hJ z hz
    have h2 : ‖coefficients J₀ c z - coefficients J c z‖ < (coefficients J₀ c z₀ 1).im := by
      rw [← dist_eq_norm]
      exact hJ z hz
    have h3 : (coefficients J₀ c z 1).im - (coefficients J c z 1).im <
        (coefficients J₀ c z₀ 1).im := by
      refine lt_of_le_of_lt ?_ h2
      rw [← Complex.sub_im, ← sub_apply]
      refine ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans ?_
      simpa using (coefficients J₀ c z - coefficients J c z).le_opNorm 1
    linarith [isMinOn_iff.1 hmin z hz]
  filter_upwards [(Finset.eventually_all T).2 hmain, self_mem_nhdsWithin] with J hJ hJQ
  refine mem_structuresSplitOver_iff.2 ⟨hJQ, fun s hs a => ?_⟩
  obtain ⟨c, hc, hac⟩ := mem_iUnion₂.1 (hT (mem_univ a))
  exact (positive_iff_coefficients (J := J) (by simpa [extChartAt_source] using hac.1)
    fun v => (hJQ.2 s hs a v).1).2 (hJ c hc (s, _) ⟨hs, Metric.ball_subset_closedBall hac.2⟩)

/-- **The admissible structures form a Baire space.** -/
theorem baireSpace_structuresSplitOver : BaireSpace (H.structuresSplitOver V) := by
  set Q := PathSpace.smoothPaths ℂ (structureValues H V)
  have : BaireSpace Q := PathSpace.baireSpace_smoothPaths fun s _ a => isClosed_structureValues s a
  have hPQ : H.structuresSplitOver V ⊆ Q := fun J hJ => (mem_structuresSplitOver_iff.1 hJ).1
  have ho : IsOpen {J : Q | J.1 ∈ H.structuresSplitOver V} := isOpen_iff_mem_nhds.2 fun J hJ => by
    have h := eventually_mem_structuresSplitOver hJ
    rw [nhdsWithin_eq_map_subtype_coe (hPQ hJ)] at h
    exact h
  have : BaireSpace {J : Q | J.1 ∈ H.structuresSplitOver V} := ho.baireSpace
  let e : {J : Q | J.1 ∈ H.structuresSplitOver V} ≃ₜ H.structuresSplitOver V :=
    { toFun := fun J => ⟨J.1.1, J.2⟩
      invFun := fun J => ⟨⟨J.1, hPQ J.2⟩, J.2⟩
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact e.baireSpace

/-- The admissible structures form a first countable space. -/
theorem firstCountableTopology_structuresSplitOver :
    FirstCountableTopology (H.structuresSplitOver V) := by
  have := PathSpace.firstCountableTopology_smoothPaths (E := ℂ) (X := H.Surface)
    (A := structureValues H V)
  exact (Topology.IsEmbedding.inclusion fun J hJ =>
    (mem_structuresSplitOver_iff.1 hJ).1).toIsInducing.firstCountableTopology

variable (H V) in
/-- The directions of perturbation of the structures split over `V`: smooth paths of endomorphisms
that vanish over `V`. -/
abbrev DirectionOf : Type :=
  {Y : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface //
    (∀ x₀, ContDiffOn ℝ ∞ (coefficients Y x₀) (PathSpace.chartDomain ℂ x₀)) ∧
      ∀ (s : ℝ), ∀ a ∈ V, Y s a = 0}

/-- **Families in given directions.** -/
theorem exists_family (J : H.structuresSplitOver V) {m : ℕ} (Y : Fin m → DirectionOf H V) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin m)))
      (F : EuclideanSpace ℝ (Fin m) → H.structuresSplitOver V),
      IsOpen U ∧ 0 ∈ U ∧ F 0 = J ∧ ContinuousAt F 0 ∧
      (∀ x₀ : H.Surface, ContDiffOn ℝ ∞
        (fun b : EuclideanSpace ℝ (Fin m) × (ℝ × ℂ) => coefficients (F b.1).1 x₀ b.2)
        (U ×ˢ PathSpace.chartDomain ℂ x₀)) ∧
      (∀ c ∈ U, ∀ (s : ℝ) (a : H.Surface), (∀ i, (Y i).1 s a = 0) → (F c).1 s a = J.1 s a) ∧
      ∀ (x₀ : H.Surface) (p : ℝ × ℂ), p ∈ PathSpace.chartDomain ℂ x₀ →
        ∀ a : EuclideanSpace ℝ (Fin m),
          HasDerivAt (fun r : ℝ => coefficients (F (r • a)).1 x₀ p)
            (∑ i, a i • ((coefficients (Y i).1 x₀ p).comp (coefficients J.1 x₀ p) -
              (coefficients J.1 x₀ p).comp (coefficients (Y i).1 x₀ p))) 0 := by
  classical
  obtain ⟨hQ, -⟩ := mem_structuresSplitOver_iff.1 J.2
  obtain ⟨U₀, Jt, hU₀, h0, hJ0, hcont, hac, hfix, hsm, hder⟩ :=
    exists_conjugateFamily (Y := fun i => (Y i).1) J.2.1 fun i => (Y i).2.1
  set e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] (Fin m → ℝ) := EuclideanSpace.equiv (Fin m) ℝ
  have hmem : ∀ a ∈ U₀, Jt a ∈ PathSpace.smoothPaths ℂ (structureValues H V) := fun a ha => by
    obtain ⟨h1, h2⟩ := isAlmostComplexPath_iff_contDiffOn_coefficients.1 (hac a ha)
    exact ⟨h2, fun s hs x v => ⟨h1 s hs x v, fun hx =>
      (congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (hfix a s x fun i => (Y i).2.2 s x hx)).trans
        ((hQ.2 s hs x v).2 hx)⟩⟩
  have hev : ∀ᶠ a in 𝓝 (0 : Fin m → ℝ), a ∈ U₀ ∧ Jt a ∈ H.structuresSplitOver V := by
    have ht : Tendsto Jt (𝓝 0) (𝓝[PathSpace.smoothPaths ℂ (structureValues H V)] J.1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_of_mem (hU₀.mem_nhds h0) hmem⟩
      rw [← hJ0]
      exact (hcont.continuousAt (hU₀.mem_nhds h0)).tendsto
    exact (eventually_of_mem (hU₀.mem_nhds h0) fun _ h => h).and
      (ht.eventually (eventually_mem_structuresSplitOver J.2))
  obtain ⟨U₁, hU₁, hU₁o, h₁⟩ := mem_nhds_iff.1 hev
  set U : Set (EuclideanSpace ℝ (Fin m)) := e ⁻¹' U₁
  let F : EuclideanSpace ℝ (Fin m) → H.structuresSplitOver V := fun c =>
    if h : c ∈ U then ⟨Jt (e c), (hU₁ h).2⟩ else J
  have hUo : IsOpen U := hU₁o.preimage e.continuous
  have h0U : (0 : EuclideanSpace ℝ (Fin m)) ∈ U := by simpa [U] using h₁
  have hF : ∀ c ∈ U, (F c).1 = Jt (e c) := fun c hc => by simp [F, hc]
  refine ⟨U, F, hUo, h0U, Subtype.ext ?_, ?_, fun x₀ => ?_, fun c hc s x h => ?_,
    fun x₀ p hp a => ?_⟩
  · rw [hF 0 h0U, map_zero, hJ0]
  · refine tendsto_subtype_rng.2 ?_
    have h2 : Tendsto (fun c => Jt (e c)) (𝓝 0) (𝓝 (Jt (e 0))) :=
      ((hcont.continuousAt (hU₀.mem_nhds (by simpa using h0))).comp
          e.continuous.continuousAt).tendsto
    rw [hF 0 h0U]
    exact h2.congr' (eventually_of_mem (hUo.mem_nhds h0U) fun c hc => (hF c hc).symm)
  · refine ((hsm x₀).comp ((e.contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun b hb => ⟨(hU₁ hb.1).1, hb.2⟩).congr fun b hb => ?_
    rw [hF b.1 hb.1]
    rfl
  · rw [hF c hc]
    exact hfix _ s x h
  · have h := hder x₀ p hp (e a)
    refine (h.congr_of_eventuallyEq ?_).congr_deriv (by simp [e, EuclideanSpace.equiv])
    have hlim : Tendsto (fun r : ℝ => r • a) (𝓝 0) (𝓝 0) := by
      simpa [Pi.smul_def'] using (continuous_id.smul (continuous_const (y := a))).tendsto (0 : ℝ)
    filter_upwards [hlim.eventually (hUo.mem_nhds h0U)] with r hr
    rw [hF _ hr, map_smul]

/-- The open set of parameters of the family in given directions. -/
def directionDomain (J : H.structuresSplitOver V) {m : ℕ} (Y : Fin m → DirectionOf H V) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  (exists_family J Y).choose

/-- The family through `J` in the directions `Y`. -/
def directionFamily (J : H.structuresSplitOver V) {m : ℕ} (Y : Fin m → DirectionOf H V) :
    EuclideanSpace ℝ (Fin m) → H.structuresSplitOver V :=
  (exists_family J Y).choose_spec.choose

/-- The family in given directions is a smooth family of admissible structures through `J`, equal
to it where the directions vanish, with the commutators as derivative. -/
theorem directionFamily_spec (J : H.structuresSplitOver V) {m : ℕ}
    (Y : Fin m → DirectionOf H V) :
    IsOpen (directionDomain J Y) ∧ 0 ∈ directionDomain J Y ∧ directionFamily J Y 0 = J ∧
      ContinuousAt (directionFamily J Y) 0 ∧
      (∀ x₀ : H.Surface, ContDiffOn ℝ ∞
        (fun b : EuclideanSpace ℝ (Fin m) × (ℝ × ℂ) =>
          coefficients (directionFamily J Y b.1).1 x₀ b.2)
        (directionDomain J Y ×ˢ PathSpace.chartDomain ℂ x₀)) ∧
      (∀ c ∈ directionDomain J Y, ∀ (s : ℝ) (a : H.Surface), (∀ i, (Y i).1 s a = 0) →
        (directionFamily J Y c).1 s a = J.1 s a) ∧
      ∀ (x₀ : H.Surface) (p : ℝ × ℂ), p ∈ PathSpace.chartDomain ℂ x₀ →
        ∀ a : EuclideanSpace ℝ (Fin m),
          HasDerivAt (fun r : ℝ => coefficients (directionFamily J Y (r • a)).1 x₀ p)
            (∑ i, a i • ((coefficients (Y i).1 x₀ p).comp (coefficients J.1 x₀ p) -
              (coefficients J.1 x₀ p).comp (coefficients (Y i).1 x₀ p))) 0 :=
  (exists_family J Y).choose_spec.choose_spec

/-- **Genericity from pieces.**  If countably many pieces of solutions are sequentially compact
over the structures split over `V`, regularity persists in them and near every solution finitely
many directions make the singular parameters null, then on a dense `G_δ` set of these structures
all solutions in all pieces are regular. -/
theorem exists_isGδ_dense_regular_structures {M : Type*} [TopologicalSpace M]
    [SecondCountableTopology M] [RegularSpace M] [T0Space M]
    (pieces : ℕ → H.structuresSplitOver V → Set M) (Reg : H.structuresSplitOver V → M → Prop)
    (hcpt : ∀ n, TR.IsSeqCompactFamily (pieces n))
    (hreg : ∀ n, TR.IsRegularityOpen (pieces n) Reg)
    (hpert : ∀ n J, ∀ u ∈ pieces n J, ∃ Ys : Finset (DirectionOf H V), ∃ N ∈ 𝓝 u,
      ∀ {m : ℕ} (Y : Fin m → DirectionOf H V), (↑Ys ⊆ range Y) → ∀ w ∈ pieces n J ∩ N,
        TR.IsNullSingularAt (pieces n) Reg (directionFamily J Y) w) :
    ∃ G : Set (H.structuresSplitOver V),
      IsGδ G ∧ Dense G ∧ ∀ J ∈ G, ∀ n, ∀ u ∈ pieces n J, Reg J u := by
  have := baireSpace_structuresSplitOver (H := H) (V := V)
  have := firstCountableTopology_structuresSplitOver (H := H) (V := V)
  exact TR.exists_isGδ_dense_regular (Reg := Reg) (pieces := pieces)
    (fun J {_} Y => directionFamily J Y) (fun J {_} Y => (directionFamily_spec J Y).2.2.1)
    (fun J {_} Y => (directionFamily_spec J Y).2.2.2.1) hcpt hreg hpert

end BorderedFloer.Strips
