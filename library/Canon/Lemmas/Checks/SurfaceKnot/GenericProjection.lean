/-
Every surface-knot has a generic projection after a small isotopy.
-/
import Canon.Lemmas.Checks.SurfaceKnot.Regions
import Canon.Lemmas.Checks.SurfaceKnot.Umbrella
import Canon.Lemmas.Knot.SmoothAmbientIsotopic
import Canon.Lemmas.SurfaceKnot.Invariance

/-!
# Generic projections of surface-knots

Diagrams are drawn of surface-knots whose projection to three-space is generic.  There are enough of
them: every surface-knot gets a generic projection by an arbitrarily small isotopy of four-space.
Hence the state sum of a three-cocycle, which is taken from a diagram and is the same for isotopic
surface-knots with diagrams, is an invariant of all surface-knots.

## Main results

* `exists_isotopy_hasGenericProjection`: the small isotopy.
* `exists_ambientIsotopic_hasGenericProjection`: a near surface-knot with a generic projection.
* `existsUnique_stateSum`: the state sum of a surface-knot without a diagram.
-/

noncomputable section

open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff

-- the space of jets is a product of spaces of iterated linear maps
set_option maxSynthPendingDepth 3

namespace Checks.GenericSurfaceKnot

open SurfaceKnot SurfaceKnotRegions

universe w

/-! ### Small displacements -/

variable {ρ : ContDiffBump (0 : E4)} {c : Coeff}

/-- The displaced identity as a diffeomorphism. -/
def displacement (h : IsSmall ρ c) (t : ℝ) : E4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ E4 where
  toEquiv := h.equiv t
  contMDiff_toFun := (contDiff_id.add ((contDiff_shift ρ c).comp
    (contDiff_const.prodMk contDiff_id))).contMDiff
  contMDiff_invFun := by
    have hs : ContDiff ℝ ∞ (h.homeo t) := contDiff_id.add ((contDiff_shift ρ c).comp
      (contDiff_const.prodMk contDiff_id))
    have hinj : ∀ y, Function.Injective (fderiv ℝ (h.homeo t) y) := fun y =>
      (injective_iff_map_eq_zero _).2 fun v hv => h.injective_fderiv t y v hv
    refine ((h.homeo t).contDiff_symm (f₀' := fun y => (LinearEquiv.ofInjectiveEndo
      (fderiv ℝ (h.homeo t) y).toLinearMap (hinj y)).toContinuousLinearEquiv) (fun y => ?_)
        hs).contMDiff
    refine (hs.differentiable (by simp) y).hasFDerivAt.congr_fderiv ?_
    ext v
    rfl

/-- The displacement of a point. -/
theorem displacement_apply (h : IsSmall ρ c) (t : ℝ) (y : E4) :
    displacement h t y = y + shift ρ c (t, y) := rfl

/-- The displacements depend smoothly on the time. -/
theorem contDiff_displacement (h : IsSmall ρ c) :
    ContDiff ℝ ∞ fun p : ℝ × E4 => displacement h p.1 p.2 :=
  contDiff_snd.add (contDiff_shift ρ c)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold (𝓡 2) ∞ M]
  [CompactSpace M] [T2Space M] (K : SurfaceKnot M)

/-- The constant family, displaced, is the family of the displaced surface-knots. -/
theorem perturbed_constant (h : IsSmall ρ c) :
    (constant K).perturbed h = K.movingFamily (contDiff_displacement h) := rfl

variable {K} {ψ : ℝ → E4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ E4} (hψ : ContDiff ℝ ∞ fun p : ℝ × E4 => ψ p.1 p.2) {s : ℝ}

/-- A regular time at which the singular points are Whitney umbrellas has a generic projection. -/
theorem hasGenericProjection_of_isRegularAt (hr : (K.movingFamily hψ).IsRegularAt s)
    (hu : ∀ b, ¬ (K.movingFamily hψ).IsImmersedAt s b → ∃ v w,
      (K.movingFamily hψ).shadowDeriv s b v = 0 ∧
      LinearIndependent ℝ ![(K.movingFamily hψ).shadowDeriv s b w,
        fderiv ℝ (fderiv ℝ ((K.movingFamily hψ).shadow s ∘ ((atlas K.orientation).chart b).symm))
          ((atlas K.orientation).chart b b) v v,
        fderiv ℝ (fderiv ℝ ((K.movingFamily hψ).shadow s ∘ ((atlas K.orientation).chart b).symm))
          ((atlas K.orientation).chart b b) v w]) :
    (K.moved (ψ s)).HasGenericProjection := fun x => by
  refine ⟨fun a _ => ?_, fun a b ha hb hi => ?_, fun a b hab ha hb => ?_,
    fun a b d hab hbd had ha hb hd => ?_, fun p hp hall => ?_⟩
  · rw [or_iff_not_imp_left, ← isImmersedAt_movingFamily K hψ]
    intro hi
    obtain ⟨v, w, hv, hli⟩ := hu a hi
    refine ⟨(chartFlip K.orientation a).symm v, (chartFlip K.orientation a).symm w, ?_, ?_⟩
    · simpa [shadowDeriv_movingFamily] using hv
    · simpa [shadowDeriv_movingFamily, shadowHessian_movingFamily] using hli
  · exact hr.branch_alone a b (by rwa [isImmersedAt_movingFamily]) (hb.trans ha.symm)
  · rw [← cross₃_ne_zero_iff_linearIndependent, ← normal_movingFamily K hψ,
      ← normal_movingFamily K hψ]
    refine hr.double ![a, b] ⟨fun i j hij => ?_, fun i j => ?_⟩
    · fin_cases i <;> fin_cases j <;> first | rfl | simp_all
    · fin_cases i <;> fin_cases j <;> simp [shadow_movingFamily, ha, hb]
  · rw [← det₃_ne_zero_iff_linearIndependent, ← normal_movingFamily K hψ,
      ← normal_movingFamily K hψ, ← normal_movingFamily K hψ]
    refine hr.triple ![a, b, d] ⟨fun i j hij => ?_, fun i j => ?_⟩
    · fin_cases i <;> fin_cases j <;> first | rfl | simp_all
    · fin_cases i <;> fin_cases j <;> simp [shadow_movingFamily, ha, hb, hd]
  · exact hr.no_quadruple p ⟨hp, fun i j => (hall i).trans (hall j).symm⟩

/-! ### Generic projections -/

/-- Small coefficients displace every point by little. -/
theorem eventually_norm_shift_lt (ρ : ContDiffBump (0 : E4)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c in 𝓝 (0 : Coeff), ∀ p, ‖shift ρ c p‖ < ε := by
  let b := Module.finBasis ℝ Coeff
  choose L hL using fun i => exists_lipschitz_shift ρ (b i)
  have hb : ∀ i p, ‖shift ρ (b i) p‖ ≤ L i := fun i p => by
    rcases eq_or_ne (pertWeight p.1) 0 with h | h
    · rw [← Prod.mk.eta (p := p), shift_of_weight_eq_zero ρ _ h, norm_zero]
      exact (L i).2
    · have h0 := (hL i).dist_le_mul p (0, p.2)
      rw [dist_eq_norm, shift_of_weight_eq_zero ρ _ pertWeight_zero, sub_zero] at h0
      refine h0.trans (mul_le_of_le_one_right (L i).2 ?_)
      have h1 := mem_Icc_of_pertWeight_ne_zero h
      simp [Prod.dist_eq, abs_le, h1.2, (neg_nonpos.2 zero_le_one).trans h1.1]
  have hc : Continuous fun c : Coeff => ∑ i, |b.repr c i| * (L i : ℝ) :=
    continuous_finsetSum _ fun i _ => ((Continuous.abs
      (LinearMap.continuous_of_finiteDimensional (b.coord i))).mul continuous_const)
  filter_upwards [hc.continuousAt.eventually (Iio_mem_nhds
    (show ∑ i, |b.repr (0 : Coeff) i| * (L i : ℝ) < ε by simpa using hε))] with c hc p
  let T : Coeff →ₗ[ℝ] E4 :=
    { toFun := fun c => shift ρ c p
      map_add' := fun a a' => shift_add ρ a a' p
      map_smul' := fun r a => shift_smul ρ r a p }
  have hsum : shift ρ c p = ∑ i, b.repr c i • shift ρ (b i) p := by
    have := congrArg T (b.sum_repr c).symm
    rw [map_sum] at this
    simpa only [map_smul, T, LinearMap.coe_mk, AddHom.coe_mk] using this
  refine lt_of_le_of_lt ?_ hc
  rw [hsum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hb i p) (abs_nonneg _)

/-- Halfway the weight of the displacement is not zero. -/
theorem pertWeight_half_ne_zero : pertWeight (1 / 2) ≠ 0 := by
  refine mul_ne_zero ?_ ?_ <;> rw [ne_eq, Real.smoothTransition.zero_iff_nonpos] <;> norm_num

/-- Every surface-knot is displaced by little to one with a generic projection. -/
theorem exists_displacement (K : SurfaceKnot M) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ρ : ContDiffBump (0 : E4)) (c : Coeff) (h : IsSmall ρ c) (t : ℝ),
      (∀ p, ‖shift ρ c p‖ < ε) ∧ (K.moved (displacement h t)).HasGenericProjection := by
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover
    (fun a : M => ((atlas K.orientation).chart a).source)
    (fun a => ((atlas K.orientation).chart a).open_source)
    fun b _ => mem_iUnion.2 ⟨b, (atlas K.orientation).mem_source b⟩
  have hS' : ∀ b : M, ∃ a ∈ S, b ∈ ((atlas K.orientation).chart a).source := fun b => by
    obtain ⟨a, ha, hb⟩ := mem_iUnion₂.1 (hS (mem_univ b))
    exact ⟨a, ha, hb⟩
  obtain ⟨R, hR0, hR⟩ : ∃ R, 0 < R ∧ ∀ b, K.toFun b ∈ Metric.closedBall (0 : E4) R := by
    obtain ⟨R, hR⟩ := (isCompact_univ.image K.contMDiff.continuous).isBounded.subset_closedBall
      (0 : E4)
    exact ⟨max R 1, lt_max_of_lt_right one_pos, fun b => Metric.closedBall_subset_closedBall
      (le_max_left R 1) (hR ⟨b, mem_univ b, rfl⟩)⟩
  let ρ : ContDiffBump (0 : E4) := ⟨R, R + 1, hR0, by linarith⟩
  obtain ⟨U, hUsub, hUo, hU0⟩ := eventually_nhds_iff.1
    ((eventually_isSmall ρ).and (eventually_norm_shift_lt ρ hε))
  obtain ⟨c, ⟨hc, hcu⟩, hcU⟩ := (Measure.dense_of_ae
    ((Family.ae_isGoodCoeff ((constant K).chartData S)).and
      (ae_countable_badTimes ((constant K).chartData S)))).exists_mem_open hUo ⟨0, hU0⟩
  obtain ⟨h, hsmall⟩ := hUsub c hcU
  have hρ : ∀ s b, (constant K).slowed.toFun s b ∈ Metric.closedBall (0 : E4) ρ.rIn :=
    fun _ b => hR b
  obtain ⟨bad, hbad, hreg⟩ := exists_countable_isRegularAt (e := constant K) h hS' hρ hc
  obtain ⟨t, ht, ht'⟩ : ∃ t, pertWeight t ≠ 0 ∧
      t ∉ bad ∪ ⋃ k, badTimes ((constant K).chartData S) c k := by
    have hopen : IsOpen {t | pertWeight t ≠ 0} :=
      isOpen_ne_fun contDiff_pertWeight.continuous continuous_const
    obtain ⟨t, ht, ht'⟩ := ((hbad.union (countable_iUnion hcu)).dense_compl ℝ).exists_mem_open
      hopen ⟨1 / 2, pertWeight_half_ne_zero⟩
    exact ⟨t, ht', ht⟩
  simp only [mem_union, not_or, mem_iUnion, not_exists] at ht'
  have hu := fun b hb =>
    exists_umbrella_perturbed (e := constant K) h hS' hρ hc ht ht'.2 (b := b) hb
  have hr := hreg t ht'.1 ht
  rw [perturbed_constant] at hr hu
  exact ⟨ρ, c, h, t, hsmall, hasGenericProjection_of_isRegularAt (contDiff_displacement h) hr hu⟩

/-- **Generic projections by small isotopies.**  Every surface-knot has a generic projection after
an arbitrarily small smooth isotopy of four-space. -/
theorem exists_isotopy_hasGenericProjection (K : SurfaceKnot M) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : ℝ → E4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ E4, ContDiff ℝ ∞ (fun p : ℝ × E4 => ψ p.1 p.2) ∧
      ψ 0 = Diffeomorph.refl (𝓡 4) E4 ∞ ∧ (∀ t y, dist (ψ t y) y < ε) ∧
      (K.moved (ψ 1)).HasGenericProjection := by
  obtain ⟨ρ, c, h, t, hsmall, hgen⟩ := exists_displacement K hε
  refine ⟨fun s => displacement h (s * t), ?_, ?_, fun s y => ?_, ?_⟩
  · exact ContDiff.comp (g := fun p : ℝ × E4 => displacement h p.1 p.2)
      (f := fun p : ℝ × E4 => (p.1 * t, p.2)) (contDiff_displacement h)
      ((contDiff_fst.mul contDiff_const).prodMk contDiff_snd)
  · ext y : 1
    rw [displacement_apply, zero_mul, shift_of_weight_eq_zero ρ c pertWeight_zero, add_zero]
    rfl
  · rw [displacement_apply, dist_eq_norm, add_sub_cancel_left]
    exact hsmall _
  · change (K.moved (displacement h (1 * t))).HasGenericProjection
    rwa [one_mul]

/-- Every surface-knot is ambient isotopic to one with a generic projection, as near as we like. -/
theorem exists_ambientIsotopic_hasGenericProjection (K : SurfaceKnot M) {ε : ℝ} (hε : 0 < ε) :
    ∃ K' : SurfaceKnot M, K.AmbientIsotopic K' ∧ K'.HasGenericProjection ∧
      ∀ a, dist (K'.toFun a) (K.toFun a) < ε := by
  obtain ⟨ψ, hψ, h0, hsmall, hgen⟩ := exists_isotopy_hasGenericProjection K hε
  refine ⟨K.moved (ψ 1), ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.Preserves.id _,
    inferInstance, inferInstance, ψ, ?_, h0, rfl⟩, hgen, fun a => hsmall 1 _⟩
  rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff]

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E2 N] [IsManifold (𝓡 2) ∞ N]
  [CompactSpace N] [T2Space N] {P : Type*} [TopologicalSpace P] [ChartedSpace E2 P]
  [IsManifold (𝓡 2) ∞ P] [CompactSpace P] [T2Space P]

/-- Two surface-knots that are ambient isotopic to a third one are ambient isotopic. -/
theorem ambientIsotopic_of_common {K' : SurfaceKnot N} {K'' : SurfaceKnot P}
    (h : K.AmbientIsotopic K') (h' : K.AmbientIsotopic K'') : K'.AmbientIsotopic K'' := by
  obtain ⟨g, hg, hψ⟩ := h
  obtain ⟨g', hg', hψ'⟩ := h'
  refine ⟨g.symm.trans g', ?_, ?_⟩
  · exact hg'.comp (hg.of_inverse g.apply_symm_apply (g.contMDiff.mdifferentiable (by simp))
      (g.symm.contMDiff.mdifferentiable (by simp))) (g'.contMDiff.mdifferentiable (by simp))
      (g.symm.contMDiff.mdifferentiable (by simp))
  · have h1 := ((Knot.SmoothAmbientIsotopic.symm hψ).trans hψ').comp_right g.symm
    rwa [Function.comp_assoc, Function.comp_assoc, show g ∘ g.symm = id from
      funext g.apply_symm_apply, Function.comp_id] at h1

/-- **The state sum is an invariant of all surface-knots.**  The surface-knots with generic
projections that are ambient isotopic to a given one have one common state sum. -/
theorem existsUnique_stateSum {M : Type w} [TopologicalSpace M] [ChartedSpace E2 M]
    [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M] {X : Type*} [Quandle X] [Nonempty X]
    {G : Type*} [CommGroup G] {θ : X → X → X → G} (hθ : Quandle.IsThreeCocycle θ)
    (K : SurfaceKnot M) :
    ∃! z, ∀ {N : Type w} [TopologicalSpace N] [ChartedSpace E2 N] [IsManifold (𝓡 2) ∞ N]
      [CompactSpace N] [T2Space N] (K' : SurfaceKnot N), K.AmbientIsotopic K' →
        K'.HasGenericProjection → K'.stateSum θ = z := by
  obtain ⟨K₀, h₀, hK₀, -⟩ := exists_ambientIsotopic_hasGenericProjection K one_pos
  refine ⟨K₀.stateSum θ, fun K' h' hK' => ?_, fun z hz => (hz K₀ h₀ hK₀).symm⟩
  obtain ⟨g, hg, -, -, ψ, hψ, h0, h1⟩ := ambientIsotopic_of_common h' h₀
  refine stateSum_eq_of_moving ?_ hθ h0 hg h1 hK' hK₀
  rwa [← contMDiff_iff_contDiff, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]

end Checks.GenericSurfaceKnot
