/-
Morse position of cobordisms flat over a set.
-/
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Shift
import Canon.Lemmas.RibbonGraph.Cutoff
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.MorsePosition
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Morse position of flat cobordisms

The time on a cobordism flat over a set gets non-degenerate critical points by adding a small
linear function of the plane near the critical points: at such a point the plane coordinates are
parameters of the surface, so the coefficients at which a critical point degenerates are critical
values of a smooth map of the plane to itself and form a null set.  Small constants added near the
finitely many critical points then give them different times.  Both changes are shifts of time
inside the open cylinder over the interior of the set, so the moved cobordism is flat over the
set, isotopic, and of homeomorphic shadow.

## Main results

* `FloerLinks.EventValues.volume_setOf_degenerate`: almost no linear function degenerates.
* `FloerLinks.EventValues.IsFlatOver.exists_isFlatMorse`: **Morse position**.
-/

noncomputable section

open FoamCat Set Filter Canon MeasureTheory FloerLinks.FlatMap
open scoped Manifold ContDiff Topology

namespace FloerLinks.EventValues

variable {X Y : DrawnLink} {S : Knot.LinkCobordism X.link Y.link} {V : Set (ℝ × ℝ)} {z₀ : ℝ}

/-- For almost all `a` the function `t + a₁ q₁ + a₂ q₂` on a plane set has no degenerate critical
point at which the differentials of `q₁` and `q₂` are independent. -/
theorem volume_setOf_degenerate {W : Set (ℝ × ℝ)} (hW : IsOpen W) {q₁ q₂ t : ℝ × ℝ → ℝ}
    (h₁ : ContDiffOn ℝ ∞ q₁ W) (h₂ : ContDiffOn ℝ ∞ q₂ W) (ht : ContDiffOn ℝ ∞ t W) :
    volume {a : ℝ × ℝ | ∃ y ∈ W,
      fderiv ℝ q₁ y (1, 0) * fderiv ℝ q₂ y (0, 1) - fderiv ℝ q₁ y (0, 1) * fderiv ℝ q₂ y (1, 0)
          ≠ 0 ∧
      fderiv ℝ (fun y => t y + a.1 * q₁ y + a.2 * q₂ y) y = 0 ∧
      ¬ Function.Injective (fderiv ℝ (fderiv ℝ fun y => t y + a.1 * q₁ y + a.2 * q₂ y) y)} = 0 := by
  set δ : ℝ × ℝ → ℝ := fun y =>
    fderiv ℝ q₁ y (1, 0) * fderiv ℝ q₂ y (0, 1) - fderiv ℝ q₁ y (0, 1) * fderiv ℝ q₂ y (1, 0)
  -- the coefficients for which a point is critical
  set A : ℝ × ℝ → ℝ × ℝ := fun y =>
    (-(fderiv ℝ t y (1, 0) * fderiv ℝ q₂ y (0, 1) - fderiv ℝ t y (0, 1) * fderiv ℝ q₂ y (1, 0)) /
        δ y,
      -(fderiv ℝ q₁ y (1, 0) * fderiv ℝ t y (0, 1) - fderiv ℝ q₁ y (0, 1) * fderiv ℝ t y (1, 0)) /
        δ y)
  have hpart : ∀ {g : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ g W → ∀ v : ℝ × ℝ,
      ContDiffOn ℝ ∞ (fun y => fderiv ℝ g y v) W := fun hg v =>
    (hg.fderiv_of_isOpen hW le_rfl).clm_apply contDiffOn_const
  have hδ : ContDiffOn ℝ ∞ δ W :=
    ((hpart h₁ _).mul (hpart h₂ _)).sub ((hpart h₁ _).mul (hpart h₂ _))
  set W' := W ∩ δ ⁻¹' {0}ᶜ
  have hW' : IsOpen W' := hδ.continuousOn.isOpen_inter_preimage hW isOpen_compl_singleton
  have hA : ContDiffOn ℝ ∞ A W' := by
    refine ((((hpart ht _).mul (hpart h₂ _)).sub ((hpart ht _).mul (hpart h₂ _))).neg.mono
      inter_subset_left |>.div (hδ.mono inter_subset_left) fun y hy => hy.2).prodMk
      ((((hpart h₁ _).mul (hpart ht _)).sub ((hpart h₁ _).mul (hpart ht _))).neg.mono
        inter_subset_left |>.div (hδ.mono inter_subset_left) fun y hy => hy.2)
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  refine measure_mono_null ?_ (addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f := A) (f' := fun y => fderiv ℝ A y)
    (s := {y ∈ W' | (fderiv ℝ A y).det = 0})
    (fun y hy => ((hA.differentiableOn (by simp)).differentiableAt
      (hW'.mem_nhds hy.1)).hasFDerivAt.hasFDerivWithinAt) fun y hy => hy.2)
  rintro a ⟨y, hy, hd, hcr, hni⟩
  -- the differential is a combination with the coefficients `a - A`
  have hform : ∀ z ∈ W', fderiv ℝ (fun y => t y + a.1 * q₁ y + a.2 * q₂ y) z =
      (a.1 - (A z).1) • fderiv ℝ q₁ z + (a.2 - (A z).2) • fderiv ℝ q₂ z := by
    intro z hz
    have hz' : W ∈ 𝓝 z := hW.mem_nhds hz.1
    rw [(((((ht.differentiableOn (by simp)).differentiableAt hz').hasFDerivAt.fun_add
      (((h₁.differentiableOn (by simp)).differentiableAt hz').hasFDerivAt.const_mul a.1)).fun_add
      (((h₂.differentiableOn (by simp)).differentiableAt hz').hasFDerivAt.const_mul a.2))).fderiv]
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨v₁, v₂⟩ := v
    have hz0 : δ z ≠ 0 := hz.2
    simp only [Knot.continuousLinearMap_apply_prodMk _ v₁ v₂, add_apply, smul_apply, smul_eq_mul, A]
    field_simp
    simp only [δ]
    ring
  have hyW : y ∈ W' := ⟨hy, hd⟩
  have hAy : A y = a := by
    have e := fun v => DFunLike.congr_fun ((hform y hyW).symm.trans hcr) v
    have e₁ := e (1, 0)
    have e₂ := e (0, 1)
    simp only [add_apply, smul_apply, smul_eq_mul, zero_apply] at e₁ e₂
    refine Prod.ext ?_ ?_
    · have : (a.1 - (A y).1) * δ y = 0 := by
        simp only [δ]
        linear_combination fderiv ℝ q₂ y (0, 1) * e₁ - fderiv ℝ q₂ y (1, 0) * e₂
      linarith [(mul_eq_zero.1 this).resolve_right hd]
    · have : (a.2 - (A y).2) * δ y = 0 := by
        simp only [δ]
        linear_combination fderiv ℝ q₁ y (1, 0) * e₂ - fderiv ℝ q₁ y (0, 1) * e₁
      linarith [(mul_eq_zero.1 this).resolve_right hd]
  refine ⟨y, ⟨hyW, ?_⟩, hAy⟩
  by_contra hdet
  refine hni ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
  have hDA := ((hA.differentiableOn (by simp)).differentiableAt (hW'.mem_nhds hyW)).hasFDerivAt
  have hdq : ∀ {g : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ g W →
      HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) y) y := fun hg =>
    (((hg.fderiv_of_isOpen hW le_rfl (m := ∞)).differentiableOn (by simp)).differentiableAt
      (hW.mem_nhds hy)).hasFDerivAt
  have hH := ((((hDA.fst).const_sub a.1).smul (hdq h₁)).add
    (((hDA.snd).const_sub a.2).smul (hdq h₂))).congr_of_eventuallyEq
      (show fderiv ℝ (fun y => t y + a.1 * q₁ y + a.2 * q₂ y) =ᶠ[𝓝 y] _ from
        eventually_of_mem (hW'.mem_nhds hyW) hform)
  rw [hH.fderiv, hAy] at hv
  have e₁ := DFunLike.congr_fun hv (1, 0)
  have e₂ := DFunLike.congr_fun hv (0, 1)
  simp [sub_self] at e₁ e₂
  have hv0 : fderiv ℝ A y v = 0 := by
    refine Prod.ext ?_ ?_
    · have : (fderiv ℝ A y v).1 * δ y = 0 := by
        simp only [δ]
        linear_combination -fderiv ℝ q₂ y (0, 1) * e₁ + fderiv ℝ q₂ y (1, 0) * e₂
      exact (mul_eq_zero.1 this).resolve_right hd
    · have : (fderiv ℝ A y v).2 * δ y = 0 := by
        simp only [δ]
        linear_combination -fderiv ℝ q₁ y (1, 0) * e₂ + fderiv ℝ q₁ y (0, 1) * e₁
      exact (mul_eq_zero.1 this).resolve_right hd
  exact ((fderiv ℝ A y).toContinuousLinearEquivOfDetNeZero hdet).injective
    (by simpa using hv0)

/-- Non-degenerate critical points are finitely many. -/
theorem finite_critical_of_nondegenerate {L₀ L₁ : Canon.Link} (T : Canon.LinkCobordism L₀ L₁)
    (hT : ∀ p, T.IsCriticalPoint p → T.IsNondegenerateCriticalPoint p) :
    {p | T.IsCriticalPoint p}.Finite := by
  set K := {p | T.IsCriticalPoint p}
  have hc : IsCompact K :=
    T.isCompact.of_isClosed_subset (Canon.LinkCobordism.isClosed_setOf_isCriticalPoint T)
      fun _ h => h.1
  obtain ⟨u, hu, hcov⟩ := hc.elim_nhds_subcover (fun p => {q | T.IsCriticalPoint q → q = p})
    fun p hp => Canon.LinkCobordism.eventually_eq_of_isNondegenerateCriticalPoint (hT p hp)
  refine u.finite_toSet.subset fun p hp => ?_
  obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 (hcov hp)
  exact (hpq hp : p = q) ▸ hq

/-- A small multiple of two fixed functions has a small differential. -/
theorem eventually_norm_fderiv_le {ψ₁ ψ₂ : Trace.Space → ℝ}
    (h₁ : ContDiff ℝ ∞ ψ₁) (h₂ : ContDiff ℝ ∞ ψ₂) (hc₁ : HasCompactSupport ψ₁)
    (hc₂ : HasCompactSupport ψ₂) :
    ∀ᶠ a : ℝ × ℝ in 𝓝 0, ∀ x, ‖fderiv ℝ (fun x => a.1 * ψ₁ x + a.2 * ψ₂ x) x‖ ≤ 1 / 2 := by
  obtain ⟨C₁, hC₁⟩ := (h₁.continuous_fderiv (n := ∞) (by simp)).bounded_above_of_compact_support
    (hc₁.fderiv ℝ)
  obtain ⟨C₂, hC₂⟩ := (h₂.continuous_fderiv (n := ∞) (by simp)).bounded_above_of_compact_support
    (hc₂.fderiv ℝ)
  have hlim : Tendsto (fun a : ℝ × ℝ => |a.1| * C₁ + |a.2| * C₂) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) 0 0 (by simp)
  filter_upwards [hlim.eventually (eventually_le_nhds (show (0 : ℝ) < 1 / 2 by norm_num))]
    with a ha x
  refine le_trans ?_ ha
  rw [((((h₁.differentiable (by simp) x).hasFDerivAt.const_mul a.1)).fun_add
    ((h₂.differentiable (by simp) x).hasFDerivAt.const_mul a.2)).fderiv]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, Real.norm_eq_abs]
  exacts [mul_le_mul_of_nonneg_left (hC₁ x) (abs_nonneg _),
    mul_le_mul_of_nonneg_left (hC₂ x) (abs_nonneg _)]

/-- A cutoff inside the open cylinder. -/
theorem exists_cylinderCutoffs {ι : Type*} [Finite ι] (V : Set (ℝ × ℝ))
    {K : ι → Set Trace.Space} (hK : ∀ i, IsCompact (K i))
    (hKK : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    (hsub : ∀ i, K i ⊆ interior V ×ˢ Ioo (0 : ℝ) 1) :
    ∃ χ : ι → Trace.Space → ℝ, (∀ i, ContDiff ℝ ∞ (χ i)) ∧ (∀ i, HasCompactSupport (χ i)) ∧
      (∀ i, tsupport (χ i) ⊆ interior V ×ˢ Ioo (0 : ℝ) 1) ∧
      (∀ i, ∀ᶠ x in 𝓝ˢ (K i), χ i x = 1) ∧
      ∀ i j, i ≠ j → ∀ᶠ x in 𝓝ˢ (K j), χ i x = 0 := by
  obtain ⟨R, hR⟩ := (isCompact_iUnion hK).isBounded.subset_ball (0 : Trace.Space)
  set O := interior V ×ˢ Ioo (0 : ℝ) 1 ∩ Metric.ball (0 : Trace.Space) R
  obtain ⟨χ, hs, -, h1, h0, hoff, -⟩ := exists_contDiff_cutoffs hK
    ((isOpen_interior.prod isOpen_Ioo).inter Metric.isOpen_ball).isClosed_compl hKK
    fun i => disjoint_compl_right_iff_subset.2
      (subset_inter (hsub i) ((subset_iUnion K i).trans hR))
  have hsupp : ∀ i, tsupport (χ i) ⊆ O := fun i x hx => by_contra fun hxO =>
    notMem_tsupport_iff_eventuallyEq.2 (eventually_nhdsSet_iff_forall.1 (h0 i) x hxO) hx
  exact ⟨χ, hs, fun i => Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _)
    (Metric.isBounded_ball.subset ((hsupp i).trans inter_subset_right)),
    fun i => (hsupp i).trans inter_subset_left, h1, hoff⟩

namespace IsFlatOver

/-- The critical points are non-degenerate after a shift of time. -/
theorem exists_nondegenerate (hS : IsFlatOver S V z₀) :
    ∃ R : Knot.LinkCobordism X.link Y.link, S.IsotopicB R ∧ IsFlatOver R V z₀ ∧
      (∃ Ψ : Trace.Space ≃ₜ Trace.Space, (∀ x ∉ interior V ×ˢ Ioo (0 : ℝ) 1, Ψ x = x) ∧
        Ψ '' flatShadow S V = flatShadow R V) ∧
      ∀ p, R.toSlab.IsCriticalPoint p → R.toSlab.IsNondegenerateCriticalPoint p := by
  set O := interior V ×ˢ Ioo (0 : ℝ) 1
  have hK : IsCompact (planeTime '' {p | S.toSlab.IsCriticalPoint p}) :=
    (S.toSlab.isCompact.of_isClosed_subset (Canon.LinkCobordism.isClosed_setOf_isCriticalPoint _)
      fun _ h => h.1).image planeTime.continuous
  obtain ⟨χ', hχ', hc', hs', h1', -⟩ := exists_cylinderCutoffs (ι := Unit) V
    (K := fun _ => planeTime '' {p | S.toSlab.IsCriticalPoint p}) (fun _ => hK)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun _ => by
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨hS.critical_mem hp, snd_mem_Ioo_of_isCriticalPoint hp⟩)
  set χ := χ' ()
  set G : Set Trace.Space := interior {x | χ x = 1}
  have hψ₁ : ContDiff ℝ ∞ fun x : Trace.Space => χ x * x.1.1 := (hχ' ()).mul (by fun_prop)
  have hψ₂ : ContDiff ℝ ∞ fun x : Trace.Space => χ x * x.1.2 := (hχ' ()).mul (by fun_prop)
  have hW : IsOpen (planeTime ⁻¹' G) := isOpen_interior.preimage planeTime.continuous
  have hev := (eventually_stationary_mem (S := S) hψ₁ hψ₂
    ((tsupport_mul_subset_left).trans (hs' ())) ((tsupport_mul_subset_left).trans (hs' ())) hW
    fun p hp => mem_interior_iff_mem_nhds.2
      (eventually_nhdsSet_iff_forall.1 (h1' ()) _ (mem_image_of_mem _ hp))).and
    (eventually_norm_fderiv_le hψ₁ hψ₂ ((hc' ()).mul_right) ((hc' ()).mul_right))
  -- coefficients without degenerate points
  obtain ⟨n, θ, hθ⟩ := S.toSlab.exists_surfaceCharts
  have hnull := measure_iUnion_null (μ := volume) fun i =>
    volume_setOf_degenerate (θ i).isOpen_dom
      (q₁ := fun y => ((θ i).toFun y).1 0) (q₂ := fun y => ((θ i).toFun y).1 1)
      (t := fun y => ((θ i).toFun y).2)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp_contDiffOn
        (θ i).contDiffOn_toFun.fst)
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp_contDiffOn
        (θ i).contDiffOn_toFun.fst)
      (θ i).contDiffOn_toFun.snd
  obtain ⟨U, hU, hUo, hU0⟩ := eventually_nhds_iff.1 hev
  obtain ⟨a, haU, hgood⟩ := nonempty_of_measure_ne_zero
    (ne_of_gt (lt_of_lt_of_eq (hUo.measure_pos volume ⟨0, hU0⟩)
      (measure_sdiff_null hnull).symm))
  obtain ⟨hmem, hsmall⟩ := hU a haU
  set h : Trace.Space → ℝ := fun x => a.1 * (χ x * x.1.1) + a.2 * (χ x * x.1.2) with hhdef
  have hh : ContDiff ℝ ∞ h := (contDiff_const.mul hψ₁).add (contDiff_const.mul hψ₂)
  have hsub : tsupport h ⊆ O := (tsupport_add _ _).trans (union_subset
    (tsupport_mul_subset_right.trans (tsupport_mul_subset_left.trans (hs' ())))
    (tsupport_mul_subset_right.trans (tsupport_mul_subset_left.trans (hs' ()))))
  obtain ⟨R, hiso, hR, hΨ, hback, hnd⟩ := hS.exists_shifted hh
    ((((hc' ()).mul_right).mul_left).add (((hc' ()).mul_right).mul_left)) hsub hsmall
  refine ⟨R, hiso, hR, hΨ, fun p hp => ?_⟩
  obtain ⟨q, hqS, hqt, rfl, hst⟩ := hback p hp
  obtain ⟨i, hi⟩ := hθ q hqS hqt
  obtain ⟨hy, hθy⟩ := (θ i).right_inv q hi hqS
  set y := (θ i).inv q
  have hqG : planeTime q ∈ G := hmem q hqS hqt hst
  have hqO : planeTime q ∈ O := hs' () (subset_tsupport _
    (show χ (planeTime q) ≠ 0 by
      rw [show χ (planeTime q) = 1 from @interior_subset _ _ {x | χ x = 1} _ hqG]
      exact one_ne_zero))
  rw [← hθy] at hst hqG hqO ⊢
  have hcr := (isStationary_toFun_iff hh (θ i) hy).1 hst
  refine hnd (θ i) y hy hcr ?_
  -- the shift is linear near the point
  have hc : ContinuousAt (θ i).toFun y := ((θ i).contDiffAt_toFun hy).continuousAt
  have hf : (fun v => ((θ i).toFun v).2 + h (planeTime ((θ i).toFun v))) =ᶠ[𝓝 y] fun v =>
      ((θ i).toFun v).2 + a.1 * ((θ i).toFun v).1 0 + a.2 * ((θ i).toFun v).1 1 := by
    filter_upwards [(planeTime.continuous.continuousAt.comp hc).eventually
      (isOpen_interior.mem_nhds hqG)] with v hv
    have hv1 : χ (planeTime ((θ i).toFun v)) = 1 := @interior_subset _ _ {x | χ x = 1} _ hv
    rw [hhdef]
    simp only [hv1, one_mul, add_assoc]
    rfl
  by_contra hni
  rw [hf.fderiv_eq] at hcr
  rw [(hf.fderiv).fderiv_eq] at hni
  refine hgood (mem_iUnion.2 ⟨i, y, hy, ?_, hcr, hni⟩)
  -- near the point the height is constant, so the plane coordinates are parameters
  have hz : (fun v => ((θ i).toFun v).1 2) =ᶠ[𝓝 y] fun _ => z₀ := by
    filter_upwards [(planeTime.continuous.continuousAt.comp hc).eventually
      ((isOpen_interior.prod isOpen_Ioo).mem_nhds hqO), (θ i).isOpen_dom.mem_nhds hy]
      with v hv hvd
    have hvS := ((θ i).mapsTo v hvd).2.1
    exact hS.height _ (Ioo_subset_Icc_self hv.2) _ (interior_subset hv.1) hvS.1
  intro h0
  obtain ⟨e, he, he₁, he₂⟩ : ∃ e : ℝ × ℝ, e ≠ 0 ∧
      fderiv ℝ (fun v => ((θ i).toFun v).1 0) y e = 0 ∧
      fderiv ℝ (fun v => ((θ i).toFun v).1 1) y e = 0 := by
    set D₁ := fderiv ℝ (fun v => ((θ i).toFun v).1 0) y
    set D₂ := fderiv ℝ (fun v => ((θ i).toFun v).1 1) y
    have e : ∀ (D : ℝ × ℝ →L[ℝ] ℝ) (u w : ℝ), D (u, w) = u * D (1, 0) + w * D (0, 1) :=
      fun D u w => by simp [Knot.continuousLinearMap_apply_prodMk D u w]
    by_cases hA : D₁ (1, 0) = 0 ∧ D₁ (0, 1) = 0
    · by_cases hB : D₂ (1, 0) = 0 ∧ D₂ (0, 1) = 0
      · exact ⟨(1, 0), by simp, hA.1, hB.1⟩
      · exact ⟨(D₂ (0, 1), -D₂ (1, 0)), fun h => hB ⟨by simpa using congrArg Prod.snd h,
          congrArg Prod.fst h⟩, by rw [e, hA.1, hA.2]; ring, by rw [e]; ring⟩
    · refine ⟨(D₁ (0, 1), -D₁ (1, 0)), fun h => hA ⟨by simpa using congrArg Prod.snd h,
        congrArg Prod.fst h⟩, by rw [e]; ring, ?_⟩
      rw [e]
      linear_combination -h0
  refine he ((θ i).injective_fderiv hy ?_)
  rw [map_zero]
  have hd := ((θ i).contDiffAt_toFun hy).differentiableAt (by simp) |>.hasFDerivAt
  have coord : ∀ j : Fin 3, fderiv ℝ (fun v => ((θ i).toFun v).1 j) y =
      ((EuclideanSpace.proj j).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)).comp
          (fderiv ℝ (θ i).toFun y) := fun j =>
    (((EuclideanSpace.proj j).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)).hasFDerivAt.comp y hd).fderiv
  have e₀ : (fderiv ℝ (θ i).toFun y e).1 0 = 0 := by simpa [coord] using he₁
  have e₁ : (fderiv ℝ (θ i).toFun y e).1 1 = 0 := by simpa [coord] using he₂
  have e₂ : (fderiv ℝ (θ i).toFun y e).1 2 = 0 := by
    have h2 := DFunLike.congr_fun ((coord 2).symm.trans
      (hz.fderiv_eq.trans (fderiv_const_apply z₀))) e
    simpa using h2
  refine Prod.ext ?_ ?_
  · ext j
    fin_cases j
    exacts [e₀, e₁, e₂]
  · have h3 := DFunLike.congr_fun hcr e
    have hsum := ((hd.snd).add ((((EuclideanSpace.proj (0 : Fin 3)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)).hasFDerivAt.comp y hd).const_mul
          a.1)).add ((((EuclideanSpace.proj (1 : Fin 3)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)).hasFDerivAt.comp y hd).const_mul
          a.2)
    erw [hsum.fderiv] at h3
    simpa [e₀, e₁] using h3

/-- **Morse position**: a flat cobordism is isotopic to one in Morse position with a shadow
homeomorphic relative to every set away from the interior. -/
theorem exists_isFlatMorse {E : Knot.LinkCobordism X.link Y.link} (hE : IsFlatOver E V z₀) :
    ∃ S : Knot.LinkCobordism X.link Y.link, E.IsotopicB S ∧ IsFlatMorse S V z₀ ∧
      ∀ Z : Set (ℝ × ℝ), Disjoint Z (interior V) → ∃ f g,
        IsRelHomeomorph (pieceRim Z) (flatShadow S V) (flatShadow E V) f g := by
  classical
  obtain ⟨R, hER, hR, ⟨Φ, hΦfix, hΦ⟩, hnd⟩ := hE.exists_nondegenerate
  have hfin := finite_critical_of_nondegenerate R.toSlab hnd
  set K := {p | R.toSlab.IsCriticalPoint p}
  have : Finite K := hfin.to_subtype
  have : Fintype K := Fintype.ofFinite K
  have hmemO : ∀ p : K, planeTime p.1 ∈ interior V ×ˢ Ioo (0 : ℝ) 1 := fun p =>
    ⟨hR.critical_mem p.2, snd_mem_Ioo_of_isCriticalPoint p.2⟩
  obtain ⟨χ, hχ, hc, hs, h1, h0⟩ := exists_cylinderCutoffs V
    (K := fun p : K => {planeTime p.1}) (fun _ => isCompact_singleton)
    (fun p q hpq => disjoint_singleton.2 fun he => hpq (Subtype.ext
      (hR.eq_of_planeProj_eq q.2.1 p.2.1 (interior_subset (hmemO q).1)
        (Prod.mk.inj he).2 (Prod.mk.inj he).1)))
    (fun p => singleton_subset_iff.2 (hmemO p))
  let c : K → ℝ := fun p => (Fintype.equivFin K p : ℕ)
  have hcinj : Function.Injective c := fun p q h =>
    (Fintype.equivFin K).injective (Fin.ext (Nat.cast_injective h))
  set ψ : Trace.Space → ℝ := fun x => ∑ p : K, c p * χ p x
  have hψ : ContDiff ℝ ∞ ψ := ContDiff.sum fun p _ => contDiff_const.mul (hχ p)
  have hψs : tsupport ψ ⊆ interior V ×ˢ Ioo (0 : ℝ) 1 := by
    refine (closure_minimal (fun x hx => ?_) (isClosed_iUnion_of_finite fun p =>
      isClosed_tsupport (χ p))).trans (iUnion_subset hs)
    obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    exact mem_iUnion.2 ⟨p, subset_tsupport _ (right_ne_zero_of_mul hp)⟩
  have hψc : HasCompactSupport ψ := (isCompact_iUnion fun p => hc p).of_isClosed_subset
    (isClosed_tsupport _) (closure_minimal (fun x hx => by
      obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
      exact mem_iUnion.2 ⟨p, subset_tsupport _ (right_ne_zero_of_mul hp)⟩)
      (isClosed_iUnion_of_finite fun p => isClosed_tsupport (χ p)))
  -- near a critical point the shift is constant
  have hconst : ∀ p : K, ∀ᶠ x in 𝓝 (planeTime p.1), ψ x = c p ∧ χ p x = 1 := fun p => by
    filter_upwards [eventually_all.2 fun q : K => (if hq : q = p then
        (eventually_nhdsSet_iff_forall.1 (h1 q) _ (by rw [hq]; exact rfl)).mono
          fun x hx => (show χ q x = if q = p then 1 else 0 by rw [if_pos hq]; exact hx)
      else (eventually_nhdsSet_iff_forall.1 (h0 q p hq) _ rfl).mono
          fun x hx => (show χ q x = if q = p then 1 else 0 by rw [if_neg hq]; exact hx))] with x hx
    exact ⟨by simp [ψ, hx], by simpa using hx p⟩
  set W : Set SpaceTime :=
    ⋃ p : K, planeTime ⁻¹' interior {x | ψ x = c p ∧ χ p x = 1}
  have hW : IsOpen W := isOpen_iUnion fun p => isOpen_interior.preimage planeTime.continuous
  have hev := (eventually_stationary_mem (S := R) hψ hψ hψs hψs hW fun p hp =>
    mem_iUnion.2 ⟨⟨p, hp⟩, mem_interior_iff_mem_nhds.2 (hconst ⟨p, hp⟩)⟩).and
    (eventually_norm_fderiv_le hψ hψ hψc hψc)
  have hline : Tendsto (fun δ : ℝ => (δ, (0 : ℝ))) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) 0 0 rfl)
  have hsep : ∀ᶠ δ : ℝ in 𝓝[≠] 0, ∀ p q : K, p ≠ q → p.1.2 + δ * c p ≠ q.1.2 + δ * c q := by
    refine eventually_all.2 fun p => eventually_all.2 fun q => ?_
    by_cases ht : p.1.2 = q.1.2
    · filter_upwards [self_mem_nhdsWithin] with δ hδ hpq h
      exact hpq (hcinj (mul_left_cancel₀ hδ (by linarith)))
    · have hcont : Continuous fun δ : ℝ => p.1.2 + δ * c p - (q.1.2 + δ * c q) := by fun_prop
      filter_upwards [nhdsWithin_le_nhds (hcont.continuousAt.eventually_ne
        (show p.1.2 + 0 * c p - (q.1.2 + 0 * c q) ≠ 0 by simpa [sub_ne_zero] using ht))]
        with δ hδ _ using sub_ne_zero.1 hδ
  obtain ⟨δ, ⟨hmem, hsmall⟩, hδ⟩ := ((hline.eventually hev).and hsep).exists
  set h : Trace.Space → ℝ := fun x => δ * ψ x + 0 * ψ x with hhdef
  have hh : ContDiff ℝ ∞ h := (contDiff_const.mul hψ).add (contDiff_const.mul hψ)
  have hsub : tsupport h ⊆ interior V ×ˢ Ioo (0 : ℝ) 1 := (tsupport_add _ _).trans
    (union_subset (tsupport_mul_subset_right.trans hψs) (tsupport_mul_subset_right.trans hψs))
  obtain ⟨S, hRS, hS, ⟨Ψ, hΨfix, hΨ⟩, hback, hnd'⟩ :=
    hR.exists_shifted hh (hψc.mul_left.add hψc.mul_left) hsub hsmall
  -- the critical points are the old ones
  obtain ⟨n, θ, hθ⟩ := R.toSlab.exists_surfaceCharts
  have hold : ∀ p, S.toSlab.IsCriticalPoint p → ∃ q : K, p = (q.1.1, q.1.2 + δ * c q) ∧
      S.toSlab.IsNondegenerateCriticalPoint p := by
    intro p hp
    obtain ⟨q, hq, hqt, rfl, hst⟩ := hback p hp
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hmem q hq hqt hst)
    have hnear : ∀ᶠ x in 𝓝 (planeTime q), h x = δ * c j := by
      filter_upwards [mem_interior_iff_mem_nhds.1 hj] with x hx
      simp only [hhdef, hx.1, zero_mul, add_zero]
    have h0' : fderiv ℝ h (planeTime q) = 0 :=
      (EventuallyEq.fderiv_eq (f := fun _ => δ * c j) hnear).trans (by simp)
    have hcq : R.toSlab.IsCriticalPoint q := (isStationary_iff_of_fderiv_eq_zero hq h0').1 hst
    obtain rfl : j = ⟨q, hcq⟩ := by_contra fun hne => by
      have h0q : χ j (planeTime q) = 0 :=
        (eventually_nhdsSet_iff_forall.1 (h0 j ⟨q, hcq⟩ hne) _ rfl).self_of_nhds
      exact one_ne_zero ((interior_subset hj).2.symm.trans h0q)
    refine ⟨⟨q, hcq⟩, by rw [hnear.self_of_nhds], ?_⟩
    obtain ⟨i, hi⟩ := hθ q hq hqt
    obtain ⟨hy, hθy⟩ := (θ i).right_inv q hi hq
    set y := (θ i).inv q
    rw [← hθy]
    have hst' : IsStationary R h ((θ i).toFun y) := hθy.symm ▸ hst
    refine hnd' (θ i) y hy ((isStationary_toFun_iff hh (θ i) hy).1 hst') ?_
    have hf : (fun v => ((θ i).toFun v).2 + h (planeTime ((θ i).toFun v))) =ᶠ[𝓝 y]
        fun v => ((θ i).toFun v).2 + δ * c ⟨q, hcq⟩ := by
      filter_upwards [(planeTime.continuous.continuousAt.comp
        ((θ i).contDiffAt_toFun hy).continuousAt).eventually
          (show ∀ᶠ x in 𝓝 (planeTime ((θ i).toFun y)), h x = δ * c ⟨q, hcq⟩ from
            hθy.symm ▸ hnear)] with v hv
      rw [Function.comp_apply] at hv
      rw [hv]
    rw [(hf.fderiv).fderiv_eq,
      show (fderiv ℝ fun v => ((θ i).toFun v).2 + δ * c ⟨q, hcq⟩) =
        fderiv ℝ fun v => ((θ i).toFun v).2 from funext fun v => fderiv_add_const _]
    exact (Canon.LinkCobordism.isNondegenerateCriticalPoint_iff (θ i) hy
      (hθy.symm ▸ hcq)).1 (hθy.symm ▸ hnd q hcq)
  refine ⟨S, hER.comp hRS, ⟨hS, finite_critical_of_nondegenerate S.toSlab fun p hp =>
    (hold p hp).choose_spec.2, fun p hp => ⟨hS.critical_mem hp, (hold p hp).choose_spec.2⟩,
    fun p p' hp hp' ht => ?_⟩, fun Z hZ => ?_⟩
  · obtain ⟨q, rfl, -⟩ := hold p hp
    obtain ⟨q', rfl, -⟩ := hold p' hp'
    by_contra hne
    exact hδ q q' (fun h => hne (by rw [h])) ht
  · -- the moves fix the rim
    have hrim : ∀ x ∈ pieceRim Z, Ψ (Φ x) = x := fun x hx => by
      have hxO : x ∉ interior V ×ˢ Ioo (0 : ℝ) 1 := fun hm => by
        rcases hx with hx | hx | hx
        exacts [disjoint_left.1 hZ hx hm.1, hm.2.1.ne' hx, hm.2.2.ne hx]
      rw [hΦfix x hxO, hΨfix x hxO]
    have himg : (Φ.trans Ψ) '' flatShadow E V = flatShadow S V := by
      rw [← hΨ, ← hΦ, image_image]
      rfl
    refine ⟨(Φ.trans Ψ).symm, Φ.trans Ψ, (Φ.trans Ψ).symm.continuous.continuousOn,
      (Φ.trans Ψ).continuous.continuousOn, fun x hx => ?_, fun x hx => himg ▸ mem_image_of_mem _ hx,
      fun x _ => (Φ.trans Ψ).apply_symm_apply x, fun x _ => (Φ.trans Ψ).symm_apply_apply x,
      fun x hx => (Φ.trans Ψ).symm_apply_eq.2 (hrim x hx.2).symm, fun x hx => hrim x hx.2⟩
    rw [← himg] at hx
    obtain ⟨w, hw, rfl⟩ := hx
    rw [(Φ.trans Ψ).symm_apply_apply]
    exact hw

end IsFlatOver

end FloerLinks.EventValues

end
