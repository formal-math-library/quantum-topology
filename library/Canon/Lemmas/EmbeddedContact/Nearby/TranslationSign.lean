/-
The integrals of the translation of a curve and of the graphs near it.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.GraphSmooth
import Canon.Lemmas.EmbeddedContact.Nearby.GraphVariation
import Canon.Lemmas.EmbeddedContact.Nearby.NormalBoxes
import Canon.Lemmas.EmbeddedContact.Nearby.RegularCurve
import Canon.Lemmas.EmbeddedContact.Nearby.RigidCurrents
import Canon.Lemmas.FloerApplications.Taubes.Regularity.FramedCurves
import Canon.Lemmas.FloerApplications.Taubes.Regularity.StructureFields
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Translation

/-!
# The translation of a graph

The translation of a symplectisation moves a regular curve, and the surfaces near it, along normal
fields. The linearised equation of the curve has only one solution for which the integral of the
product with the weight is zero. So this integral is not zero for the translation. It has the same
sign for the surfaces near the curve.

## Main result

* `EmbeddedContact.RegularCurve.exists_forall_translation_pos`
-/

universe u

open Complex FarFloer.Taubes Filter Manifold3 MeasureTheory Metric FurtherProofs.InstantonKnot Set
open Manifold (IsLocalAddition)
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

section Functions

variable {M : Type u} {v : Parametrisation M} {Y : v.Domain → ℂ}

/-- The derivative of a function in terms of those along the vector field. -/
theorem mfderiv_mul_eq (f : v.Domain → ℂ) (z : v.Domain) (c : ℂ) :
    (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) (Y z * c) =
      c.re • (fieldJet Y f z).2.1 + c.im • (fieldJet Y f z).2.2 := by
  have h : Y z * c = c.re • Y z + c.im • (I * Y z) := by
    rw [real_smul, real_smul]
    linear_combination (-Y z) * re_add_im c
  rw [h, map_add, map_smul, map_smul]
  rfl

theorem fieldJet_zero (z : v.Domain) : fieldJet Y 0 z = 0 :=
  have h : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (0 : v.Domain → ℂ) z = 0 := mfderiv_const
  Prod.ext rfl (Prod.ext (DFunLike.congr_fun h _) (DFunLike.congr_fun h _))

variable [CompactSpace v.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
  {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} (hY : IsSurfaceField v σ l Y)

/-- A solution of a regular equation is zero if the integral is. -/
theorem IsRegularTerm.eq_zero {T : v.Domain → ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}
    (hT : IsSurfacePotential v σ l T A) (hA : ∀ p ∈ v.punctures, IsNondegeneratePotential (A p))
    {θ : v.Domain → ℂ}
    (hR : IsRegularTerm hY θ fun z => -(T z).comp (ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ)))
    {t : v.Domain → ℂ} (ht : t ∈ surfaceFields v σ) (ht0 : surfaceOperator v Y T t = 0)
    (h0 : ∫ z : surface v, (θ z * t z).re ∂(surfaceMetric hY).volume = 0) {z : v.Domain}
    (hz : z ∈ v.interior) : t z = 0 := by
  obtain ⟨K, hK⟩ := hT.exists_isJet hY hA ht fun p hp => ⟨1, one_pos, by
    rw [ht0]
    exact Asymptotics.isBigO_zero _ _⟩
  have h1 : ∀ᵐ z ∂(surfaceMetric hY).volume, (weakJet hY K z).1 = t z := hK.fst_ae_eq
  have h2 {K : SobolevField hY} (hK : surfaceMap hY (hT.memLp hY) K = 0) :
      ∀ᵐ z ∂(surfaceMetric hY).volume, (weakJet hY K z).2.1 + I * (weakJet hY K z).2.2 =
        (-(T z).comp (ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ))) (weakJet hY K z) +
          (0 : SquareField hY) z := by
    filter_upwards [surfaceMap_weakJet_ae (hT.memLp hY) K] with z h2
    rw [← hK, h2]
    exact (neg_add_cancel_comm_assoc _ _).symm
  have h3 : surfaceMap hY (hT.memLp hY) K = 0 := Lp.ext <|
    (surfaceMap_ae_eq hY (hT.memLp hY) hK).trans <| by
      rw [ht0]
      exact (Lp.coeFn_zero ..).symm
  have h4 : K = 0 := (hR 0 0).unique ⟨h2 h3, (integral_congr_ae (h1.mono fun z hz => by
    simp only [hz])).trans h0⟩ ⟨h2 (map_zero _), integral_eq_zero_of_ae (by
      filter_upwards [weakJet_zero_ae (hY := hY)] with z hz
      simp [hz])⟩
  have h5 : (fun z : surface v => t z) =ᵐ[(surfaceMetric hY).volume] fun _ => 0 := by
    rw [h4] at h1
    filter_upwards [h1, weakJet_zero_ae (hY := hY)] with z h1 h2
    rw [← h1, h2]
    rfl
  have h6 : Continuous fun z : surface v => t z := ht.2.1.continuousOn.domRestrict
  exact congrFun ((h6.ae_eq_iff_eq _ continuous_const).1 h5) ⟨z, hz⟩

end Functions

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {E : TangentBundle (𝓡 3) M → M}

section Boxes

variable {v : Parametrisation M} {e : v.Domain → ℝ × Space} {Y : v.Domain → ℂ} {r : ℝ} {x₀ : M}
  {κ : ℂ → v.Domain} {Ω : Set ℂ}

/-- The vertical vector in the coordinates given by the curve and its normal discs. -/
theorem IsNormalBox.inverse_normalDeriv_vertical (h : IsNormalBox α J E v e Y r x₀ κ Ω) {ζ w : ℂ}
    (hζ : ζ ∈ Ω) (hw : ‖w‖ < r) : (normalDeriv α J E v e Y (κ ζ) w).inverse (1, 0) =
      (normalDerivInChart α J E v e Y x₀ (κ ζ) w).2.inverse (1, 0) := by
  have h1 := (h.isBoundedMap.mapsTo (x := (ζ, w)) ⟨hζ, mem_ball_zero_iff.2 hw⟩).2
  refine h1.injective (Eq.trans ?_ (h1.self_apply_inverse _).symm)
  refine (congrArg (lineChange _ x₀ _)
    ((h.isInvertible_normalDeriv hζ hw).self_apply_inverse _)).trans ?_
  exact Prod.ext rfl (map_zero (tangentCoordChange (𝓡 3) _ x₀ _))

/-- The translation moves the surfaces near the curve nearly as the curve. -/
theorem IsNormalBox.exists_norm_graphQuotient_sub_le (h : IsNormalBox α J E v e Y r x₀ κ Ω) :
    ∃ K, ∀ ζ ∈ Ω, ∀ f : v.Domain → ℂ, ‖fieldJet Y f (κ ζ)‖ < r →
      ‖graphQuotient α J E v e Y f (κ ζ) (1, 0) - graphQuotient α J E v e Y 0 (κ ζ) (1, 0)‖ ≤
        K * ‖fieldJet Y f (κ ζ)‖ := by
  obtain ⟨K, hK⟩ := h.isBoundedMap_inverse.exists_norm_le h.isOpen 1
  set G : ℂ × ℂ → ℝ × Space →L[ℝ] ℂ × ℂ := fun x =>
    (normalDerivInChart α J E v e Y x₀ (κ x.1) x.2).2.inverse
  have hG : ContDiffOn ℝ ∞ G (Ω ×ˢ ball 0 r) := h.isBoundedMap_inverse.contDiffOn
  have hp : ‖((1, 0) : ℝ × Space)‖ = 1 := by simp [Prod.norm_def]
  refine ⟨3 * K, fun ζ hζ f hf => ?_⟩
  set q := fieldJet Y f (κ ζ)
  have hf0 : ‖f (κ ζ)‖ ≤ ‖q‖ := norm_fst_le q
  have hr : 0 < r := (norm_nonneg _).trans_lt hf
  have h1 (w : ℂ) (hw : w ∈ ball (0 : ℂ) r) : HasFDerivAt (fun w => G (ζ, w) (1, 0))
      ((ContinuousLinearMap.apply ℝ (ℂ × ℂ) ((1, 0) : ℝ × Space)).comp
        ((fderiv ℝ G (ζ, w)).comp (.inr ℝ ℂ ℂ))) w := by
    have h1 : HasFDerivAt G (fderiv ℝ G (ζ, w)) (ζ, w) :=
      ((hG.contDiffAt (h.isOpen.mem_nhds ⟨hζ, hw⟩)).differentiableAt (by simp)).hasFDerivAt
    exact (ContinuousLinearMap.apply ℝ (ℂ × ℂ) ((1, 0) : ℝ × Space)).hasFDerivAt.comp w
      (h1.comp w (hasFDerivAt_prodMk_right ζ w))
  have h2 (w : ℂ) (hw : w ∈ ball (0 : ℂ) r) : ‖G (ζ, w) (1, 0)‖ ≤ K := by
    have h3 := hK (ζ, w) ⟨hζ, hw⟩ 0 zero_le_one
    rw [norm_iteratedFDeriv_zero] at h3
    exact ((G (ζ, w)).le_opNorm _).trans (by rwa [hp, mul_one])
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (h2 0 (mem_ball_self hr))
  have h3 := (convex_ball (0 : ℂ) r).norm_image_sub_le_of_norm_hasFDerivWithin_le (C := K)
    (fun w hw => (h1 w hw).hasFDerivWithinAt) (fun w hw => ?_) (mem_ball_self hr)
    (mem_ball_zero_iff.2 (hf0.trans_lt hf))
  · have h4 (f : v.Domain → ℂ) (hf : ‖f (κ ζ)‖ < r) : graphQuotient α J E v e Y f (κ ζ) (1, 0) =
        (G (ζ, f (κ ζ)) (1, 0)).2 - ((G (ζ, f (κ ζ)) (1, 0)).1.re • (fieldJet Y f (κ ζ)).2.1 +
          (G (ζ, f (κ ζ)) (1, 0)).1.im • (fieldJet Y f (κ ζ)).2.2) := by
      rw [← mfderiv_mul_eq]
      exact congrArg (fun a : ℂ × ℂ => a.2 -
        (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (κ ζ)) (Y (κ ζ) * a.1))
          (h.inverse_normalDeriv_vertical hζ hf)
    rw [h4 f (hf0.trans_lt hf), h4 0 (by simpa), fieldJet_zero]
    set A := G (ζ, f (κ ζ)) (1, 0)
    have h5 : ‖A‖ ≤ K := h2 _ (mem_ball_zero_iff.2 (hf0.trans_lt hf))
    have h6 (a : ℝ) (b : ℂ) (ha : |a| ≤ ‖A.1‖) (hb : ‖b‖ ≤ ‖q‖) : ‖a • b‖ ≤ K * ‖q‖ := by
      rw [norm_smul]
      exact mul_le_mul ((ha.trans (norm_fst_le A)).trans h5) hb (norm_nonneg _) hK0
    set A₀ := G (ζ, (0 : v.Domain → ℂ) (κ ζ)) (1, 0)
    have h7 : ‖A.2 - A₀.2‖ ≤ K * ‖q‖ := (norm_snd_le (A - A₀)).trans (h3.trans (by
      rw [sub_zero]
      gcongr))
    have h8 := h6 A.1.re q.2.1 (abs_re_le_norm _) ((norm_fst_le _).trans (norm_snd_le q))
    have h9 := h6 A.1.im q.2.2 (abs_im_le_norm _) ((norm_snd_le _).trans (norm_snd_le q))
    have h10 : A.2 - (A.1.re • q.2.1 + A.1.im • q.2.2) - (A₀.2 - (A₀.1.re • (0 : ℂ × ℂ × ℂ).2.1 +
        A₀.1.im • (0 : ℂ × ℂ × ℂ).2.2)) = A.2 - A₀.2 - A.1.re • q.2.1 - A.1.im • q.2.2 := by
      simp only [Prod.snd_zero, Prod.fst_zero, smul_zero]
      ring
    rw [h10]
    linarith [norm_sub_le (A.2 - A₀.2 - A.1.re • q.2.1) (A.1.im • q.2.2),
      norm_sub_le (A.2 - A₀.2) (A.1.re • q.2.1)]
  · have h4 := hK (ζ, w) ⟨hζ, hw⟩ 1 le_rfl
    rw [norm_iteratedFDeriv_one] at h4
    refine ContinuousLinearMap.opNorm_le_bound _ hK0 fun c => ?_
    have h5 : ‖((0, c) : ℂ × ℂ)‖ = ‖c‖ := by simp [Prod.norm_def]
    refine ((fderiv ℝ G (ζ, w) (0, c)).le_opNorm (1, 0)).trans ?_
    rw [hp, mul_one]
    exact ((fderiv ℝ G (ζ, w)).le_opNorm _).trans (by rw [h5]; gcongr)

end Boxes

namespace RegularCurve

/-- **The translation moves the graph** of a small function along a normal field. -/
theorem isTranslation_graphQuotient (C : RegularCurve α J) {ι : Type*} {r : ℝ} {x₀ : ι → M}
    {κ : ι → ℂ → C.curve.Domain} {Ω : ι → Set ℂ}
    (hbox : ∀ j, IsNormalBox α J E C.curve C.frame C.field r (x₀ j) (κ j) (Ω j))
    (hcover : C.curve.interior ⊆ ⋃ j, κ j '' Ω j) {f : C.curve.Domain → ℂ}
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f C.curve.interior)
    (hfr : ∀ z ∈ C.curve.interior, ‖f z‖ < r) :
    C.IsTranslation E f fun z => graphQuotient α J E C.curve C.frame C.field f z (1, 0) := by
  have hv := C.isFramedCurve.isCurve.2.2.2.2.1
  have : T1Space (moved E C.curve (frameSection α J C.curve C.frame f ())).Domain :=
    inferInstanceAs (T1Space C.curve.Domain)
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩ <;>
    obtain ⟨j, ζ, hζ, rfl⟩ := mem_iUnion.1 (hcover hz)
  · exact ((hbox j).contMDiffAt_graphQuotient hζ hf (hfr _ hz) (v := C.curve)
      (u := moved E C.curve (frameSection α J C.curve C.frame f ())) (φ := id)
      contMDiffOn_id (mapsTo_id _) (fun _ _ => rfl) (isSmoothAlong_vertical
        (contMDiffOn_moved hbox hcover hv hf hfr) 1)).continuousAt.continuousWithinAt
  · have hD := (hbox j).isInvertible_normalDeriv hζ (hfr _ hz)
    refine ⟨((normalDeriv α J E C.curve C.frame C.field (κ j ζ) (f (κ j ζ))).inverse (1, 0)).1,
      (congrArg _ (Prod.ext ?_ ?_)).trans (hD.self_apply_inverse (1, 0))⟩
    · rfl
    rw [add_assoc, ← mfderiv_mul_eq]
    exact sub_add_cancel _ _

/-- The translation of the curve itself. -/
theorem IsTranslation.eq_normalQuotient {C : RegularCurve α J} (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (hE : IsLocalAddition E) {t : C.curve.Domain → ℂ}
    (h : C.IsTranslation E 0 t) {z : C.curve.Domain} (hz : z ∈ C.curve.interior) :
    t z = normalQuotient α J C.curve C.frame z (1, 0) := by
  have hv := C.isFramedCurve
  have hi := hv.injective_curveDeriv z hz
  have h0 : curveDeriv C.curve z 1 ≠ 0 := fun h => one_ne_zero (hi (h.trans (map_zero _).symm))
  have hh := hv.isCurve.2.2.2.2.2.1 z hz
  have hn := (hv.isTransverseFrame hα hJ).normalPart_ne_zero z ⟨hz, hi⟩
  obtain ⟨a, ha⟩ := h.2 z hz
  rw [Pi.zero_apply, normalDeriv_zero hE] at ha
  have h1 : t z + a.re • (fieldJet C.field 0 z).2.1 + a.im • (fieldJet C.field 0 z).2.2 = t z := by
    simp [fieldJet_zero]
  rw [h1] at ha
  rw [normalQuotient, ← ha, map_add, normalPart_curveDeriv hα hJ hh h0, zero_add, ← normalQuotient,
    normalQuotient_complexLine hα hJ hh, normalQuotient, ← quotientMap_apply,
    quotientMap_self hα hJ _ hn, mul_one]

variable [CompactSpace M] [T2Space M]

/-- The integral of the translation of the curve against the weight is not zero. -/
theorem IsTranslation.integral_ne_zero {C : RegularCurve α J} {t : C.curve.Domain → ℂ}
    (ht : C.IsTranslation E 0 t) (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hJ : IsCompatibleStructure α J) (hE : IsLocalAddition E) (h0 : ¬ IsOrbitCylinder α C.curve) :
    ∫ z : surface C.curve, (C.weight z * t z).re
      ∂(surfaceMetric C.isFramedCurve.isSurfaceField).volume ≠ 0 := fun h => by
  have hv := C.isFramedCurve
  have hT := hv.isTransverseFrame hα hJ
  obtain ⟨t', ht', ht0, htq⟩ := hT.exists_translationFunction (J := ⟨J, hJ⟩) hα hn
  have htq' (z) (hz : z ∈ C.curve.interior) :
      t' z = normalQuotient α J C.curve C.frame z (1, 0) :=
    htq z ⟨hz, hv.injective_curveDeriv z hz⟩
  obtain ⟨z₀, θ, -, -, hθs, -, hθq⟩ := hT.exists_chartPairing_ne_zero (J := ⟨J, hJ⟩) hα hn
    hv.isCriticalFamily h0
  refine hθq ((chartPairing_congr hθs (g := 0) fun z hz => ?_).trans (by simp [chartPairing]))
  rw [← htq z hz]
  refine C.isRegularTerm.eq_zero hv.isSurfaceField hv.isSurfacePotential
    hv.isNondegeneratePotential ht' ht0 (Eq.trans (integral_congr_ae (.of_forall fun z => ?_)) h)
      hz.1
  simp only [htq' z z.2, ht.eq_normalQuotient hα hJ hE z.2]

/-- **The integrals of the translations have the same sign** for the curve and for the graphs near
it. -/
theorem exists_forall_translation_pos (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hJ : IsCompatibleStructure α J) (hE : IsLocalAddition E) (C : RegularCurve α J)
    (h0 : ¬ IsOrbitCylinder α C.curve) :
    ∃ r₀ > 0, ∀ f : C.curve.Domain → ℂ, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f C.curve.interior →
      (∀ z ∈ C.curve.interior, ‖fieldJet C.field f z‖ ≤ r₀) →
        ∃ t t' : C.curve.Domain → ℂ, C.IsTranslation E 0 t ∧ C.IsTranslation E f t' ∧
          0 < (∫ z : surface C.curve, (C.weight z * t z).re
              ∂(surfaceMetric C.isFramedCurve.isSurfaceField).volume) *
            ∫ z : surface C.curve, (C.weight z * t' z).re
              ∂(surfaceMetric C.isFramedCurve.isSurfaceField).volume := by
  have hv := C.isFramedCurve
  obtain ⟨r, n, x₀, κ, Ω, hr, hbox, hcover⟩ := exists_isNormalBox hα hn hJ hE hv
  choose K hK using fun j => (hbox j).exists_norm_graphQuotient_sub_le
  set μ := (surfaceMetric hv.isSurfaceField).volume
  let q (f : C.curve.Domain → ℂ) (z : C.curve.Domain) : ℂ :=
    graphQuotient α J E C.curve C.frame C.field f z (1, 0)
  let Φ (t : C.curve.Domain → ℂ) : ℝ := ∫ z : surface C.curve, (C.weight z * t z).re ∂μ
  have hq0 : C.IsTranslation E 0 (q 0) :=
    C.isTranslation_graphQuotient hbox hcover contMDiffOn_const fun z _ => by simpa
  have hΦ : Φ (q 0) ≠ 0 := hq0.integral_ne_zero hα hn hJ hE h0
  have hW := memLp_of_tsupport_subset hv.isSurfaceField C.continuous_weight C.tsupport_subset 1
  set W : ℝ := ∫ z : surface C.curve, ‖C.weight z‖ ∂μ
  have hint {t : C.curve.Domain → ℂ} (ht : ContinuousOn t C.curve.interior) :
      Integrable (fun z : surface C.curve => (C.weight z * t z).re) μ := by
    have h1 : Continuous fun z : surface C.curve => t z := ht.domRestrict
    exact (((C.continuous_weight.comp continuous_subtype_val).mul
      h1).integrable_of_hasCompactSupport
        (hasCompactSupport_surface C.tsupport_subset).mul_right).re
  set B := ∑ j, |K j|
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨r₀, hr₀, hr₀r, hr₀B⟩ : ∃ r₀ > 0, r₀ < r ∧ B * r₀ * W < |Φ (q 0)| := by
    have h1 : Tendsto (fun r₀ => B * r₀ * W) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_const.mul continuous_id).mul continuous_const).tendsto' 0 0 (by simp)
        |>.mono_left nhdsWithin_le_nhds
    obtain ⟨r₀, h2, h3, h4⟩ := ((h1.eventually_lt_const (abs_pos.2 hΦ)).and
      (Ioo_mem_nhdsGT hr)).exists
    exact ⟨r₀, h3, h4, h2⟩
  refine ⟨r₀, hr₀, fun f hf hfr => ?_⟩
  have hq : C.IsTranslation E f (q f) := C.isTranslation_graphQuotient hbox hcover hf fun z hz =>
    ((norm_fst_le (fieldJet C.field f z)).trans (hfr z hz)).trans_lt hr₀r
  refine ⟨q 0, q f, hq0, hq, ?_⟩
  have h1 : |Φ (q f) - Φ (q 0)| ≤ B * r₀ * W := by
    rw [← integral_sub (hint hq.1) (hint hq0.1), ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((memLp_one_iff_integrable.1 hW).norm.const_mul _)
      (.of_forall fun z => ?_)
    obtain ⟨j, ζ, hζ, hz⟩ := mem_iUnion.1 (hcover z.2)
    rw [← sub_re, ← mul_sub, mul_comm]
    refine (abs_re_le_norm _).trans ((norm_mul _ _).trans_le
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
    have h2 := hK j ζ hζ f
    rw [hz] at h2
    have h3 : |K j| ≤ B :=
      Finset.single_le_sum (f := fun j => |K j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    exact (h2 ((hfr z z.2).trans_lt hr₀r)).trans
      (mul_le_mul ((le_abs_self _).trans h3) (hfr z z.2) (norm_nonneg _) hB0)
  have h2 := abs_lt.1 (h1.trans_lt hr₀B)
  rcases hΦ.lt_or_gt with h | h
  · rw [abs_of_neg h] at h2
    exact mul_pos_of_neg_of_neg h (by linarith)
  · rw [abs_of_pos h] at h2
    exact mul_pos h (by linarith)

end RegularCurve

end EmbeddedContact
