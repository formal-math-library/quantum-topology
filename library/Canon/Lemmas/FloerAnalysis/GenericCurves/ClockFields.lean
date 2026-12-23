/-
Fields along a disc that are dual to clocks.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.KernelClocks
import Canon.Lemmas.FloerAnalysis.GenericCurves.KernelFields

/-!
# Fields that are dual to clocks

The kernel of the linearised equation of a disc in a symmetric product has as many clocks as
dimensions. We find smooth fields with compact support that are dual to them, up to a small error.
The linearised equation has small values at these fields.

## Main result

* `FloerAnalysis.GenericCurves.exists_clockField`
-/

open Complex FloerAnalysis.TR HeegaardFloer Manifold MeasureTheory Set SymmetricProductSpace
open Topology
open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

namespace FloerAnalysis.GenericCurves

/-- Integrals of linear functions of a field with compact support are continuous in the mean
square. -/
private theorem exists_forall_abs_integral_sub_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {R : Set ℂ} (hR : IsCompact R) {A : ℂ → E →L[ℝ] ℝ} (hA : ContinuousOn A R)
    (hA0 : ∀ z ∉ R, A z = 0) {δ : ℝ} (hδ : 0 < δ) : ∃ ε > 0, ∀ X Y : ℂ → E, ContinuousOn X R →
      ContinuousOn Y R → ∫ z in R, ‖X z - Y z‖ ^ 2 ≤ ε →
        |(∫ z, A z (X z)) - ∫ z, A z (Y z)| ≤ δ := by
  obtain ⟨C, hC⟩ := hR.exists_bound_of_continuousOn hA
  set m := volume.real R
  have hm : 0 ≤ m := measureReal_nonneg
  set a := δ / (2 * (m + 1))
  have ha : 0 < a := by positivity
  have ham : m * a ≤ δ / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  set b := C ^ 2 / (4 * a)
  have hb : 0 ≤ b := by positivity
  refine ⟨δ / (2 * (b + 1)), by positivity, fun X Y hX hY h => ?_⟩
  have h1 {X : ℂ → E} (hX : ContinuousOn X R) : IntegrableOn (fun z => A z (X z)) R ∧
      ∫ z, A z (X z) = ∫ z in R, A z (X z) :=
    ⟨(hA.clm_apply hX).integrableOn_compact hR, (setIntegral_eq_integral_of_forall_compl_eq_zero
      fun z hz => by rw [hA0 z hz, zero_apply]).symm⟩
  have h2 : IntegrableOn (fun z => a + b * ‖X z - Y z‖ ^ 2) R :=
    ContinuousOn.integrableOn_compact hR (by fun_prop)
  rw [(h1 hX).2, (h1 hY).2, ← integral_sub (h1 hX).1 (h1 hY).1, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le h2 ((ae_restrict_iff' hR.measurableSet).2
    (.of_forall fun z hz => ?_))).trans ?_
  · rw [← map_sub]
    refine ((A z).le_of_opNorm_le (hC z hz) _).trans ?_
    have h3 : b * ‖X z - Y z‖ ^ 2 * (4 * a) = (C * ‖X z - Y z‖) ^ 2 := by
      simp only [b]
      field_simp
    nlinarith [sq_nonneg (C * ‖X z - Y z‖ - 2 * a)]
  · rw [integral_add (continuousOn_const.integrableOn_compact hR)
      (ContinuousOn.integrableOn_compact hR (by fun_prop)), integral_const_mul, setIntegral_const,
      smul_eq_mul]
    have h3 : b * (δ / (2 * (b + 1))) ≤ δ / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
      nlinarith
    linarith [mul_le_mul_of_nonneg_left h hb]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Tα Tβ : Set (SymmetricProductSpace S d)}
  {x y : SymmetricProductSpace S d} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace S d)} {ρ R : ℝ}
  {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {ξ : StripSections d p}
  {K : Set S}

/-- **Fields dual to the clocks** of the kernel of the linearised equation, up to a small error. -/
theorem exists_clockField (hp : 2 < p) (hp' : p ≠ ⊤) (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hΦ : IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
      (chartLead Φ fun _ => complexStructurePath _) (chartZero Φ fun _ => complexStructurePath _))
    (hsm : IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) u)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) u x y) (hξ : IsSectionOf Φ ρ ξ u)
    [FiniteDimensional ℝ (linearisation Φ (complexStructurePath _) ξ).ker] {n : ℕ}
    (hn : Module.finrank ℝ (linearisation Φ (complexStructurePath _) ξ).ker = n)
    {φ : Fin n → OpenPartialHomeomorph S ℂ} {c : Fin n → ℂ} {r : Fin n → ℝ}
    {α β : Fin n → ℝ → ℝ} {e : Fin n → ℂ}
    (hc : ∀ i, IsStripClock (fun ζ => stripForm u (ζ.re, ζ.im)) K (φ i) (c i) (r i) (α i) (β i))
    (hker : ∀ η : StripSections d p, linearisation Φ (complexStructurePath _) ξ η = 0 →
      (∀ i, ∫ ζ : ℂ, ⟪(α i ζ.re * β i ζ.im) • e i, pointVelocity Φ (φ i) (c i) (r i)
        ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) (CR.rep η (ζ.re, ζ.im))⟫ = 0) → η = 0)
    {Z : Set (ℝ × ℝ)} (hZ : Z.Finite) {δ : ℝ} (hδ : 0 < δ) (i : Fin n) :
    ∃ X : ℝ × ℝ → Fin d → ℂ, ContDiff ℝ ∞ X ∧ HasCompactSupport X ∧
      (∀ t : ℝ, X (0, t) ∈ realVectors d ∧ X (1, t) ∈ realVectors d) ∧
      (∀ q ∈ Z, ∀ᶠ q' in 𝓝 q, X q' = 0) ∧
      ∫ q in strip, ‖linearExpr Φ (complexStructurePath _) (CR.rep ξ) X q‖ ^ 2 ≤ δ ∧
      ∀ k, |(∫ ζ : ℂ, ⟪(α k ζ.re * β k ζ.im) • e k, pointVelocity Φ (φ k) (c k) (r k)
        ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)) (X (ζ.re, ζ.im))⟫) - if k = i then 1 else 0| ≤ δ := by
  obtain ⟨η, hη, hηi⟩ := exists_forall_integral_eq h hξ hn hc hker i
  let Q (k : Fin n) : Set ℂ := tsupport (α k) ×ℂ tsupport (β k)
  have hQ (k : Fin n) : IsCompact (Q k) := (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    ((hc k).tsupport_subset.trans Ioo_subset_Icc_self)).reProdIm (hc k).hasCompactSupport
  have hη' : ContinuousOn (fun ζ : ℂ => CR.rep η (ζ.re, ζ.im)) (⋃ k, Q k) := fun ζ hζ => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 hζ
    exact (continuousAt_rep η ((hc k).tsupport_subset hk.1)).continuousWithinAt
  -- the clocks depend on a field over a compact part of the strip
  choose ε hε hεX using fun k => exists_forall_abs_integral_sub_le (hQ k)
    (A := fun ζ : ℂ => (innerSL ℝ ((α k ζ.re * β k ζ.im) • e k)).comp (pointVelocity Φ (φ k) (c k)
      (r k) ((ζ.re, ζ.im), CR.rep ξ (ζ.re, ζ.im)))) (fun ζ hζ => by
      have h1 : ContinuousAt (fun ζ : ℂ => innerSL ℝ ((α k ζ.re * β k ζ.im) • e k)) ζ :=
        (innerSL ℝ).continuous.continuousAt.comp (((((hc k).contDiff_re.continuous.comp
          continuous_re).mul ((hc k).contDiff_im.continuous.comp continuous_im)).smul
            continuous_const).continuousAt)
      exact (h1.clm_comp (continuousAt_pointVelocity h hξ (hc k).mem_maximalAtlas
        (hc k).closedBall_subset ((hc k).tsupport_subset hζ.1)
          ((hc k).mem_onePoint ζ hζ.1 hζ.2))).continuousWithinAt) (fun ζ hζ => by
      have h1 : α k ζ.re * β k ζ.im = 0 := by
        by_contra h1
        exact hζ ⟨subset_tsupport _ (left_ne_zero_of_mul h1),
          subset_tsupport _ (right_ne_zero_of_mul h1)⟩
      ext
      simp [h1]) hδ
  obtain ⟨ε₀, ⟨hε₀, hε₀δ⟩, hε₀ε⟩ := ((Filter.eventually_mem_set.2 (Ioc_mem_nhdsGT hδ)).and
    (Filter.eventually_all.2 fun k => Ioc_mem_nhdsGT (hε k))).exists
  obtain ⟨X, hX, hXc, hXr, hXZ, h2, h3⟩ := exists_kernelField hp hp'
    isAlmostComplexPath_complexStructurePath h hΦ hsm hends hξ hη
    ((isCompact_iUnion hQ).image equivRealProdCLM.continuous) (by
      rintro _ ⟨ζ, hζ, rfl⟩
      obtain ⟨k, hk⟩ := mem_iUnion.1 hζ
      exact ⟨Ioo_subset_Icc_self ((hc k).tsupport_subset hk.1), mem_univ _⟩) hZ hε₀
  refine ⟨X, hX, hXc, hXr, hXZ, h2.trans hε₀δ, fun k => ?_⟩
  rw [← hηi k]
  have hX' : Continuous fun ζ : ℂ => X (ζ.re, ζ.im) := hX.continuous.comp (by fun_prop)
  have h4 := volume_preserving_equiv_real_prod.setIntegral_image_emb
    measurableEquivRealProd.measurableEmbedding (fun q => ‖X q - CR.rep η q‖ ^ 2) (⋃ k, Q k)
  exact hεX k _ _ hX'.continuousOn (hη'.mono (subset_iUnion Q k)) ((setIntegral_mono_set
    (((hX'.continuousOn.sub hη').norm.pow 2).integrableOn_compact (isCompact_iUnion hQ))
      (.of_forall fun ζ => sq_nonneg _) (subset_iUnion Q k).eventuallyLE).trans
        (h4.symm.trans_le (h3.trans (hε₀ε k).2)))

end FloerAnalysis.GenericCurves
