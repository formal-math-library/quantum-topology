/-
Coordinates in which a nearly holomorphic function is holomorphic.
-/
import Canon.Lemmas.BareCurves.Domains.CoordinateChange
import Canon.Lemmas.BareCurves.RealCharts
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Plane
import Canon.Lemmas.Kleinian.Deformation.Conjugate
import Canon.Lemmas.MeasurableRiemannMapping.ConformalPullback
import Canon.Lemmas.MeasurableRiemannMapping.LocalFactor

/-!
# Coordinates from a function

A function on an open set of a Riemann surface with `|∂̄a| ≤ k |∂a|` is holomorphic for a change of
coordinates of dilatation `k`, by the measurable Riemann mapping theorem.  If the function is real
for an antiholomorphic involution, the involution stays antiholomorphic.

## Main results

* `BareCurves.exists_coordinateChange`
-/

open MeasurableRiemann MeasureTheory Set StableMappingClass.Moduli Topology
open scoped ComplexConjugate ContDiff Manifold

noncomputable section

namespace BareCurves

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The image of an open set in the chart at a point. -/
def chartImage (V : Set X) (x : X) : Set ℂ := (chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' V

/-- The Beltrami coefficient of a function in the chart at a point, and zero off an open set. -/
def beltramiCoefficient (V : Set X) (a : X → ℂ) (x : X) : ℂ → ℂ :=
  (chartImage V x).indicator fun z =>
    wirtingerBar (a ∘ (chartAt ℂ x).symm) z / wirtinger (a ∘ (chartAt ℂ x).symm) z

theorem isOpen_chartImage {V : Set X} (hV : IsOpen V) (x : X) : IsOpen (chartImage V x) :=
  (chartAt ℂ x).isOpen_inter_preimage_symm hV

/-- The function `a` is **almost holomorphic** on an open set: at each point it is continuously
differentiable and `|∂̄a| ≤ k |∂a|` in the chart there. -/
structure IsAlmostHolomorphicOn (k : ℝ) (V : Set X) (a : X → ℂ) : Prop where
  isOpen : IsOpen V
  contDiffAt : ∀ x ∈ V, ContDiffAt ℝ 1 (a ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)
  norm_le : ∀ x ∈ V, ‖wirtingerBar (a ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)‖ ≤
    k * ‖wirtinger (a ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)‖

/-- The changes of charts are holomorphic. -/
theorem differentiableOn_transition [IsManifold 𝓘(ℂ) ω X] (x y : X) :
    DifferentiableOn ℂ ((chartAt ℂ x).symm ≫ₕ chartAt ℂ y)
      ((chartAt ℂ x).symm ≫ₕ chartAt ℂ y).source := fun _ hz =>
  (((mdifferentiable_chart y).mdifferentiableAt hz.2).comp _
    ((mdifferentiable_chart x).mdifferentiableAt_symm hz.1)
      ).differentiableAt.differentiableWithinAt

namespace IsAlmostHolomorphicOn

variable [IsManifold 𝓘(ℂ) ω X] {k : ℝ} {V : Set X} {a : X → ℂ} (h : IsAlmostHolomorphicOn k V a)
include h

/-- The conditions hold in all charts. -/
theorem contDiffAt_and_norm_le {x : X} {z : ℂ} (hz : z ∈ chartImage V x) :
    ContDiffAt ℝ 1 (a ∘ (chartAt ℂ x).symm) z ∧ ‖wirtingerBar (a ∘ (chartAt ℂ x).symm) z‖ ≤
      k * ‖wirtinger (a ∘ (chartAt ℂ x).symm) z‖ := by
  set y := (chartAt ℂ x).symm z
  set φ := (chartAt ℂ x).symm ≫ₕ chartAt ℂ y
  have hφz : z ∈ φ.source := ⟨hz.1, mem_chart_source ℂ y⟩
  have hφ : ContDiffAt ℂ ω φ z := ((differentiableOn_transition x y).contDiffOn
    φ.open_source).contDiffAt (φ.open_source.mem_nhds hφz)
  have heq : a ∘ (chartAt ℂ x).symm =ᶠ[𝓝 z] (a ∘ (chartAt ℂ y).symm) ∘ φ := by
    filter_upwards [φ.open_source.mem_nhds hφz] with w hw
    exact congrArg a ((chartAt ℂ y).left_inv hw.2).symm
  have h1 : ContDiffAt ℝ 1 (a ∘ (chartAt ℂ y).symm) (φ z) := h.contDiffAt y hz.2
  refine ⟨(h1.comp z ((hφ.restrict_scalars ℝ).of_le le_top)).congr_of_eventuallyEq heq, ?_⟩
  obtain ⟨h2, h3⟩ := wirtinger_congr heq
  obtain ⟨h4, h5⟩ := wirtinger_comp_holomorphic (h1.differentiableAt one_ne_zero)
    (hφ.differentiableAt (by simp))
  rw [h2, h3, h4, h5, norm_mul, norm_mul, RCLike.norm_conj, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.norm_le y hz.2) (norm_nonneg _)

theorem contDiffOn (x : X) : ContDiffOn ℝ 1 (a ∘ (chartAt ℂ x).symm) (chartImage V x) :=
  fun _ hz => (h.contDiffAt_and_norm_le hz).1.contDiffWithinAt

theorem aestronglyMeasurable (x : X) : AEStronglyMeasurable (beltramiCoefficient V a x) volume := by
  have hV := isOpen_chartImage h.isOpen x
  obtain ⟨h1, h2⟩ := continuousOn_wirtinger hV (h.contDiffOn x)
  exact (aestronglyMeasurable_indicator_iff hV.measurableSet).2
    ((h2.aestronglyMeasurable hV.measurableSet).aemeasurable.div
      (h1.aestronglyMeasurable hV.measurableSet).aemeasurable).aestronglyMeasurable

theorem norm_coefficient_le (hk : 0 ≤ k) (x : X) (z : ℂ) : ‖beltramiCoefficient V a x z‖ ≤ k := by
  by_cases hz : z ∈ chartImage V x
  · rw [beltramiCoefficient, indicator_of_mem hz, norm_div]
    exact div_le_of_le_mul₀ (norm_nonneg _) hk (h.contDiffAt_and_norm_le hz).2
  · rwa [beltramiCoefficient, indicator_of_notMem hz, norm_zero]

/-- The function solves the Beltrami equation of the coefficient. -/
theorem wirtingerBar_eq {x : X} {z : ℂ} (hz : z ∈ chartImage V x) :
    wirtingerBar (a ∘ (chartAt ℂ x).symm) z =
      beltramiCoefficient V a x z * wirtinger (a ∘ (chartAt ℂ x).symm) z := by
  rw [beltramiCoefficient, indicator_of_mem hz]
  by_cases h0 : wirtinger (a ∘ (chartAt ℂ x).symm) z = 0
  · have h1 := (h.contDiffAt_and_norm_le hz).2
    rw [h0, norm_zero, mul_zero, norm_le_zero_iff] at h1
    rw [h1, h0, mul_zero]
  · rw [div_mul_cancel₀ _ h0]

end IsAlmostHolomorphicOn

/-- The quotient of the derivatives of a function after a holomorphic map. -/
theorem wirtingerBar_div_of_eventuallyEq {g u w : ℂ → ℂ} {z : ℂ}
    (hu : DifferentiableAt ℝ u (w z)) (hw : DifferentiableAt ℂ w z) (hg : g =ᶠ[𝓝 z] u ∘ w) :
    wirtingerBar g z / wirtinger g z =
      wirtingerBar u (w z) / wirtinger u (w z) * (conj (deriv w z) / deriv w z) := by
  obtain ⟨h1, h2⟩ := wirtinger_congr hg
  obtain ⟨h3, h4⟩ := wirtinger_comp_holomorphic hu hw
  rw [h1, h2, h3, h4, mul_div_mul_comm]

/-- A `C¹` solution of a Beltrami equation is a holomorphic function of the normalised solution. -/
theorem differentiableOn_comp_symm_of_contDiffOn {k : ℝ} (h₀ : 0 ≤ k) (h₁ : k < 1) {g : ℂ → ℂ}
    {W : Set ℂ} (hW : IsOpen W) (hg : ContDiffOn ℝ 1 g W) {μ p : ℂ → ℂ}
    (hμ : AEStronglyMeasurable μ volume) (hb : ∀ᵐ z, ‖μ z‖ ≤ k)
    (h : ∀ z ∈ W, wirtingerBar g z = μ z * wirtinger g z) {F : ℂ ≃ₜ ℂ} (F0 : F 0 = 0)
    (F1 : F 1 = 1) (hF : HasWeakWirtinger F p fun z => μ z * p z) :
    DifferentiableOn ℂ (fun w => g (F.symm w)) (F '' W) := by
  obtain ⟨h2, h3⟩ := continuousOn_wirtinger hW hg
  have hmem {f : ℂ → ℂ} (hf : ContinuousOn f W) {K : Set ℂ} (hKW : K ⊆ W) (hK : IsCompact K) :
      MemLp f 2 (volume.restrict K) := by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hf.mono hKW)
    have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_ne_top
    exact MemLp.of_bound ((hf.mono hKW).aestronglyMeasurable hK.measurableSet) C
      ((ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ hC))
  have hparts {φ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ W) :=
    LowDimensionalTopology.TwistedHodge.integral_wirtinger_mul_eq_neg hW hg (hφ.of_le (by simp)) hc hs
  exact differentiableOn_comp_symm h₀ h₁ hW hg.continuousOn
    (fun K hKW hK => ⟨hmem h2 hKW hK, hmem h3 hKW hK⟩)
    (fun φ hφ hc hs => by rw [(hparts hφ hc hs).1, neg_neg])
    (fun φ hφ hc hs => by rw [(hparts hφ hc hs).2, neg_neg]) hμ hb (ae_of_all _ h) F0 F1 hF

variable [RiemannSurface X]

/-- **Coordinates from a function.** -/
theorem exists_coordinateChange {τ : X → X} (hτ : IsRealStructure τ) {k : ℝ} (h₀ : 0 ≤ k)
    (h₁ : k < 1) {V : Set X} {a : X → ℂ} (h : IsAlmostHolomorphicOn k V a)
    (hV : ∀ x, τ x ∈ V ↔ x ∈ V) (ha : ∀ x ∈ V, a (τ x) = conj (a x)) :
    ∃ c : CoordinateChange X, (∀ x, IsNormalisedQC k (c.map x)) ∧
      c.IsReal τ ∧ ∀ x ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (a ∘ c.toSurface.symm) (c.toSurface x) := by
  have hd {x : X} {z : ℂ} (hz : z ∈ chartImage V x) :
      DifferentiableAt ℝ (a ∘ (chartAt ℂ x).symm) z :=
    (h.contDiffAt_and_norm_le hz).1.differentiableAt one_ne_zero
  have hμ := fun x => h.aestronglyMeasurable x
  have hb := fun x => ae_of_all volume (h.norm_coefficient_le h₀ x)
  have hcomp {x : X} {u ν w : ℂ → ℂ} {z : ℂ} (hz : z ∈ (chartAt ℂ x).target)
      (hw : DifferentiableAt ℂ w z) (h1 : (chartAt ℂ x).symm z ∈ V → DifferentiableAt ℝ u (w z) ∧
        ν (w z) = wirtingerBar u (w z) / wirtinger u (w z) ∧
          a ∘ (chartAt ℂ x).symm =ᶠ[𝓝 z] u ∘ w)
      (h2 : (chartAt ℂ x).symm z ∉ V → ν (w z) = 0) :
      beltramiCoefficient V a x z = ν (w z) * (conj (deriv w z) / deriv w z) := by
    by_cases hzV : (chartAt ℂ x).symm z ∈ V
    · obtain ⟨h3, h4, h5⟩ := h1 hzV
      rw [beltramiCoefficient, indicator_of_mem (show z ∈ chartImage V x from ⟨hz, hzV⟩), h4,
        wirtingerBar_div_of_eventuallyEq h3 hw h5]
    · rw [beltramiCoefficient, indicator_of_notMem (fun h => hzV h.2), h2 hzV, zero_mul]
  choose F p F0 F1 hF using fun x => Kleinian.Teichmueller.exists_solution h₀ h₁ (hμ x) (hb x)
  let c : CoordinateChange X :=
    { map := F
      differentiableOn := fun x y => by
        set φ := (chartAt ℂ x).symm ≫ₕ chartAt ℂ y
        have hφ : DifferentiableOn ℂ φ φ.source := differentiableOn_transition x y
        refine differentiableOn_comp_symm_of_pullback (φ := φ) h₀ h₁ (hμ y) (hb y) (hμ x) (hb x)
          (F0 y) (F1 y) (hF y) (F0 x) (F1 x) (hF x) φ.open_source hφ φ.injOn
          (ae_of_all _ fun z hz => ?_)
        have hinv {w : ℂ} (hw : w ∈ φ.source) : (chartAt ℂ y).symm (φ w) = (chartAt ℂ x).symm w :=
          (chartAt ℂ y).left_inv hw.2
        have hmem : φ z ∈ (chartAt ℂ y).target := (chartAt ℂ y).map_source hz.2
        refine hcomp (u := a ∘ (chartAt ℂ y).symm) hz.1 (hφ.differentiableAt
          (φ.open_source.mem_nhds hz)) (fun hzV => ?_) fun hzV =>
            indicator_of_notMem (fun h => hzV (hinv hz ▸ h.2)) _
        have h1 : φ z ∈ chartImage V y := ⟨hmem, by rwa [mem_preimage, hinv hz]⟩
        refine ⟨hd h1, indicator_of_mem h1 _, ?_⟩
        filter_upwards [φ.open_source.mem_nhds hz] with w hw
        simp only [Function.comp_apply, hinv hw] }
  -- the involution in the new charts
  have hreal (x : X) : DifferentiableAt ℂ (fun w => conj (F (τ x) (chartAt ℂ (τ x) (τ
      ((chartAt ℂ x).symm ((F x).symm w)))))) (F x (chartAt ℂ x x)) := by
    set T := chartImage (τ ⁻¹' (chartAt ℂ (τ x)).source) x
    have hT : IsOpen T := isOpen_chartImage ((chartAt ℂ (τ x)).open_source.preimage hτ.continuous) x
    set θ : ℂ → ℂ := fun z => conj (chartAt ℂ (τ x) (τ ((chartAt ℂ x).symm z)))
    have hθ : DifferentiableOn ℂ θ T := fun z hz =>
      ((hτ.mdifferentiableAt_conj_comp
        ((mdifferentiable_chart (τ x)).mdifferentiableAt hz.2)).comp z
          ((mdifferentiable_chart x).mdifferentiableAt_symm hz.1)
            ).differentiableAt.differentiableWithinAt
    have hi : InjOn θ T := fun z hz z' hz' h => (chartAt ℂ x).symm.injOn hz.1 hz'.1
      (hτ.involutive.injective ((chartAt ℂ (τ x)).injOn hz.2 hz'.2 ((starRingEnd ℂ).injective h)))
    have hinv {z : ℂ} (hz : z ∈ T) : (chartAt ℂ (τ x)).symm (conj (θ z)) =
        τ ((chartAt ℂ x).symm z) := by
      rw [Complex.conj_conj]
      exact (chartAt ℂ (τ x)).left_inv hz.2
    have hq := Kleinian.Deformation.measurePreserving_conj.quasiMeasurePreserving
    have h2 := differentiableOn_comp_symm_of_pullback (φ := θ) h₀ h₁
      (H := Complex.conjLIE.toHomeomorph.trans ((F (τ x)).trans Complex.conjLIE.toHomeomorph))
      (κ := fun w => conj (beltramiCoefficient V a (τ x) (conj w)))
      (Complex.continuous_conj.comp_aestronglyMeasurable
        ((hμ (τ x)).comp_quasiMeasurePreserving hq))
      ((hq.ae (hb (τ x))).mono fun z hz => by rwa [RCLike.norm_conj]) (hμ x) (hb x) (by simp [F0])
      (by simp [F1]) ((Kleinian.Deformation.hasWeakWirtinger_conj_conj (hF (τ x))).congr
        (Filter.EventuallyEq.refl _ _) (ae_of_all _ fun z => map_mul conj _ _)) (F0 x) (F1 x) (hF x)
      hT hθ hi (ae_of_all _ fun z hz => ?_)
    · have h3 : chartAt ℂ x x ∈ T := ⟨mem_chart_target ℂ x, by
        rw [mem_preimage, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
        exact mem_chart_source ℂ (τ x)⟩
      refine (h2.differentiableAt (((F x).isOpenMap _ hT).mem_nhds
        (mem_image_of_mem _ h3))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
      simp [θ]
    · refine hcomp (u := fun w => conj ((a ∘ (chartAt ℂ (τ x)).symm) (conj w)))
        (ν := fun w => conj (beltramiCoefficient V a (τ x) (conj w))) hz.1
        (hθ.differentiableAt (hT.mem_nhds hz)) (fun hzV => ?_) fun hzV => ?_
      · have h3 : conj (θ z) ∈ chartImage V (τ x) := ⟨by
          rw [Complex.conj_conj]
          exact (chartAt ℂ (τ x)).map_source hz.2, by
          rw [mem_preimage, hinv hz]
          exact (hV _).2 hzV⟩
        obtain ⟨h4, h5⟩ := Kleinian.Deformation.wirtinger_conj_conj (hd h3)
        refine ⟨?_, ?_, ?_⟩
        · exact Complex.conjCLE.differentiableAt.comp _ ((hd h3).comp _
            Complex.conjCLE.differentiableAt)
        · rw [h4, h5, beltramiCoefficient, indicator_of_mem h3, map_div₀]
        · filter_upwards [hT.mem_nhds hz, (isOpen_chartImage h.isOpen x).mem_nhds ⟨hz.1, hzV⟩]
            with w hw hwV
          simp only [Function.comp_apply, hinv hw]
          rw [ha _ hwV.2, Complex.conj_conj]
      · have h3 : conj (θ z) ∉ chartImage V (τ x) := fun h3 => hzV ((hV _).1 (hinv hz ▸ h3.2))
        show conj (beltramiCoefficient V a (τ x) (conj (θ z))) = 0
        rw [beltramiCoefficient, indicator_of_notMem h3, map_zero]
  refine ⟨c, fun x => ⟨F0 x, F1 x, _, p x, hμ x, hb x, hF x⟩, ⟨fun x => ?_, ?_, fun x => ?_⟩,
    fun x hx => ?_⟩
  · simp [hτ.involutive _]
  · exact c.toSurface.continuous.comp (hτ.continuous.comp c.toSurface.symm.continuous)
  · obtain ⟨x, rfl⟩ := c.toSurface.surjective x
    refine ((hreal x).mdifferentiableAt.comp (c.toSurface x) ((mdifferentiable_chart
      (I := 𝓘(ℂ)) (c.toSurface x)).mdifferentiableAt (mem_chart_source ℂ _))
        ).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt ℂ (c.toSurface x)).open_source.mem_nhds (mem_chart_source ℂ _)]
      with y hy
    show _ = conj (F (τ x) (chartAt ℂ (τ x) (τ ((chartAt ℂ x).symm ((F x).symm (F x
      (chartAt ℂ x y)))))))
    rw [(F x).symm_apply_apply, (chartAt ℂ x).left_inv hy]
    rfl
  · have h2 := differentiableOn_comp_symm_of_contDiffOn h₀ h₁ (isOpen_chartImage h.isOpen x)
      (h.contDiffOn x) (hμ x) (hb x) (fun z hz => h.wirtingerBar_eq hz) (F0 x) (F1 x) (hF x)
    have hx' := mem_chart_source ℂ x
    have h3 : chartAt ℂ x x ∈ chartImage V x := ⟨mem_chart_target ℂ x, by
      rwa [mem_preimage, (chartAt ℂ x).left_inv hx']⟩
    have h4 := (h2.differentiableAt (((F x).isOpenMap _ (isOpen_chartImage h.isOpen x)).mem_nhds
      (mem_image_of_mem _ h3))).mdifferentiableAt
    refine (h4.comp (c.toSurface x) ((mdifferentiable_chart (I := 𝓘(ℂ)) (c.toSurface x)
      ).mdifferentiableAt (mem_chart_source ℂ _))).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt ℂ (c.toSurface x)).open_source.mem_nhds (mem_chart_source ℂ _)]
      with y hy
    show a (c.toSurface.symm y) = a ((chartAt ℂ x).symm ((F x).symm (F x (chartAt ℂ x y))))
    rw [(F x).symm_apply_apply, (chartAt ℂ x).left_inv hy]
    rfl

end BareCurves

end
