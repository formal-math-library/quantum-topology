/-
Solutions of class L²_1 of equations on a punctured surface are smooth.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.WeakCoordinate
import Canon.Lemmas.FloerApplications.Taubes.Surface.SquareFredholm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SliceEquation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Parallel

/-!
# Solutions of class `L²_1` are smooth

On a punctured surface with a vector field `Y` without zeros we consider the equations
`df(Y) + i df(i Y) = R (z, f(z), df(Y), df(i Y))`.  The functions `R` depend only a little on the
derivatives.  In a coordinate a solution of class `L²_1` is a weak solution of an equation of the
same kind in the plane, so it is smooth after a change on a null set.

## Main results

* `EmbeddedContact.exists_isTermSolution_of_weakJet`: solutions of class `L²_1` are smooth.
-/

universe u

open Complex FarFloer.Taubes FloerAnalysis Filter MeasureTheory Metric Set
open FurtherProofs.InstantonKnot
open scoped ComplexConjugate ContDiff ENNReal Manifold Topology

noncomputable section

namespace EmbeddedContact

/-- A function that is almost everywhere equal to a continuous function near each point is almost
everywhere equal to a function that is near each point the continuous one. -/
theorem exists_forall_eqOn_of_ae_eq {X V : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [μ.IsOpenPosMeasure]
    [TopologicalSpace V] [T2Space V] {u : X → V} {U : X → Set X} {F : X → X → V}
    (hU : ∀ x, IsOpen (U x)) (hx : ∀ x, x ∈ U x) (hF : ∀ x, ContinuousOn (F x) (U x))
    (h : ∀ x, u =ᵐ[μ.restrict (U x)] F x) : ∃ f : X → V, (∀ x, EqOn f (F x) (U x)) ∧ u =ᵐ[μ] f := by
  have h1 (x : X) : EqOn (fun x => F x x) (F x) (U x) := fun y hy => by
    refine Measure.eqOn_open_of_ae_eq (μ := μ) (U := U x ∩ U y) ?_ ((hU x).inter (hU y))
      ((hF y).mono inter_subset_right) ((hF x).mono inter_subset_left) ⟨hy, hx y⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left (h x),
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (h y)] with z h1 h2
    rw [← h1, h2]
  refine ⟨fun x => F x x, h1, ae_iff.2 (measure_null_of_locally_null _ fun x _ =>
    ⟨_, inter_mem_nhdsWithin _ ((hU x).mem_nhds (hx x)), ?_⟩)⟩
  have h2 := h x
  rw [EventuallyEq, ae_restrict_iff' (hU x).measurableSet, ae_iff] at h2
  refine measure_mono_null (fun z hz => ?_) h2
  simp only [mem_ofPred_eq, Classical.not_imp]
  exact ⟨hz.2, fun e => hz.1 (e.trans (h1 x hz.2).symm)⟩

variable {M : Type u} {v : Parametrisation M} [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
  {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {Y : v.Domain → ℂ} (hY : IsSurfaceField v σ l Y)

/-- **Solutions of class `L²_1` are smooth.** -/
theorem exists_isTermSolution_of_weakJet [CompactSpace v.Domain] : ∃ ε > 0, ∀ (K : ℝ)
    (R : v.Domain → ℂ × ℂ × ℂ → ℂ), IsFullTerm v Y K ε R → ∀ k : SobolevField hY,
      (∀ᵐ z : surface v ∂(surfaceMetric hY).volume,
        (weakJet hY k z).2.1 + I * (weakJet hY k z).2.2 = R z (weakJet hY k z)) →
      ∃ f, IsTermSolution v Y R f ∧
        ∀ᵐ z : surface v ∂(surfaceMetric hY).volume, weakJet hY k z = fieldJet Y f z := by
  obtain ⟨ε, hε, h⟩ := exists_forall_contDiffOn_ae_eq
  obtain ⟨ρ, K₁, hρ, hd⟩ := exists_forall_isCoordinate_ball hY
  refine ⟨ε / 2, by positivity, fun K R hR k hk => ?_⟩
  -- smoothness in coordinate discs
  have key (z₀ : surface v) : ∃ (Ψ : ℂ → v.Domain) (b : ℂ → ℂ) (g : ℂ → ℂ),
      IsCoordinate v Y Ψ b (ball 0 (ρ / 2)) ∧ InjOn Ψ (ball 0 (ρ / 2)) ∧ Ψ 0 = z₀ ∧
      ContDiffOn ℝ ∞ g (ball 0 (ρ / 2)) ∧
      (∀ᵐ z : surface v ∂(surfaceMetric hY).volume, ∀ ζ ∈ ball (0 : ℂ) (ρ / 2), Ψ ζ = z →
        (weakJet hY k z).1 = g ζ) ∧
      ∀ ζ ∈ ball (0 : ℂ) (ρ / 2), fderiv ℝ g ζ 1 + I * fderiv ℝ g ζ I =
        coordinateTerm Ψ b R (equivRealProdCLM ζ, discJet g ζ) := by
    obtain ⟨Ψ, b, hΨ, h0, hi, hb⟩ := hd z₀ z₀.2
    have l1 : ball (0 : ℂ) (ρ / 2) ⊆ ball 0 ρ := ball_subset_ball (by linarith)
    have hΨ' := hΨ.mono isOpen_ball l1
    have hi' := hi.mono l1
    have hK₁ : 0 ≤ K₁ := (norm_nonneg _).trans (hb 0 (mem_ball_self hρ)).1
    obtain ⟨K', hS⟩ := hR.exists_isSmallTerm hρ hΨ hb
    obtain ⟨Φ, hΦ, hq⟩ :=
      exists_quasiMeasurePreserving hY hΨ' hi' ⟨0, mem_ball_self (by positivity)⟩
    obtain ⟨hJ, hs, ht⟩ := hasWeakPartial_coordinateJet hY hΨ' hi' hK₁
      (fun ζ hζ => ⟨(hb ζ (l1 hζ)).1, (hb ζ (l1 hζ)).2.1⟩) hΦ hq k
    have hU : IsOpen (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) (ρ / 2)) :=
      isOpen_ball.preimage equivRealProdCLM.symm.continuous
    have hmp : MeasurePreserving equivRealProdCLM.symm
        (MeasureTheory.volume.restrict (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) (ρ / 2)))
        (MeasureTheory.volume.restrict (ball 0 (ρ / 2))) :=
      (volume_preserving_equiv_real_prod.symm measurableEquivRealProd).restrict_preimage
        measurableSet_ball
    have k2 : ∀ᵐ x ∂MeasureTheory.volume.restrict
        (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) (ρ / 2)),
          (coordinateJet hY b Φ k x).2.1 + I * (coordinateJet hY b Φ k x).2.2 =
            coordinateTerm Ψ b R (x, coordinateJet hY b Φ k x) := by
      refine hmp.quasiMeasurePreserving.ae (p := fun ζ =>
        (turnJet (conj (b ζ)) (weakJet hY k (Φ ζ))).2.1 +
          I * (turnJet (conj (b ζ)) (weakJet hY k (Φ ζ))).2.2 =
            b ζ * R (Ψ ζ) (turnJet (conj (b ζ))⁻¹ (turnJet (conj (b ζ)) (weakJet hY k (Φ ζ))))) ?_
      filter_upwards [hq.ae hk, ae_restrict_mem measurableSet_ball] with ζ h1 h2
      rw [turnJet_add_I_mul, h1, hΦ ζ h2, turnJet_turnJet,
        inv_mul_cancel₀ ((map_ne_zero conj).2 (hΨ'.ne_zero h2)), turnJet_one, conj_conj]
    obtain ⟨g, hg, hJg, -, -, he⟩ := h hU hS.contDiffOn (fun x hx =>
        ⟨fun P => (hS.slope_le x hx P).trans_eq (by ring), hS.fderiv_le x hx⟩)
      (fun Q hQ _ => ⟨hJ.fst.mono_measure (Measure.restrict_mono hQ le_rfl),
        hJ.snd.fst.mono_measure (Measure.restrict_mono hQ le_rfl),
        hJ.snd.snd.mono_measure (Measure.restrict_mono hQ le_rfl)⟩) hs ht k2
    have k3 : equivRealProdCLM ⁻¹' (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) (ρ / 2)) =
        ball 0 (ρ / 2) := by
      ext ζ
      rw [mem_preimage, mem_preimage, ContinuousLinearEquiv.symm_apply_apply]
    have hmp' : MeasurePreserving equivRealProdCLM
        (MeasureTheory.volume.restrict (ball (0 : ℂ) (ρ / 2)))
        (MeasureTheory.volume.restrict (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) (ρ / 2))) := by
      have k4 := volume_preserving_equiv_real_prod.restrict_preimage hU.measurableSet
      rwa [show measurableEquivRealProd ⁻¹' (equivRealProdCLM.symm ⁻¹' ball (0 : ℂ) (ρ / 2)) =
        ball 0 (ρ / 2) from k3] at k4
    have k4 (ζ w : ℂ) : fderiv ℝ (g ∘ equivRealProdCLM) ζ w =
        fderiv ℝ g (equivRealProdCLM ζ) (equivRealProdCLM w) :=
      DFunLike.congr_fun (equivRealProdCLM.comp_right_fderiv (f := g) (x := ζ)) w
    refine ⟨Ψ, b, g ∘ equivRealProdCLM, hΨ', hi', h0,
      hg.comp equivRealProdCLM.contDiff.contDiffOn fun ζ hζ => k3.ge hζ, ?_, fun ζ hζ => ?_⟩
    · have k5 := hmp'.quasiMeasurePreserving.ae hJg
      filter_upwards [ae_forall_of_ae hY hΨ' hi' k5] with z hz ζ hζ e
      have k6 := hz ζ hζ e
      have k7 : Φ ζ = z := Subtype.ext ((hΦ ζ hζ).trans e)
      rw [coordinateJet, ContinuousLinearEquiv.symm_apply_apply, k7] at k6
      exact k6
    · have k5 := he (equivRealProdCLM ζ) (k3.ge hζ)
      have k6 : equivRealProdCLM 1 = (1, 0) := by simp
      have k7 : equivRealProdCLM I = (0, 1) := by simp
      rw [discJet, k4, k4, k6, k7]
      exact k5
  choose Ψ b g hΨ hi h0 hg hk' he using key
  have hm (z₀ : surface v) : (0 : ℂ) ∈ ball (0 : ℂ) (ρ / 2) := mem_ball_self (by positivity)
  choose Θ hΘ0 hΘ hΨΘ using fun z₀ => (hΨ z₀).exists_inverse (hm z₀)
  have hO (z₀ : surface v) : ∃ O : Set v.Domain, (∀ z ∈ O, Θ z₀ z ∈ ball (0 : ℂ) (ρ / 2) ∧
      ContinuousAt (Θ z₀) z ∧ Ψ z₀ (Θ z₀ z) = z) ∧ IsOpen O ∧ Ψ z₀ 0 ∈ O := by
    have k1 : ball (0 : ℂ) (ρ / 2) ∈ 𝓝 (Θ z₀ (Ψ z₀ 0)) := by
      rw [hΘ0]
      exact isOpen_ball.mem_nhds (hm z₀)
    refine eventually_nhds_iff.1 ?_
    filter_upwards [(hΘ z₀).continuousAt.eventually_mem k1,
      (contMDiffAt_iff_contMDiffAt_nhds (n := 0) (by simp)).1 ((hΘ z₀).of_le (by simp)), hΨΘ z₀]
        with z h1 h2 h3
    exact ⟨h1, h2.continuousAt, h3⟩
  choose O hO hOo hO0 using hO
  have := ChartedSpace.secondCountable_of_sigmaCompact ℂ (surface v)
  set U : surface v → Set (surface v) := fun z₀ => {z | (z : v.Domain) ∈ O z₀}
  have hU (z₀ : surface v) : IsOpen (U z₀) := (hOo z₀).preimage continuous_subtype_val
  have hUz (z₀ : surface v) : z₀ ∈ U z₀ := by
    have := hO0 z₀
    rwa [h0] at this
  obtain ⟨f₀, hf₀, hkf₀⟩ := exists_forall_eqOn_of_ae_eq (μ := (surfaceMetric hY).volume)
    (u := fun z => (weakJet hY k z).1) (F := fun z₀ z => g z₀ (Θ z₀ z)) hU hUz
    (fun z₀ z hz => (((hg z₀).continuousOn.continuousAt
      (isOpen_ball.mem_nhds (hO z₀ z hz).1)).comp (f := fun z : surface v => Θ z₀ z)
        ((hO z₀ z hz).2.1.comp continuous_subtype_val.continuousAt)).continuousWithinAt)
    fun z₀ => by
      filter_upwards [ae_restrict_of_ae (hk' z₀), ae_restrict_mem (hU z₀).measurableSet]
        with z h1 h2
      exact h1 _ (hO z₀ z h2).1 (hO z₀ z h2).2.2
  obtain ⟨f, rfl⟩ : ∃ f : v.Domain → ℂ, f₀ = fun z : surface v => f z :=
    ⟨Function.extend Subtype.val f₀ 0, funext fun z =>
      (Subtype.val_injective.extend_apply f₀ 0 z).symm⟩
  -- the function in a coordinate
  have h1 (z₀ : surface v) : f ∘ Ψ z₀ =ᶠ[𝓝 0] g z₀ := by
    filter_upwards [isOpen_ball.mem_nhds (hm z₀), ((hΨ z₀).contMDiffOn.continuousOn.continuousAt
      (isOpen_ball.mem_nhds (hm z₀))).eventually_mem ((hOo z₀).mem_nhds (hO0 z₀))] with ζ k1 k2
    have k3 := @hf₀ z₀ ⟨Ψ z₀ ζ, (hΨ z₀).mem_interior k1⟩ k2
    have k4 := hi z₀ (hO z₀ _ k2).1 k1 (hO z₀ _ k2).2.2
    exact k3.trans (congrArg (g z₀) k4)
  have h2 (z₀ : surface v) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f z₀ := by
    have k1 := (hΨ z₀).contMDiffAt (f := f) (hm z₀)
      (((hg z₀).contDiffAt (isOpen_ball.mem_nhds (hm z₀))).congr_of_eventuallyEq (h1 z₀))
    rwa [h0] at k1
  refine ⟨f, ⟨fun z hz => (h2 ⟨z, hz⟩).contMDiffWithinAt, fun z hz => ?_⟩, ?_⟩
  · set z₀ : surface v := ⟨z, hz⟩
    have k0 : z = Ψ z₀ 0 := (h0 z₀).symm
    have k1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (Ψ z₀ 0) := by
      rw [h0]
      exact (h2 z₀).mdifferentiableAt (by simp)
    have k2 := (hΨ z₀).operator_eq (T := 0) (hm z₀) k1
    have k3 : discJet (f ∘ Ψ z₀) 0 = discJet (g z₀) 0 := by
      rw [discJet, discJet, (h1 z₀).fderiv_eq, (h1 z₀).self_of_nhds]
    rw [(h1 z₀).fderiv_eq, he z₀ 0 (hm z₀), ← k3, discJet_comp (hΨ z₀) (hm z₀) k1,
      coordinateTerm] at k2
    simp only [ContinuousLinearEquiv.symm_apply_apply, turnJet_turnJet,
      inv_mul_cancel₀ ((map_ne_zero conj).2 ((hΨ z₀).ne_zero (hm z₀))), turnJet_one] at k2
    have k4 := mul_left_cancel₀ ((hΨ z₀).ne_zero (hm z₀)) k2
    rw [k0, k4]
    simp
  · have k1 : (MetricBundle.trivial (surfaceMetric hY) ℂ).IsSmooth fun z : surface v => f z :=
      MetricBundle.isSmooth_trivial.2 fun z => contMDiffAt_subtype_iff.2 (h2 z)
    exact weakJet_ae_eq hY ⟨k1, hkf₀,
      ((MetricBundle.isLocalJet_jet k).congr hkf₀ (ae_eq_refl _)).ae_eq k1.isLocalJet⟩

end EmbeddedContact
