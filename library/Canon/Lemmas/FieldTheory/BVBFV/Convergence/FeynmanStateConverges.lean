/-
Convergence of the Feynman integrals of a BF-like theory.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.LocalIntegrability
import Canon.Lemmas.FieldTheory.BVBFV.TopForm

/-!
# Convergence of the Feynman integrals

For the forms given by a gauge fixing all integrals in the state of a BF-like theory converge
absolutely.  Instead of the compactified configuration spaces the proof uses centred coordinates
at every configuration and the bound of a form of top degree by the scales of the configuration.

* `BVBFV.isConfigurationIntegrable_regular`: products of regular factors are integrable.
* `BVBFV.feynmanStateConverges_gaugeData`: the integrals of the state converge.
-/

open MeasureTheory Module Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k m : ℕ} {P : PolarisedManifold n} {G : GaugeData n P.M P.N}

/-- The configurations with a bulk point of height zero form a null set. -/
theorem volume_height_eq_zero (v : Fin k) :
    volume {u : ConfigurationVector n k m | u.1 v 0 = 0} = 0 := by
  have := isAddHaarMeasure_volume_configurationVector (n := n) (k := k) (m := m)
  let ℓ : ConfigurationVector n k m →ₗ[ℝ] ℝ := ((EuclideanSpace.proj (0 : Fin (n + 1))).comp
    (configurationPosition (Sum.inl v))).toLinearMap
  have hne : LinearMap.ker ℓ ≠ ⊤ := fun h => by
    have h1 := LinearMap.congr_fun (LinearMap.ker_eq_top.1 h)
      ((Pi.single v (EuclideanSpace.single 0 1), 0) : ConfigurationVector n k m)
    simp [ℓ, configurationPosition_inl] at h1
  refine le_antisymm ((measure_mono fun w hw => ?_).trans_eq
    (Measure.addHaar_submodule (volume : Measure (ConfigurationVector n k m)) _ hne)) bot_le
  simpa [ℓ, configurationPosition_inl] using hw

/-- The coordinates of the configurations of distinct points form a measurable set. -/
theorem measurableSet_configurationTarget (c : Fin k → P.M) (e : Fin m → P.N) :
    MeasurableSet (configurationTarget (n := n) c e) := by
  let A : Set (ConfigurationVector n k m) :=
    (univ.pi fun v => (extChartAt (𝓡∂ (n + 1)) (c v)).target) ×ˢ
      univ.pi fun b => (extChartAt (𝓡 n) (e b)).target
  have hA : MeasurableSet A :=
    (MeasurableSet.univ_pi fun v => Manifold.measurableSet_extChartAt_target _ (c v)).prod
      (MeasurableSet.univ_pi fun b => Manifold.measurableSet_extChartAt_target _ (e b))
  have h : configurationTarget (n := n) c e =
      {u | u ∈ A ∧ Function.Injective (bulkPoints P c u)} ∩
        {u | u ∈ A ∧ Function.Injective (boundaryPoints P e u)} := by
    ext u
    exact ⟨fun h => ⟨⟨⟨fun v _ => h.1 v, fun b _ => h.2.1 b⟩, h.2.2.1⟩,
      ⟨fun v _ => h.1 v, fun b _ => h.2.1 b⟩, h.2.2.2⟩,
      fun h => ⟨fun v => h.1.1.1 v (mem_univ v), fun b => h.1.1.2 b (mem_univ b), h.1.2, h.2.2⟩⟩
  rw [h]
  refine (measurableSet_injective hA _ fun v => ?_).inter
    (measurableSet_injective hA _ fun b => ?_)
  · exact (continuousOn_extChartAt_symm (c v)).comp
      ((continuous_apply v).comp continuous_fst).continuousOn fun u hu => hu.1 v (mem_univ v)
  · exact (continuousOn_extChartAt_symm (e b)).comp
      ((continuous_apply b).comp continuous_snd).continuousOn fun u hu => hu.2 b (mem_univ b)

/-- A constant times a product of regular factors is absolutely integrable over
configurations. -/
theorem isConfigurationIntegrable_regular (hincl : G.incl = P.incl)
    (heta : IsSmoothOnTwoPoints P G.eta) (L : List (PointFactor n k m P.M P.N))
    (hL : ∀ j ∈ L, j.IsRegular) (ς : ℂ) :
    IsConfigurationIntegrable P.orientation P.boundaryOrientation (fun x y w =>
      ς * (wedgeValue (L.map fun j => (⟨j.degree, j.value G x y⟩ :
        HomForm (ConfigurationVector n k m))) w : ℂ)) := by
  refine ⟨(Supplements.isTopForm_mul (fun _ _ => ς) (Supplements.isTopForm_wedgeValue fun x y =>
    L.map fun j => ⟨j.degree, j.value G x y⟩)).isConfigurationForm, fun c e => ?_⟩
  set f := configurationIntegrand P.orientation P.boundaryOrientation (fun x y w =>
    ς * (wedgeValue (L.map fun j => (⟨j.degree, j.value G x y⟩ :
      HomForm (ConfigurationVector n k m))) w : ℂ)) c e
  let Q : Set (ConfigurationVector n k m) :=
    (univ.pi fun v => extChartAt (𝓡∂ (n + 1)) (c v) ''
        tsupport ((Manifold.chartPartition (𝓡∂ (n + 1)) P.M).1 (c v))) ×ˢ
      (univ.pi fun b => extChartAt (𝓡 n) (e b) ''
        tsupport ((Manifold.chartPartition (𝓡 n) P.N).1 (e b)))
  have hsrcM : ∀ v, tsupport ((Manifold.chartPartition (𝓡∂ (n + 1)) P.M).1 (c v)) ⊆
      (extChartAt (𝓡∂ (n + 1)) (c v)).source := fun v => by
    rw [extChartAt_source]
    exact (Manifold.chartPartition (𝓡∂ (n + 1)) P.M).2 (c v)
  have hsrcN : ∀ b, tsupport ((Manifold.chartPartition (𝓡 n) P.N).1 (e b)) ⊆
      (extChartAt (𝓡 n) (e b)).source := fun b => by
    rw [extChartAt_source]
    exact (Manifold.chartPartition (𝓡 n) P.N).2 (e b)
  have hQ : IsCompact Q :=
    (isCompact_univ_pi fun v => (isClosed_tsupport _).isCompact.image_of_continuousOn
      ((continuousOn_extChartAt (c v)).mono (hsrcM v))).prod
    (isCompact_univ_pi fun b => (isClosed_tsupport _).isCompact.image_of_continuousOn
      ((continuousOn_extChartAt (e b)).mono (hsrcN b)))
  have hQt : ∀ u ∈ Q, (∀ v, u.1 v ∈ (extChartAt (𝓡∂ (n + 1)) (c v)).target) ∧
      ∀ b, u.2 b ∈ (extChartAt (𝓡 n) (e b)).target := by
    intro u hu
    refine ⟨fun v => ?_, fun b => ?_⟩
    · obtain ⟨x, hx, hxu⟩ := hu.1 v (mem_univ _)
      exact hxu ▸ (extChartAt (𝓡∂ (n + 1)) (c v)).map_source (hsrcM v hx)
    · obtain ⟨x, hx, hxu⟩ := hu.2 b (mem_univ _)
      exact hxu ▸ (extChartAt (𝓡 n) (e b)).map_source (hsrcN b hx)
  have hzero : ∀ u ∈ configurationTarget c e \ (configurationTarget c e ∩ Q), f u = 0 := by
    rintro u ⟨hu, hnu⟩
    have hnQ : u ∉ Q := fun h => hnu ⟨hu, h⟩
    have hw : ((∏ v, (Manifold.chartPartition (𝓡∂ (n + 1)) P.M).1 (c v) (bulkPoints P c u v)) *
        ∏ b, (Manifold.chartPartition (𝓡 n) P.N).1 (e b) (boundaryPoints P e u b)) = 0 := by
      by_contra hne
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
      refine hnQ ⟨fun v _ => ⟨_, subset_tsupport _
        (Finset.prod_ne_zero_iff.1 h1 v (Finset.mem_univ _)), ?_⟩, fun b _ => ⟨_,
          subset_tsupport _ (Finset.prod_ne_zero_iff.1 h2 b (Finset.mem_univ _)), ?_⟩⟩
      · exact (extChartAt (𝓡∂ (n + 1)) (c v)).right_inv (hu.1 v)
      · exact (extChartAt (𝓡 n) (e b)).right_inv (hu.2.1 b)
    simp only [f, configurationIntegrand]
    rw [show ((∏ v, (Manifold.chartPartition (𝓡∂ (n + 1)) P.M).1 (c v)
        ((extChartAt (𝓡∂ (n + 1)) (c v)).symm (u.1 v))) *
      ∏ b, (Manifold.chartPartition (𝓡 n) P.N).1 (e b)
        ((extChartAt (𝓡 n) (e b)).symm (u.2 b))) = 0 from hw]
    simp
  have hloc : ∀ u₀ ∈ Q, ∃ t ∈ 𝓝[Q] u₀, IntegrableOn f (configurationTarget c e ∩ t) := by
    intro u₀ hu₀
    obtain ⟨s, hs, hsnhds, ⟨K⟩⟩ := exists_centring P c e (hQt u₀ hu₀).1 (hQt u₀ hu₀).2
    have hQA : Q ⊆ {u : ConfigurationVector n k m | ∀ v, u.1 v ∈ range (𝓡∂ (n + 1))} :=
      fun u hu v => extChartAt_target_subset_range (c v) ((hQt u hu).1 v)
    refine ⟨s, nhdsWithin_mono _ hQA hsnhds, ?_⟩
    have hnull : volume (⋃ v : Fin k, {u : ConfigurationVector n k m | u.1 v 0 = 0}) = 0 :=
      measure_iUnion_null fun v => volume_height_eq_zero v
    refine ((integrableOn_configurationIntegrand_separatedSet hs K hincl heta L hL ς).union
      (show IntegrableOn f (⋃ v : Fin k, {u : ConfigurationVector n k m | u.1 v 0 = 0}) from
        ?_)).mono_set ?_
    · rw [IntegrableOn, Measure.restrict_eq_zero.2 hnull]
      exact integrable_zero_measure
    · rintro u ⟨hu, hus⟩
      by_cases h : ∀ v, u.1 v 0 ≠ 0
      · exact Or.inl ⟨hus, hu.2.2.1, hu.2.2.2, h⟩
      · push Not at h
        exact Or.inr (mem_iUnion.2 h)
  have hall : IntegrableOn f (configurationTarget c e ∩ Q) :=
    hQ.induction_on (p := fun t => IntegrableOn f (configurationTarget c e ∩ t) volume)
      (by simp) (fun t t' htt' h => h.mono_set (inter_subset_inter_right _ htt'))
      (fun t t' h h' => by rw [inter_union_distrib_left]; exact h.union h') hloc
  exact hall.of_forall_sdiff_eq_zero (measurableSet_configurationTarget c e) hzero

/-- **Convergence of the Feynman integrals**: with the forms of a gauge fixing all integrals in
the state of a BF-like theory converge absolutely. -/
theorem feynmanStateConverges_gaugeData (P : PolarisedManifold n) {ι : Type}
    (V : Interaction n P.M ι) (gf : GaugeFixing P) (c : ResidualBases gf) :
    FeynmanStateConverges V c.gaugeData P.orientation P.boundaryOrientation := by
  intro k τ l Pg hPg
  obtain ⟨L, ς, hL, heq⟩ := exists_graphIntegrand_eq (G := c.gaugeData)
    (fun r => (gf.repA _ (c.basisA r.1 r.2)).1.2.1)
    (fun r => (gf.repB _ (c.basisB r.1 r.2)).1.2.1) Pg hPg
  rw [funext fun x => funext fun y => funext fun w => heq x y w]
  exact isConfigurationIntegrable_regular rfl gf.isPropagator.1 L hL ς

end BVBFV
