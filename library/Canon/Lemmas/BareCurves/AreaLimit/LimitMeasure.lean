/-
The areas of maps that tend to a map tend to a measure on its domain.
-/
import Canon.Lemmas.BareCurves.AreaLimit.CloseForms
import Canon.Lemmas.BareCurves.AreaLimit.Convergence

/-!
# The limit of the areas

## Main results

* `BareCurves.IsApproach.exists_measure_le`: no area is lost.
* `BareCurves.exists_limitMeasure`: the areas of maps that tend to `u` off finitely many points tend
  to a measure on the domain of `u`, which does not depend on these points.
-/

open Filter Function Manifold MeasureTheory Module Set SkeinCount Topology TopologicalSpace
open scoped ContDiff

noncomputable section

/-- Fewer points are a stronger condition. -/
theorem SkeinCount.BareMap.approach_mono {X : Type} [TopologicalSpace X] {L : Set X} {u : BareMap L}
    {P Q : Finset u.carrier} (h : P ⊆ Q) : u.exactApproach P ≤ u.exactApproach Q :=
  biInf_mono fun _ hW => ⟨hW.1, (Finset.coe_subset.2 h).trans hW.2⟩

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {σ : SymplecticForm 𝓘(ℝ, E) X} {L : Set X} {w : X → V} {C r : ℝ}
  {u : BareMap L} {P Q : Finset u.carrier} {F G : Filter (Σ v : BareMap L, u.carrier → v.carrier)}
  {m : ∀ v : BareMap L, Measure v.carrier}

omit [FiniteDimensional ℝ V] in
theorem IsApproach.mono (hF : IsApproach σ w C r u P F) (h : P ⊆ Q) : IsApproach σ w C r u Q F :=
  { hF with le_approach := hF.le_approach.trans (BareMap.approach_mono h) }

omit [FiniteDimensional ℝ V] in
theorem IsApproach.sup (hF : IsApproach σ w C r u P F) (hG : IsApproach σ w C r u P G) :
    IsApproach σ w C r u P (F ⊔ G) :=
  { hF with le_approach := sup_le hF.le_approach hG.le_approach }

/-- **No area is lost.** -/
theorem IsApproach.exists_measure_le (hF : IsApproach σ w C r u P F)
    (ht : ∀ᶠ q in F, IsTameMap σ q.1 w C) (hm : ∀ᶠ q in F, IsAreaMeasure q.1 σ (m q.1)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ W : Set u.carrier, IsOpen W ∧ ↑P ⊆ W ∧ ∀ᶠ q in F, (m q.1).real (q.2 '' Wᶜ)ᶜ ≤ ε := by
  obtain ⟨A, hA, hAF⟩ := hF.exists_eventually_measure_le ht
  obtain ⟨W, hW, hPW, hWF⟩ := hF.exists_forall_measure_le ht (ε := ε / (A + 1)) (by positivity)
  refine ⟨W, hW, hPW, ?_⟩
  filter_upwards [hAF, hWF, hm] with q h1 h2 h3
  refine (h2 _ h3).trans ((mul_le_mul_of_nonneg_left (h1 _ h3) (by positivity)).trans ?_)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- **The limit of the areas** does not depend on the finite set. -/
theorem exists_limitMeasure {F : Finset u.carrier → Filter (Σ v : BareMap L, u.carrier → v.carrier)}
    (hF : ∀ P, IsApproach σ w C r u P (F P)) (ht : ∀ P, ∀ᶠ q in F P, IsTameMap σ q.1 w C)
    (hm : ∀ v : BareMap L, ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v.toFun → (∀ p, 0 ≤ areaDensity σ v p) →
      IsAreaMeasure v σ (m v)) :
    ∃ μ : Measure u.carrier, IsFiniteMeasure μ ∧ (ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun →
      (∀ p, 0 ≤ areaDensity σ u p) → μ = m u) ∧ ∀ P, ∃ Q : Finset u.carrier, P ⊆ Q ∧ μ ↑Q = 0 ∧
        ∀ f, Continuous f → tsupport f ⊆ (↑Q)ᶜ →
          Tendsto (fun q => ∫ x, pushed q.2 f x ∂(m q.1)) (F P) (𝓝 (∫ p, f p ∂μ)) := by
  have hm' : ∀ P, ∀ᶠ q in F P, IsAreaMeasure q.1 σ (m q.1) := fun P =>
    (ht P).mono fun q hq => hm q.1 hq.contMDiff hq.density_nonneg
  by_cases hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun ∧ ∀ p, 0 ≤ areaDensity σ u p
  · have hμ := hm u hu.1 hu.2
    have h1 := (isTameMap_zero hu.1 hu.2).nullSingletonClass hμ
    refine ⟨m u, hμ.1, fun _ _ => rfl, fun P =>
      ⟨P, subset_rfl, P.measure_zero _, fun f hf hfP => ?_⟩⟩
    obtain ⟨A, hA⟩ := (hF P).exists_hasBoundedEnergy (ht P) (hm' P)
    exact (hF P).tendsto_integral hA hu.1 hμ hf hfP
  by_cases hP : ∃ P, (F P).NeBot
  · obtain ⟨P₀, hP₀⟩ := hP
    obtain ⟨A, hA⟩ := (hF P₀).exists_hasBoundedEnergy (ht P₀) (hm' P₀)
    obtain ⟨μ, h1, h2, h3⟩ := ((hF P₀).isEmbeddedOff hA).exists_measure P₀.finite_toSet.isClosed
      fun f hf hfP => (hF P₀).exists_tendsto hA hf hfP
    refine ⟨μ, h1, fun h h' => absurd ⟨h, h'⟩ hu, fun P => ?_⟩
    classical
    refine ⟨P ∪ P₀, Finset.subset_union_left, ?_, fun f hf hfP => ?_⟩
    · refine (measure_null_iff_singleton (P ∪ P₀).countable_toSet).2 fun p _ => ?_
      by_cases hp : p ∈ P₀
      · exact measure_mono_null (singleton_subset_iff.2 hp) h2
      refine ((hF P₀).isEmbeddedOff hA).measure_singleton_eq_zero P₀.finite_toSet.isClosed h3 hp
        fun ε hε => ?_
      obtain ⟨W, hW, hPW, hWF⟩ := ((hF P₀).mono (Finset.subset_insert p P₀)).exists_measure_le
        (ht P₀) (hm' P₀) hε
      exact ⟨W, hW, by rwa [← Finset.coe_insert], hWF⟩
    · have h4 := ((hF P).mono Finset.subset_union_left).sup
        ((hF P₀).mono (Finset.subset_union_right (s₁ := P)))
      obtain ⟨A', hA'⟩ := h4.exists_hasBoundedEnergy (eventually_sup.2 ⟨ht P, ht P₀⟩)
        (eventually_sup.2 ⟨hm' P, hm' P₀⟩)
      obtain ⟨c, hc⟩ := h4.exists_tendsto hA' hf hfP
      have h5 := h3 f hf (hfP.trans (compl_subset_compl.2 (by simp)))
      exact tendsto_nhds_unique (hc.mono_left le_sup_right) h5 ▸ hc.mono_left le_sup_left
  · simp only [not_exists, not_neBot] at hP
    exact ⟨0, inferInstance, fun h h' => absurd ⟨h, h'⟩ hu, fun P => ⟨P, subset_rfl, by simp,
      fun f _ _ => by rw [hP P]; exact tendsto_bot⟩⟩

end BareCurves
