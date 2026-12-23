/-
Smooth families of translates of quantum observables.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Translation.Support
import Canon.Lemmas.FieldTheory.SmoothFamilies

/-!
# Translates as smooth families in the convenient space of observables

Translates of an observable by vectors that keep its open set inside another one form a smooth
family of observables on the latter, for all bounded linear forms.

## Main results

* `BVTheory.Quantisation.IsTranslationInvariant.contDiff_dual_translate`
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set

noncomputable section

namespace BVTheory.Quantisation.IsTranslationInvariant

variable {n : ℕ} {T : ClassicalTheory n (EuclideanSpace ℝ (Fin n))} {G : GaugeFixing T}
  {I : Quantisation G} {hG : G.IsTranslationInvariant} (hI : I.IsTranslationInvariant hG)
  {Φ₁ : Parametrix G} (hΦ : ∀ x, hG.translate x Φ₁ = Φ₁) {p : ℤ} {O : QuantumSeries G}
  {U U' : Set (EuclideanSpace ℝ (Fin n))} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P]

include hI

/-- Translates by vectors from a compact set have supports in common. -/
theorem hasSupportsOverCompacts_translate (hO : I.IsObservable U p O.family) (hU' : IsOpen U')
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (h : ∀ v ∈ K, ∀ y ∈ U, y + v ∈ U') :
    HasSupportsOverCompacts U' ((fun v => QuantumSeries.translate hG v O) '' K) := by
  obtain ⟨hwithin, hex⟩ := (StatementNotions.QuantumObservables.exists_parametrices G).2
  refine I.hasSupportsOverCompacts_of_common (exists_difference_supported fun Φ Ψ => (hex Φ Ψ).1)
    hwithin hU' (p := p) ?_ fun a => ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact (hI.isObservable_translate v hO).mono hU' fun y hy => by simpa using h v hv _ hy
  · obtain ⟨C, hCU, hC, W, hW, hs⟩ := hO.support a.1 a.2
    refine ⟨(fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) => q.1 + q.2) '' (C ×ˢ K),
      ?_, (hC.prod hK).image (by fun_prop), _, hW.forall_translate hK, ?_⟩
    · rintro _ ⟨⟨y, v⟩, ⟨hy, hv⟩, rfl⟩
      exact h v hv y (hCU hy)
    · rintro _ ⟨v, hv, rfl⟩ Φ hΦ
      refine (distSupport_translateFunctional v _).subset.trans fun y hy j _ => ?_
      have h1 := hs (hG.translate (-v) Φ) (hG.isWithin_translate.2 (hΦ.trans fun y hy =>
        hy v hv)) hy j trivial
      exact ⟨(y j - v, v), ⟨h1, hv⟩, sub_add_cancel _ _⟩

include hΦ

/-- **Translates form a smooth family** for all bounded linear forms on the observables. -/
theorem contDiff_dual_translate (hO : I.IsObservable U p O.family) (hU' : IsOpen U') {ρ : P → _}
    (hρ : ContDiff ℝ ∞ ρ) (h : ∀ q, ∀ y ∈ U, y + ρ q ∈ U') {φ : QuantumSeries G → ℝ}
    (hφ : φ ∈ I.observablesDual U' p) :
    ContDiff ℝ ∞ fun q => φ (QuantumSeries.translate hG (ρ q) O) := by
  obtain ⟨hwithin, hex⟩ := (StatementNotions.QuantumObservables.exists_parametrices G).2
  have hP := fun Φ Ψ : Parametrix G => (hex Φ Ψ).1
  let σ : EuclideanSpace ℝ (Fin (Module.finrank ℝ P)) → EuclideanSpace ℝ (Fin n) := fun q =>
    ρ (toEuclidean.symm q)
  have hσ : ContDiff ℝ ∞ σ := hρ.comp toEuclidean.symm.contDiff
  have hmem : ∀ q, I.IsObservable U' p (QuantumSeries.translate hG (σ q) O).family := fun q =>
    (hI.isObservable_translate _ hO).mono hU' fun y hy => by
      simpa [σ] using h (toEuclidean.symm q) _ hy
  have key := (ConvenientCurves.isScalarlyBoundedMap_iff_contDiff
    (I.isConvenientOn_eval (p := p) hP hwithin hU') (f := id)
    (ζ := fun φ : I.observablesDual U' p => φ.1) ?_).1 ?_ _ _ hmem (fun t => ?_) ⟨φ, hφ⟩
  · simpa [σ, Function.comp_def] using key.comp (toEuclidean (E := P)).contDiff
  · rintro ⟨ψ, hadd, hsmul, -⟩ r x hx x' hx'
    exact (hadd _ ((I.isConvenientOn_eval hP hwithin hU').smul_mem r x hx) _ hx').trans
      (congrArg (· + _) (hsmul r x hx))
  · intro B hBS hB
    rw [image_id]
    exact (I.isScalarlyBounded_observablesDual_iff hP hwithin hU' hBS).2 hB
  · refine contDiff_iff_contDiffAt.2 fun q₀ => ?_
    obtain ⟨M, hM⟩ := (hI.hasSupportsOverCompacts_translate hO hU'
      ((isCompact_closedBall q₀ 1).image hσ.continuous) (by
        rintro _ ⟨q, -, rfl⟩
        exact h _)).exists_forall_eq_zero (by
          rintro _ ⟨v, -, rfl⟩
          exact fun a Φ => (hI.isObservable_translate v hO).isDistribution Φ a.1 a.2) t
    have hs : ContDiff ℝ ∞ fun q => ∑ j ∈ Finset.range M,
        QuantumSeries.translate hG (σ q) O t.index (t.parametrix j) (t.kernel j) :=
      ContDiff.sum fun j _ => (contDiff_translate hI hΦ (hO.mono isOpen_univ (subset_univ U))
        t.index (t.parametrix j) (t.isTestKernel j)).comp hσ
    refine hs.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Metric.closedBall_mem_nhds q₀ one_pos] with q hq
    exact t.eval_eq_sum (hM _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩)

/-- **The derivative of the translates along a curve**, for all bounded linear forms. -/
theorem hasDerivAt_dual_translate (hO : I.IsObservable U p O.family) (hU' : IsOpen U')
    {i : Fin n} {O' : QuantumSeries G} (hO' : I.IsObservable univ p O'.family)
    (hd : QuantumSeries.IsAxisDeriv Φ₁ i O O') {ρ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hρ : ContDiff ℝ ∞ ρ) (h : ∀ q, ∀ y ∈ U, y + ρ q ∈ U') {t : ℝ}
    (ht : HasDerivAt ρ (EuclideanSpace.single i 1) t) {φ : QuantumSeries G → ℝ}
    (hφ : φ ∈ I.observablesDual U' p) : HasDerivAt
      (fun r => φ (QuantumSeries.translate hG (ρ r) O)) (φ (QuantumSeries.translate hG (ρ t) O')) t
      := by
  obtain ⟨hwithin, hex⟩ := (StatementNotions.QuantumObservables.exists_parametrices G).2
  have hP := fun Φ Ψ : Parametrix G => (hex Φ Ψ).1
  have huniv := hO.mono isOpen_univ (subset_univ U)
  have hs : ∀ ψ : I.observablesDual U' p,
      ContDiff ℝ ∞ fun r => ψ.1 (QuantumSeries.translate hG (ρ r) O) := fun ψ =>
    contDiff_dual_translate hI hΦ hO hU' hρ h ψ.2
  obtain ⟨A, hA, hAd⟩ := ConvenientCurves.exists_deriv
    (I.isConvenientOn_observablesDual (p := p) hP hwithin hU') (fun r =>
      (hI.isObservable_translate (ρ r) hO).mono hU' fun y hy => by simpa using h r _ hy) hs t
  have e : A = QuantumSeries.translate hG (ρ t) O' := by
    refine I.eq_of_forall_testKernel hA (hI.isObservable_translate (ρ t) hO') fun Φ j m w hw => ?_
    choose Q hQ hQd using exists_isAxisDeriv (hG := hG) (Φ₁ := Φ₁) huniv
    obtain rfl : Q i = O' := (I.bijOn_family Φ₁).injOn (hQ i) hO'
      (funext fun j => (hQd i j).trans (hd j).symm)
    have h1 := (hasFDerivAt_translate hI hΦ huniv hQ hQd (j, m) Φ hw (ρ t)).comp_hasDerivAt t ht
    refine (hAd ⟨fun O => O (j, m) Φ w, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun B _ hB =>
      hB.1 (j, m) Φ w hw⟩).trans (h1.deriv.trans ?_)
    simp
  rw [← e]
  exact ((hs ⟨φ, hφ⟩).differentiable (by simp) t).hasDerivAt.congr_deriv (hAd ⟨φ, hφ⟩).symm

end BVTheory.Quantisation.IsTranslationInvariant
