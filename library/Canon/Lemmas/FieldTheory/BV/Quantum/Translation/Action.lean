/-
The action of translations on the quantum observables of a translation-invariant quantisation.
-/
import Canon.Lemmas.FieldTheory.AlgebraOfElementsProduct
import Canon.Lemmas.FieldTheory.BV.Quantum.Convenient.Algebra
import Canon.Lemmas.FieldTheory.BV.Quantum.Translation.Derivation
import Canon.Lemmas.FieldTheory.SmoothTranslates

/-!
# Translations of quantum observables

When a quantisation on `ℝⁿ` does not change under translations, the translates of quantum
observables form a smooth action of the translations on the prefactorization algebra of quantum
observables.

## Main results

* `BVTheory.Quantisation.IsTranslationInvariant.exists_translationAction`: the action.
-/

open scoped Manifold ContDiff Topology
open TopologicalSpace Set PrefactorizationAlgebra

noncomputable section

namespace BVTheory.Quantisation.IsTranslationInvariant

variable {n : ℕ} {T : ClassicalTheory n (EuclideanSpace ℝ (Fin n))} {G : GaugeFixing T}
  {I : Quantisation G} {hG : G.IsTranslationInvariant} (hI : I.IsTranslationInvariant hG)
  {Φ₁ : Parametrix G} (hΦ : ∀ x, hG.translate x Φ₁ = Φ₁)
  {F : PrefactorizationAlgebra.{0} (PowerSeries ℝ) (EuclideanSpace ℝ (Fin n))}
  {e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G}
  {mul : QuantumSeries G → QuantumSeries G → QuantumSeries G}
  {d : QuantumSeries G → QuantumSeries G} (hF : I.IsObservablesAlgebra F e mul d)

include hI in
/-- Translates of bounded sets of observables are bounded. -/
theorem isBoundedObservables_translate (x : EuclideanSpace ℝ (Fin n))
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {p : ℤ} {B : Set (QuantumSeries G)}
    (hB : ∀ O ∈ B, I.IsObservable U p O.family) (hb : IsBoundedObservables U B) :
    IsBoundedObservables ((fun y => y - x) ⁻¹' U) (QuantumSeries.translate hG x '' B) := by
  obtain ⟨hwithin, hex⟩ := (StatementNotions.QuantumObservables.exists_parametrices G).2
  refine ⟨fun a Φ w hw => ?_, ?_⟩
  · obtain ⟨c, hc⟩ := hb.1 a (hG.translate (-x) Φ) (shiftKernel x w) (hw.shiftKernel x)
    refine ⟨c, ?_⟩
    rintro _ ⟨O, hO, rfl⟩
    exact hc O hO
  · refine I.hasSupportsOverCompacts_of_common (exists_difference_supported fun Φ Ψ => (hex Φ Ψ).1)
      hwithin (hU.preimage (continuous_id.sub continuous_const)) (p := p) ?_ fun a => ?_
    · rintro _ ⟨O, hO, rfl⟩
      exact hI.isObservable_translate x (hB O hO)
    · obtain ⟨C, hCU, hC, W, K, hW, -, hs⟩ := hb.2 a
      refine ⟨(fun y => y - x) ⁻¹' C, preimage_mono hCU,
        (Homeomorph.subRight x).isCompact_preimage.2 hC, (fun y j => y j + -x) ⁻¹' W,
        ⟨hW.1.preimage (by fun_prop), fun y => hW.2 (y + -x)⟩, ?_⟩
      rintro _ ⟨O, hO, rfl⟩ Φ hΦ
      refine (distSupport_translateFunctional x _).subset.trans fun y hy j _ => ?_
      exact hs O hO (hG.translate (-x) Φ) (inter_subset_left.trans (hG.isWithin_translate.2 hΦ))
        hy j trivial

include hI hF

/-- Translations are compatible with products. -/
theorem translate_mul (x : EuclideanSpace ℝ (Fin n)) {U V : Opens (EuclideanSpace ℝ (Fin n))}
    (hd : Disjoint U V) {p q : ℤ} {O O' : QuantumSeries G} (hO : I.IsObservable U p O.family)
    (hO' : I.IsObservable V q O'.family) : QuantumSeries.translate hG x (mul O O') =
      mul (QuantumSeries.translate hG x O) (QuantumSeries.translate hG x O') := by
  have hd' : Disjoint (translateOpens x U) (translateOpens x V) := by
    rw [← Opens.coe_disjoint] at hd ⊢
    exact hd.preimage _
  have h := hI.isObservable_translate x hO
  have h' := hI.isObservable_translate x hO'
  exact I.eq_of_forall_testKernel (hI.isObservable_translate x (hF.mul_mem hd hO hO'))
    (hF.mul_mem hd' h h') fun Φ i m w hw => FurtherTheory.BV.isObservableProduct_apply_eq I
      (hI.isObservableProduct_translate x (hF.isObservableOperations.2 U V hd p q O hO O' hO'))
      (hF.isObservableOperations.2 _ _ hd' p q _ h _ h') Φ i m hw

include hΦ

/-- Translates of an observable depend smoothly on the translation, as long as their supports stay
in an open subset. -/
theorem contDiffAt_dual_translate_apply {U V : Opens (EuclideanSpace ℝ (Fin n))} {p : ℤ}
    (a : (F.obj U).X p) {ψ : QuantumSeries G → ℝ}
    (hψ : ψ ∈ I.observablesDual (V : Set (EuclideanSpace ℝ (Fin n))) p)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ interior {x | translateOpens x U ≤ V}) :
    ContDiffAt ℝ ∞ (fun x => ψ (QuantumSeries.translate hG x (e U p a))) x₀ ∧ ∀ i,
      fderiv ℝ (fun x => ψ (QuantumSeries.translate hG x (e U p a))) x₀
        (EuclideanSpace.single i 1) = ψ (QuantumSeries.translate hG x₀
          (e U p ((deriv hI hΦ hF i).app U (add_zero p) a))) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x₀ hx₀
  obtain ⟨θ, hθ, hθ0, hθδ⟩ := AdditionalLemmas.NormalDiscs.exists_contDiff_eq_self_near_zero
    (EuclideanSpace ℝ (Fin n)) hδ
  have hσ : ContDiff ℝ ∞ fun v => x₀ + θ v := contDiff_const.add hθ
  have hσV : ∀ v, ∀ y ∈ (U : Set (EuclideanSpace ℝ (Fin n))), y + (x₀ + θ v) ∈ V := fun v y hy =>
    (interior_subset (hball (by simpa [dist_eq_norm] using hθδ v)) :
      translateOpens (x₀ + θ v) U ≤ V) (show y + (x₀ + θ v) - (x₀ + θ v) ∈ U by simpa using hy)
  have hs := contDiff_dual_translate hI hΦ (hF.apply_mem _ _ a) V.isOpen hσ hσV hψ
  have heq : (fun x => ψ (QuantumSeries.translate hG x (e U p a))) =ᶠ[𝓝 x₀]
      fun x => ψ (QuantumSeries.translate hG (x₀ + θ (x - x₀)) (e U p a)) := by
    have h1 : Filter.Tendsto (fun z => z - x₀) (𝓝 x₀) (𝓝 0) := by
      have h2 : Continuous fun z => z - x₀ := by fun_prop
      simpa using h2.tendsto x₀
    filter_upwards [h1.eventually hθ0] with z hz
    simp [hz]
  have hs' := hs.comp (show ContDiff ℝ ∞ fun x => x - x₀ by fun_prop)
  refine ⟨hs'.contDiffAt.congr_of_eventuallyEq heq, fun i => ?_⟩
  let v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
  have hl : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hθ1 : ∀ᶠ t : ℝ in 𝓝 0, θ (t • v) = t • v :=
    (show Filter.Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) by
      simpa using hl.continuousAt.tendsto).eventually hθ0
  have h1 : HasDerivAt (fun t : ℝ => ψ (QuantumSeries.translate hG (x₀ + θ (t • v)) (e U p a)))
      (fderiv ℝ (fun x => ψ (QuantumSeries.translate hG x (e U p a))) x₀ v) 0 := by
    have h2 := (hs'.differentiable (by simp) (x₀ + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0
      (hl.const_add x₀)
    rw [zero_smul, add_zero] at h2
    rw [heq.fderiv_eq]
    simpa [Function.comp_def] using h2
  have h3 := hasDerivAt_dual_translate hI hΦ (hF.apply_mem _ _ a) V.isOpen
    ((hF.apply_mem _ _ ((deriv hI hΦ hF i).app U (add_zero p) a)).mono isOpen_univ
      (subset_univ _)) (deriv_apply hI hΦ hF i U (add_zero p) a) (hσ.comp (by fun_prop))
    (fun t : ℝ => hσV (t • v)) (((hl.congr_of_eventuallyEq hθ1).const_add x₀)) hψ
  rw [h1.unique h3]
  simp [hθ0.self_of_nhds]

/-- **The translations act smoothly on the quantum observables.** -/
theorem exists_translationAction : ∃ τ : F.TranslationAction fun U p =>
      {φ | ∃ ψ ∈ I.observablesDual (U : Set (EuclideanSpace ℝ (Fin n))) p,
        φ = fun a => ψ (e U p a)},
    (∀ x U V (h : translateOpens x U = V) p (a : (F.obj U).X p),
      e V p ((τ.translate h).f p a) = QuantumSeries.translate hG x (e U p a)) ∧
    ∀ i U p q (h : p + 0 = q) (a : (F.obj U).X p),
      QuantumSeries.IsAxisDeriv Φ₁ i (e U p a) (e U q ((τ.deriv i).app U h a)) := by
  have hdiff := hF.isDifferentiable
  have hbdd := fun (U : Opens (EuclideanSpace ℝ (Fin n))) p (A : Set ((F.obj U).X p)) =>
    hF.isScalarlyBounded_iff U p A
  have huniv : ∀ {U : Opens (EuclideanSpace ℝ (Fin n))} {p : ℤ} (a : (F.obj U).X p),
      I.IsObservable univ p (e U p a).family := fun a =>
    (hF.apply_mem _ _ a).mono isOpen_univ (subset_univ _)
  refine ⟨{
    isConvenientOn := fun U p => ?_
    isScalarlyBoundedMap_d := fun U p q => ?_
    isScalarlyBounded_mul := fun {U V W} hU hV hd {p q r} hr A B hA hB =>
      hdiff.isScalarlyBounded_mul hU hV hd hr A B hA hB
    translate := fun h => hI.translate hF h
    isScalarlyBoundedMap_translate := fun {x U V} h p => ?_
    translate_zero := fun {U} h => ?_
    translate_add := fun {x y U V W} h h' h'' => ?_
    translate_extend := fun {x U U' V V'} h h' hU hV => ?_
    translate_mul := fun {x U V W U' V' W'} hx hy hz hU hV hd hU' hV' hd' {p q r} hr a b => ?_
    translate_one := fun {x} h => ?_
    deriv := deriv hI hΦ hF
    isScalarlyBoundedMap_deriv := fun i U p => ?_
    deriv_d := fun i U p a => ?_
    deriv_comm := fun i j U p a => ?_
    smooth := fun {k} U W {p r} hr a φ hφ => ?_ },
    fun x U V h p a => hI.translate_apply hF h p a, fun i U p q h a => deriv_apply hI hΦ hF i U h a⟩
  · let _ := Module.compHom ((F.obj U).X p) (algebraMap ℝ (PowerSeries ℝ))
    exact (hdiff.isDifferentiableSeriesModule U p).toIsConvenientOn
  · by_cases hpq : p + 1 = q
    · subst hpq
      exact hdiff.isScalarlyBoundedMap_d U p
    · rw [(F.obj U).shape p q hpq]
      rintro B - - ⟨φ, hφ⟩
      exact ⟨|φ 0|, by rintro _ ⟨a, -, rfl⟩; exact le_rfl⟩
  · intro B _ hB
    refine (hbdd V p _).2 ?_
    have h1 := hI.isBoundedObservables_translate x U.isOpen (p := p) (by
      rintro _ ⟨a, -, rfl⟩
      exact hF.apply_mem U p a) ((hbdd U p B).1 hB)
    rw [image_image] at h1 ⊢
    rw [image_congr fun a _ => hI.translate_apply hF h p a]
    exact h ▸ h1
  · refine HomologicalComplex.hom_ext _ _ fun p => ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    refine IsAlgebraOfElements.injective hF.toIsAlgebraOfElements U p ?_
    exact (hI.translate_apply hF h p a).trans (QuantumSeries.translate_zero hG _)
  · refine HomologicalComplex.hom_ext _ _ fun p => ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    refine hF.injective W p ?_
    refine (hI.translate_apply hF h' p _).trans ?_
    refine (congrArg _ (hI.translate_apply hF h p a)).trans ?_
    refine (QuantumSeries.translate_translate hG y x _).trans ?_
    rw [add_comm]
    exact (hI.translate_apply hF h'' p a).symm
  · refine HomologicalComplex.hom_ext _ _ fun p => ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    refine hF.injective V' p ?_
    refine (hF.map_extend hV p _).trans ?_
    refine (hI.translate_apply hF h p a).trans ?_
    refine Eq.trans ?_ (hI.translate_apply hF h' p _).symm
    exact congrArg _ (hF.map_extend hU p a).symm
  · refine hF.injective W' r ?_
    rw [hI.translate_apply hF, hF.map_mul, hF.map_mul, hI.translate_apply hF, hI.translate_apply hF]
    exact translate_mul hI hF x hd (hF.apply_mem U p a) (hF.apply_mem V q b)
  · refine hF.injective ⊥ 0 ?_
    rw [hI.translate_apply hF, hF.map_one]
    funext ⟨i, j⟩ Φ w
    rcases i with _ | i
    · rcases j with _ | j
      · exact congrFun (congrArg w (Subsingleton.elim _ _)) _
      · rfl
    · rfl
  · intro B _ hB
    refine (hbdd U p _).2 ?_
    obtain ⟨h1, h2⟩ := isBoundedObservables_isAxisDeriv hI hΦ (i := i) U.isOpen (p := p) (by
      rintro _ ⟨a, -, rfl⟩
      exact hF.apply_mem U p a) ((hbdd U p B).1 hB)
    have hsub : ∀ O ∈ e U p '' ((deriv hI hΦ hF i).app U (add_zero p) '' B),
        ∃ O' ∈ e U p '' B, I.IsObservable U p O.family ∧ QuantumSeries.IsAxisDeriv Φ₁ i O' O := by
      rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨_, ⟨a, ha, rfl⟩, hF.apply_mem U p _, deriv_apply hI hΦ hF i U _ a⟩
    refine ⟨fun a Φ w hw => (h1 a Φ w hw).imp fun c hc O hO => hc O (hsub O hO), fun a => ?_⟩
    obtain ⟨C, hCU, hC, W, K, hW, hK, hs⟩ := h2 a
    exact ⟨C, hCU, hC, W, K, hW, hK, fun O hO => hs O (hsub O hO)⟩
  · refine eq_of_isAxisDeriv hI hΦ hF (add_zero (p + 1)) (deriv_apply hI hΦ hF i U _ _) ?_
    rw [hF.map_d, hF.map_d]
    exact isAxisDeriv_differential hI hΦ hF (huniv _) (huniv _) (deriv_apply hI hΦ hF i U _ a)
  · refine hF.injective U p ((I.bijOn_family Φ₁).injOn (huniv _) (huniv _) (funext fun k => ?_))
    have hi := fun a => deriv_apply hI hΦ hF i U (add_zero p) a k
    have hj := fun a => deriv_apply hI hΦ hF j U (add_zero p) a k
    exact ((hi _).trans (congrArg (derivJet i) (hj a))).trans ((derivJet_comm hG.proj_eq i j
      ((huniv a).isClassicalObservable Φ₁ k)).trans
        ((hj _).trans (congrArg (derivJet j) (hi a))).symm)
  · have hbp : F.HasBoundedProducts fun U p => {φ | ∃ ψ ∈ I.observablesDual
        (U : Set (EuclideanSpace ℝ (Fin n))) p, φ = fun a => ψ (e U p a)} :=
      ⟨fun U p => by
        let _ := Module.compHom ((F.obj U).X p) (algebraMap ℝ (PowerSeries ℝ))
        exact (hdiff.isDifferentiableSeriesModule U p).toIsConvenientOn,
      fun hU hV hd _ _ _ hr A B hA hB => hdiff.isScalarlyBounded_mul hU hV hd hr A B hA hB⟩
    refine hbp.exists_contDiffOn_translates (fun x U => hI.translate hF rfl) (deriv hI hΦ hF)
      (fun U V p a φ hφ => ?_) U W hr a hφ
    obtain ⟨ψ, hψ, rfl⟩ := hφ
    have hval : ∀ x (hx : translateOpens x U ≤ V) (b : (F.obj U).X p),
        ψ (QuantumSeries.translate hG x (e U p b)) =
          ψ (e V p ((F.extend hx).f p ((hI.translate hF rfl).f p b))) := fun x hx b => by
      rw [hF.map_extend, hI.translate_apply hF]
    exact ⟨_, fun x hx => hval x hx a, fun x hx =>
      (contDiffAt_dual_translate_apply hI hΦ hF a hψ hx).1.contDiffWithinAt, fun x hx i =>
        ((contDiffAt_dual_translate_apply hI hΦ hF a hψ hx).2 i).trans
          (hval x (interior_subset hx) _)⟩

end BVTheory.Quantisation.IsTranslationInvariant
