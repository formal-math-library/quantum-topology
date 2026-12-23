/-
The operators of a bundle along a holomorphic curve as realised Fredholm operators.
-/
import Canon.Lemmas.BareCurves.Linear.FirstOrder
import Canon.Lemmas.BareCurves.Linear.FormRange
import Canon.Lemmas.BareCurves.Linear.Realisation
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Retract

/-!
# Operators of bundles along a curve are realised by Fredholm operators

The Cauchy-Riemann operators of a bundle along a compact holomorphic curve with boundary are a
retract of such operators on functions, so they are realised by Fredholm operators, too.

## Main results

* `BareCurves.IsSummand.isRetract`: the sections are a retract of the functions.
* `BareCurves.continuous_ofForm`: continuous families of forms.
* `BareCurves.exists_bundleRealisation`: the operators are realised by Fredholm operators.
-/

open Manifold SkeinCount FloerAnalysis FloerAnalysis.Orientation
open ContinuousLinearMap (IsFredholm)
open scoped ContDiff Topology

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}
  {π : S → E →L[ℝ] E} {n : ℕ} {a : S → E →L[ℝ] (Fin n → ℂ)} {b : S → (Fin n → ℂ) →L[ℝ] E}

/-- The sections of a summand of a trivial bundle are a retract of the functions. -/
theorem IsSummand.isRetract (h : IsSummand J i u π a b) (hu : IsBorderedCurve J i u) :
    IsRetract (pointForms S (Fin n → ℂ)) (pointForms S E) (h.toFunction hu) (h.toSection hu)
      (h.toForm hu) where
  leftInverse w := Subtype.ext (funext fun p => ((h.apply_apply p _).1).trans (w.2.2.1 p))
  injective := Function.LeftInverse.injective (g := h.toBundleForm hu) fun f =>
    Subtype.ext (funext fun p => ContinuousLinearMap.ext fun v =>
      ((h.apply_apply p _).1).trans (f.2.2 p v).1)
  exists_form := by
    rintro _ ⟨p, φ, rfl⟩
    exact ⟨_, ⟨p, φ.comp (b p), rfl⟩, fun w => congrArg φ
      (((h.apply_apply p _).1).trans (w.2.2.1 p)).symm⟩
  forms_separate w hw := Subtype.ext (funext fun p =>
    SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun φ => hw _ ⟨p, φ, rfl⟩)
  apply_apply z hz := Subtype.ext (funext fun p =>
    sub_eq_zero.1 (SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun φ =>
      hz _ ⟨p, φ.comp ((a p).comp (b p) - ContinuousLinearMap.id ℝ (Fin n → ℂ)), rfl⟩ fun w => by
        change φ (a p (b p (a p (w.1 p))) - a p (w.1 p)) = 0
        rw [(h.apply_apply p _).1, (h.apply_apply p _).2.1, sub_self, map_zero]))

omit [FiniteDimensional ℝ E] in
/-- Continuous families of forms are continuous in the Banach space of forms. -/
theorem continuous_ofForm [CompactSpace S] {Θ : Type} [TopologicalSpace Θ]
    {f : Θ → antilinearForms S n}
    (hf : Continuous fun q : Θ × TangentBundle (𝓡∂ 2) S => (f q.1).1 q.2.1 q.2.2) :
    Continuous fun τ => ofForm S n (f τ) := by
  cases n with
  | zero =>
    refine (continuous_const (y := (0 : FormSpace S 0))).congr fun τ => ?_
    rw [show f τ = 0 from Subtype.ext (funext fun p => ContinuousLinearMap.ext fun v =>
      Subsingleton.elim _ _), map_zero]
  | succ n =>
    exact continuous_tgt (realisation S (n + 1)) realises_operator
      (fun _ hA => continuous_operator hA) 0 f hf

/-- **The operators of a bundle along a curve** are realised by Fredholm operators, which depend
continuously on the term of order zero; forms that vanish near the boundary are dense. -/
theorem exists_bundleRealisation [CompactSpace S] (hu : IsBorderedCurve J i u)
    (hπ : IsSubbundle J i u π) :
    ∃ (U0 : Submodule ℝ (S → E)) (T0 : Submodule ℝ (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E))
      (W V : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (_ : CompleteSpace W)
      (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : CompleteSpace V)
      (R : Realisation U0 T0 (pointForms S E) W V) (L : bundlePotentials J u π → W →L[ℝ] V),
      (U0 : Set (S → E)) = bundleSections i u π ∧ (T0 : Set _) = bundleForms J u π ∧
        (∀ A, R.Realises (bundleOperator J u π A.1) (L A) ∧ IsFredholm (L A)) ∧
        (∀ {Θ : Type} [TopologicalSpace Θ] (A : Θ → bundlePotentials J u π),
          (∀ w, IsSmoothAlong u w → Continuous fun q : Θ × TangentBundle (𝓡∂ 2) S =>
            (⟨u q.2.1, (A q.1).1 q.2.1 (w q.2.1) q.2.2⟩ : TangentBundle 𝓘(ℝ, E) X)) →
              Continuous fun τ => L (A τ)) ∧
        (∀ y, ∀ ε > 0, ∃ f : T0, (∀ᶠ p in 𝓝ˢ ((𝓡∂ 2).boundary S), f.1 p = 0) ∧
          ‖R.tgt f - y‖ < ε) ∧
        (∀ {Θ : Type} [TopologicalSpace Θ] (f : Θ → T0),
          (Continuous fun q : Θ × TangentBundle (𝓡∂ 2) S =>
            (⟨u q.2.1, (f q.1).1 q.2.1 q.2.2⟩ : TangentBundle 𝓘(ℝ, E) X)) →
              Continuous fun τ => R.tgt (f τ)) ∧
        (∀ l : S → E →L[ℝ] ℝ, (∀ w, IsSmoothAlong u w → Continuous fun p => l p (w p)) →
          ∃ C, ∀ (w : U0) p, |l p (w.1 p)| ≤ C * ‖R.emb w‖) ∧
        ∀ {Θ : Type} [TopologicalSpace Θ] (τ₀ : Θ)
          (G : Θ → (S → E) → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E),
          (∀ τ w w', IsSmoothAlong u w → IsSmoothAlong u w' → G τ (w + w') = G τ w + G τ w') →
          (∀ τ (c : ℝ) w, IsSmoothAlong u w → G τ (c • w) = c • G τ w) →
          (∀ τ w p, IsSmoothAlong u w → w p = 0 → alongDeriv u w p = 0 → G τ w p = 0) →
          (∀ w, IsSmoothAlong u w → Continuous fun q : Θ × TangentBundle (𝓡∂ 2) S =>
            (⟨u q.2.1, G q.1 w q.2.1 q.2.2⟩ : TangentBundle 𝓘(ℝ, E) X)) →
          (∀ w, IsSmoothAlong u w → G τ₀ w = 0) → ∀ ε > 0, ∀ᶠ τ in 𝓝 τ₀, ∀ (w : U0) (f : T0),
            f.1 = G τ w.1 → ‖R.tgt f‖ ≤ ε * ‖R.emb w‖ := by
  obtain ⟨n, a, b, h1, h2, h3, h4, h5⟩ := exists_isSummand hu hπ
  have h : IsSummand J i u π a b := ⟨h1, h2, h3, h4, h5⟩
  let R := realisation S n
  have hr := h.isRetract hu
  choose B hB hBf hBb hBa using fun A : bundlePotentials J u π => h.exists_potential hu hπ A.2
  have hD (A : bundlePotentials J u π) (w : sectionSpace hu π) : ∃ f : formSpace hu π,
      f = bundleOperator J u π A.1 w ∧
        (fun p => dbar (h.toFunction hu w).1 p + B A p ((h.toFunction hu w).1 p)) =
          (h.toForm hu f).1 :=
    ⟨⟨_, bundleOperator_mem hu hπ A.2 w.2.1⟩, rfl, funext fun p => ContinuousLinearMap.ext fun v =>
      hBa A w.1 w.2.1 w.2.2.1 p v⟩
  refine ⟨sectionSpace hu π, formSpace hu π,
    (LinearMap.range (R.emb ∘ₗ h.toFunction hu)).topologicalClosure,
    (LinearMap.range (R.tgt ∘ₗ h.toForm hu)).topologicalClosure, inferInstance, inferInstance,
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe, inferInstance, inferInstance,
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe, R.retract hr,
    fun A => (operator ⟨B A, hB A⟩).restrict
      ((realises_operator ⟨B A, hB A⟩).mapsTo_closure (hD A)), rfl, rfl,
    fun A => (realises_operator ⟨B A, hB A⟩).retract (isFredholm_operator _) hr (hD A)
      fun z f hzf => ?_,
    fun {Θ} _ A hA => continuous_restrict
      (continuous_operator (A := fun τ => ⟨B (A τ), hB (A τ)⟩) fun z => ?_) _,
    fun y ε hε => ?_, fun f hf => ?_, fun l hl => ?_, fun {Θ} _ τ₀ G h6 h7 h8 h9 h10 ε hε => ?_⟩
  · obtain ⟨f', hf', hf⟩ := hD A (h.toSection hu z)
    obtain rfl : f' = f := by
      refine Subtype.ext (hf'.trans (funext fun p => ContinuousLinearMap.ext fun v => ?_))
      refine (hBb A z.1 z.2.1 p v).symm.trans ?_
      have h1 : dbar z.1 p v + B A p (z.1 p) v = a p (f.1 p v) :=
        congrArg (fun F : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) => F p v) hzf
      rw [h1, (h3 p _).1, (f.2.2 p v).1]
    exact hf
  · have hz := h.isSmoothAlong _ (contMDiff_const (c := z))
    have h0 : (0 : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E) ∈ bundlePotentials J u π :=
      fun _ _ => (formSpace hu π).zero_mem
    have h6 : bundleOperator J u π 0 (fun p => b p z) ∈ bundleForms J u π :=
      bundleOperator_mem hu hπ h0 hz
    have h7 := dbar_mem_antilinearForms (h.contMDiff _ hz)
    have h8 := (h.toForm hu ⟨_, h6⟩).2.1.continuous.comp (continuous_snd (X := Θ))
    have h9 := (sub_mem h7 (h.toForm hu (h.toBundleForm hu ⟨_, h7⟩)).2).1.continuous.comp
      (continuous_snd (X := Θ))
    refine ((h8.add (continuous_apply_field hu.contMDiff h.contMDiff
      ((FiberBundle.continuous_proj _ _).comp continuous_snd) (hA _ hz))).sub h9).congr fun q => ?_
    refine Eq.trans ?_ (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) => L q.2.2)
      (hBf (A q.1) q.2.1 z)).symm
    refine congrArg (· - _) ((map_add (a q.2.1) _ _).symm.trans (congrArg (a q.2.1) ?_))
    exact congrArg (· + _) (add_zero _)
  · obtain ⟨f, hf⟩ := Metric.denseRange_iff.1 (R.retract hr).denseRange_tgt y (ε / 2) (half_pos hε)
    obtain ⟨χ, g, hg, hg0, hgε⟩ := exists_form_cutoff (h.toForm hu f) (half_pos hε)
    have h6 : h.toForm hu (h.toBundleForm hu g) = g := Subtype.ext (funext fun p =>
      ContinuousLinearMap.ext fun v => by
        change a p (b p (g.1 p v)) = g.1 p v
        have h7 : g.1 p v = χ p • a p (f.1 p v) := by rw [hg]; rfl
        rw [h7, map_smul, map_smul, (h3 p _).1, (h3 p _).2.1])
    refine ⟨h.toBundleForm hu g, hg0.mono fun p hp => ?_, ?_⟩
    · change (b p).comp (g.1 p) = 0
      rw [hp, ContinuousLinearMap.comp_zero]
    · have h7 : ‖(R.retract hr).tgt (h.toBundleForm hu g) - (R.retract hr).tgt f‖ < ε / 2 := by
        refine lt_of_eq_of_lt ?_ hgε
        exact congrArg (fun f => ‖R.tgt f - R.tgt (h.toForm hu _)‖) h6
      rw [dist_comm, dist_eq_norm_sub] at hf
      calc ‖(R.retract hr).tgt (h.toBundleForm hu g) - y‖
          ≤ _ + _ := norm_sub_le_norm_sub_add_norm_sub _ ((R.retract hr).tgt f) _
        _ < ε := by linarith
  · exact (continuous_ofForm (continuous_apply_field hu.contMDiff h.contMDiff
      ((FiberBundle.continuous_proj _ _).comp continuous_snd) hf)).subtype_mk _
  · obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn (f := fun p => (l p).comp (b p))
      (continuous_clm_apply.2 fun z => hl (fun p => b p z)
        (h.isSmoothAlong _ contMDiff_const)).continuousOn
    refine ⟨K, fun w p => ?_⟩
    have h6 : l p (w.1 p) = (l p).comp (b p) (a p (w.1 p)) :=
      congrArg (l p) (((h.apply_apply p _).1).trans (w.2.2.1 p)).symm
    rw [h6, ← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_of_opNorm_le _ (hK p trivial) _).trans
      (mul_le_mul_of_nonneg_left (((toMap (h.toFunction hu w)).norm_coe_le_norm p).trans
        (norm_inclusion_le (ofMap S n (h.toFunction hu w)))) ((norm_nonneg _).trans (hK p trivial)))
  · refine (eventually_norm_ofForm_le (G := fun τ z p => (a p).comp (G τ (fun q => b q (z q)) p))
      (fun τ z z' hz hz' => ?_) (fun τ c z hz => ?_) (fun τ z p hz hz0 hz1 => ?_) (fun z hz => ?_)
        (fun z hz => ?_) hε).mono fun τ hτ w f hf => ?_
    · have h11 : (fun q => b q ((z + z') q)) = (fun q => b q (z q)) + fun q => b q (z' q) :=
        funext fun q => map_add (b q) _ _
      beta_reduce
      rw [h11, h6 τ _ _ (h.isSmoothAlong _ hz) (h.isSmoothAlong _ hz')]
      exact funext fun p => ContinuousLinearMap.comp_add _ _ _
    · have h11 : (fun q => b q ((c • z) q)) = c • fun q => b q (z q) :=
        funext fun q => (b q).map_smul c _
      beta_reduce
      rw [h11, h7 τ c _ (h.isSmoothAlong _ hz)]
      exact funext fun p => ContinuousLinearMap.comp_smul _ _ _
    · beta_reduce
      rw [h8 τ _ p (h.isSmoothAlong _ hz) (by rw [hz0, map_zero]), ContinuousLinearMap.comp_zero]
      refine ContinuousLinearMap.ext fun v => ?_
      rw [alongDeriv_clm_apply (fun c => h.isSmoothAlong _ contMDiff_const)
        (hz.mdifferentiable (by simp) p), hz1, hz0]
      have h11 : (fun q => tangentCoordChange 𝓘(ℝ, E) (u q) (u p) (u q) (b q 0)) = fun _ => 0 :=
        funext fun q => (congrArg _ (map_zero (b q))).trans (map_zero _)
      have h12 : alongDeriv u (fun q => b q 0) p = 0 := by
        unfold alongDeriv
        rw [h11]
        exact (hasMFDerivAt_const (0 : E) p).mfderiv
      rw [h12]
      exact (add_zero _).trans (map_zero (b p))
    · exact continuous_apply_field hu.contMDiff h.contMDiff
        ((FiberBundle.continuous_proj _ _).comp continuous_snd) (h9 _ (h.isSmoothAlong _ hz))
    · beta_reduce
      rw [h10 _ (h.isSmoothAlong _ hz)]
      exact funext fun p => ContinuousLinearMap.comp_zero _
    · refine hτ (h.toFunction hu w) (h.toForm hu f) ?_
      have h11 : (fun q => b q ((h.toFunction hu w).1 q)) = w.1 :=
        funext fun q => ((h.apply_apply q _).1).trans (w.2.2.1 q)
      beta_reduce
      rw [h11, ← hf]
      rfl

end BareCurves
