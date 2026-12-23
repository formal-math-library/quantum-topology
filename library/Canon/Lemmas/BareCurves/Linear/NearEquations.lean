/-
The normal operators of nearby curves are near those of the curve.
-/
import Canon.Lemmas.BareCurves.Linear.Comparison
import Canon.Lemmas.BareCurves.Linear.Leibniz
import Canon.Lemmas.BareCurves.Linear.SmallTerms
import Canon.Lemmas.BareCurves.Neck.CommonPart
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.NearMaps

/-!
# The normal operators of nearby curves

In a smooth family of holomorphic curves the operators that define the sign, carried back to one
curve, differ from those of this curve by small terms of order one.

## Main result

* `BareCurves.IsTransport.eventually_forall_isNear`: the operators are near.
-/

open Filter FloerAnalysis.Orientation Manifold Set SkeinCount SingularInstanton Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X} {S : Type}
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S]
  [CompactSpace S] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {J' : P → EndoField E X}
  {e₀ : P} {y : P → S → X} {Θ Θ' : P → S → E →L[ℝ] E} {I : S → E →L[ℝ] E}

/-- **The normal operators of nearby curves** are near those of the curve. -/
theorem IsTransport.eventually_forall_isNear (hΘ : IsTransport J' i e₀ y univ Θ Θ')
    (hJ : IsSmoothFamily J' e₀) (hu : IsBorderedCurve (J' e₀) i (y e₀))
    (hI : IsNormalRotation (J' e₀) (y e₀) I) {U0 : Submodule ℝ (S → E)}
    (hU : (U0 : Set _) = normalSections (y e₀) i I)
    {T0 : Submodule ℝ (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)}
    (hT : (T0 : Set _) = bundleForms (J' e₀) (y e₀) fun p => -(I p).comp (I p)) {W V : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (R : Realisation U0 T0 (pointForms S E) W V) {L : ℝ → W →L[ℝ] V}
    (hL : ∀ s, R.Realises (normalOperator (J' e₀) (y e₀) I s) (L s))
    (hsmall : ∀ {Θ : Type} [TopologicalSpace Θ] (τ₀ : Θ)
      (G : Θ → (S → E) → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E), IsSmallTerm (y e₀) τ₀ G →
        ∀ ε > 0, ∀ᶠ τ in 𝓝 τ₀, ∀ (w : U0) (f : T0), f.1 = G τ w.1 → ‖R.tgt f‖ ≤ ε * ‖R.emb w‖)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ e in 𝓝 e₀, ∀ {S' : Type} [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
      [BorderedRiemannSurface S'] {v : S' → X} (φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S') {I' : S' → E →L[ℝ] E},
      IsCommonPart (J' e₀) (J' e) i (y e₀) v univ φ φ.symm (Θ e) (Θ' e) I I' →
      IsNormalRotation (J' e) v I' → ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v →
      (∀ p a, curveDeriv (E := E) v p (turn a) = structureAt (J' e) (v p) (curveDeriv v p a)) →
      v ∘ φ = y e → ∀ U0' : Submodule ℝ (S' → E), (U0' : Set _) = normalSections v i I' →
        ∀ (F : Finset T0) (G : Finset ((S → E) → ℝ)),
          IsNear R L F G ε (normalOperator (J' e) v I') U0'
            (carryForm (y e₀) v φ φ.symm (Θ e) (Θ' e) univ)
            fun q w => q fun p => Θ' e p (w (φ p)) := by
  obtain ⟨O, hO, Γ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hΘ.exists_forall_linearisedEquation hJ hu
    isClosed_univ fun p hp => hΘ.eventually_contMDiffAt hu.contMDiff hp
  have hΓ : IsSmallTerm (y e₀) (⟨e₀, mem_of_mem_nhds hO⟩ : O) fun τ => Γ τ :=
    ⟨fun τ => h1 τ τ.2, fun τ => h2 τ τ.2, fun τ => h3 τ τ.2, fun w hw =>
      (h6 w hw).comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
        fun q => ⟨q.1.2, trivial⟩, h7⟩
  have hB (w) (hw : IsSmoothAlong (y e₀) w) :
      IsSmoothAlong (y e₀) fun p => (-(I p).comp (I p)) (w p) := by
    simpa [IsSmoothAlong] using contMDiff_field_smul (-1) (hI.1 _ (hI.1 w hw))
  have h9 {Q : O → Prop} (hQ : ∀ᶠ τ in 𝓝 ⟨e₀, mem_of_mem_nhds hO⟩, Q τ) :
      ∀ᶠ e in 𝓝 e₀, ∃ he : e ∈ O, Q ⟨e, he⟩ := by
    rw [← map_nhds_subtype_coe_eq_nhds (mem_of_mem_nhds hO) hO]
    exact eventually_map.2 (hQ.mono fun τ hτ => ⟨τ.2, hτ⟩)
  filter_upwards [h9 (hsmall _ _ (hΓ.comp hu.contMDiff hB (C := fun _ => .id ℝ E)
      fun w hw => hw) (ε / 2) (half_pos hε)),
    h9 (hsmall _ _ (hΓ.comp hu.contMDiff hI.1 hI.1) (ε / 2) (half_pos hε))]
    with e ⟨he, h10⟩ ⟨_, h11⟩ S' _ _ _ v φ I' hc hI' hv hvJ hvφ U0' hU' F G s hs w hw c hwc
  have hw' : w ∈ normalSections v i I' := hU' ▸ hw
  let z (p : S) : E := Θ' e p (w (φ p))
  have hz : z ∈ normalSections (y e₀) i I := by
    simpa using hc.smul_mem_normalSections hu hw' (χ := fun _ => 1) contMDiff_const (subset_univ _)
  have hwz (p) : w (φ p) = Θ e p (z p) := ((hc.symm_apply p trivial _).2).symm
  let z' : U0 := ⟨z, by rwa [← SetLike.mem_coe, hU]⟩
  have hT' (f) (hf : f ∈ bundleForms (J' e₀) (y e₀) fun p => -(I p).comp (I p)) : f ∈ T0 := by
    rwa [← SetLike.mem_coe, hT]
  have hI3 (p a) := (hI.2 p a).2.1
  have hIJ (p a) := (hI.2 p a).2.2
  -- the small forms
  have h12 {B : S → E →L[ℝ] E} (hB : ∀ w, IsSmoothAlong (y e₀) w →
      IsSmoothAlong (y e₀) fun p => B p (w p)) (hB' : ∀ p a, -I p (I p (B p a)) = B p a ∧
        B p (structureAt (J' e₀) (y e₀ p) a) = structureAt (J' e₀) (y e₀ p) (B p a)) {w : S → E}
      (hw : IsSmoothAlong (y e₀) w) : (fun p => (B p).comp (Γ e w p)) ∈ T0 := by
    refine hT' _ ⟨contMDiff_field_apply hu.contMDiff hB (Bundle.contMDiff_proj _) (h4 e he w hw),
      fun p a => ⟨(hB' p _).1, ?_⟩⟩
    rw [ContinuousLinearMap.comp_apply, h5 e he w p a hw, map_neg, (hB' p _).2]
    rfl
  let f₁ : T0 := ⟨_, h12 hB (fun p a => by simp [hI3, hIJ]) hz.1⟩
  let f₂ : T0 := ⟨_, h12 hI.1 (fun p a => by simp [hI3, hIJ]) (hI.1 _ hz.1)⟩
  -- the equation, carried back
  have h13 : (⟨_, (hL s).mapsTo z'⟩ : T0) - ∑ f ∈ F, c f • f = (s / 2) • f₂ - (1 - s / 2) • f₁ := by
    refine Subtype.ext (funext fun p => ContinuousLinearMap.ext fun a => ?_)
    obtain ⟨b, hb⟩ := hc.map_curveDeriv p trivial a
    have h14 := h8 e he φ hv hvJ (fun p _ => φ.contMDiff p) (.of_forall (congrFun hvφ)) z w hz.1
      hw'.1 (.of_forall hwz) p trivial a b hb.symm
    have h15 := h8 e he φ hv hvJ (fun p _ => φ.contMDiff p) (.of_forall (congrFun hvφ))
      (fun q => I q (z q)) (fun q => I' q (w q)) (hI.1 _ hz.1) (hI'.1 _ hw'.1)
      (.of_forall fun q => by rw [hwz, hc.turn_map q trivial]) p trivial a b hb.symm
    have h16 : Θ' e p (normalOperator (J' e) v I' s w (φ p) b) = ∑ f ∈ F, c f • f.1 p a := by
      rw [hwc]
      simp only [Finset.sum_apply, Pi.smul_apply, sum_apply, smul_apply, map_sum, map_smul]
      refine Finset.sum_congr rfl fun f _ => congrArg (c f • ·) ?_
      rw [hc.carryForm_apply hu.injective (D := univ) (fun p hp => (hp trivial).elim) trivial hb,
        (hc.symm_apply p trivial _).1]
    simp only [normalOperator, add_apply, smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
      map_add, map_neg, map_smul, hc.symm_turn trivial, ← h14, ← h15] at h16
    change normalOperator (J' e₀) (y e₀) I s z p a - (∑ f ∈ F, c f • f).1 p a =
      (s / 2) • I p (Γ e (fun q => I q (z q)) p a) - (1 - s / 2) • -I p (I p (Γ e z p a))
    have h17 : (∑ f ∈ F, c f • f).1 p a = ∑ f ∈ F, c f • f.1 p a := by simp
    rw [h17, ← h16]
    simp only [normalOperator, add_apply, smul_apply, neg_apply, ContinuousLinearMap.comp_apply,
      map_add, map_smul]
    module
  have h14 : 0 ≤ ∑ f ∈ F, |c f| := Finset.sum_nonneg fun f _ => abs_nonneg _
  refine ⟨z', ?_, fun q _ => ?_, fun hz0 _ => ?_⟩
  · have h15 : L s (R.emb z') - ∑ f ∈ F, c f • R.tgt f =
        (s / 2) • R.tgt f₂ - (1 - s / 2) • R.tgt f₁ := by
      rw [← map_smul, ← map_smul, ← map_sub, ← h13, map_sub, (hL s).comm]
      simp only [map_sum, map_smul]
    rw [h15]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hs.1]),
      Real.norm_of_nonneg (by linarith [hs.2])]
    have h16 := h10 z' f₁ rfl
    have h17 := h11 z' f₂ rfl
    nlinarith [hs.1, hs.2, norm_nonneg (R.emb z'), norm_nonneg (R.tgt f₁), norm_nonneg (R.tgt f₂)]
  · rw [show q (fun p => Θ' e p (w (φ p))) - q z'.1 = 0 from sub_self _, abs_zero]
    positivity
  · refine funext fun p => ?_
    rw [← φ.apply_symm_apply p, hwz, show z = 0 from congrArg Subtype.val hz0]
    exact map_zero _

end BareCurves

end
