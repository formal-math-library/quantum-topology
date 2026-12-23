/-
Configuration integrals under a renumbering of the boundary points.
-/
import Canon.Lemmas.FieldTheory.BVBFV.ConfigurationForm
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.WedgeList
import Mathlib.GroupTheory.Perm.Sign

/-!
# Renumbering the boundary points

Renumbering the boundary points of configurations by a permutation `σ` is a change of variables of
Lebesgue measure in every product of charts and multiplies the orientation of `M^k × N^m` by
`sgn σ ^ n`, so it multiplies the integral of an alternating form by this sign.

## Main definitions

* `FieldTheoryResults.BVBFV.configurationPermute`: the renumbering on tangent vectors.

## Main results

* `FieldTheoryResults.BVBFV.configurationIntegral_permute`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set
open scoped Manifold ContDiff
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

variable {n k m m' : ℕ}

/-- Renumbering the boundary points in tangent vectors of configurations. -/
def configurationPermute (n k : ℕ) (σ : Fin m ≃ Fin m') :
    ConfigurationVector n k m' →L[ℝ] ConfigurationVector n k m :=
  (ContinuousLinearMap.fst ℝ _ _).prod
    (ContinuousLinearMap.pi fun b =>
      (ContinuousLinearMap.proj (σ b)).comp (ContinuousLinearMap.snd ℝ _ _))

/-- Renumbering the boundary points in a list of coordinates. -/
def coordinatePermute (n k : ℕ) (σ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (k * (n + 1) + m * n)) :=
  (coordinateIndex n k m).symm.permCongr
    (Equiv.Perm.sumCongr (Equiv.refl _) (Equiv.prodCongrLeft fun _ : Fin n => σ))

/-- The sign of renumbering the coordinates. -/
theorem sign_coordinatePermute (σ : Equiv.Perm (Fin m)) :
    Equiv.Perm.sign (coordinatePermute n k σ) = Equiv.Perm.sign σ ^ n := by
  simp [coordinatePermute, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr,
    Equiv.Perm.sign_prodCongrLeft]

/-- The product of a list of forms alternates in the vectors. -/
theorem wedgeValue_comp_perm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : List (HomForm W)) {D : ℕ} (π : Equiv.Perm (Fin D)) (w : Fin D → W) :
    wedgeValue L (w ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℝ) * wedgeValue L w := by
  rw [← wedgeForm_apply, ← wedgeForm_apply, ← zsmul_eq_mul]
  exact (wedgeForm D L).toAlternatingMap.map_perm w π

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]

/-- The coordinate frame of the renumbered configuration. -/
theorem configurationFrame_permute (σ : Equiv.Perm (Fin m)) (c x : Fin k → M) (e y : Fin m → N) :
    configurationFrame c x (e ∘ σ) (y ∘ σ) =
      configurationPermute n k σ ∘ configurationFrame c x e y ∘ coordinatePermute n k σ := by
  funext i
  simp only [Function.comp_apply, configurationFrame, coordinatePermute, Equiv.permCongr_apply,
    Equiv.symm_symm, Equiv.apply_symm_apply]
  rcases coordinateIndex n k m i with ⟨v, a⟩ | ⟨v, a⟩
  · simp only [Equiv.Perm.sumCongr_apply, Sum.map_inl, Equiv.refl_apply]
    refine Prod.ext rfl (funext fun b => ?_)
    simp [configurationPermute]
  · simp only [Equiv.Perm.sumCongr_apply, Sum.map_inr, Equiv.prodCongrLeft_apply]
    refine Prod.ext rfl (funext fun b => ?_)
    simp only [configurationPermute, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.coe_snd']
    by_cases hb : b = v
    · subst hb; simp
    · simp [Pi.single_eq_of_ne hb, Pi.single_eq_of_ne (σ.injective.ne hb)]

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  (oM : Manifold.Orientation (𝓡∂ (n + 1)) M) (oN : Manifold.Orientation (𝓡 n) N)

/-- An alternating form with renumbered boundary points: its integrability and its integral. -/
theorem permute_configurationIntegral (σ : Equiv.Perm (Fin m))
    (F : (Fin k → M) → (Fin m → N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ)
    (hF : ∀ x y (π : Equiv.Perm (Fin (k * (n + 1) + m * n))) w,
      F x y (w ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * F x y w) :
    (IsConfigurationIntegrable oM oN
        (fun x y w => F x (y ∘ σ) (configurationPermute n k σ ∘ w)) ↔
      IsConfigurationIntegrable oM oN F) ∧
    configurationIntegral oM oN (fun x y w => F x (y ∘ σ) (configurationPermute n k σ ∘ w)) =
      (((Equiv.Perm.sign σ ^ n : ℤˣ) : ℤ) : ℂ) * configurationIntegral oM oN F := by
  set u : ℂ := (((Equiv.Perm.sign σ ^ n : ℤˣ) : ℤ) : ℂ) with hu
  have hu1 : u * u = 1 := by
    rw [hu, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
  -- the change of variables
  let T : ConfigurationVector n k m ≃ᵐ ConfigurationVector n k m :=
    (MeasurableEquiv.refl (Fin k → EuclideanSpace ℝ (Fin (n + 1)))).prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ : Fin m => EuclideanSpace ℝ (Fin n)) σ.symm)
  have hT : ⇑T = configurationPermute n k σ := by
    funext z
    refine Prod.ext rfl (funext fun b => ?_)
    have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin m => EuclideanSpace ℝ (Fin n)) σ.symm
      z.2 (σ b)
    rw [Equiv.symm_apply_apply] at h
    exact h
  have hmp : MeasurePreserving T volume volume :=
    (MeasurePreserving.id volume).prod (volume_measurePreserving_piCongrLeft
      (fun _ : Fin m => EuclideanSpace ℝ (Fin n)) σ.symm)
  have htarget : ∀ (c : Fin k → M) (e : Fin m → N),
      configurationTarget (n := n) c e = T ⁻¹' configurationTarget c (e ∘ σ) := by
    intro c e
    ext z
    rw [Set.mem_preimage, hT]
    refine and_congr Iff.rfl (and_congr (σ.forall_congr_right.symm) (and_congr Iff.rfl ?_))
    exact (σ.injective_comp fun b => (extChartAt (𝓡 n) (e b)).symm (z.2 b)).symm
  have hint : ∀ (c : Fin k → M) (e : Fin m → N) (z : ConfigurationVector n k m),
      configurationIntegrand oM oN
          (fun x y w => F x (y ∘ σ) (configurationPermute n k σ ∘ w)) c e z =
        u * configurationIntegrand oM oN F c (e ∘ σ) (T z) := by
    intro c e z
    rw [hT]
    set x := fun v => (extChartAt (𝓡∂ (n + 1)) (c v)).symm (z.1 v)
    set y := fun v => (extChartAt (𝓡 n) (e v)).symm (z.2 v)
    show ((((∏ v, (Manifold.chartPartition (𝓡∂ (n + 1)) M).1 (c v) (x v)) *
        ∏ v, (Manifold.chartPartition (𝓡 n) N).1 (e v) (y v)) *
          configurationSign oM oN c x e y : ℝ) : ℂ) *
        F x (y ∘ σ) (configurationPermute n k σ ∘ configurationFrame c x e y) =
      u * (((((∏ v, (Manifold.chartPartition (𝓡∂ (n + 1)) M).1 (c v) (x v)) *
        ∏ v, (Manifold.chartPartition (𝓡 n) N).1 (e (σ v)) (y (σ v))) *
          configurationSign oM oN c x (e ∘ σ) (y ∘ σ) : ℝ) : ℂ) *
        F x (y ∘ σ) (configurationFrame c x (e ∘ σ) (y ∘ σ)))
    rw [Equiv.prod_comp σ fun v => (Manifold.chartPartition (𝓡 n) N).1 (e v) (y v),
      show configurationSign oM oN c x (e ∘ σ) (y ∘ σ) = configurationSign oM oN c x e y from
        congrArg (_ * ·) (Equiv.prod_comp σ fun v => Manifold.frameSign (oN.toFun (y v)) fun a =>
          tangentCoordChange (𝓡 n) (e v) (y v) (y v)
            (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1)),
      configurationFrame_permute, ← Function.comp_assoc, hF, sign_coordinatePermute]
    linear_combination (-(((((∏ v, (Manifold.chartPartition (𝓡∂ (n + 1)) M).1 (c v) (x v)) *
        ∏ v, (Manifold.chartPartition (𝓡 n) N).1 (e v) (y v)) *
          configurationSign oM oN c x e y : ℝ) : ℂ) *
        F x (y ∘ σ) (configurationPermute n k σ ∘ configurationFrame c x e y))) * hu1
  have hform : ∀ (τ : Equiv.Perm (Fin m)) {F : (Fin k → M) → (Fin m → N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ},
      Supplements.IsConfigurationForm F → Supplements.IsConfigurationForm fun x y w =>
        F x (y ∘ τ) (configurationPermute n k τ ∘ w) := fun τ F h x y hx hy hi => by
    obtain ⟨Ω, hΩ⟩ := h x (y ∘ τ) hx (hy.comp τ.injective) hi
    exact ⟨Ω.compLinearMap (configurationPermute n k τ).toLinearMap, fun w => hΩ _⟩
  have hu0 : u ≠ 0 := left_ne_zero_of_mul_eq_one hu1
  have hiff : ∀ (c : Fin k → M) (e : Fin m → N),
      IntegrableOn (configurationIntegrand oM oN
        (fun x y w => F x (y ∘ σ) (configurationPermute n k σ ∘ w)) c e) (configurationTarget c e) ↔
      IntegrableOn (configurationIntegrand oM oN F c (e ∘ σ)) (configurationTarget c (e ∘ σ)) := by
    intro c e
    rw [funext (hint c e), htarget c e]
    exact (integrable_const_mul_iff hu0.isUnit _).trans
      (hmp.integrableOn_comp_preimage (f := configurationIntegrand oM oN F c (e ∘ σ))
        T.measurableEmbedding)
  have hint' : IsConfigurationIntegrable oM oN
      (fun x y w => F x (y ∘ σ) (configurationPermute n k σ ∘ w)) ↔
        IsConfigurationIntegrable oM oN F := by
    refine and_congr ⟨fun h => (hform σ.symm h).congr fun x y _ _ _ w => ?_, hform σ⟩
      ⟨fun h c e => ?_, fun h c e => (hiff c e).2 (h _ _)⟩
    · refine congrArg₂ (F x) (funext fun b => ?_) (funext fun i => Prod.ext rfl (funext fun b => ?_))
      · simp
      · simp [configurationPermute]
    · have h' := (hiff c (e ∘ σ.symm)).1 (h _ _)
      rwa [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] at h'
  refine ⟨hint', Supplements.configurationIntegral_eq_mul u hint' ?_⟩
  rw [← finsum_comp_equiv
      ((Equiv.refl (Fin k → M)).prodCongr (Equiv.arrowCongr σ.symm (Equiv.refl N)))
      (f := fun ce : (Fin k → M) × (Fin m → N) =>
        ∫ z in configurationTarget ce.1 ce.2, configurationIntegrand oM oN F ce.1 ce.2 z),
    ← smul_eq_mul u (∑ᶠ _, _), smul_finsum]
  refine finsum_congr fun ce => ?_
  simp only [hint, integral_const_mul, smul_eq_mul, htarget ce.1 ce.2]
  rw [hmp.setIntegral_preimage_emb T.measurableEmbedding
    (configurationIntegrand oM oN F ce.1 (ce.2 ∘ σ))]
  rfl

/-- **Renumbering the boundary points** multiplies the integral of an alternating form by the sign
of the permutation to the power of the dimension of the boundary. -/
theorem configurationIntegral_permute (σ : Equiv.Perm (Fin m))
    (F : (Fin k → M) → (Fin m → N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ)
    (hF : ∀ x y (π : Equiv.Perm (Fin (k * (n + 1) + m * n))) w,
      F x y (w ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * F x y w) :
    configurationIntegral oM oN (fun x y w => F x (y ∘ σ) (configurationPermute n k σ ∘ w)) =
      (((Equiv.Perm.sign σ ^ n : ℤˣ) : ℤ) : ℂ) * configurationIntegral oM oN F :=
  (permute_configurationIntegral oM oN σ F hF).2

variable {oM oN} in
/-- **A renumbered integrable form is integrable.** -/
theorem isConfigurationIntegrable_permute (σ : Equiv.Perm (Fin m))
    {F : (Fin k → M) → (Fin m → N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ}
    (hF : ∀ x y (π : Equiv.Perm (Fin (k * (n + 1) + m * n))) w,
      F x y (w ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * F x y w)
    (h : IsConfigurationIntegrable oM oN F) :
    IsConfigurationIntegrable oM oN
      (fun x y w => F x (y ∘ σ) (configurationPermute n k σ ∘ w)) :=
  (permute_configurationIntegral oM oN σ F hF).1.2 h

end FieldTheoryResults.BVBFV
