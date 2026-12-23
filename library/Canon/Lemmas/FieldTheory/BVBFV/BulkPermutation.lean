/-
Configuration integrals under a renumbering of the bulk points.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.PermutationIntegral

/-!
# Renumbering the bulk points

Renumbering the bulk points of configurations by a permutation `σ` multiplies the integral of an
alternating form by `sgn σ ^ (n + 1)`, as their coordinates are renumbered in blocks of `n + 1`.

## Main definitions and results

* `BVBFV.bulkPermute`: the renumbering on tangent vectors.
* `BVBFV.configurationIntegral_bulkPermute`: **the sign of a renumbering.**

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k m : ℕ}

/-- Renumbering the bulk points in tangent vectors of configurations. -/
def bulkPermute (n m : ℕ) (σ : Equiv.Perm (Fin k)) :
    ConfigurationVector n k m →L[ℝ] ConfigurationVector n k m :=
  ContinuousLinearMap.prod
    (ContinuousLinearMap.pi fun v =>
      (ContinuousLinearMap.proj (σ v)).comp (ContinuousLinearMap.fst ℝ _ _))
    (ContinuousLinearMap.snd ℝ _ _)

/-- Renumbering the bulk points in a list of coordinates. -/
def bulkCoordinatePermute (n m : ℕ) (σ : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin (k * (n + 1) + m * n)) :=
  (coordinateIndex n k m).symm.permCongr
    (Equiv.Perm.sumCongr (Equiv.prodCongrLeft fun _ : Fin (n + 1) => σ) (Equiv.refl _))

/-- The sign of renumbering the coordinates. -/
theorem sign_bulkCoordinatePermute (σ : Equiv.Perm (Fin k)) :
    Equiv.Perm.sign (bulkCoordinatePermute n m σ) = Equiv.Perm.sign σ ^ (n + 1) := by
  simp [bulkCoordinatePermute, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr,
    Equiv.Perm.sign_prodCongrLeft]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]

/-- The coordinate frame of the renumbered configuration. -/
theorem configurationFrame_bulkPermute (σ : Equiv.Perm (Fin k)) (c x : Fin k → M)
    (e y : Fin m → N) :
    configurationFrame (c ∘ σ) (x ∘ σ) e y =
      bulkPermute n m σ ∘ configurationFrame c x e y ∘ bulkCoordinatePermute n m σ := by
  funext i
  simp only [Function.comp_apply, configurationFrame, bulkCoordinatePermute,
    Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  rcases coordinateIndex n k m i with ⟨v, a⟩ | ⟨v, a⟩
  · simp only [Equiv.Perm.sumCongr_apply, Sum.map_inl, Equiv.prodCongrLeft_apply]
    refine Prod.ext (funext fun b => ?_) rfl
    simp only [bulkPermute, ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.coe_fst']
    by_cases hb : b = v
    · subst hb; simp
    · simp [Pi.single_eq_of_ne hb, Pi.single_eq_of_ne (σ.injective.ne hb)]
  · simp only [Equiv.Perm.sumCongr_apply, Sum.map_inr, Equiv.refl_apply]
    refine Prod.ext (funext fun b => ?_) rfl
    simp [bulkPermute]

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]
  (oM : Manifold.Orientation (𝓡∂ (n + 1)) M) (oN : Manifold.Orientation (𝓡 n) N)

/-- **Renumbering the bulk points** multiplies the integral of an alternating form by the sign of
the permutation to the power of the dimension. -/
theorem configurationIntegral_bulkPermute (σ : Equiv.Perm (Fin k))
    (F : (Fin k → M) → (Fin m → N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ)
    (hF : ∀ x y (π : Equiv.Perm (Fin (k * (n + 1) + m * n))) w,
      F x y (w ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * F x y w) :
    configurationIntegral oM oN (fun x y w => F (x ∘ σ) y (bulkPermute n m σ ∘ w)) =
      (((Equiv.Perm.sign σ ^ (n + 1) : ℤˣ) : ℤ) : ℂ) * configurationIntegral oM oN F := by
  set u : ℂ := (((Equiv.Perm.sign σ ^ (n + 1) : ℤˣ) : ℤ) : ℂ) with hu
  have hu1 : u * u = 1 := by
    rw [hu, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
  let T : ConfigurationVector n k m ≃ᵐ ConfigurationVector n k m :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin k => EuclideanSpace ℝ (Fin (n + 1))) σ.symm).prodCongr
      (MeasurableEquiv.refl (Fin m → EuclideanSpace ℝ (Fin n)))
  have hT : ⇑T = bulkPermute n m σ := by
    funext z
    refine Prod.ext (funext fun b => ?_) rfl
    have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin k => EuclideanSpace ℝ (Fin (n + 1)))
      σ.symm z.1 (σ b)
    rw [Equiv.symm_apply_apply] at h
    exact h
  have hmp : MeasurePreserving T volume volume :=
    (volume_measurePreserving_piCongrLeft
      (fun _ : Fin k => EuclideanSpace ℝ (Fin (n + 1))) σ.symm).prod (MeasurePreserving.id volume)
  have htarget : ∀ (c : Fin k → M) (e : Fin m → N),
      configurationTarget (n := n) c e = T ⁻¹' configurationTarget (c ∘ σ) e := by
    intro c e
    ext z
    rw [Set.mem_preimage, hT]
    refine and_congr (σ.forall_congr_right.symm) (and_congr Iff.rfl (and_congr ?_ Iff.rfl))
    exact (σ.injective_comp fun b => (extChartAt (𝓡∂ (n + 1)) (c b)).symm (z.1 b)).symm
  have hint : ∀ (c : Fin k → M) (e : Fin m → N) (z : ConfigurationVector n k m),
      configurationIntegrand oM oN (fun x y w => F (x ∘ σ) y (bulkPermute n m σ ∘ w)) c e z =
        u * configurationIntegrand oM oN F (c ∘ σ) e (T z) := by
    intro c e z
    rw [hT]
    set x := fun v => (extChartAt (𝓡∂ (n + 1)) (c v)).symm (z.1 v)
    set y := fun v => (extChartAt (𝓡 n) (e v)).symm (z.2 v)
    show ((((∏ v, (Manifold.chartPartition (𝓡∂ (n + 1)) M).1 (c v) (x v)) *
        ∏ v, (Manifold.chartPartition (𝓡 n) N).1 (e v) (y v)) *
          configurationSign oM oN c x e y : ℝ) : ℂ) *
        F (x ∘ σ) y (bulkPermute n m σ ∘ configurationFrame c x e y) =
      u * (((((∏ v, (Manifold.chartPartition (𝓡∂ (n + 1)) M).1 (c (σ v)) (x (σ v))) *
        ∏ v, (Manifold.chartPartition (𝓡 n) N).1 (e v) (y v)) *
          configurationSign oM oN (c ∘ σ) (x ∘ σ) e y : ℝ) : ℂ) *
        F (x ∘ σ) y (configurationFrame (c ∘ σ) (x ∘ σ) e y))
    rw [Equiv.prod_comp σ fun v => (Manifold.chartPartition (𝓡∂ (n + 1)) M).1 (c v) (x v),
      show configurationSign oM oN (c ∘ σ) (x ∘ σ) e y = configurationSign oM oN c x e y from
        congrArg (· * _) (Equiv.prod_comp σ fun v => Manifold.frameSign (oM.toFun (x v)) fun a =>
          tangentCoordChange (𝓡∂ (n + 1)) (c v) (x v) (x v)
            (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1)),
      configurationFrame_bulkPermute, ← Function.comp_assoc, hF, sign_bulkCoordinatePermute]
    linear_combination (-(((((∏ v, (Manifold.chartPartition (𝓡∂ (n + 1)) M).1 (c v) (x v)) *
        ∏ v, (Manifold.chartPartition (𝓡 n) N).1 (e v) (y v)) *
          configurationSign oM oN c x e y : ℝ) : ℂ) *
        F (x ∘ σ) y (bulkPermute n m σ ∘ configurationFrame c x e y))) * hu1
  have hform : ∀ (τ : Equiv.Perm (Fin k)) {F : (Fin k → M) → (Fin m → N) →
      (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ},
      Supplements.IsConfigurationForm F → Supplements.IsConfigurationForm fun x y w =>
        F (x ∘ τ) y (bulkPermute n m τ ∘ w) := fun τ F h x y hx hy hi => by
    obtain ⟨Ω, hΩ⟩ := h (x ∘ τ) y (hx.comp τ.injective) hy fun v => hi (τ v)
    exact ⟨Ω.compLinearMap (bulkPermute n m τ).toLinearMap, fun w => hΩ _⟩
  have hiff : ∀ (c : Fin k → M) (e : Fin m → N),
      IntegrableOn (configurationIntegrand oM oN
        (fun x y w => F (x ∘ σ) y (bulkPermute n m σ ∘ w)) c e) (configurationTarget c e) ↔
      IntegrableOn (configurationIntegrand oM oN F (c ∘ σ) e) (configurationTarget (c ∘ σ) e) := by
    intro c e
    rw [funext (hint c e), htarget c e]
    exact (integrable_const_mul_iff (left_ne_zero_of_mul_eq_one hu1).isUnit _).trans
      (hmp.integrableOn_comp_preimage (f := configurationIntegrand oM oN F (c ∘ σ) e)
        T.measurableEmbedding)
  have hint' : IsConfigurationIntegrable oM oN
      (fun x y w => F (x ∘ σ) y (bulkPermute n m σ ∘ w)) ↔ IsConfigurationIntegrable oM oN F := by
    refine and_congr ⟨fun h => (hform σ.symm h).congr fun x y _ _ _ w => ?_, hform σ⟩
      ⟨fun h c e => ?_, fun h c e => (hiff c e).2 (h _ _)⟩
    · refine congr (congrArg (F · y) (funext fun b => ?_)) (funext fun i =>
        Prod.ext (funext fun b => ?_) rfl)
      · simp
      · simp [bulkPermute]
    · have h' := (hiff (c ∘ σ.symm) e).1 (h _ _)
      rwa [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] at h'
  refine Supplements.configurationIntegral_eq_mul u hint' ?_
  rw [← finsum_comp_equiv
      ((Equiv.arrowCongr σ.symm (Equiv.refl M)).prodCongr (Equiv.refl (Fin m → N)))
      (f := fun ce : (Fin k → M) × (Fin m → N) =>
        ∫ z in configurationTarget ce.1 ce.2, configurationIntegrand oM oN F ce.1 ce.2 z),
    ← smul_eq_mul u (∑ᶠ _, _), smul_finsum]
  refine finsum_congr fun ce => ?_
  simp only [hint, integral_const_mul, smul_eq_mul, htarget ce.1 ce.2]
  rw [hmp.setIntegral_preimage_emb T.measurableEmbedding
    (configurationIntegrand oM oN F (ce.1 ∘ σ) ce.2)]
  rfl

end BVBFV
