/-
Composites of distributions with a common density.
-/
import Canon.Lemmas.Analysis.TemperateDistribution.Composite
import Canon.Lemmas.Analysis.TemperateDistribution.JointDensity

/-!
# Composites of distributions with a common density

Suppose that the products `A φ * B ψ` of a distribution `A` on `ℝ^(n ⊔ m)` and a distribution `B` on
`ℝ^(m ⊔ l)` are integrals of a smooth density over the differences of the two values of the
variables in `m` and further variables.  Then the pull-backs of `A` and `B` have a joint density, so
that `A` and `B` are composable as soon as the density at equal values extends to functions that do
not decay in the variables of `m`.

## Main results

* `TemperateDistribution.HasCommonDensity.isComposite`
-/

noncomputable section

open Filter MeasureTheory OscillatoryIntegral
open scoped SchwartzMap

namespace TemperateDistribution

variable {n m l : Type} [Fintype n] [Fintype m] [Fintype l]

/-- The measure on all variables as a product. -/
theorem measurePreserving_arrange {R : Type*} [MeasurableSpace R] (ρ : Measure R) [SFinite ρ] :
    MeasurePreserving (fun z : ((m → ℝ) × R) × (l → ℝ) × (n → ℝ) =>
      ((Sum.elim z.2.2 (Sum.elim z.1.1 z.2.1), z.1.2) : (n ⊕ m ⊕ l → ℝ) × R))
      ((volume.prod ρ).prod (volume.prod volume)) (volume.prod ρ) := by
  have h1 : MeasurePreserving (fun z : (n → ℝ) × (m → ℝ) × (l → ℝ) =>
      (Sum.elim z.1 (Sum.elim z.2.1 z.2.2) : n ⊕ m ⊕ l → ℝ))
      (volume.prod (volume.prod volume)) volume := by
    have h2 := (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : n ⊕ m ⊕ l => ℝ)).comp
      ((MeasurePreserving.id (volume : Measure (n → ℝ))).prod
        (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : m ⊕ l => ℝ)))
    refine (congrArg (MeasurePreserving · _ _) (funext fun z => funext fun i => ?_)).mp h2
    rcases i with i | i | i <;> rfl
  have h2 : MeasurePreserving (fun z : ((m → ℝ) × R) × (l → ℝ) => ((z.1.1, z.2), z.1.2))
      ((volume.prod ρ).prod volume) ((volume.prod volume).prod ρ) :=
    ((measurePreserving_prodAssoc (volume : Measure (m → ℝ)) (volume : Measure (l → ℝ)) ρ).symm
      MeasurableEquiv.prodAssoc).comp (((MeasurePreserving.id (volume : Measure (m → ℝ))).prod
        Measure.measurePreserving_swap).comp (measurePreserving_prodAssoc _ _ _))
  have h3 := ((measurePreserving_prodAssoc (volume : Measure (n → ℝ))
    ((volume : Measure (m → ℝ)).prod (volume : Measure (l → ℝ))) ρ).symm
      MeasurableEquiv.prodAssoc).comp (((MeasurePreserving.id (volume : Measure (n → ℝ))).prod
        h2).comp (Measure.measurePreserving_swap.comp ((measurePreserving_prodAssoc
          ((volume : Measure (m → ℝ)).prod ρ) (volume : Measure (l → ℝ))
          (volume : Measure (n → ℝ))).symm MeasurableEquiv.prodAssoc)))
  exact (h1.prod (MeasurePreserving.id ρ)).comp h3

variable {R W : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R] [MeasurableSpace R]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The products `A φ * B ψ` are given by the density `a`: the arguments of `φ` and `ψ` are the
components of `p`, those of `ψ` in `m` less the first variable. -/
structure HasCommonDensity (A : 𝓢(n ⊕ m → ℝ, ℂ) →L[ℂ] ℂ) (B : 𝓢(m ⊕ l → ℝ, ℂ) →L[ℂ] ℂ)
    (a : (m → ℝ) × R → ℂ) (p : (m → ℝ) × R →L[ℝ] n ⊕ m ⊕ l → ℝ) (T : (m → ℝ) × R →L[ℝ] W)
    (ρ : Measure R) : Prop extends IsDensity a p T where
  mul_eq (φ : 𝓢(n ⊕ m → ℝ, ℂ)) (ψ : 𝓢(m ⊕ l → ℝ, ℂ)) :
    A φ * B ψ = ∫ q, a q * (φ (fun i => p q (Sum.map id Sum.inl i)) *
      ψ (Sum.elim (fun j => p q (.inr (.inl j)) - q.1 j) fun k => p q (.inr (.inr k))))
        ∂volume.prod ρ

namespace HasCommonDensity

variable [FiniteDimensional ℝ R] [BorelSpace R] {A : 𝓢(n ⊕ m → ℝ, ℂ) →L[ℂ] ℂ}
  {B : 𝓢(m ⊕ l → ℝ, ℂ) →L[ℂ] ℂ} {a : (m → ℝ) × R → ℂ} {p : (m → ℝ) × R →L[ℝ] n ⊕ m ⊕ l → ℝ}
  {T : (m → ℝ) × R →L[ℝ] W} {ρ : Measure R} [ρ.IsAddHaarMeasure]
  (h : HasCommonDensity A B a p T ρ)

/-- The variables of a common density among all variables. -/
def common (n m l : Type) (R : Type*) [NormedAddCommGroup R] [NormedSpace ℝ R] :
    (n ⊕ m ⊕ l → ℝ) × R →L[ℝ] (m → ℝ) × R :=
  ((ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : n ⊕ m ⊕ l => ℝ) (.inr (.inl j))).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      (ContinuousLinearMap.snd ℝ _ _)

/-- The variables of the last factor, next to zeros. -/
def last (n m l : Type) : (n ⊕ m ⊕ l → ℝ) →L[ℝ] n ⊕ m ⊕ l → ℝ :=
  ContinuousLinearMap.pi (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) fun k =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ⊕ m ⊕ l => ℝ) (.inr (.inr k))))

omit [FiniteDimensional ℝ R] [BorelSpace R] [MeasurableSpace R] in
/-- The arguments of a common density among all variables. -/
def arguments (p : (m → ℝ) × R →L[ℝ] n ⊕ m ⊕ l → ℝ) : (n ⊕ m ⊕ l → ℝ) × R →L[ℝ] n ⊕ m ⊕ l → ℝ :=
  p.comp (common n m l R) + (last n m l).comp (ContinuousLinearMap.fst ℝ _ _)

include h

/-- **The pull-backs have a joint density.** -/
theorem hasJointDensity : HasJointDensity (pullback (Equiv.sumAssoc n m l) A)
    (pullback (Equiv.sumComm (m ⊕ l) n) B) (fun q => a (common n m l R q)) (arguments p)
    (T.comp (common n m l R)) ρ := by
  have h0 : IsDensity (fun q => a (common n m l R q)) (arguments p) (T.comp (common n m l R)) := by
    obtain ⟨w, g, ha, hw⟩ := h.exists_decay
    refine ⟨⟨_, g, ha.comp (fun q => by linarith [hw q, norm_nonneg (T q)]) (common n m l R),
      fun q => hw _⟩, fun s h1 h2 => h.eq_zero s h1 ?_⟩
    have h3 : arguments p (0, s) = p (0, s) + last n m l 0 := rfl
    rwa [h3, map_zero, add_zero] at h2
  refine ⟨h0, fun φ ψ => ?_⟩
  obtain ⟨h1, h2⟩ := h0.contDiff_and_bound φ ψ
  obtain ⟨φ', hφ', hA⟩ := pullback_apply (Equiv.sumAssoc n m l) A φ
  obtain ⟨ψ', hψ', hB⟩ := pullback_apply (Equiv.sumComm (m ⊕ l) n) B ψ
  obtain ⟨C, hC⟩ := h2 0 (Module.finrank ℝ ((n ⊕ m ⊕ l → ℝ) × R) + 1)
  have hi := integrable_of_bound (volume.prod ρ) h1.continuous
    fun q => by simpa only [norm_iteratedFDeriv_zero] using hC q
  have hM := measurePreserving_arrange (n := n) (m := m) (l := l) ρ
  rw [hA, hB, h.mul_eq, ← hM.map_eq,
    integral_map hM.aemeasurable h1.continuous.aestronglyMeasurable]
  refine Eq.trans ?_ (integral_prod _ (hM.integrable_comp_of_integrable hi)).symm
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  let f : (l → ℝ) → ℂ := fun z => φ fun i =>
    Sum.elim (fun i => p q (Sum.map id Sum.inl i)) z ((Equiv.sumAssoc n m l).symm i)
  let g : (n → ℝ) → ℂ := fun z => ψ fun i =>
    Sum.elim (Sum.elim (fun j => p q (.inr (.inl j)) - q.1 j) fun k => p q (.inr (.inr k))) z
      ((Equiv.sumComm (m ⊕ l) n).symm i)
  have h3 : ∀ z : (l → ℝ) × (n → ℝ), a (common n m l R (Sum.elim z.2 (Sum.elim q.1 z.1), q.2)) *
      (φ (arguments p (Sum.elim z.2 (Sum.elim q.1 z.1), q.2)) *
        ψ (arguments p (Sum.elim z.2 (Sum.elim q.1 z.1), q.2) - Sum.elim z.2 (Sum.elim q.1 z.1))) =
      a q * (f ((fun k => p q (.inr (.inr k))) + z.1) * g ((fun i => p q (.inl i)) - z.2)) := by
    intro z
    refine congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) (congrArg φ (funext fun i => ?_))
      (congrArg ψ (funext fun i => ?_)))
    · rcases i with i | i | i
      · exact add_zero _
      · exact add_zero _
      · rfl
    · rcases i with i | i | i
      · exact congrArg (· - z.2 i) (add_zero _)
      · exact congrArg (· - q.1 i) (add_zero _)
      · exact add_sub_cancel_right _ (z.1 i)
  change _ = ∫ z : (l → ℝ) × (n → ℝ), a (common n m l R (Sum.elim z.2 (Sum.elim q.1 z.1), q.2)) *
      (φ (arguments p (Sum.elim z.2 (Sum.elim q.1 z.1), q.2)) *
        ψ (arguments p (Sum.elim z.2 (Sum.elim q.1 z.1), q.2) - Sum.elim z.2 (Sum.elim q.1 z.1)))
      ∂volume.prod volume
  simp only [h3, hφ', hψ']
  rw [integral_const_mul, integral_prod_mul (fun z => f ((fun k => p q (.inr (.inr k))) + z))
    fun z => g ((fun i => p q (.inl i)) - z), integral_add_left_eq_self f,
    integral_sub_left_eq_self g]

/-- **The composite** is the push-forward of the density at equal values, if this extends to
functions that do not decay in the variables of `m`. -/
theorem isComposite {C : 𝓢(n ⊕ l → ℝ, ℂ) →L[ℂ] ℂ} {V : ((n ⊕ m ⊕ l → ℝ) → ℂ) →ₗ[ℂ] ℂ}
    (hV : ∀ ψ : 𝓢(n ⊕ m ⊕ l → ℝ, ℂ), V ψ = ∫ r, a (0, r) * ψ (p (0, r)) ∂ρ)
    (hV' : IsBoundedlyContinuous (fun (x : n ⊕ m ⊕ l → ℝ) i => x (Sum.map id Sum.inr i)) V)
    (hC : ∀ φ, C φ = V fun x => φ fun i => x (Sum.map id Sum.inr i)) : IsComposite A B C := by
  have h1 : ∀ r, arguments p (0, r) = p (0, r) := fun r => by
    have h2 : arguments p (0, r) = p (0, r) + last n m l 0 := rfl
    rw [h2, map_zero, add_zero]
  refine ⟨fun x ξ => h.hasJointDensity.transversal, V, h.hasJointDensity.isProduct fun ψ => ?_,
    hV', hC⟩
  simp only [h1]
  exact hV ψ

end HasCommonDensity

end TemperateDistribution

end
