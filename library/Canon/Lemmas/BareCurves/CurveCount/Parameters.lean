/-
Lemmas only: moved structures are tamed at nearby times and for nearby coefficients.
-/
import Canon.Lemmas.BareCurves.Freezing.RigidSections
import Canon.Lemmas.BareCurves.NearbyTimes

/-!
# Nearby parameters

An almost complex structure that is moved by templates and tamed stays tamed if the time and the
coefficients change a little.

## Main results

* `BareCurves.IsContinuousFamily.update`: at one time another tamed structure may serve to measure.
* `BareCurves.IsTemplate.eventually_isTamed_fst`: nearby parameters.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : ℝ → EndoField E X} {t : ℝ}

/-- At one time another tamed structure may serve to measure. -/
theorem IsContinuousFamily.update (hσ' : IsContinuousFamily σ J)
    (hJ : IsAlmostComplexStructure (J t)) {A : EndoField E X} (hA : IsAlmostComplexStructure A)
    (hσA : (σ t).IsTamed A) : IsContinuousFamily σ (Function.update J t A) := by
  intro s K hK ε hε
  obtain rfl | hs := eq_or_ne s t
  · obtain ⟨B, hB, h⟩ := exists_forall_apply_le_mul hA hσA hJ.contMDiff hK
    rw [Function.update_self]
    filter_upwards [hσ' s K hK (ε / (B + 1)) (by positivity)] with s' hs' x hx v w
    have hv := apply_nonneg_of_isTamed _ hσA x v
    have hw := apply_nonneg_of_isTamed _ hσA x w
    refine (hs' x hx v w).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hε.le
    linarith [h x hx v, h x hx w]
  · rw [Function.update_of_ne hs]
    exact hσ' s K hK ε hε

/-- **Nearby parameters.**  If a moved structure is tamed, so are those that are moved with nearby
coefficients at nearby times. -/
theorem IsTemplate.eventually_isTamed_fst {L : Set X} {N : ℕ} {R : Fin N → EndoField E X}
    (hR : IsTemplate L R) (hσ' : IsContinuousFamily σ J) (hJ : IsAlmostComplexStructure (J t))
    (hJ₀ : IsSmoothFamily J₀ t) (hσ₀ : ∀ t, (σ t).IsTamed (J₀ t)) {c : Fin N → ℝ}
    (hc : IsAlmostComplexStructure (movedField R (J₀ t) c))
    (hct : (σ t).IsTamed (movedField R (J₀ t) c)) :
    ∀ᶠ e in 𝓝 (t, c), (σ e.1).IsTamed (movedField R (J₀ e.1) e.2) := by
  obtain ⟨C, hC, -, hRC⟩ := hR.exists_support
  obtain ⟨δ, hδ, -, h1⟩ := (hσ'.update hJ hc hct).exists_forall_le_two_mul (t₀ := t)
    (by rwa [Function.update_self]) (by rwa [Function.update_self]) hC one_pos
  rw [Function.update_self] at h1
  have h2 := hR.isSmoothFamily_movedField hJ₀ (isUnit_of_movedField hc)
  obtain ⟨O, hO, h3, -⟩ := id h2
  filter_upwards [hO, continuousAt_fst.eventually h1, h2.eventually_isWithin (σ := σ t) hct hC hδ]
    with e heO he he'
  refine ⟨h3 e heO, fun x v hv => ?_⟩
  by_cases hx : x ∈ C
  · linarith [hct x v hv, (he x hx _ (he' x hx) v).1]
  · rw [movedField_eq fun j => .inr (hRC j x hx)]
    exact hσ₀ e.1 x v hv

end BareCurves
