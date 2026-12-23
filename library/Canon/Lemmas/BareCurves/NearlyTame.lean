/-
Nearly holomorphic maps are tame.
-/
import Canon.Lemmas.BareCurves.Invariance
import Canon.Lemmas.BareCurves.TameCurves

/-!
# Nearly holomorphic maps are tame

## Main results

* `BareCurves.IsNearlyHolomorphic.add_le`: the area of a nearly holomorphic map bounds its energy.
* `BareCurves.exists_forall_isTameMap_of_isNearlyHolomorphic`: nearly holomorphic maps to a compact
  set are tame.
-/

open Manifold Set SkeinCount
open FurtherProofs.OoguriVafa (partialDeriv)
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}
  {L : Set X} {u : BareMap L}

/-- The area density is the value of the form on the partial derivatives. -/
private theorem areaDensity_eq (p : u.carrier) : areaDensity σ u p = σ.toFun (u.toFun p)
    ![(mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 1 (1 : ℝ)) :
        TangentSpace 𝓘(ℝ, E) (u.toFun p)),
      mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 0 (1 : ℝ))] :=
  congrArg (σ.toFun (u.toFun p)) (funext fun i => by fin_cases i <;> rfl)

/-- The area of a nearly holomorphic map bounds its energy. -/
theorem IsNearlyHolomorphic.add_le (hu : IsNearlyHolomorphic σ J u)
    (hJ : IsAlmostComplexStructure J) (ht : σ.IsTamed J) (p : u.carrier) :
    let a : TangentSpace 𝓘(ℝ, E) (u.toFun p) :=
      mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 0 (1 : ℝ))
    let b : TangentSpace 𝓘(ℝ, E) (u.toFun p) :=
      mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 1 (1 : ℝ))
    σ.toFun (u.toFun p) ![a, J _ a] + σ.toFun (u.toFun p) ![b, J _ b] ≤
      14 * areaDensity σ u p := by
  intro a b
  obtain ⟨h1, h2⟩ := hu.apply_frame p
  have hA : ∀ v, J (u.toFun p) (J (u.toFun p) v) = -v := fun v =>
    DFunLike.congr_fun (hJ.comp_self (u.toFun p)) v
  have key : ∀ (f : E [⋀^Fin 2]→L[ℝ] ℝ) (A : E →L[ℝ] E) (a b : E), (∀ v, A (A v) = -v) →
      (∀ v, 0 ≤ f ![v, A v]) → 4 * f ![a - A b, A (a - A b)] ≤ f ![b, A b] →
      f ![b, A b] ≤ 4 * f ![b, a] → f ![a, A a] + f ![b, A b] ≤ 14 * f ![b, a] := by
    intro f A a b hA hf h1 h2
    have h3 := apply_two_sub_le hf (A b) (-(a - A b))
    have h4 : f ![A b, A (A b)] = f ![b, A b] := by
      rw [hA, apply_two_neg, apply_two_swap, neg_neg]
    rw [apply_two_neg_neg, sub_neg_eq_add, add_sub_cancel, h4] at h3
    linarith
  rw [areaDensity_eq]
  exact key (σ.toFun (u.toFun p)) (J (u.toFun p)) a b hA (apply_nonneg_of_isTamed σ ht _) h1 h2

/-- **Close forms have close areas.** -/
theorem IsNearlyHolomorphic.abs_areaDensity_sub_le (hu : IsNearlyHolomorphic σ J u)
    (hJ : IsAlmostComplexStructure J) (ht : σ.IsTamed J) {σ' : SymplecticForm 𝓘(ℝ, E) X} {ε : ℝ}
    (hε : 0 ≤ ε) (p : u.carrier) (h : ∀ v w : TangentSpace 𝓘(ℝ, E) (u.toFun p),
      |σ'.toFun (u.toFun p) ![v, w] - σ.toFun (u.toFun p) ![v, w]| ≤
        ε * (σ.toFun (u.toFun p) ![v, J _ v] + σ.toFun (u.toFun p) ![w, J _ w])) :
    |areaDensity σ' u p - areaDensity σ u p| ≤ ε * 14 * areaDensity σ u p := by
  have h1 := h (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 1 (1 : ℝ)))
    (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 0 (1 : ℝ)))
  rw [← areaDensity_eq, ← areaDensity_eq] at h1
  linarith [mul_le_mul_of_nonneg_left (hu.add_le hJ ht p) hε]

variable [FiniteDimensional ℝ E] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {w : X → V}

/-- **Nearly holomorphic maps are tame**, in a compact set for one constant. -/
theorem exists_forall_isTameMap_of_isNearlyHolomorphic (hJ : IsAlmostComplexStructure J)
    (ht : σ.IsTamed J) (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) {K : Set X} (hK : IsCompact K) :
    ∃ C, 0 ≤ C ∧ ∀ {L : Set X} (u : BareMap L), IsNearlyHolomorphic σ J u →
      (∀ p, u.toFun p ∈ K) → IsTameMap σ u w C := by
  obtain ⟨M, hM, hMK⟩ := exists_forall_abs_le σ hJ ht hw hK
  refine ⟨M * 14, by positivity, fun u hu huK => ⟨hu.1, fun p => ?_, fun p => ?_⟩⟩
  · have h1 := hu.add_le hJ ht p
    have h2 := apply_nonneg_of_isTamed σ ht (u.toFun p)
    linarith [h2 (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 0 (1 : ℝ))),
      h2 (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 1 (1 : ℝ)))]
  · have h2 (j : Fin 2) : partialDeriv (w ∘ u.toFun) j p = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w (u.toFun p)
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single j (1 : ℝ))) :=
      DFunLike.congr_fun (mfderiv_comp p ((hw _).mdifferentiableAt (by simp))
        ((hu.1 _).mdifferentiableAt (by simp))) _
    rw [h2, h2, mul_assoc]
    refine (add_le_add ((hMK _ (huK p)).2 _) ((hMK _ (huK p)).2 _)).trans ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hu.add_le hJ ht p) hM

end BareCurves
