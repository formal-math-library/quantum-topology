/-
Tangent vectors to the conjugation orbit of a representation in `SL₂(ℂ)`.
-/
import Canon.CharacterVariety.GoldmanBracket.Pointwise
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.Differential
import Canon.Lemmas.ComparisonTheorems.GoldmanBracket.TraceKernel

/-!
# Tangent vectors to the conjugation orbit

A tangent vector to the space of representations is the derivative along any curve with its
velocity.  At a representation without a common eigenvector it is tangent to the conjugation orbit
exactly when its first variation is a coboundary, and it then kills the invariant functions.

## Main results

* `ComparisonTheorems.GoldmanBracket.hasDerivAt_curve`: tangent vectors as derivatives along curves.
* `ComparisonTheorems.GoldmanBracket.mem_tangentSpace_orbit_iff`: the tangent space of the orbit.
-/

open CharacterVariety Matrix groupCohomology
open scoped Matrix.Norms.Operator Topology

noncomputable section

namespace ComparisonTheorems.GoldmanBracket

variable {π : Type} [Group π] {ρ : π →* SpecialLinearGroup (Fin 2) ℂ}

/-- A tangent vector is the derivative of regular functions along every curve with its velocity. -/
theorem hasDerivAt_curve (D : tangentSpace (coordinateRing π) Set.univ ρ)
    {c : ℂ → π →* SpecialLinearGroup (Fin 2) ℂ} (h0 : c 0 = ρ)
    (hc : ∀ γ, HasDerivAt (fun t => (c t γ).1) (velocity D γ) 0) (f : coordinateRing π) :
    HasDerivAt (fun t => f.1 (c t)) (D.1 f) 0 := by
  obtain ⟨f, hf⟩ := f
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨⟨γ, i, j⟩, rfl⟩ := hf
    exact ((entryLinearMap ℂ ℂ i j).toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt (0 : ℂ)
      (hc γ)
  | algebraMap r =>
    have h1 : D.1 1 = 0 := by simpa using D.2.1 1 1
    refine (hasDerivAt_const (0 : ℂ) r).congr_deriv ?_
    show 0 = D.1 (algebraMap ℂ (coordinateRing π) r)
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
  | add f f' hf hf' h h' => exact ((h.add h').congr_deriv (map_add D.1 ⟨f, hf⟩ ⟨f', hf'⟩).symm)
  | mul f f' hf hf' h h' =>
    refine (h.mul h').congr_deriv ?_
    rw [h0]
    refine Eq.trans ?_ (D.2.1 ⟨f, hf⟩ ⟨f', hf'⟩).symm
    ring

/-- The first variation in terms of matrices. -/
theorem coe_firstVariation (D : tangentSpace (coordinateRing π) Set.univ ρ) (γ : π) :
    (firstVariation ρ D γ).1 = velocity D γ * (ρ γ)⁻¹.1 := rfl

/-- The velocity is the first variation, translated back to the value of the representation. -/
theorem firstVariation_mul (D : tangentSpace (coordinateRing π) Set.univ ρ) (γ : π) :
    (firstVariation ρ D γ).1 * (ρ γ).1 = velocity D γ := by
  have h : (ρ γ)⁻¹.1 * (ρ γ).1 = 1 := congrArg Subtype.val (inv_mul_cancel (ρ γ))
  rw [coe_firstVariation, mul_assoc, h, mul_one]

/-- A tangent vector whose first variation is a coboundary is the derivative along a curve of
conjugates. -/
theorem exists_hasDerivAt_conjRep {D : tangentSpace (coordinateRing π) Set.univ ρ}
    (hD : (firstVariation ρ D).1 ∈ coboundaries₁ (Rep.of (adjoint.comp ρ))) :
    ∃ A : ℂ → SpecialLinearGroup (Fin 2) ℂ, ∀ f : coordinateRing π,
      HasDerivAt (fun t => f.1 (conjRep (A t) ρ)) (D.1 f) 0 := by
  obtain ⟨Y, hY⟩ := hD
  have hX : (-Y.1).trace = 0 := by
    have h : Y.1.trace = 0 := Y.2
    rw [trace_neg, h, neg_zero]
  obtain ⟨A, hA, hc⟩ := exists_curve_coboundary ρ hX
  refine ⟨A, fun f => hasDerivAt_curve D ?_ (fun γ => (hc γ).congr_deriv ?_) f⟩
  · rw [hA]
    exact MonoidHom.ext fun γ => by simp [conjRep]
  · have h1 : (firstVariation ρ D γ).1 = (ρ γ).1 * Y.1 * (ρ γ)⁻¹.1 - Y.1 :=
      (congrArg Subtype.val (congrFun hY γ)).symm
    rw [← firstVariation_mul, h1]
    congr 1
    simp only [mul_neg, neg_mul]
    abel

/-- A tangent vector whose first variation is a coboundary kills the invariant functions. -/
theorem apply_invariant_eq_zero {D : tangentSpace (coordinateRing π) Set.univ ρ}
    (hD : (firstVariation ρ D).1 ∈ coboundaries₁ (Rep.of (adjoint.comp ρ))) (f : invariantRing π) :
    D.1 ⟨f.1, f.2.1⟩ = 0 := by
  obtain ⟨A, hA⟩ := exists_hasDerivAt_conjRep hD
  refine (hA ⟨f.1, f.2.1⟩).unique ?_
  simp only [f.2.2]
  exact hasDerivAt_const (0 : ℂ) _

/-- The derivative of a trace function in the direction of a tangent vector. -/
theorem apply_trace (D : tangentSpace (coordinateRing π) Set.univ ρ) {f : coordinateRing π} {γ : π}
    (hf : ∀ σ, f.1 σ = (σ γ).1.trace) : D.1 f = ((firstVariation ρ D γ).1 * (ρ γ).1).trace := by
  have h : f = entry γ 0 0 + entry γ 1 1 := Subtype.ext (funext fun σ =>
    (hf σ).trans (trace_fin_two _))
  rw [h, map_add, firstVariation_mul, trace_fin_two]
  rfl

/-- At a representation without a common eigenvector the first variation of a tangent vector that
kills the trace functions is a coboundary. -/
theorem firstVariation_mem_coboundaries₁
    (hρ : ¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ γ, ∃ t : ℂ, (ρ γ).1 *ᵥ v = t • v)
    {D : tangentSpace (coordinateRing π) Set.univ ρ}
    (hD : ∀ γ, ((firstVariation ρ D γ).1 * (ρ γ).1).trace = 0) :
    (firstVariation ρ D).1 ∈ coboundaries₁ (Rep.of (adjoint.comp ρ)) := by
  obtain ⟨X, hX, hu⟩ := exists_coboundary_of_trace_eq_zero hρ
    (u := fun γ => (firstVariation ρ D γ).1) (fun a b => (congrArg Subtype.val
      ((mem_cocycles₁_iff _).1 (firstVariation ρ D).2 a b)).trans (add_comm _ _)) hD
  refine ⟨-⟨X, hX⟩, funext fun γ => Subtype.ext ((hu γ).trans ?_).symm⟩
  show _ = (ρ γ).1 * (-X) * (ρ γ)⁻¹.1 - -X
  rw [mul_neg, neg_mul, sub_neg_eq_add, add_comm, sub_eq_add_neg]

/-- **The tangent space of the orbit.**  At a representation without a common eigenvector a tangent
vector is tangent to the conjugation orbit exactly when its first variation is a coboundary. -/
theorem mem_tangentSpace_orbit_iff
    (hρ : ¬ ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ γ, ∃ t : ℂ, (ρ γ).1 *ᵥ v = t • v)
    (D : tangentSpace (coordinateRing π) Set.univ ρ) :
    D.1 ∈ tangentSpace (coordinateRing π)
        (Set.range fun A => (MulAut.conj A).toMonoidHom.comp ρ) ρ ↔
      (firstVariation ρ D).1 ∈ coboundaries₁ (Rep.of (adjoint.comp ρ)) := by
  refine ⟨fun h => firstVariation_mem_coboundaries₁ hρ fun γ => ?_,
    fun h => ⟨D.2.1, fun f hf => ?_⟩⟩
  · have h1 : D.1 1 = 0 := by simpa using D.2.1 1 1
    let f : coordinateRing π := entry γ 0 0 + entry γ 1 1 - (ρ γ).1.trace • 1
    have h2 : D.1 f = 0 := h.2 f <| by
      rintro _ ⟨A, rfl⟩
      have h3 : A⁻¹.1 * A.1 = 1 := congrArg Subtype.val (inv_mul_cancel A)
      have h4 : (A.1 * (ρ γ).1 * A⁻¹.1).trace = (ρ γ).1.trace := by
        rw [trace_mul_comm, ← mul_assoc, h3, one_mul]
      rw [trace_fin_two] at h4
      show (A.1 * (ρ γ).1 * A⁻¹.1) 0 0 + (A.1 * (ρ γ).1 * A⁻¹.1) 1 1 - (ρ γ).1.trace * 1 = 0
      rw [h4, mul_one, sub_self]
    rw [map_sub, map_smul, h1, smul_zero, sub_zero] at h2
    rw [← h2, ← apply_trace D (f := entry γ 0 0 + entry γ 1 1) fun σ => (trace_fin_two _).symm]
  · obtain ⟨A, hA⟩ := exists_hasDerivAt_conjRep h
    refine (hA f).unique ?_
    have h1 : (fun t => f.1 (conjRep (A t) ρ)) = fun _ => 0 := funext fun t => hf _ ⟨A t, rfl⟩
    rw [h1]
    exact hasDerivAt_const (0 : ℂ) _

end ComparisonTheorems.GoldmanBracket
