/-
A constant form that tames a linear complex structure and vanishes on a totally real subspace.
-/
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.LinearAlgebra.Projection

/-!
# Constant taming forms

For an endomorphism `A` of a finite dimensional space with `A² = -1` and a subspace `L` that meets
`A L` only in zero there is an alternating form that vanishes on `L` and tames every endomorphism
close to `A`.  It is `g (A v, w)` for an inner product `g` invariant under `A` in which `L` and
`A L` are orthogonal.  The subspace may be zero.
-/

open Set
open scoped RealInnerProductSpace

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- An inner product invariant under `A` in which the totally real subspace `L` is orthogonal to
its image under `A`. -/
theorem exists_invariant_inner {A : E →L[ℝ] E} (hA : ∀ v, A (A v) = -v) {L : Submodule ℝ E}
    (hL : ∀ v ∈ L, A v ∈ L → v = 0) :
    ∃ g : E →L[ℝ] E →L[ℝ] ℝ, (∀ v w, g v w = g w v) ∧ (∀ v w, g (A v) (A w) = g v w) ∧
      (∀ v ∈ L, ∀ w ∈ L, g v (A w) = 0) ∧ ∃ c > (0 : ℝ), ∀ v, c * ‖v‖ ^ 2 ≤ g v v := by
  set M : Submodule ℝ E := L.map (A : E →ₗ[ℝ] E) with hM
  have hdisj : Disjoint L M := by
    rw [Submodule.disjoint_def]
    rintro x hx ⟨w, hw, rfl⟩
    rw [hL w hw hx, map_zero]
  obtain ⟨C, hMC, hLC⟩ : ∃ C, M ≤ C ∧ IsCompl L C :=
    hdisj.symm.exists_isCompl.imp fun _ h => ⟨h.1, h.2.symm⟩
  set π : E →L[ℝ] E := LinearMap.toContinuousLinearMap (L.subtype ∘ₗ L.projectionOnto C hLC)
  have hπL : ∀ v ∈ L, π v = v := fun v hv =>
    congrArg Subtype.val (L.projectionOnto_apply_left hLC ⟨v, hv⟩)
  have hπC : ∀ v ∈ L, π (A v) = 0 := fun v hv =>
    congrArg Subtype.val
      (L.projectionOnto_apply_right hLC ⟨A v, hMC (Submodule.mem_map_of_mem hv)⟩)
  set Ψ : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := toEuclidean
  set P : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (Ψ : E →L[ℝ] _).comp π with hP
  set Q : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (Ψ : E →L[ℝ] _).comp (ContinuousLinearMap.id ℝ E - π) with hQ
  set g₀ : E →L[ℝ] E →L[ℝ] ℝ :=
    (innerSL ℝ).bilinearComp P P + (innerSL ℝ).bilinearComp Q Q with hg₀
  have hg₀a : ∀ v w, g₀ v w = ⟪P v, P w⟫ + ⟪Q v, Q w⟫ := fun v w => rfl
  set g : E →L[ℝ] E →L[ℝ] ℝ := g₀ + g₀.bilinearComp A A with hg
  have hga : ∀ v w, g v w = g₀ v w + g₀ (A v) (A w) := fun v w => rfl
  have hQL : ∀ v ∈ L, Q v = 0 := fun v hv => by simp [hQ, hπL v hv]
  have hPA : ∀ v ∈ L, P (A v) = 0 := fun v hv => by simp [hP, hπC v hv]
  refine ⟨g, fun v w => ?_, fun v w => ?_, fun v hv w hw => ?_, ?_⟩
  · simp only [hga, hg₀a, real_inner_comm]
  · simp only [hga, hA, map_neg, neg_apply, neg_neg, add_comm]
  · have h1 : P (A v) = 0 := hPA v hv
    simp [hga, hg₀a, hA, hQL v hv, hPA w hw, hQL w hw, h1]
  · set K : ℝ := ‖(Ψ.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E)‖
    refine ⟨1 / (2 * (K ^ 2 + 1)), by positivity, fun v => ?_⟩
    have h1 : ‖v‖ ≤ K * ‖Ψ v‖ := by
      simpa [K] using (Ψ.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E).le_opNorm (Ψ v)
    have h2 : ‖Ψ v‖ ^ 2 ≤ 2 * g₀ v v := by
      have hsum : Ψ v = P v + Q v := by simp [hP, hQ]
      rw [hg₀a, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hsum]
      nlinarith [norm_add_le (P v) (Q v), norm_nonneg (P v + Q v),
        sq_nonneg (‖P v‖ - ‖Q v‖)]
    have h3 : 0 ≤ g₀ (A v) (A v) := by
      rw [hg₀a, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      positivity
    rw [hga, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ (norm_nonneg v) h1 2, sq_nonneg K]

/-- A constant alternating form that vanishes on the totally real subspace `L` and tames all
endomorphisms near `A`. -/
theorem exists_totallyReal_tamingForm {A : E →L[ℝ] E} (hA : ∀ v, A (A v) = -v) {L : Submodule ℝ E}
    (hL : ∀ v ∈ L, A v ∈ L → v = 0) :
    ∃ ω : E →L[ℝ] E →L[ℝ] ℝ, (∀ v, ω v v = 0) ∧ (∀ v ∈ L, ∀ w ∈ L, ω v w = 0) ∧
      ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ S : E →L[ℝ] E, ‖S - A‖ ≤ δ →
        ∀ v, c * ‖v‖ ^ 2 ≤ ω v (S v) := by
  obtain ⟨g, hsymm, hinv, horth, c, hc, hpos⟩ := exists_invariant_inner hA hL
  set ω : E →L[ℝ] E →L[ℝ] ℝ := g.comp A with hω
  have hωa : ∀ v w, ω v w = g (A v) w := fun v w => rfl
  refine ⟨ω, fun v => ?_, fun v hv w hw => ?_, c / 2, half_pos hc, c / (2 * (‖ω‖ + 1)),
    by positivity, fun S hS v => ?_⟩
  · have h := hinv (A v) v
    rw [hA, map_neg, neg_apply] at h
    rw [hsymm v] at h
    rw [hωa]
    linarith
  · rw [hωa, hsymm]
    exact horth w hw v hv
  · have h1 : ω v (S v) = g v v + ω v ((S - A) v) := by
      rw [sub_apply, map_sub, show ω v (A v) = g v v from (hωa v (A v)).trans (hinv v v)]
      ring
    have h2 : |ω v ((S - A) v)| ≤ c / 2 * ‖v‖ ^ 2 := by
      rw [← Real.norm_eq_abs]
      refine (ω.le_opNorm₂ _ _).trans ?_
      refine (mul_le_mul_of_nonneg_left ((S - A).le_of_opNorm_le hS v)
        (mul_nonneg ω.opNorm_nonneg (norm_nonneg _))).trans ?_
      have h3 : ‖ω‖ * (c / (2 * (‖ω‖ + 1))) ≤ c / 2 := by
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]
        nlinarith [ω.opNorm_nonneg]
      calc _ = ‖ω‖ * (c / (2 * (‖ω‖ + 1))) * ‖v‖ ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
    rw [h1]
    linarith [hpos v, neg_abs_le (ω v ((S - A) v))]

end FloerAnalysis
