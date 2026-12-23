/-
Unipotent symplectic changes of the residual fields of a solution of the master equation.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.Periods
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.FibreExponent
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.FibreSubst
import Canon.Lemmas.FieldTheory.BVBFV.UnipotentChangeState
import Canon.Lemmas.FieldTheory.BVBFV.VectorField

/-!
# Unipotent changes of solutions

The substitution of a symplectic map `1 + N` with `N ∘ N = 0` in the residual fields of a solution
of the master equation gives a solution with a cohomologous state.  A period vector `w` of the old
solution gives the period vector `w - N w` of the new one.

## Main results

* `BVBFV.IsSolution.comap_unipotent`
* `BVBFV.IsSolution.areCohomologous_comap_unipotent`
* `BVBFV.IsPeriodVector.comap_unipotent`, `BVBFV.IsPeriodVector.comap_unipotent_of_pairing`
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {V : ℤ → Type} [∀ g, AddCommGroup (V g)]
  [∀ g, Module ℝ (V g)] {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {N : ∀ g, V g →ₗ[ℝ] V g} {ħ : ℝ}
  {S : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}

/-- The substitution of a unipotent symplectic map keeps the solutions of `Q f = 0`. -/
theorem quantumOperator_comap_unipotent_eq_zero (hb : IsOddSymplectic b)
    (hN : ∀ g v, N g (N g v) = 0)
    (hU : ∀ g h v w, b g h (v + N g v) (w + N h w) = b g h v w)
    {f : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ}
    (hf : f ∈ formalFunctionals _ ℂ) (h : quantumOperator b ħ f = 0) :
    quantumOperator b ħ
      (comap (residualSubst (boundaryFields P) fun g => LinearMap.id + N g) f) = 0 := by
  have hm : comap (residualSubst (boundaryFields P) fun g => LinearMap.id + N g) f ∈
      formalFunctionals _ ℂ := by
    rw [show comap (residualSubst (boundaryFields P) fun g => LinearMap.id + N g) f = _ from
      funext fun l => comap_residualSubst_eq_map _ _ l]
    exact comp_fibrePoint_mem _ hf
  rw [quantumOperator_eq hf] at h
  rw [quantumOperator_eq hm]
  set T := derivationHom (R := ℂ) (residualField (boundaryFields P) N)
  funext l
  rw [master_congr (f' := ∑ k ∈ Finset.range (l.length + 3),
    algebraMap ℝ ℂ (k.factorial : ℝ)⁻¹ • T^[k] f) l fun m hm => by
      rw [comap_residualSubst_apply hN hf m (show m.length < l.length + 3 by omega),
        Finset.sum_apply]
      rfl]
  show masterHom hb (boundaryDerivative P) ((ħ : ℂ) ^ 2) (boundaryCoeff n ħ) _ l = 0
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [map_smul, masterHom_iterate_derivation hb (pairing_skew hN hU)
    (fun y z hz => boundaryDerivative_apply_mem hz) (fun g v => rfl) _ _ k hf,
    show masterHom hb (boundaryDerivative P) ((ħ : ℂ) ^ 2) (boundaryCoeff n ħ) f = 0 from h,
    iterate_map_zero, smul_zero]
  rfl

/-- **A unipotent symplectic change of a solution is a solution.** -/
theorem IsSolution.comap_unipotent (hb : IsOddSymplectic b) (h : IsSolution b ħ S)
    (hN : ∀ g v, N g (N g v) = 0)
    (hU : ∀ g h v w, b g h (v + N g v) (w + N h w) = b g h v w) :
    IsSolution b ħ (comap (residualSubst (boundaryFields P) fun g => LinearMap.id + N g) S) := by
  have hmap : comap (residualSubst (boundaryFields P) fun g => LinearMap.id + N g) S =
      fun l => S (l.map (fibrePoint fun g => LinearMap.id + N g)) :=
    funext fun l => comap_residualSubst_eq_map _ _ l
  refine ⟨?_, fun l hl => ?_, fun l hl => ?_, ?_, ?_⟩
  · rw [hmap]
    exact comp_fibrePoint_mem _ h.mem
  · rw [hmap]
    exact h.length _ (by simpa using hl)
  · rw [hmap]
    refine h.degree _ ?_
    rwa [listDegree_map _ (degree_fibrePoint _)]
  · rw [hmap]
    exact h.kernels.comp_fibrePoint _
  · rw [← comap_exp _ h.twist_eq]
    exact quantumOperator_comap_unipotent_eq_zero hb hN hU (exp_mem h.mem) h.master

/-- **A unipotent symplectic change of a solution gives a cohomologous state.** -/
theorem IsSolution.areCohomologous_comap_unipotent (hb : IsOddSymplectic b) (hħ : ħ ≠ 0)
    (h : IsSolution b ħ S) (hN : ∀ g v, N g (N g v) = 0)
    (hU : ∀ g h v w, b g h (v + N g v) (w + N h w) = b g h v w)
    {T : GradedBasis V → ℂ} (hT : IsHalfDensity T) :
    AreCohomologous b ħ (fun e => T e • exp S) (fun e => T e •
      exp (comap (residualSubst (boundaryFields P) fun g => LinearMap.id + N g) S)) := by
  have hreg : IsRegular (exp S) := (isRegular_iff _).2 ⟨exp_mem h.mem, h.kernels.exp⟩
  have hstate : IsHalfDensity fun e => T e • exp S := fun e e' => by
    show T e' • exp S = _ • T e • exp S
    rw [hT e e', smul_assoc]
  have hqme : SolvesMasterEquation b ħ fun e => T e • exp S := fun e => by
    rw [quantumOperator_smul hb, h.master, smul_zero]
  obtain ⟨χ, hχ, hχr, hdeg, heq⟩ :=
    exists_isRegular_comap_sub hħ hb hN hU hstate (fun e => hreg.smul _) hqme
  refine ⟨χ, hχ, fun e => ⟨hχr e, by simpa using hdeg e 0 (h.degree.exp.smul _)⟩, fun e => ?_⟩
  rw [← heq e, comap_smul, comap_exp _ h.twist_eq]

/-- **Period vectors of a unipotent change.** -/
theorem IsPeriodVector.comap_unipotent (hN : ∀ g v, N g (N g v) = 0) {q : ℕ}
    {φ : formsOn P P.aPart q} {Φ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    {w : V (1 - (q : ℤ))} (hw : IsPeriodVector ħ S φ Φ w) :
    IsPeriodVector ħ (comap (residualSubst (boundaryFields P) fun g => LinearMap.id + N g) S) φ Φ
      (w - N _ w) := by
  have hw' : (LinearMap.id + N (1 - (q : ℤ)) : V _ →ₗ[ℝ] V _) (w - N _ w) = w := by
    rw [LinearMap.add_apply, LinearMap.id_apply, map_sub, hN, sub_zero, sub_add_cancel]
  have hpt : fibrePoint (B := boundaryFields P) (fun g => LinearMap.id + N g)
      (leftPoint (boundaryFields P) (w - N _ w)) = leftPoint (boundaryFields P) w :=
    congrArg (leftPoint (boundaryFields P)) hw'
  refine ⟨fun g v => ?_, fun p hp ψ hψ => ?_⟩
  · simp only [comap_residualSubst_eq_map, List.map_cons, List.map_nil, hpt]
    exact hw.1 g ((LinearMap.id + N g : V g →ₗ[ℝ] V g) v)
  · simp only [comap_residualSubst_eq_map, List.map_cons, List.map_nil, hpt]
    exact hw.2 p hp ψ hψ

/-- A period vector with the pairings of `z + N z` gives the period vector `z` of the change. -/
theorem IsPeriodVector.comap_unipotent_of_pairing (hb : IsOddSymplectic b)
    (hN : ∀ g v, N g (N g v) = 0) {q : ℕ} {φ : formsOn P P.aPart q}
    {Φ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ} {w z : V (1 - (q : ℤ))}
    (hw : IsPeriodVector ħ S φ Φ w) (hp : ∀ g y, b g _ y w = b g _ y (z + N _ z)) :
    IsPeriodVector ħ (comap (residualSubst (boundaryFields P) fun g => LinearMap.id + N g) S) φ Φ
      z := by
  obtain rfl : w = z + N _ z := sub_eq_zero.1 (hb.2.2.2.2 _ _ fun g y => by
    rw [hb.2.2.2.1, map_sub, hp, sub_self])
  have h := hw.comap_unipotent hN
  rwa [map_add, hN, add_zero, add_sub_cancel_right] at h

end BVBFV
