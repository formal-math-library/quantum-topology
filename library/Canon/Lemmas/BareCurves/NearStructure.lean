/-
Maps that nearly solve the equation are holomorphic for nearby structures.
-/
import Canon.Lemmas.BareCurves.TameCurves

/-!
# Structures near a given one

A smooth bare map that solves the equation for an almost complex structure `J` up to a small error
is holomorphic for almost complex structures near `J`, one for each point of its domain.

## Main result

* `BareCurves.exists_isHolomorphic_of_le`: the structures.
-/

open Manifold SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {J : E →L[ℝ] E}

/-- Near a complex structure there is one that sends `a` to `J a + c`. -/
private theorem exists_apply_apply_eq_neg (hJ : ∀ v, J (J v) = -v) {N : Seminorm ℝ E}
    (hN : ∀ v, N (J v) = N v) {l : E →L[ℝ] ℝ} {a c : E} (h0 : l a = 0) (h1 : l (J a) = 1) {ε : ℝ}
    (hε : ε ≤ 1 / 2) (hc : |l c| ≤ ε) (hc' : |l (J c)| ≤ ε) (h : ∀ v, |l v| * N c ≤ ε * N v) :
    ∃ A : E →L[ℝ] E, (∀ v, A (A v) = -v) ∧ A a = J a + c ∧ ∀ v, N (A v - J v) ≤ 4 * ε * N v := by
  have h2 := abs_le.1 hc
  have h3 : 1 / 2 ≤ 1 + l c := by linarith
  set k := (1 + l c)⁻¹ with hk
  have h4 : k * (1 + l c) = 1 := inv_mul_cancel₀ (by linarith)
  have h5 : 0 < k := inv_pos.2 (by linarith)
  have h6 : k ≤ 2 := by
    rw [hk, inv_le_comm₀ (by linarith) two_pos]
    linarith
  let A : E →L[ℝ] E := J - (k • l).smulRight (J c) + (l.comp J - (k * l (J c)) • l).smulRight c
  have hA (v : E) : A v = J v - (k * l v) • J c + (l (J v) - k * l (J c) * l v) • c := rfl
  refine ⟨A, fun v => ?_, ?_, fun v => ?_⟩
  · have h7 : J (A v) = -v + (k * l v) • c + (l (J v) - k * l (J c) * l v) • J c := by
      rw [hA, map_add, map_sub, map_smul, map_smul, hJ, hJ, smul_neg, sub_neg_eq_add]
    have h8 : k * l (A v) = l (J v) - k * l (J c) * l v := by
      rw [hA, map_add, map_sub, map_smul, map_smul]
      simp only [smul_eq_mul]
      linear_combination (l (J v) - k * l (J c) * l v) * h4
    have h9 : l (J (A v)) - k * l (J c) * l (A v) = -(k * l v) := by
      rw [h7, map_add, map_add, map_smul, map_smul, map_neg]
      simp only [smul_eq_mul]
      linear_combination (-l (J c)) * h8 + l v * h4
    rw [hA (A v), h8, h9, h7]
    module
  · rw [hA, h0, h1]
    simp
  · have h7 : A v - J v = -((k * l v) • J c) + (l (J v) - k * l (J c) * l v) • c := by
      rw [hA]
      abel
    have h8 := h v
    have h9 := h (J v)
    rw [hN] at h9
    have h10 := apply_nonneg N v
    have h11 := apply_nonneg N c
    have h12 : 0 ≤ ε := (abs_nonneg _).trans hc
    rw [h7]
    refine (map_add_le_add N _ _).trans ?_
    rw [map_neg_eq_map, map_smul_eq_mul, map_smul_eq_mul, hN, Real.norm_eq_abs, Real.norm_eq_abs]
    have h13 : |k * l v| * N c ≤ 2 * (ε * N v) := by
      rw [abs_mul, abs_of_pos h5, mul_assoc]
      exact mul_le_mul h6 h8 (by positivity) two_pos.le
    have h14 : |l (J v) - k * l (J c) * l v| * N c ≤ ε * N v + ε * (2 * (ε * N v)) := by
      refine (mul_le_mul_of_nonneg_right (abs_sub _ _) h11).trans ?_
      rw [add_mul]
      refine add_le_add h9 ?_
      rw [mul_comm k, mul_assoc, abs_mul, mul_assoc]
      exact mul_le_mul hc' h13 (by positivity) h12
    nlinarith [mul_nonneg h12 h10]

/-- Near a complex structure that is tamed by the form `f` there is one that sends `a` to `b`, if
`b` is near `J a`. -/
private theorem exists_apply_eq {f : E [⋀^Fin 2]→L[ℝ] ℝ} (hJ : ∀ v, J (J v) = -v)
    (hf : ∀ v, v ≠ 0 → 0 < f ![v, J v]) {a b : E} {ε : ℝ} (h0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (h : f ![b - J a, J (b - J a)] ≤ ε ^ 2 * f ![a, J a]) :
    ∃ A : E →L[ℝ] E, (∀ v, A (A v) = -v) ∧ A a = b ∧
      ∀ v, f ![A v - J v, J (A v - J v)] ≤ (4 * ε) ^ 2 * f ![v, J v] := by
  -- the part of the form that is invariant
  let g : E [⋀^Fin 2]→L[ℝ] ℝ := (1 / 2 : ℝ) • (f + f.compContinuousLinearMap J)
  have hg (v w : E) : g ![v, w] = 1 / 2 * (f ![v, w] + f ![J v, J w]) := by
    refine congrArg (fun x => 1 / 2 * (f ![v, w] + f x)) (funext fun i => ?_)
    fin_cases i <;> rfl
  have hneg (v w : E) : f ![-v, w] = -f ![v, w] := by
    rw [apply_two_swap, apply_two_neg, apply_two_swap f w, neg_neg]
  have hgJ (v w : E) : g ![J v, J w] = g ![v, w] := by
    rw [hg, hg, hJ, hJ, hneg, apply_two_neg, neg_neg, add_comm]
  have hgf (v : E) : g ![v, J v] = f ![v, J v] := by
    rw [hg, hJ, apply_two_neg, apply_two_swap f (J v) v]
    ring
  have hg0 (v : E) : 0 ≤ g ![v, J v] := by
    rw [hgf]
    rcases eq_or_ne v 0 with rfl | hv
    · exact (f.map_coord_zero (m := ![0, J 0]) 0 rfl).ge
    · exact (hf v hv).le
  have hJN (v : E) : g ![J v, J (J v)] = g ![v, J v] := hgJ v (J v)
  have hcs (v w : E) := abs_apply_two_le_of_invariant hJ hgJ hg0 v w
  let N : Seminorm ℝ E := Seminorm.of (fun v => √(g ![v, J v])) (fun v w => by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h1 := (le_abs_self _).trans (hcs v (J w))
    have h2 := (le_abs_self _).trans (hcs w (J v))
    rw [hJN] at h1 h2
    rw [map_add, apply_two_add, add_apply_two, add_apply_two, add_sq, Real.sq_sqrt (hg0 v),
      Real.sq_sqrt (hg0 w)]
    linarith) fun t v => by
      have h1 : g ![t • v, J (t • v)] = t ^ 2 * g ![v, J v] := by
        rw [smul_apply_two, map_smul, apply_two_swap, smul_apply_two, apply_two_swap g (J v) v]
        ring
      rw [h1, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs, Real.norm_eq_abs]
  have hN (v : E) : N v ^ 2 = f ![v, J v] := (Real.sq_sqrt (hg0 v)).trans (hgf v)
  have hN0 (v : E) : 0 ≤ N v := apply_nonneg N v
  have h1 : N (b - J a) ≤ ε * N a := by
    rw [← hN, ← hN, ← mul_pow] at h
    exact (pow_le_pow_iff_left₀ (hN0 _) (mul_nonneg h0 (hN0 a)) two_ne_zero).1 h
  rcases eq_or_ne a 0 with rfl | ha
  · refine ⟨J, hJ, ?_, fun v => ?_⟩
    · by_contra hb
      have h2 := hf (b - J 0) (sub_ne_zero.2 (Ne.symm hb))
      rw [map_zero N, mul_zero] at h1
      rw [← hN, (h1.antisymm (hN0 _))] at h2
      simp at h2
    · rw [sub_self]
      refine (f.map_coord_zero (m := ![0, J 0]) 0 rfl).le.trans ?_
      rw [← hN]
      positivity
  have ha' : 0 < N a := lt_of_le_of_ne (hN0 a) fun h2 => (hf a ha).ne (by rw [← hN, ← h2]; simp)
  let l : E →L[ℝ] ℝ := (N a ^ 2)⁻¹ • g.toContinuousMultilinearMap.toContinuousLinearMap ![a, 0] 1
  have hl (v : E) : l v = (N a ^ 2)⁻¹ * g ![a, v] := by
    refine congrArg (fun x => (N a ^ 2)⁻¹ * g x) (funext fun i => ?_)
    fin_cases i <;> rfl
  have hl' (v : E) : |l v| * N a ≤ N v := by
    rw [hl, abs_mul, abs_of_pos (by positivity)]
    have h2 : |g ![a, v]| ≤ N a * N v := hcs a v
    calc _ ≤ (N a ^ 2)⁻¹ * (N a * N v) * N a := by gcongr
      _ = N v := by field_simp
  have hl'' (v : E) (hv : N v ≤ ε * N a) : |l v| ≤ ε :=
    le_of_mul_le_mul_right ((hl' v).trans hv) ha'
  have h2 : l a = 0 := (hl a).trans <| mul_eq_zero_of_right _
    (g.map_eq_zero_of_eq ![a, a] (i := 0) (j := 1) rfl zero_ne_one)
  have h3 : l (J a) = 1 := by rw [hl, hgf, ← hN, inv_mul_cancel₀ (by positivity)]
  obtain ⟨A, h4, h5, h6⟩ := exists_apply_apply_eq_neg hJ (N := N)
    (fun v => congrArg Real.sqrt (hJN v)) h2 h3 hε (hl'' _ h1)
      (hl'' _ ((congrArg Real.sqrt (hJN _)).trans_le h1)) fun v => by
        calc |l v| * N (b - J a) ≤ |l v| * (ε * N a) := by gcongr
          _ = ε * (|l v| * N a) := by ring
          _ ≤ ε * N v := by
            gcongr
            exact hl' v
  refine ⟨A, h4, by rw [h5, add_sub_cancel], fun v => ?_⟩
  rw [← hN, ← hN, ← mul_pow]
  exact pow_le_pow_left₀ (hN0 _) (h6 v) 2

end Pointwise

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- **Nearly holomorphic maps** are holomorphic for almost complex structures near the given one. -/
theorem exists_isHolomorphic_of_le (hJ : IsAlmostComplexStructure J) (ht : σ.IsTamed J) {ε : ℝ}
    (h0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) {L : Set X} {u : BareMap L}
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun) (h : ∀ p,
      let a : TangentSpace 𝓘(ℝ, E) (u.toFun p) :=
        mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 1 (1 : ℝ))
      let b : TangentSpace 𝓘(ℝ, E) (u.toFun p) :=
        mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 0 (1 : ℝ))
      σ.toFun (u.toFun p) ![b - J _ a, J _ (b - J _ a)] ≤ ε ^ 2 * σ.toFun (u.toFun p) ![a, J _ a]) :
    ∃ J' : u.carrier → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x,
      (∀ p x, (J' p x).comp (J' p x) = -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x)) ∧
      (∀ p, IsWithin σ J (4 * ε) (u.toFun p) (J' p (u.toFun p)) (J (u.toFun p))) ∧
      u.IsHolomorphic J' := by
  classical
  have key (p : u.carrier) :
      ∃ A : TangentSpace 𝓘(ℝ, E) (u.toFun p) →L[ℝ] TangentSpace 𝓘(ℝ, E) (u.toFun p),
        A.comp A = -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) (u.toFun p)) ∧
        A (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 1 (1 : ℝ))) =
          mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 0 (1 : ℝ)) ∧
        IsWithin σ J (4 * ε) (u.toFun p) A (J (u.toFun p)) := by
    obtain ⟨A, h1, h2, h3⟩ := exists_apply_eq (E := E) (J := J (u.toFun p))
      (f := σ.toFun (u.toFun p)) (fun v => DFunLike.congr_fun (hJ.comp_self (u.toFun p)) v)
      (ht (u.toFun p)) h0 hε (h p)
    exact ⟨A, ContinuousLinearMap.ext h1, h2, h3⟩
  choose A h1 h2 h3 using key
  refine ⟨fun p => Function.update J (u.toFun p) (A p), fun p x => ?_, fun p => ?_, hu,
    fun p => ?_⟩ <;> beta_reduce
  · rcases eq_or_ne x (u.toFun p) with rfl | hx
    · rw [Function.update_self]
      exact h1 p
    · rw [Function.update_of_ne hx]
      exact hJ.comp_self x
  · rw [Function.update_self]
    exact h3 p
  · rw [Function.update_self]
    exact (h2 p).symm

end BareCurves
