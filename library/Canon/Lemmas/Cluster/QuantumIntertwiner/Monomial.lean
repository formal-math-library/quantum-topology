/-
The monomial part of a mutation on the generators of the double.
-/
import Canon.Lemmas.Analysis.UnitaryGroup.PhaseTranslationProduct
import Canon.Lemmas.Cluster.QuantumIntertwiner.Elementary

/-!
# The monomial part of a mutation on the generators

The linear map `a ↦ a'` of a mutation moves the monomials `p^* X` by `X'_k = X_k⁻¹` and
`X'_i = X_i X_k ^ [ε_ik]₊`, and its pull-back moves the operators `x` of the realisation (78) in
the same way, in the Weyl ordering. In the realisation (68) the plain pull-back does not send
`x'_k` to `-x_k`; conjugation by quadratic phases multiplies it by a phase.

## Main results

* `Cluster.RationalFeed.logMonomial_logMutationPrime`: the rule for the monomials.
* `Cluster.RationalFeed.mutationPullback_comp_xGroup_of_ne`: the rule for the operators.
* `Cluster.RationalFeed.phase_comp_mutationPullback`: conjugation by phases.
* `Cluster.RationalFeed.exists_mutationPullback_comp_plus_ne`: the realisation (68).
-/

noncomputable section

open MeasureTheory QuantumTeichmuller WeylSystem

namespace Schrodinger

variable {I : Type*} [Fintype I]

/-- A multiplication by `exp (i φ)`, `φ` linear, which has no effect has `φ = 0`. -/
theorem eq_zero_of_phase_eq {φ : (I → ℝ) →L[ℝ] ℝ} {g g' : C(I → ℝ, ℝ)} {u : I → ℝ}
    (hg : ∀ a, g a = g' a + φ a) (h : phase g * translation u = phase g' * translation u) :
    φ = 0 := by
  set Φ : C(I → ℝ, ℝ) := ⟨fun a => φ a, φ.continuous⟩ with hΦ
  have h0 : phase Φ * translation (0 : I → ℝ) =
      phase (0 : C(I → ℝ, ℝ)) * translation (0 : I → ℝ) := by
    have e := congrArg (fun T => phase (-g') * translation (0 : I → ℝ) * T *
      (phase (0 : C(I → ℝ, ℝ)) * translation (-u))) h
    simp only [phase_translation_mul_phase_translation, zero_add, add_neg_cancel] at e
    convert e using 3 <;> ext a <;> simp [hΦ, hg]
  have hexp : ∀ w, Complex.exp ((φ w : ℝ) * Complex.I) = 1 := fun w => by
    have e₁ := congrArg (fun T => phase (0 : C(I → ℝ, ℝ)) * translation w * T) h0
    have e₂ := congrArg (fun T => T * (phase (0 : C(I → ℝ, ℝ)) * translation w)) h0
    simp only [phase_translation_mul_phase_translation, add_zero, zero_add,
      ContinuousMap.zero_comp] at e₁ e₂
    refine eq_one_of_smul_phase_translation (g := Φ) (u := w) ?_
    rw [← smul_mul_assoc, smul_phase_eq_phase_add_const,
      show Φ + ContinuousMap.const _ (φ w) = Φ.comp ⟨fun x => x + w, by fun_prop⟩ by
        ext a; simp [hΦ], e₁, e₂]
  ext w
  by_contra hne
  have e := hexp ((Real.pi / φ w) • w)
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne, Complex.exp_pi_mul_I] at e
  norm_num at e

end Schrodinger

namespace Cluster.RationalFeed

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

/-- The map `a ↦ a'` commutes with the monomials: `log X'_k = -log X_k`, and otherwise
`log X'_i = log X_i + [ε_ik]₊ log X_k`, where `log X_p = ∑ ε_pq a_q`. -/
theorem logMonomial_logMutationPrime (f : RationalFeed I) (k i : I) (a : I → ℝ) :
    (ClusterTransformation.mutation f k).logMonomial i (f.logMutationPrime k a) =
      if i = k then -f.logMonomial k a
      else f.logMonomial i a + ((max (f.ε i k) 0 : ℤ) : ℝ) * f.logMonomial k a := by
  simp only [logMonomial, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, mutation_ε]
  split_ifs with hi
  · subst hi
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rcases eq_or_ne q i with rfl | hq
    · simp [f.exchange_self, matrixMutation_row]
    · simp [f.logMutationPrime_apply, matrixMutation_row, hq]
  have key : ∀ q, ((matrixMutation id f.ε k i q : ℤ) : ℝ) * f.logMutationPrime k a q =
      (f.ε i q : ℝ) * a q + ((max (f.ε i k) 0 : ℤ) : ℝ) * ((f.ε k q : ℝ) * a q) +
        (f.ε i k : ℝ) * (((max (-f.ε k q) 0 : ℤ) : ℝ) * a q) -
          if q = k then (f.ε i k : ℝ) * f.logMonomialMinus k a else 0 := fun q => by
    rcases eq_or_ne q k with rfl | hq
    · simp [f.exchange_self, matrixMutation_col, f.logMutationPrime_apply]
      ring
    · simp [f.logMutationPrime_apply, matrixMutation_apply_of_ne f.ε (t := 1) (Or.inl rfl) hi hq,
        hq]
      ring
  simp only [key, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [logMonomialMinus]

/-- The pull-back moves `x'_i`, `i ≠ k`, to `x_i + [ε_ik]₊ x_k`: the group of the latter is the
product of those of the summands times the phase of the Weyl ordering. -/
theorem mutationPullback_comp_xGroup_of_ne (f : RationalFeed I) (ħ : ℝ) {k i : I} (hi : i ≠ k)
    (t : ℝ) :
    f.mutationPullback k (Equiv.refl I) ∘L
        (ClusterTransformation.mutation f k).xGroup ħ i t =
      Complex.exp (((Real.pi * (ħ / f.d k) * max (f.ε i k) 0 * f.ε i k * t ^ 2 : ℝ) : ℂ) *
          Complex.I) •
        ((f.xGroup ħ i t * f.xGroup ħ k ((max (f.ε i k) 0 : ℤ) * t)) ∘L
          f.mutationPullback k (Equiv.refl I)) := by
  set m : ℤ := max (f.ε i k) 0 with hm
  have hv : doubleMap f.ε k (t • doubleX i) =
      t • doubleX i + ((m : ℝ) * t) • doubleX k := by
    rw [map_smul, doubleMap_doubleX, frameMutation_of_ne _ hi, smul_add, ← hm,
      ← Int.cast_smul_eq_zsmul ℝ, smul_smul, mul_comm]
  refine ContinuousLinearMap.ext fun h => ?_
  rw [xGroup_eq, xGroup_eq, xGroup_eq, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, f.intertwines_mutationPullback ħ k, hv,
    (f.weylSystem_doubleSystem ħ).map_mul, smul_apply, smul_smul, ← Complex.exp_add]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, doubleForm_x_x]
  rw [← add_mul, ← Complex.ofReal_add]
  have : (Real.pi * (ħ / f.d k) * m * f.ε i k * t ^ 2 : ℝ) +
      -((m : ℝ) * t * (t * (2 * Real.pi * ħ * f.ε i k / f.d k))) / 2 = 0 := by ring
  push_cast at this ⊢
  ring_nf at this ⊢
  simp

/-- Conjugation by phases: `exp (iF) K'` is `exp (i (F - G ∘ μ')) K' exp (iG)`. -/
theorem phase_comp_mutationPullback (f : RationalFeed I) (k : I) (F : C(I → ℝ, ℝ))
    (G : C(I → ℝ, ℝ)) :
    Schrodinger.phase F ∘L f.mutationPullback k (Equiv.refl I) =
      Schrodinger.phase (F - G.comp ⟨f.logMutationPrime k,
          (f.logMutationPrime k).continuous_of_finiteDimensional⟩) ∘L
        f.mutationPullback k (Equiv.refl I) ∘L Schrodinger.phase G := by
  refine ContinuousLinearMap.ext fun h => Lp.ext ?_
  simp only [ContinuousLinearMap.comp_apply]
  filter_upwards [Schrodinger.coeFn_phase F (f.mutationPullback k (Equiv.refl I) h),
    f.coeFn_mutationPullback k h,
    Schrodinger.coeFn_phase (F - G.comp ⟨f.logMutationPrime k,
      (f.logMutationPrime k).continuous_of_finiteDimensional⟩)
      (f.mutationPullback k (Equiv.refl I) (Schrodinger.phase G h)),
    f.coeFn_mutationPullback k (Schrodinger.phase G h),
    (LinearMap.measurePreserving_volume_of_involutive
      (f.logMutationPrime_involutive k)).quasiMeasurePreserving.ae
        (Schrodinger.coeFn_phase G h)] with a h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, h5, ← mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [ContinuousMap.sub_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  push_cast
  ring

/-- In the realisation (68), `x_p = 2πiħ_p ∂/∂y_p - α⁺_p (y)` with `y = 2a`, the plain pull-back
does not send `x'_k` to `-x_k` as soon as some `ε_kq` is not zero. -/
theorem exists_mutationPullback_comp_plus_ne (f : RationalFeed I) (ħ : ℝ) {k q : I}
    (hq : f.ε k q ≠ 0) :
    let plus := fun (e : RationalFeed I) (t : ℝ) =>
      Schrodinger.phase ⟨fun a => -(2 * t) * ∑ r, max (e.ε k r : ℝ) 0 * a r, by fun_prop⟩ *
        Schrodinger.translation (Pi.single k (-t * (Real.pi * (ħ / e.d k))))
    ∃ t, f.mutationPullback k (Equiv.refl I) ∘L plus (ClusterTransformation.mutation f k) t ≠
      plus f (-t) ∘L f.mutationPullback k (Equiv.refl I) := by
  intro plus
  by_contra hall
  push Not at hall
  set g := ClusterTransformation.mutation f k with hg
  have hgk : ∀ r, g.ε k r = -f.ε k r := fun r => by simp [hg, mutation_ε, matrixMutation_row]
  have hL : ∀ a r, (max (g.ε k r : ℝ) 0) * f.logMutationPrime k a r =
      max (-(f.ε k r : ℝ)) 0 * a r := fun a r => by
    rcases eq_or_ne r k with rfl | hr
    · simp [hgk, f.exchange_self]
    · simp [hgk, f.logMutationPrime_apply, hr]
  have hshift : f.logMutationPrime k (Pi.single k (-1 * (Real.pi * (ħ / f.d k)))) =
      Pi.single k (-(-1) * (Real.pi * (ħ / f.d k))) := by
    funext r
    rcases eq_or_ne r k with rfl | hr
    · simp [f.logMutationPrime_apply, logMonomialMinus, Pi.single_apply, f.exchange_self]
      ring
    · simp [f.logMutationPrime_apply, hr]
  -- the pull-back of the group at `t = 1`
  have hP : f.mutationPullback k (Equiv.refl I) ∘L plus g 1 =
      (Schrodinger.phase ⟨fun a => -2 * ∑ r, max (-(f.ε k r : ℝ)) 0 * a r, by fun_prop⟩ *
        Schrodinger.translation (Pi.single k (-(-1) * (Real.pi * (ħ / f.d k))))) ∘L
          f.mutationPullback k (Equiv.refl I) := by
    refine ContinuousLinearMap.ext fun h => Lp.ext ?_
    simp only [plus, ContinuousLinearMap.comp_apply, mul_apply_eq_comp]
    set u : I → ℝ := Pi.single k (-1 * (Real.pi * (ħ / g.d k)))
    set v : I → ℝ := Pi.single k (-(-1) * (Real.pi * (ħ / f.d k))) 
    set F : C(I → ℝ, ℝ) := ⟨fun a => -(2 * 1) * ∑ r, max (g.ε k r : ℝ) 0 * a r, by fun_prop⟩
    set G : C(I → ℝ, ℝ) := ⟨fun a => -2 * ∑ r, max (-(f.ε k r : ℝ)) 0 * a r, by fun_prop⟩
    have hm := (LinearMap.measurePreserving_volume_of_involutive
      (f.logMutationPrime_involutive k)).quasiMeasurePreserving
    filter_upwards [
      f.coeFn_mutationPullback k (Schrodinger.phase F (Schrodinger.translation u h)),
      hm.ae (Schrodinger.coeFn_phase F (Schrodinger.translation u h)),
      hm.ae (Schrodinger.coeFn_translation u h),
      Schrodinger.coeFn_phase G
        (Schrodinger.translation v (f.mutationPullback k (Equiv.refl I) h)),
      Schrodinger.coeFn_translation v (f.mutationPullback k (Equiv.refl I) h),
      (measurePreserving_add_right (volume : Measure (I → ℝ)) v).quasiMeasurePreserving.ae
        (f.coeFn_mutationPullback k h)] with a h1 h2 h3 h4 h5 h6
    rw [h1, h2, h3, h4, h5, h6]
    congr 2
    · simp [F, G, hL]
    · have e : u = f.logMutationPrime k v := by
        rw [← hshift, f.logMutationPrime_involutive k]
        rfl
      rw [map_add, e]
  have h1 := hP.symm.trans (hall 1)
  have hbij : Function.Surjective (f.mutationPullback k (Equiv.refl I)) := fun h =>
    ⟨f.mutationPullback k (Equiv.refl I) h, Lp.ext <| by
      filter_upwards [f.coeFn_mutationPullback k (f.mutationPullback k (Equiv.refl I) h),
        (LinearMap.measurePreserving_volume_of_involutive
          (f.logMutationPrime_involutive k)).quasiMeasurePreserving.ae
            (f.coeFn_mutationPullback k h)] with a e1 e2
      rw [e1, e2, f.logMutationPrime_involutive k a]⟩
  set φ : (I → ℝ) →L[ℝ] ℝ :=
    ∑ r, (-2 * (max (-(f.ε k r : ℝ)) 0 + max (f.ε k r : ℝ) 0)) • ContinuousLinearMap.proj r with hφ
  have hc : Schrodinger.phase (⟨fun a => -2 * ∑ r, max (-(f.ε k r : ℝ)) 0 * a r, by fun_prop⟩ :
        C(I → ℝ, ℝ)) * Schrodinger.translation (Pi.single k (-(-1) * (Real.pi * (ħ / f.d k)))) =
      plus f (-1) := ContinuousLinearMap.ext fun x => by
    obtain ⟨y, rfl⟩ := hbij x
    exact DFunLike.congr_fun h1 y
  have h0 : φ = 0 := Schrodinger.eq_zero_of_phase_eq (fun a => by
    simp only [φ, ContinuousMap.coe_mk, sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring) hc
  have e := DFunLike.congr_fun h0 (Pi.single q 1)
  simp [hφ, Pi.single_apply] at e
  have h2 : (f.ε k q : ℝ) ≠ 0 := by exact_mod_cast hq
  rcases le_total (f.ε k q : ℝ) 0 with h | h <;> simp [h] at e <;> exact hq e

end Cluster.RationalFeed

end
