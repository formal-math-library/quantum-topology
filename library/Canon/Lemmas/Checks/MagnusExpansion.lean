import Canon.Lemmas.RingTheory.FreeSeriesCoeff

/-!
# The Magnus expansion and Taylor's formula in a free group

The algebra `ℤ⟨⟨X₁, …, Xₘ⟩⟩` of formal power series in non-commuting variables, as the functions on
the words with the product of series, and the Magnus expansion of the free group in it; and Taylor's
formula, whose coefficients are those of the Magnus expansion.

## Main results

* `Checks.MagnusExpansion.exists_ringEquiv_magnus`: the Magnus expansion is the homomorphism into
  the units of `ℤ⟨⟨X₁, …, Xₘ⟩⟩` with `xᵢ ↦ 1 + Xᵢ`.
* `Checks.MagnusExpansion.taylor_iff`: the integers in Taylor's formula are its coefficients.
-/

open FreeGroup FreeAlgebra GradedCompletion

namespace Checks.MagnusExpansion

/-- Let the elements of the ring `S` be series in letters `X₁, …, Xₘ` that do not commute: a
series is the family `c` of the coefficients of the words, and a word has in a product the sum of
the products of the coefficients of the two pieces into which it can be cut.  Up to an isomorphism
that keeps the coefficients, the Magnus expansion is the only homomorphism of the free group into
the units of `S` which sends `xᵢ` to `1 + Xᵢ`. -/
theorem exists_ringEquiv_magnus (m : ℕ) {S : Type*} [Ring S]
    (c : S ≃+ (List (Fin m) → ℤ))
    (hmul : ∀ x y w, c (x * y) w =
      ∑ i ∈ Finset.range (w.length + 1), c x (w.take i) * c y (w.drop i))
    (X : Fin m → S) (hX : ∀ i w, c (X i) w = if w = [i] then 1 else 0) :
    ∃ e : GradedCompletion (gradedPart ℤ (Fin m)) ≃+* S,
      (∀ x w, c (e x) w = wordCoeff ℤ w x) ∧
        ∀ M : FreeGroup (Fin m) →* Sˣ, (∀ i, (M (.of i) : S) = 1 + X i) ↔
          M = (Units.map e.toMonoidHom).comp (magnus ℤ (Fin m)) := by
  have hc (x : GradedCompletion (gradedPart ℤ (Fin m))) (w : List (Fin m)) :
      c (c.symm fun w => wordCoeff ℤ w x) w = wordCoeff ℤ w x := by
    rw [AddEquiv.apply_symm_apply]
  let e : GradedCompletion (gradedPart ℤ (Fin m)) ≃+* S :=
    { (wordCoeffEquiv ℤ (Fin m)).toAddEquiv.trans c.symm with
      map_mul' := fun x y => by
        refine c.injective (funext fun w => ?_)
        rw [hmul]
        refine (hc (x * y) w).trans ((wordCoeffL_mul (FreeMonoid.ofList w) x y).trans ?_)
        exact Finset.sum_congr rfl fun i _ => (congrArg₂ (· * ·) (hc x _) (hc y _)).symm }
  have he (x) (w : List (Fin m)) : c (e x) w = wordCoeff ℤ w x := hc x w
  have hXe (i : Fin m) : e (magnusVar ℤ (Fin m) i) = X i := by
    refine c.injective (funext fun w => ?_)
    let : Decidable (FreeMonoid.ofList w = .of i) := inferInstanceAs (Decidable (w = [i]))
    rw [he, hX]
    exact wordCoeffL_magnusVar ℤ (FreeMonoid.ofList w) i
  refine ⟨e, he, fun M => ⟨fun h => FreeGroup.ext_hom _ _ fun i => Units.ext ?_, ?_⟩⟩
  · rw [h]
    exact (congrArg (1 + ·) (hXe i).symm).trans
      (((congrArg e (magnus_of ℤ (Fin m) i)).trans ((map_add e _ _).trans
        (congrArg (· + _) (map_one e)))).symm)
  · rintro rfl i
    exact (congrArg e (magnus_of ℤ (Fin m) i)).trans ((map_add e _ _).trans
      (congrArg₂ (· + ·) (map_one e) (hXe i)))

/-- **Taylor's formula.** Write `Xᵢ` for `xᵢ - 1` in the group ring of the free group.  An element
`w` of the free group is the sum of integers `a u` times the words `u` of length at most `k` in the
`Xᵢ`, up to an element of the power `k + 1` of the augmentation ideal, exactly when `a u` is the
coefficient of `u` in the Magnus expansion of `w`: so there is exactly one such formula. -/
theorem taylor_iff (m k : ℕ) (w : FreeGroup (Fin m)) (a : List (Fin m) → ℤ) :
    MonoidAlgebra.single w (1 : ℤ) - ∑ d ∈ Finset.range (k + 1), ∑ v : Fin d → Fin m,
        a (List.ofFn v) •
          ((List.ofFn v).map fun i => MonoidAlgebra.single (FreeGroup.of i) (1 : ℤ) - 1).prod ∈
      MonoidAlgebra.augmentationIdealB ℤ (FreeGroup (Fin m)) ^ (k + 1) ↔
      ∀ u : List (Fin m), u.length ≤ k → a u =
        wordCoeff ℤ u (magnus ℤ (Fin m) w : (GradedCompletion (gradedPart ℤ (Fin m)))ˣ) := by
  have hword (l u : List (Fin m)) : wordCoeffL ℤ (FreeMonoid.ofList u) (magnusAlg ℤ (Fin m)
      (l.map fun i => MonoidAlgebra.single (FreeGroup.of i) (1 : ℤ) - 1).prod) =
        if l = u then 1 else 0 := by
    have h : (l.map (ι ℤ)).prod = basisFreeMonoid ℤ (Fin m) (FreeMonoid.ofList l) := by
      rw [basisFreeMonoid_apply, FreeMonoid.lift_ofList]
    rw [magnusAlg_prod_of_sub_one, wordCoeffL_ofHomogeneous]
    refine (congrArg (fun x => (basisFreeMonoid ℤ (Fin m)).repr x (FreeMonoid.ofList u)) h).trans ?_
    let : Decidable (FreeMonoid.ofList l = FreeMonoid.ofList u) :=
      inferInstanceAs (Decidable (l = u))
    rw [Module.Basis.repr_self, Finsupp.single_apply]
    rfl
  have key (u : List (Fin m)) (hu : u.length ≤ k) :
      wordCoeffL ℤ (FreeMonoid.ofList u) (magnusAlg ℤ (Fin m) (MonoidAlgebra.single w (1 : ℤ) -
        ∑ d ∈ Finset.range (k + 1), ∑ v : Fin d → Fin m, a (List.ofFn v) •
          ((List.ofFn v).map fun i => MonoidAlgebra.single (FreeGroup.of i) (1 : ℤ) - 1).prod)) =
      wordCoeff ℤ u (magnus ℤ (Fin m) w : (GradedCompletion (gradedPart ℤ (Fin m)))ˣ) - a u := by
    simp only [map_sub, map_sum, map_zsmul, hword, magnusAlg_single]
    refine congrArg₂ (· - ·) (congrArg _ (one_smul ℤ _)) ?_
    rw [Finset.sum_eq_single_of_mem u.length (Finset.mem_range.mpr (Nat.lt_succ_of_le hu)),
      Finset.sum_eq_single_of_mem u.get (Finset.mem_univ _)]
    · rw [List.ofFn_get, if_pos rfl, smul_eq_mul, mul_one]
    · intro v _ hv
      rw [if_neg fun h => hv (List.ofFn_injective (h.trans (List.ofFn_get u).symm)), smul_zero]
    · intro d _ hd
      refine Finset.sum_eq_zero fun v _ => ?_
      rw [if_neg fun h => hd ((List.length_ofFn (f := v)).symm.trans (congrArg List.length h)),
        smul_zero]
  have hpow (y) : y ∈ MonoidAlgebra.augmentationIdealB ℤ (FreeGroup (Fin m)) ^ (k + 1) ↔
      magnusAlg ℤ (Fin m) y ∈ degreeGE (gradedPart ℤ (Fin m)) (k + 1) := by
    rw [← mem_augPow_iff_magnusAlg_mem_degreeGE,
      ← MonoidAlgebra.augmentationIdeal_pow_restrictScalars]
    rfl
  rw [hpow, mem_degreeGE_iff]
  exact ⟨fun h u hu => (sub_eq_zero.mp ((key u hu).symm.trans
      (h (FreeMonoid.ofList u) (Nat.lt_succ_of_le hu)))).symm,
    fun h u hu => (key u.toList (Nat.le_of_lt_succ hu)).trans
      (sub_eq_zero.mpr (h u.toList (Nat.le_of_lt_succ hu)).symm)⟩

end Checks.MagnusExpansion
