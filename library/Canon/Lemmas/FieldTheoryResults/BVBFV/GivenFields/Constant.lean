/-
The constant term of the pairing of two functionals along a seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.NoPoints
import Canon.Lemmas.FieldTheoryResults.BVBFV.EmptyGraph
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeamPairing.Linear

/-!
# The pairing along a seam at order zero

At order zero in the vertices a state vanishes on boundary fields of one representation alone.  So
the pairing of two states along a seam is the product of their values at order zero if one of them
has no variables off the seam.

## Main results

* `BVBFV.IsSeamTerm.eq_mul`: the term without fields on the seam.
* `BVBFV.IsSeamIntegral.coeff_zero_of_left`, `BVBFV.IsSeamIntegral.coeff_zero_of_right`: the value
  at order zero is the product of the values if one factor vanishes on fields on the seam.
* `BVBFV.IsSeriesSeamPairing.coeff_zero_nil`: the constant term of a pairing.
-/

open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {M₁ M₂ M : PolarisedManifold n} {G : BoundaryGluing M₂ M₁ M} {ι ρ₁ ρ₂ : Type}
  {deg₁ : ρ₁ → ℕ} {deg₂ : ρ₂ → ℕ}

/-- A kernel of a function of no fields is the value of the function. -/
theorem IsFieldKernel.eq_kernelIntegrand {P : PolarisedManifold n} {j : G.S → P.N} {inA : Bool}
    {p : Fin 0 → Fin (n + 1)} {v : FieldFunction P inA p} {κ : SeamForm G 0}
    (h : IsFieldKernel G j inA v κ) (β) (x y w) :
    kernelIntegrand G (fun _ => []) κ.parts x y w = v β := by
  rw [(h.2 β fun r => r.elim0).2, configurationIntegral_empty, Subsingleton.elim x Fin.elim0,
    Subsingleton.elim y Fin.elim0]
  exact congrArg _ (funext fun i => absurd i.2 (by simp))

/-- Without fields on the seam the term of the pairing is the product of the two values. -/
theorem IsSeamTerm.eq_mul {v₂ : ∀ q : Fin 0 → Fin (n + 1), FieldFunction M₂ false q}
    {v₁ : ∀ q : Fin 0 → Fin (n + 1), FieldFunction M₁ true q} {d : ℤ} {t : ℂ}
    (h : IsSeamTerm G v₂ v₁ d t) (q q' β β') : t = v₂ q β * v₁ q' β' := by
  obtain ⟨κ₂, κ₁, h₂, h₁, -, rfl⟩ := h
  obtain rfl : q' = fun r => (q r).rev := Subsingleton.elim _ _
  rw [configurationIntegral_empty, contractionIntegrand_eq]
  beta_reduce
  rw [Fintype.sum_subsingleton _ q, QuantisationTheory.BVBFV.GluedState.kernelProduct_noPoints _ _
    (fun _ => []) (fun _ => rfl), (h₂ _).eq_kernelIntegrand β, (h₁ _).eq_kernelIntegrand β',
    wickSign]
  simp

variable [Fintype ι]

/-- **The integral at order zero** if there one of the factors vanishes on fields on the seam. -/
theorem IsFieldIntegral.coeff_zero {v₂ : FieldSeries M₂ ι false} {v₁ : FieldSeries M₁ ι true}
    {d : ℤ} {w : StateRing} (h : IsFieldIntegral G v₂ v₁ d w)
    (h0 : ∀ k, 0 < k → ∀ i : Fin k → ι, (∀ p β, PowerSeries.coeff 0 (v₂ k i p β) = 0) ∨
      ∀ p β, PowerSeries.coeff 0 (v₁ k i p β) = 0) (i : Fin 0 → ι) (p p' β β') :
    PowerSeries.coeff 0 w =
      PowerSeries.coeff 0 (v₂ 0 i p β) * PowerSeries.coeff 0 (v₁ 0 i p' β') := by
  obtain ⟨t, ht, hw⟩ := h
  obtain ⟨m, hm, he⟩ := hw 0
  refine AddMonoidAlgebra.ext (Finsupp.ext fun e => (he e).trans ?_)
  rw [termSum, Finset.sum_eq_single 0 (fun k _ hk => ?_) (by simp)]
  · have hsub : (PowerSeries.coeff 0 (v₂ 0 i p β)).coeff.support ⊆ Finset.Icc (-m : ℤ) m :=
      fun ε hε => by
        by_contra hn
        rw [Finset.mem_Icc, ← abs_le] at hn
        exact Finsupp.mem_support_iff.1 hε
          (hm 0 i p 0 le_rfl ε (Or.inr (not_le.1 hn)) β fun r => r.elim0)
    rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_of_support_subset _ hsub _ (by simp),
      Fintype.sum_subsingleton _ i, zero_add, Finset.sum_range_one, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, one_mul]
    refine Finset.sum_congr rfl fun ε _ => ((ht 0 i 0 ε _ _).eq_mul p p' β β').trans ?_
    rw [neg_add_eq_sub, Nat.cast_zero, sub_zero]
    rfl
  · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun K₂ hK =>
      Finset.sum_eq_zero fun e₂ _ => ?_)
    obtain rfl : K₂ = 0 := by simpa using hK
    rcases h0 k (Nat.pos_of_ne_zero hk) i with h | h
    · exact (ht k i 0 e₂ _ _).eq_zero_left fun q β _ => by rw [fieldCoeff, h]; rfl
    · exact (ht k i 0 e₂ _ _).eq_zero_right fun q β _ => by
        rw [fieldCoeff, Nat.sub_zero, h]; rfl

variable {Ψ₂ : List (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point → StateRing}
  {Ψ₁ : List (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point → StateRing}
  {a : List (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point}
  {c : List (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point} {w : StateRing}

/-- **The pairing at order zero** if there the first factor vanishes on fields on the seam. -/
theorem IsSeamIntegral.coeff_zero_of_left (h : IsSeamIntegral G Ψ₂ Ψ₁ a c w)
    (h0 : ∀ k, 0 < k → ∀ (i : Fin k → ι) (p : Fin k → Fin (n + 1))
      (β : ∀ r, sideForms n M₂.N (bif false then M₂.aPart else M₂.aPartᶜ) (p r)),
      PowerSeries.coeff 0 (Ψ₂ (sideVariables deg₂ false i β ++ a)) = 0) :
    PowerSeries.coeff 0 w = PowerSeries.coeff 0 (Ψ₂ a) * PowerSeries.coeff 0 (Ψ₁ c) :=
  (isSeamIntegral_iff.1 h).coeff_zero (fun k hk i => Or.inl (h0 k hk i)) Fin.elim0 Fin.elim0
    Fin.elim0 (fun r => r.elim0) fun r => r.elim0

/-- **The pairing at order zero** if there the second factor vanishes on fields on the seam. -/
theorem IsSeamIntegral.coeff_zero_of_right (h : IsSeamIntegral G Ψ₂ Ψ₁ a c w)
    (h0 : ∀ k, 0 < k → ∀ (i : Fin k → ι) (p : Fin k → Fin (n + 1))
      (β : ∀ r, sideForms n M₁.N (bif true then M₁.aPart else M₁.aPartᶜ) (p r)),
      PowerSeries.coeff 0 (Ψ₁ (sideVariables deg₁ true i β ++ c)) = 0) :
    PowerSeries.coeff 0 w = PowerSeries.coeff 0 (Ψ₂ a) * PowerSeries.coeff 0 (Ψ₁ c) :=
  (isSeamIntegral_iff.1 h).coeff_zero (fun k hk i => Or.inr (h0 k hk i)) Fin.elim0 Fin.elim0
    Fin.elim0 (fun r => r.elim0) fun r => r.elim0

/-- **The constant term of a pairing** is the product of the constant terms if at order zero the
first factor vanishes on fields on the seam. -/
theorem IsSeriesSeamPairing.coeff_zero_nil
    {F : List (compositeSpace n M.N ι (ρ₂ ⊕ ρ₁) M.aPart (Sum.elim deg₂ deg₁)).Point → StateRing}
    (h : IsSeriesSeamPairing G Ψ₂ Ψ₁ F)
    (h0 : ∀ k, 0 < k → ∀ (i : Fin k → ι) (p : Fin k → Fin (n + 1))
      (β : ∀ r, sideForms n M₂.N (bif false then M₂.aPart else M₂.aPartᶜ) (p r)),
      PowerSeries.coeff 0 (Ψ₂ (sideVariables deg₂ false i β)) = 0) :
    PowerSeries.coeff 0 (F []) = PowerSeries.coeff 0 (Ψ₂ []) * PowerSeries.coeff 0 (Ψ₁ []) :=
  (h.2 [] [] [] .nil).coeff_zero_of_left fun k hk i p β => by
    rw [List.append_nil]
    exact h0 k hk i p β

end BVBFV

end
