/-
The right trace on the projective weight modules of the unrolled quantum group of `sl(2)` with
the modified dimensions as its values on the identities of the modules `V_α`.
-/
import Canon.CGP.ModifiedDim
import Canon.Lemmas.ModifiedTrace.Ambidextrous
import Canon.Lemmas.QuantumGroup.UnrolledProjective
import Canon.QuantumGroup.UnrolledTwist

/-!
# The right trace on the projective weight modules with values `d(α)`

* `CGP.ribbonSum_twist`: the twist of the weight modules is inverse to the ribbon operator.
* `CGP.exists_isRightTrace_modifiedDim`: there is a right trace on the projective weight
  modules whose value on the identity of `V_α`, `α ∈ (ℂ ∖ ℤ) ∪ rℤ`, is `d(α)`.
* `CGP.not_isProjective_typicalModule`: the module `V_β` of an integer `β` that `r` does not
  divide is not projective.
* `CGP.isRightTrace_smul`: a multiple of a right trace is a right trace.
-/

open CategoryTheory MonoidalCategory

namespace CGP

open QuantumGroup UnrolledSl2 WeightModuleB

variable {r : ℕ} [NeZero r]

/-- The twist of the weight modules is inverse to the ribbon operator. -/
theorem ribbonSum_twist (W : WeightModuleB r) (w : W.obj.V) :
    ribbonSum W (((WeightModuleB.twist r).hom.app W).hom.1 w) = w :=
  (ribbonOperatorEquiv W).apply_symm_apply w

/-- There is a right trace on the projective weight modules, for the twist of the category,
whose value on the identity of each module `V_α`, `α ∈ (ℂ ∖ ℤ) ∪ rℤ`, is the modified dimension
`d(α)`. -/
theorem exists_isRightTrace_modifiedDim (r : ℕ) [NeZero r] :
    ∃ t : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ,
      ModifiedTrace.IsRightTrace (WeightModuleB.twist r) (isProjective (WeightModuleB r)) t ∧
        ∀ (α : ℂ) (hP : isProjective (WeightModuleB r) (typicalModule r α)),
          ((∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) →
            t ⟨typicalModule r α, hP⟩ (𝟙 (typicalModule r α)) = modifiedDim r α := by
  have hrib : TensorCat.IsRibbon (WeightModuleB.twist r) := isRibbon_of_ribbonSum _ ribbonSum_twist
  have h0 : (∀ a : ℤ, (0 : ℂ) ≠ a) ∨ ∃ a : ℤ, (0 : ℂ) = a * r := Or.inr ⟨0, by simp⟩
  obtain ⟨t₀, ht₀, h1⟩ := ModifiedTrace.exists_isRightTrace_rightIdealOf
    (WeightModuleB.twist r) hrib (typicalModule r 0) (isAmbidextrous_typicalModule _ hrib h0)
  obtain ⟨t, ht, -, hval⟩ := exists_isRightTrace_isProjective (WeightModuleB.twist r)
    ribbonSum_twist ht₀ (by simpa using h1 1)
  exact ⟨t, ht, fun α hP hα => hval α hα hP⟩

/-- The typical module `V_β` of an integer `β` that is not a multiple of `r` is not projective:
a circle coloured `V_0` around a strand coloured `V_β` is zero, while a circle coloured `V_β`
around a strand coloured `V_0` is `r`, which the modified trace forbids. -/
theorem not_isProjective_typicalModule {β : ℤ} (hβ : ¬ (r : ℤ) ∣ β) :
    ¬ isProjective (WeightModuleB r) (typicalModule r β) := by
  intro hP
  have hr : r ≠ 0 := NeZero.ne r
  obtain ⟨t, ht, hval⟩ := exists_isRightTrace_modifiedDim r
  have h0 : (∀ a : ℤ, (0 : ℂ) ≠ a) ∨ ∃ a : ℤ, (0 : ℂ) = a * r := Or.inr ⟨0, by simp⟩
  have h1 := ht.mul_apply_id_eq ⟨typicalModule r β, hP⟩
    ⟨typicalModule r 0, projective_typicalModule h0⟩
    (rightPartialTrace_monodromy_typicalModule _ ribbonSum_twist (β : ℂ) 0)
    (rightPartialTrace_monodromy_typicalModule _ ribbonSum_twist 0 (β : ℂ))
  have ha : ∑ j ∈ Finset.range r, CGP.qPow r ((β : ℂ) * (r - 1 - 2 * j)) = 0 := by
    have h2 := sum_qPow_mul_qBrace (r := r) (β : ℂ)
    have h3 : CGP.qBrace r (r * (β : ℂ)) = 0 :=
      (CGP.QBrace.eq_zero_iff hr _).2 ⟨β, mul_comm _ _⟩
    have h4 : CGP.qBrace r (β : ℂ) ≠ 0 := by
      rw [Ne, CGP.QBrace.eq_zero_iff hr]
      rintro ⟨n, hn⟩
      apply hβ
      refine ⟨n, ?_⟩
      have : ((β : ℤ) : ℂ) = ((n * r : ℤ) : ℂ) := by
        rw [hn]
        push_cast
        ring
      rw [mul_comm]
      exact_mod_cast this
    rw [h3] at h2
    exact (mul_eq_zero.1 h2).resolve_right h4
  have h4 : CGP.qPow r 0 = 1 := by simp [CGP.qPow]
  rw [sum_qPow_mul_add_eq, sum_qPow_mul_add_eq, ha, mul_zero, zero_mul, hval 0 _ h0] at h1
  simp only [zero_mul, h4, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_mul]
    at h1
  have h5 : modifiedDim r 0 ≠ 0 := CGP.ModifiedDim.ne_zero hr h0
  exact mul_ne_zero (Nat.cast_ne_zero.2 hr) h5 h1.symm

/-- A multiple of a right trace is a right trace. -/
theorem isRightTrace_smul {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] [Preadditive C] [Linear ℂ C] {θ : 𝟭 C ≅ 𝟭 C} {I : ObjectProperty C}
    {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ}
    (ht : ModifiedTrace.IsRightTrace θ I t) (a : ℂ) : ModifiedTrace.IsRightTrace θ I (a • t) := by
  refine ⟨ht.1, ht.2.1, fun V W f g => ?_, fun V W h f => ?_⟩
  · simp only [Pi.smul_apply, LinearMap.smul_apply, ht.2.2.1 V W f g]
  · simp only [Pi.smul_apply, LinearMap.smul_apply, ht.2.2.2 V W h f]

end CGP
