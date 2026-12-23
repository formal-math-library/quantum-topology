import Canon.AlgebraicGeometry.AbelianVariety.TateModule
import Canon.Lemmas.ComplementaryLemmas.WeilNumber
import Canon.Lemmas.GeometricCanonicalBasis.Comparison.AdicUnits
import Canon.NumberTheory.GaloisRepresentation.Purity

/-!
# Tate modules of weight `-2`

The Tate module of a group of units is finitely generated. If the Frobenius automorphism acts on
the points of a commutative group scheme over a finite field as multiplication by the number of
elements, the rational Tate module is pure of weight `-2`.

## Main results

* `ComplementaryLemmas.GroupDevissage.finite_tateModule_of_injective`.
* `ComplementaryLemmas.GroupDevissage.isPureOfWeight_of_frobenius`.
-/

universe u

open CategoryTheory AlgebraicGeometry AddCommGroup Polynomial ComparisonTheorems.GeometricCanonicalBasis
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas.GroupDevissage

section Rank

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The Tate module of the unit group of an algebraically closed field is finitely generated. -/
theorem finite_tateModule_units (K : Type*) [Field K] [IsAlgClosed K] [NeZero (ℓ : K)] :
    Module.Finite ℤ_[ℓ] (tateModule (Additive Kˣ) (ℓ : ℤ)) := by
  obtain ⟨y, hy⟩ := exists_tateModule_addOrderOf (ℓ := ℓ) K
  exact ⟨⟨{y}, eq_top_iff.2 fun z _ => by
    obtain ⟨c, rfl⟩ := exists_smul_eq hy z
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))⟩⟩

/-- So is the Tate module of a group that embeds in it. -/
theorem finite_tateModule_of_injective {A : Type*} [AddCommGroup A] (K : Type*) [Field K]
    [IsAlgClosed K] [NeZero (ℓ : K)] (f : A →+ Additive Kˣ) (hf : Function.Injective f) :
    Module.Finite ℤ_[ℓ] (tateModule A (ℓ : ℤ)) := by
  have := finite_tateModule_units ℓ K
  exact Module.Finite.of_injective (tateModuleLinearMap f ℓ) fun x y h =>
    Subtype.ext (funext fun n => hf (congrFun (congrArg Subtype.val h) n))

/-- The rational Tate module is not zero if there is a compatible system of points of order `ℓⁿ`. -/
theorem nontrivial_of_addOrderOf {A : Type*} [AddCommGroup A] {y : tateModule A (ℓ : ℤ)}
    (hy : ∀ n, addOrderOf (y.1 n) = ℓ ^ n) :
    Nontrivial (ℚ_[ℓ] ⊗[ℤ_[ℓ]] tateModule A (ℓ : ℤ)) :=
  have := (TensorProduct.rid ℤ_[ℓ] ℚ_[ℓ]).toEquiv.nontrivial
  (Module.Flat.lTensor_preserves_injective_linearMap (M := ℚ_[ℓ])
    (LinearMap.toSpanSingleton ℤ_[ℓ] _ y) fun _ _ h => eq_of_smul_eq hy h).nontrivial

end Rank

/-- The characteristic polynomial of a scalar. -/
theorem charpoly_smul_one {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (c : K) :
    (c • (1 : Module.End K V)).charpoly = (X - C c) ^ Module.finrank K V := by
  have h := LinearMap.charpoly_sub_smul (0 : Module.End K V) (-c)
  rw [zero_sub, neg_smul, neg_neg, LinearMap.charpoly_zero] at h
  rw [h, X_pow_comp, C_neg, sub_eq_add_neg]

section Weight

variable {F : Type u} [Field F] [Fintype F] (A : Over (Spec (.of F))) [GrpObj A] [IsCommMonObj A]
  (ℓ : ℕ) [Fact ℓ.Prime]

/-- If the Frobenius automorphism acts on the points as multiplication by the number of elements,
the rational Tate module is pure of weight `-2`. -/
theorem isPureOfWeight_of_frobenius [FiniteDimensional ℚ_[ℓ] (GroupScheme.rationalTateModule A ℓ)]
    (h : ∀ x : GroupScheme.Points A (SeparableClosure F),
      FiniteField.frobeniusAlgEquivOfAlgebraic F (SeparableClosure F) • x = Fintype.card F • x) :
    (GroupScheme.rationalTateModuleGaloisRep A ℓ).IsPureOfWeight (-2) := by
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic F (SeparableClosure F)
  have h₁ : GroupScheme.tateModuleGaloisRep A ℓ φ = (Fintype.card F : ℤ_[ℓ]) • 1 := by
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.smul_apply, Module.End.one_apply, Nat.cast_smul_eq_nsmul]
    exact Subtype.ext (funext fun n => h (x.1 n))
  have h₂ : GroupScheme.rationalTateModuleGaloisRep A ℓ φ = (Fintype.card F : ℚ_[ℓ]) • 1 := by
    refine (congrArg (LinearMap.baseChange ℚ_[ℓ]) h₁).trans ?_
    rw [LinearMap.baseChange_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
    exact congrArg _ LinearMap.baseChange_id
  have hq : (Fintype.card F : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h₃ : GroupScheme.rationalTateModuleGaloisRep A ℓ φ⁻¹ = (Fintype.card F : ℚ_[ℓ])⁻¹ • 1 := by
    have h := (map_mul (GroupScheme.rationalTateModuleGaloisRep A ℓ) φ⁻¹ φ).symm
    rw [inv_mul_cancel, map_one, h₂, mul_smul_comm, mul_one] at h
    rw [← h, smul_smul, inv_mul_cancel₀ hq, one_smul]
  intro α hα
  rw [Representation.geometricFrobenius, h₃, charpoly_smul_one, aroots_pow, aroots_X_sub_C,
    Multiset.mem_nsmul, Multiset.mem_singleton] at hα
  rw [hα.2, map_inv₀, map_natCast, ← zpow_neg_one]
  exact FontaineOuyang.isWeilNumber_zpow (K := AlgebraicClosure ℚ_[ℓ])
    (Fintype.card_pos (α := F)) (-1)

end Weight

/-- A representation that is not zero has at most one weight. -/
theorem eq_of_isPureOfWeight {R K Ks V : Type*} [Field R] [Field K] [Fintype K] [Field Ks]
    [Algebra K Ks] [Algebra.IsAlgebraic K Ks] [AddCommGroup V] [Module R V] [CharZero R]
    [FiniteDimensional R V] [Nontrivial V] {ρ : Representation R (Ks ≃ₐ[K] Ks) V} {w w' : ℤ}
    (h : ρ.IsPureOfWeight w) (h' : ρ.IsPureOfWeight w') : w = w' := by
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure R)
    ρ.geometricFrobenius.charpoly (by
      rw [degree_eq_natDegree (LinearMap.charpoly_monic _).ne_zero, LinearMap.charpoly_natDegree]
      exact_mod_cast Module.finrank_pos.ne')
  have hm := (mem_aroots.2 ⟨(LinearMap.charpoly_monic ρ.geometricFrobenius).ne_zero, hα⟩)
  obtain ⟨-, ha, h₁⟩ := h α hm
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ (minpoly ℚ α)
    (minpoly.degree_pos ha.isIntegral).ne'
  have h₂ := (h₁ β hβ).symm.trans ((h' α hm).isWeilNumber.2 β hβ)
  have hq : (1 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.one_lt_card
  rw [Real.rpow_right_inj (by positivity) hq.ne', div_left_inj' two_ne_zero] at h₂
  exact_mod_cast h₂

end ComplementaryLemmas.GroupDevissage
