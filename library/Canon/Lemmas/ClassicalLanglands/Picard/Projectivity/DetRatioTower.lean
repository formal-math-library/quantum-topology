import Canon.Lemmas.ClassicalLanglands.Picard.Projectivity.DetRatio

/-!
# Determinant ratios in a tower of rings

Bijectivity after a change of base and the ratios of determinants behave transitively, and a map
that is bijective at a point with values in a field is so after inverting an element that does not
vanish there.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard

variable {R : Type u} (S T : Type u) {P Q : Type u} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T] [AddCommGroup P] [Module R P]
  [AddCommGroup Q] [Module R Q]

/-- Extending scalars in two steps. -/
theorem cancelBaseChange_baseChange (Φ : P →ₗ[R] Q) (z : T ⊗[S] (S ⊗[R] P)) :
    Φ.baseChange T (TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T P z) =
      TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T Q
        ((Φ.baseChange S).baseChange T z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul t w =>
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul a p => simp

/-- A map bijective after a change of base is so after every further one. -/
theorem bijective_baseChange_of_tower {Φ : P →ₗ[R] Q} (h : Function.Bijective (Φ.baseChange S)) :
    Function.Bijective (Φ.baseChange T) := by
  refine ((TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T P).bijective.of_comp_iff _).1
    ?_
  rw [show ⇑(Φ.baseChange T) ∘ ⇑(TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T P) =
    _ from funext (cancelBaseChange_baseChange S T Φ)]
  exact (TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T Q).bijective.comp
    (bijective_baseChange T h)

variable [Module.Finite R P] [Module.Projective R P]

/-- Ratios after a change of base map to those after a further one. -/
theorem algebraMap_detRatio_of_tower {Φ : P →ₗ[R] Q} (h : Function.Bijective (Φ.baseChange S))
    (Ψ : P →ₗ[R] Q) :
    algebraMap S T (detRatio (Φ.baseChange S) h (Ψ.baseChange S)) =
      detRatio (Φ.baseChange T) (bijective_baseChange_of_tower S T h) (Ψ.baseChange T) := by
  rw [← detRatio_baseChange T h]
  exact (detRatio_congr _ _ _ _ (cancelBaseChange_baseChange S T Φ)
    (cancelBaseChange_baseChange S T Ψ)).symm

/-- A map bijective at a point with values in a field is bijective after inverting an element that
does not vanish at that point. -/
theorem exists_ne_zero_bijective_baseChange [Module.Finite R Q] [Module.Projective R Q] {K : Type u}
    [Field K] [Algebra R K] (hK : Function.Surjective (algebraMap R K)) {Φ : P →ₗ[R] Q}
    (h : Function.Bijective (Φ.baseChange K)) :
    ∃ f : R, algebraMap R K f ≠ 0 ∧ ∀ (A : Type u) [CommRing A] [Algebra R A],
      IsUnit (algebraMap R A f) → Function.Bijective (Φ.baseChange A) := by
  set I := RingHom.ker (algebraMap R K)
  have : I.IsMaximal := RingHom.ker_isMaximal_of_surjective _ hK
  let e : I.ResidueField →+* K := Ideal.ResidueField.lift I (algebraMap R K) le_rfl
    fun x hx ↦ IsUnit.mk0 _ fun h0 ↦ hx h0
  let _ := e.toAlgebra
  have : IsScalarTower R I.ResidueField K := IsScalarTower.of_algebraMap_eq fun r ↦
    (Ideal.ResidueField.lift_algebraMap (I := I) _ le_rfl _ r).symm
  have he : Function.Bijective e := ⟨e.injective, fun x ↦ by
    obtain ⟨r, rfl⟩ := hK x
    exact ⟨algebraMap R _ r, Ideal.ResidueField.lift_algebraMap (I := I) _ le_rfl _ r⟩⟩
  let ε : I.ResidueField ≃ₐ[R] K :=
    AlgEquiv.ofBijective (IsScalarTower.toAlgHom R I.ResidueField K) he
  have hc : ∀ z, Φ.baseChange K (TensorProduct.congr ε.toLinearEquiv (.refl R P) z) =
      TensorProduct.congr ε.toLinearEquiv (.refl R Q) (Φ.baseChange I.ResidueField z) := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul t p => simp
  have hb : Function.Bijective (Φ.baseChange I.ResidueField) := by
    refine ((TensorProduct.congr ε.toLinearEquiv (.refl R Q)).bijective.of_comp_iff' _).1 ?_
    rw [show ⇑(TensorProduct.congr ε.toLinearEquiv (.refl R Q)) ∘ ⇑(Φ.baseChange I.ResidueField) =
      _ from funext fun z ↦ (hc z).symm]
    exact h.comp (TensorProduct.congr ε.toLinearEquiv (.refl R P)).bijective
  obtain ⟨f, hf, hA⟩ := exists_notMem_bijective_baseChange ⟨I, inferInstance⟩ hb
  exact ⟨f, hf, hA⟩

end ClassicalLanglands.Picard
