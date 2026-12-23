/-
The pairing of a rigid algebra: symmetry, the double dual and the dimension.
-/
import Canon.Lemmas.Checks.SphericalTwist
import Canon.Lemmas.TensorCat.ExactPairing
import Canon.TensorCat.RigidAlgebra

/-!
# The pairing of a rigid algebra

The multiplication of a rigid algebra `A`, followed by the counit, is a pairing `e` of `A` with
itself, and the copairing `i` belongs to it. Here are its first properties (Kirillov and Ostrik,
Lemmas 1.12 to 1.14). Both are symmetric, because `A` is commutative. The pairing identifies `A`
with its dual, and so with its double dual; this is the identification that every object of a ribbon
category has exactly when the twist of `A` is trivial. The product of the copairing is then the
dimension of `A` times the unit.

## Main results

* `Checks.RigidAlgebras.coevaluation_comp_braiding`: the copairing is symmetric;
* `Checks.RigidAlgebras.doubleDualIso_hom_eq_iff`: the two identifications with the double dual;
* `Checks.RigidAlgebras.coevaluation_comp_mul`: the product of the copairing;
* `Checks.RigidAlgebras.exists_pairing`: all of them for a rigid algebra.
-/

namespace Checks.RigidAlgebras

open CategoryTheory MonoidalCategory MonObj TensorCat

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {A : C} [MonObj A]
  [IsCommMonObj A] {ε : A ⟶ 𝟙_ C} {P : ExactPairing A A}

/-- The pairing of a commutative algebra with itself is symmetric. -/
theorem braiding_comp_evaluation (hP : @ExactPairing.evaluation C _ _ A A P = μ[A] ≫ ε) :
    (β_ A A).hom ≫ @ExactPairing.evaluation C _ _ A A P =
      @ExactPairing.evaluation C _ _ A A P := by
  rw [hP, ← Category.assoc, IsCommMonObj.mul_comm]

/-- **Lemma 1.12.** The copairing of a commutative algebra with itself is symmetric. -/
theorem coevaluation_comp_braiding (hP : @ExactPairing.evaluation C _ _ A A P = μ[A] ≫ ε) :
    @ExactPairing.coevaluation C _ _ A A P ≫ (β_ A A).hom =
      @ExactPairing.coevaluation C _ _ A A P := by
  have h : @ExactPairing.coevaluation C _ _ A A P ≫ (β_ A A).inv =
      @ExactPairing.coevaluation C _ _ A A P :=
    ExactPairing.coevaluation_eq_of_evaluation_eq
      (@BraidedCategory.exactPairing_swap C _ _ _ A A P) P (braiding_comp_evaluation hP)
  rw [← h, Category.assoc, Iso.inv_hom_id, Category.comp_id, h]

variable [RightRigidCategory C]

variable (P) in
/-- The identification of `A` with its dual by a pairing of `A` with itself. -/
def dualIso : A ≅ (Aᘁ : C) :=
  rightDualIso P HasRightDual.exact

omit [BraidedCategory C] [MonObj A] [IsCommMonObj A] in
/-- The identification of `A` with its dual carries the evaluation to the pairing. -/
theorem dualIso_hom_comp_evaluation :
    (dualIso P).hom ▷ A ≫ ε_ A (Aᘁ : C) = @ExactPairing.evaluation C _ _ A A P := by
  have e := @rightAdjointMate_comp_evaluation C _ _ A A ⟨Aᘁ⟩
    (@HasRightDual.mk C _ _ A A P) (𝟙 A)
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp] at e
  exact e

variable (P) in
/-- The identification of `A` with its double dual by a pairing of `A` with itself. -/
def doubleDualIso : A ≅ ((Aᘁ : C)ᘁ : C) where
  hom := (dualIso P).hom ≫ rightAdjointMate (dualIso P).inv
  inv := rightAdjointMate (dualIso P).hom ≫ (dualIso P).inv
  hom_inv_id := by
    rw [Category.assoc, ← Category.assoc (rightAdjointMate _), ← comp_rightAdjointMate,
      Iso.hom_inv_id, rightAdjointMate_id, Category.id_comp, Iso.hom_inv_id]
  inv_hom_id := by
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← comp_rightAdjointMate, Iso.inv_hom_id,
      rightAdjointMate_id]

omit [MonObj A] [IsCommMonObj A] in
/-- For a symmetric pairing the identification with the double dual is the Drinfeld morphism. -/
theorem doubleDualIso_hom (h : (β_ A A).hom ≫ @ExactPairing.evaluation C _ _ A A P =
    @ExactPairing.evaluation C _ _ A A P) : (doubleDualIso P).hom = drinfeldMorphism A := by
  rw [SphericalTwist.drinfeldMorphism_eq_iff]
  change ((dualIso P).hom ≫ rightAdjointMate (dualIso P).inv) ▷ _ ≫ _ = _
  rw [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation,
    ← whisker_exchange_assoc, dualIso_hom_comp_evaluation, ← h, ← dualIso_hom_comp_evaluation,
    ← BraidedCategory.braiding_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- **Lemma 1.13.** The identification of a commutative algebra with its double dual by a pairing is
that of the ribbon category, `θ_A` followed by the Drinfeld morphism, exactly when `θ_A` is the
identity. -/
theorem doubleDualIso_hom_eq_iff (hP : @ExactPairing.evaluation C _ _ A A P = μ[A] ≫ ε)
    (θ : 𝟭 C ≅ 𝟭 C) :
    (doubleDualIso P).hom = θ.hom.app A ≫ drinfeldMorphism A ↔ θ.hom.app A = 𝟙 A := by
  have key (f : A ⟶ A) : drinfeldMorphism A = f ≫ drinfeldMorphism A ↔ f = 𝟙 A := by
    rw [← cancel_mono (drinfeldMorphism A), Category.id_comp, eq_comm]
  rw [doubleDualIso_hom (braiding_comp_evaluation hP)]
  exact key _

omit [BraidedCategory C] [MonObj A] [IsCommMonObj A] in
/-- The identification of `A` with its dual carries the copairing to the coevaluation. -/
theorem coevaluation_comp_dualIso_hom :
    @ExactPairing.coevaluation C _ _ A A P ≫ A ◁ (dualIso P).hom = η_ A (Aᘁ : C) := by
  have e := @coevaluation_comp_rightAdjointMate C _ _ A A ⟨Aᘁ⟩
    (@HasRightDual.mk C _ _ A A P) (𝟙 A)
  rw [id_whiskerRight, Category.comp_id] at e
  exact e

/-- When the twist of a commutative algebra is trivial, its dimension is the pairing applied to the
copairing. -/
theorem ribbonDim_eq_of_twist (hP : @ExactPairing.evaluation C _ _ A A P = μ[A] ≫ ε)
    {θ : 𝟭 C ≅ 𝟭 C} (hθ : θ.hom.app A = 𝟙 A) :
    ribbonDim θ A = @ExactPairing.coevaluation C _ _ A A P ≫ μ[A] ≫ ε := by
  have h : θ.hom.app A ▷ (Aᘁ : C) = 𝟙 (A ⊗ (Aᘁ : C)) := by
    rw [hθ]
    exact id_whiskerRight _ _
  rw [SphericalTwist.ribbonDim_eq, h, Category.id_comp, ← coevaluation_comp_dualIso_hom (P := P),
    Category.assoc, BraidedCategory.braiding_naturality_right_assoc, dualIso_hom_comp_evaluation,
    braiding_comp_evaluation hP, hP]

variable {k : Type w} [Field k] [Preadditive C] [Linear k C]

/-- **Lemma 1.14.** When the twist of a connected commutative algebra is trivial, the product of the
copairing is the dimension times the unit. -/
theorem coevaluation_comp_mul (h1 : Module.finrank k (𝟙_ C ⟶ A) = 1) (hε : η[A] ≫ ε = 𝟙 (𝟙_ C))
    (hP : @ExactPairing.evaluation C _ _ A A P = μ[A] ≫ ε) {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : θ.hom.app A = 𝟙 A) :
    @ExactPairing.coevaluation C _ _ A A P ≫ μ[A] = ribbonScalarDim k θ A • η[A] := by
  have h0 : 𝟙 (𝟙_ C) ≠ 0 := fun h => by
    have : Subsingleton (𝟙_ C ⟶ A) := ⟨fun f g => by
      rw [← Category.id_comp f, ← Category.id_comp g, h, Limits.zero_comp, Limits.zero_comp]⟩
    rw [Module.finrank_zero_of_subsingleton] at h1
    exact zero_ne_one h1
  have hη : η[A] ≠ 0 := fun h => h0 (by rw [← hε, h, Limits.zero_comp])
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' η[A] hη).1 h1
    (@ExactPairing.coevaluation C _ _ A A P ≫ μ[A])
  rw [ribbonScalarDim, ribbonDim_eq_of_twist hP hθ, ← Category.assoc, ← hc, Linear.smul_comp, hε,
    endScalar_smul_id k h0]

/-- **The pairing of a rigid algebra.** A rigid algebra `A` has a counit `ε` and a pairing
`e = ε ∘ μ` with copairing `i`, both symmetric; `e` identifies `A` with its double dual in the way
of the ribbon category exactly when `θ_A` is the identity, and then `μ ∘ i` is the dimension of `A`
times the unit. -/
theorem exists_pairing {A : C} [MonObj A] {θ : 𝟭 C ≅ 𝟭 C} (h : IsRigidAlgebra k θ A) :
    ∃ (ε : A ⟶ 𝟙_ C) (P : ExactPairing A A), η[A] ≫ ε = 𝟙 (𝟙_ C) ∧
      @ExactPairing.evaluation C _ _ A A P = μ[A] ≫ ε ∧
      (β_ A A).hom ≫ @ExactPairing.evaluation C _ _ A A P =
        @ExactPairing.evaluation C _ _ A A P ∧
      @ExactPairing.coevaluation C _ _ A A P ≫ (β_ A A).hom =
        @ExactPairing.coevaluation C _ _ A A P ∧
      ((doubleDualIso P).hom = θ.hom.app A ≫ drinfeldMorphism A ↔ θ.hom.app A = 𝟙 A) ∧
      (θ.hom.app A = 𝟙 A →
        @ExactPairing.coevaluation C _ _ A A P ≫ μ[A] = ribbonScalarDim k θ A • η[A]) := by
  obtain ⟨-, hc, h1, ⟨ε, P, hε, hP⟩, -⟩ := h
  exact ⟨ε, P, hε, hP, braiding_comp_evaluation hP, coevaluation_comp_braiding hP,
    doubleDualIso_hom_eq_iff hP θ, coevaluation_comp_mul h1 hε hP⟩

end Checks.RigidAlgebras
