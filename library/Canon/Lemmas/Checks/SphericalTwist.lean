/-
Ribbon structures and spherical structures on a braided fusion category.
-/
import Canon.Lemmas.CategoryTheory.BraidedLoop
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.PivotalTwistPremodular
import Canon.Lemmas.TensorCat.PivotalTwistSpherical
import Canon.Lemmas.TensorCat.RibbonOfSpherical

/-!
# Ribbon structures and spherical structures

The library defines a pre-modular category, its traces and its dimensions through a ribbon
structure `θ`.  Etingof, Gelaki, Nikshych and Ostrik define the trace (8.40) through a spherical
structure `ψ`, and call a braided fusion category with such a `ψ` pre-modular as well
(Definition 8.13.1).  This file proves that the two descriptions agree, through `ψ = u ∘ θ` with `u`
the Drinfeld morphism.

* `isRibbon_iff_ribbonDim_dual`: Proposition 8.10.12, with spherical in the sense of
  Definition 4.7.14.
* `existsUnique_isPremodular`: a spherical structure comes from exactly one ribbon structure.
* `isPremodular_iff`: Definition 8.13.1.
* `ribbonTrace_eq_of_pivotalIso`: the trace is (8.40), and it is also the trace closed on the other
  side.
* `ribbonDim_eq`: the formula (8.41) for the dimension.
* `drinfeldMorphism_eq_iff`: the Drinfeld morphism is the only morphism to the double dual whose
  pairing with the dual is the braiding followed by the evaluation.
-/

open CategoryTheory MonoidalCategory TensorCat
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u

namespace Checks.SphericalTwist

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- A morphism `a : X ⟶ X**` is the Drinfeld morphism exactly when `a ⊗ 1` followed by the
evaluation of `X*` is the braiding `c_{X,X*}` followed by the evaluation of `X`. -/
theorem drinfeldMorphism_eq_iff {X : C} (a : X ⟶ ((Xᘁ : C)ᘁ : C)) :
    a = drinfeldMorphism X ↔
      a ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) = (β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C) := by
  rw [← drinfeldMorphism_whiskerRight_comp_evaluation]
  exact ⟨fun h => by rw [h], fun h => RibbonCategory.whiskerRight_evaluation_injective h⟩

/-- The dimension of `X` is the formula (8.41): the coevaluation of `X`, the twist, the braiding
`c_{X,X*}` and the evaluation of `X`. -/
theorem ribbonDim_eq (θ : 𝟭 C ≅ 𝟭 C) (X : C) :
    ribbonDim θ X =
      η_ X (Xᘁ : C) ≫ θ.hom.app X ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C) := by
  rw [ribbonDim, ribbonTrace_eq_braiding_comp_evaluation, Category.id_comp]

/-- For a spherical structure `ψ` and the automorphism `θ` with `ψ = u ∘ θ`, the trace with respect
to `θ` is the trace (8.40) of `ψ`, and it can be closed on the left as well, with the inverse of
`ψ`. -/
theorem ribbonTrace_eq_of_pivotalIso [PivotalCategoryB C] [IsSpherical C] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : ∀ X : C, (pivotalIso X).hom = θ.hom.app X ≫ drinfeldMorphism X) {X : C} (f : X ⟶ X) :
    ribbonTrace θ f =
        η_ X (Xᘁ : C) ≫ (f ≫ (pivotalIso X).hom) ▷ (Xᘁ : C) ≫
          ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ∧
      ribbonTrace θ f =
        η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ ((pivotalIso X).inv ≫ f) ≫ ε_ X (Xᘁ : C) := by
  have h : ribbonTrace θ f = PivotalCategoryB.rightTrace f := by
    rw [ribbonTrace, quantumTraceB, ← hθ]
    rfl
  exact ⟨h, h.trans (IsSpherical.leftTrace_eq_rightTrace f).symm⟩

end Braided

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

omit [BraidedCategory C] [RightRigidCategory C] in
/-- Schur's lemma in a fusion category over an algebraically closed field. -/
theorem exists_smul_id [IsFusion k C] (X : C) [Simple X] (f : X ⟶ X) : ∃ c : k, c • 𝟙 X = f :=
  have := IsLocallyFinite.hasKernels k C
  have := IsLocallyFinite.finite_hom (k := k) X X
  endomorphism_simple_eq_smul_id k f

/-- A twist `θ` on a braided fusion category over an algebraically closed field is a ribbon
structure exactly when every object has the dimension of its dual. -/
theorem isRibbon_iff_ribbonDim_dual [IsFusion k C] {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) :
    IsRibbon θ ↔ ∀ X : C, ribbonDim θ (Xᘁ : C) = ribbonDim θ X := by
  have key (X : C) : @Pivotal.leftTrace C _ _ X Xᘁ _ (twistedPairing θ X) (𝟙 X) =
      ribbonDim θ (Xᘁ : C) := by
    rw [ribbonDim, ← rightAdjointMate_id, hθ.ribbonTrace_eq_rightTrace_dual X (Xᘁ : C)]
    exact (@Pivotal.rightTrace_rightMate C _ _ X (Xᘁ : C) _ (twistedPairing θ X) (𝟙 X)).symm
  refine ⟨fun h X => ?_, fun h => ?_⟩
  · rw [← key, h.leftTrace_id]
  · exact hθ.isRibbon_of_leftTrace_id_eq k
      (fun X _ f => (exists_smul_id k X f).imp fun _ => Eq.symm) fun X _ => (key X).trans (h X)

/-- On a braided fusion category over an algebraically closed field, every spherical structure `ψ`
is `u ∘ θ` for exactly one ribbon structure `θ`. -/
theorem existsUnique_isPremodular [IsFusion k C] [PivotalCategoryB C] [IsSpherical C] :
    ∃! θ : 𝟭 C ≅ 𝟭 C, IsPremodular k θ ∧
      ∀ X : C, (pivotalIso X).hom = θ.hom.app X ≫ drinfeldMorphism X := by
  refine ⟨pivotalTwist C pivotalIso pivotalIso_naturality,
    ⟨isPremodular_pivotalTwist_of_surjective_algebraMap k fun X _ f => ?_, fun X => ?_⟩, ?_⟩
  · exact (exists_smul_id k X f).imp fun c hc => hc
  · simp [pivotalTwist]
  · rintro θ ⟨-, h⟩
    ext X
    rw [← cancel_mono (drinfeldMorphism X), ← h]
    simp [pivotalTwist]

/-- Let `C` be a braided category over an algebraically closed field with an automorphism `θ` of the
identity functor. It is pre-modular exactly when it is a fusion category and `u ∘ θ` is a spherical
structure. -/
theorem isPremodular_iff {θ : 𝟭 C ≅ 𝟭 C} :
    IsPremodular k θ ↔ IsFusion k C ∧ ∃ P : PivotalCategoryB C, @IsSpherical C _ _ _ P ∧
      ∀ X : C, (@pivotalIso C _ _ _ P X).hom = θ.hom.app X ≫ drinfeldMorphism X := by
  refine ⟨fun h => ⟨h.1, twistPivotal θ h.2.1, isSpherical_twistPivotal h.2, fun X => rfl⟩, ?_⟩
  rintro ⟨hC, P, hP, h⟩
  obtain ⟨φ, hφ, -⟩ := existsUnique_isPremodular (k := k) (C := C)
  have : θ = φ := by
    ext X
    rw [← cancel_mono (drinfeldMorphism X), ← h, hφ.2]
  exact this ▸ hφ.1

end Fusion

end Checks.SphericalTwist
