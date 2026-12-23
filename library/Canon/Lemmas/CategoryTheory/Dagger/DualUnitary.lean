/-
Pivotal structures on a dagger monoidal category with duals, and unitary duality isomorphisms.
-/
import Canon.CategoryTheory.Monoidal.Graphical.Pivotal
import Canon.Lemmas.CategoryTheory.Dagger.Unitary
import Canon.Lemmas.CategoryTheory.DoubleDualIso

/-!
# Duals in dagger monoidal categories

Let `C` be a dagger monoidal category in which every object `A` has a left dual `ᘁA`.  The adjoint
of the duality between `ᘁA` and `A` makes `A` a left dual of `ᘁA`, so `A` is isomorphic to `ᘁᘁA`.
These isomorphisms form a pivotal structure exactly when the adjoint of the mate of a morphism is
the mate of the adjoint and the isomorphisms `ᘁ(A ⊗ B) ≅ ᘁB ⊗ ᘁA` are unitary.  The isomorphism
`ᘁ𝟙 ≅ 𝟙` is then unitary too.

## Main definitions

* `ComplementaryLemmas.DaggerDuals.pivotalCategory`: the pivotal structure.

## Main results

* `ComplementaryLemmas.DaggerDuals.dagger_leftAdjointMate`,
  `ComplementaryLemmas.DaggerDuals.isUnitary_leftDualTensorIso`,
  `ComplementaryLemmas.DaggerDuals.isUnitary_leftDualUnitIso`: the two conditions, and the unit object, for
  a pivotal structure that the adjoints of the dualities give.
-/

universe v u

open CategoryTheory MonoidalCategory ExactPairing PivotalCategory IsDaggerMonoidal

namespace ComplementaryLemmas.DaggerDuals

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Mates for two exact pairings, read with the coevaluations in place of the evaluations. -/
theorem coevaluation_comp_of_areMates {X₁ Y₁ X₂ Y₂ : C} [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂]
    {f : X₁ ⟶ X₂} {g : Y₂ ⟶ Y₁} (h : AreMates f g) :
    η_ X₁ Y₁ ≫ f ▷ Y₁ = η_ X₂ Y₂ ≫ X₂ ◁ g := by
  have e : f = @leftAdjointMate C _ _ Y₂ Y₁ ⟨X₂⟩ ⟨X₁⟩ g :=
    h.ext (@leftAdjointMate_comp_evaluation C _ _ Y₂ Y₁ ⟨X₂⟩ ⟨X₁⟩ g) rfl
  rw [e]
  exact @coevaluation_comp_leftAdjointMate C _ _ Y₂ Y₁ ⟨X₂⟩ ⟨X₁⟩ g

variable [DaggerCategory C] [IsDaggerMonoidal C]

/-- The adjoints of two mates are mates for the adjoint pairings. -/
theorem areMates_dagger {X₁ Y₁ X₂ Y₂ : C} [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂]
    {f : X₁ ⟶ X₂} {g : Y₂ ⟶ Y₁} (h : AreMates f g) :
    @AreMates C _ _ Y₁ X₁ Y₂ X₂ (ExactPairing.dagger X₁ Y₁) (ExactPairing.dagger X₂ Y₂)
      g† f† := by
  have e := congrArg (·†) (coevaluation_comp_of_areMates h)
  simp only [DaggerCategory.dagger_comp, dagger_whiskerLeft, dagger_whiskerRight] at e
  exact e.symm

/-- The adjoint of the tensor product of two exact pairings is the tensor product of the adjoint
pairings. -/
theorem areMates_dagger_tensor (X₁ Y₁ X₂ Y₂ : C) [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂] :
    letI := ExactPairing.dagger X₁ Y₁
    letI := ExactPairing.dagger X₂ Y₂
    @AreMates C _ _ (Y₂ ⊗ Y₁) (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) (X₁ ⊗ X₂) ExactPairing.tensor
      (ExactPairing.dagger (X₁ ⊗ X₂) (Y₂ ⊗ Y₁)) (𝟙 _) (𝟙 _) := by
  let _ := ExactPairing.dagger X₁ Y₁
  let _ := ExactPairing.dagger X₂ Y₂
  have h₁ : ε_ Y₁ X₁ = (η_ X₁ Y₁)† := rfl
  have h₂ : ε_ Y₂ X₂ = (η_ X₂ Y₂)† := rfl
  show (X₁ ⊗ X₂) ◁ 𝟙 (Y₂ ⊗ Y₁) ≫ (η_ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁))† =
    𝟙 (X₁ ⊗ X₂) ▷ (Y₂ ⊗ Y₁) ≫ ε_ (Y₂ ⊗ Y₁) (X₁ ⊗ X₂)
  rw [ExactPairing.tensor_coevaluation, ExactPairing.tensor_evaluation, h₁, h₂]
  simp [monoidalComp, dagger_whiskerLeft, dagger_whiskerRight,
    (isUnitary_associator _ _ _).dagger_hom, (isUnitary_associator _ _ _).dagger_inv,
    (isUnitary_leftUnitor _).dagger_inv]

variable [LeftRigidCategory C]

/-- The adjoint of the duality between `ᘁA` and `A` makes `A` a left dual of `ᘁA`. -/
@[instance_reducible]
def adjointPairing (A : C) : ExactPairing A (ᘁA) := ExactPairing.dagger (ᘁA) A

attribute [local instance] adjointPairing

/-- The mate of the adjoint of a morphism `f` is the adjoint of the mate of `f`, for the adjoint
dualities. -/
theorem areMates_dagger_leftAdjointMate_dagger {A B : C} (f : A ⟶ B) :
    AreMates f (ᘁ(f†))† := by
  have h := areMates_dagger (areMates_leftAdjointMate f†)
  rwa [DaggerCategory.dagger_dagger] at h

/-- The identity of `A ⊗ B`, for the tensor product of the adjoint dualities and the adjoint of the
duality of `A ⊗ B`, is a mate of an isomorphism `g` if and only if `g` is inverse to the adjoint of
the isomorphism `ᘁ(A ⊗ B) ≅ ᘁB ⊗ ᘁA`. -/
theorem areMates_id_iff (A B : C) {g : (ᘁ(A ⊗ B) : C) ≅ (ᘁB : C) ⊗ (ᘁA : C)} :
    AreMates (X₁ := A ⊗ B) (Y₁ := (ᘁB) ⊗ (ᘁA)) (X₂ := A ⊗ B) (𝟙 (A ⊗ B)) g.hom ↔
      (leftDualTensorIso A B).hom† = g.inv := by
  have d₁ := areMates_dagger (areMates_leftDualTensorIso_hom A B)
  have d₂ := areMates_dagger_tensor (ᘁB) B (ᘁA) A
  rw [DaggerCategory.dagger_id] at d₁
  constructor
  · intro h
    have e := @AreMates.comp C _ _ _ _ _ _ _ _ ExactPairing.tensor (adjointPairing (A ⊗ B))
      (ExactPairing.dagger ((ᘁB : C) ⊗ (ᘁA : C)) (A ⊗ B)) _ _ _ _ h d₁
    rw [← cancel_mono g.hom, g.inv_hom_id]
    exact @AreMates.ext_right C _ _ _ _ _ _ ExactPairing.tensor
      (ExactPairing.dagger ((ᘁB : C) ⊗ (ᘁA : C)) (A ⊗ B)) _ _ _ _ e d₂ (Category.comp_id _)
  · intro h
    rw [h] at d₁
    have e := @AreMates.inv C _ _ _ _ _ _ (adjointPairing (A ⊗ B))
      (ExactPairing.dagger ((ᘁB : C) ⊗ (ᘁA : C)) (A ⊗ B)) (Iso.refl _) g.symm d₁
    have e' := @AreMates.comp C _ _ _ _ _ _ _ _ ExactPairing.tensor
      (ExactPairing.dagger ((ᘁB : C) ⊗ (ᘁA : C)) (A ⊗ B)) (adjointPairing (A ⊗ B)) _ _ _ _ d₂ e
    simpa using e'

section Pivotal

variable [PivotalCategory C]
  (h : ∀ A : C, (η_ (ᘁA) A)† = (ᘁA) ◁ (pivot A).hom ≫ ε_ (ᘁ(ᘁA)) (ᘁA))

include h

/-- If the pivotal structure is given by the adjoints of the dualities, it is the mate of the
identity. -/
theorem areMates_pivot (A : C) : AreMates (pivot A).hom (𝟙 (ᘁA)) := by
  show (ᘁA) ◁ (pivot A).hom ≫ ε_ (ᘁ(ᘁA)) (ᘁA) = 𝟙 (ᘁA) ▷ A ≫ (η_ (ᘁA) A)†
  rw [h, id_whiskerRight, Category.id_comp]

/-- If the pivotal structure is given by the adjoints of the dualities, then the isomorphisms
`ᘁ(A ⊗ B) ≅ ᘁB ⊗ ᘁA` are unitary. -/
theorem isUnitary_leftDualTensorIso (A B : C) : IsUnitary (leftDualTensorIso A B).hom := by
  have e := (((((areMates_pivot h A).whiskerRight (X₃ := B) (Y₃ := ᘁB)).comp
    ((areMates_pivot h B).whiskerLeft (X₃ := ᘁ(ᘁA)) (Y₃ := ᘁA))).comp
      (areMates_leftDualTensorIso_inv (ᘁB) (ᘁA))).comp
        (areMates_leftAdjointMate (leftDualTensorIso A B).hom)).comp
          (AreMates.inv (g := Iso.refl _) (areMates_pivot h (A ⊗ B)))
  rw [← MonoidalCategory.tensorHom_def, Category.assoc (_ ⊗ₘ _), ← pivot_tensor,
    Iso.hom_inv_id] at e
  simp only [Iso.refl_inv, Category.id_comp, MonoidalCategory.whiskerLeft_id, id_whiskerRight,
    Category.comp_id] at e
  have e' := (areMates_id_iff A B).1 e
  exact ⟨by rw [e', Iso.hom_inv_id], by rw [e', Iso.inv_hom_id]⟩

/-- If the pivotal structure is given by the adjoints of the dualities, then the adjoint of the mate
of a morphism is the mate of its adjoint. -/
theorem dagger_leftAdjointMate {A B : C} (f : A ⟶ B) : (ᘁf)† = ᘁ(f†) := by
  have e := ((areMates_dagger_leftAdjointMate_dagger f).comp (areMates_pivot h B)).ext_right
    ((areMates_pivot h A).comp (areMates_leftAdjointMate (ᘁf))) (pivot_naturality f)
  rw [Category.id_comp, Category.comp_id] at e
  rw [← e, DaggerCategory.dagger_dagger]

/-- If the pivotal structure is given by the adjoints of the dualities, then the isomorphism
`ᘁ𝟙 ≅ 𝟙` is unitary. -/
theorem isUnitary_leftDualUnitIso : IsUnitary (leftDualUnitIso C).hom := by
  let _ : HasLeftDual (𝟙_ C) := LeftRigidCategory.leftDual _
  have e₁ : (ᘁ(λ_ (𝟙_ C)).hom)† ≫ (ᘁ(λ_ (𝟙_ C)).hom) = 𝟙 _ := by
    rw [dagger_leftAdjointMate h, ← comp_leftAdjointMate,
      (isUnitary_leftUnitor _).hom_dagger_id, leftAdjointMate_id]
  have e₂ := (isUnitary_leftDualTensorIso h (𝟙_ C) (𝟙_ C)).dagger_hom_id
  have e₃ := leftDualTensorIso_hom_left_unitality (𝟙_ C)
  have e₄ := congrArg (·†) e₃
  simp only [DaggerCategory.dagger_comp, (isUnitary_rightUnitor _).dagger_inv, dagger_whiskerLeft,
    Category.assoc] at e₄
  have e₅ := (ρ_ (ᘁ(𝟙_ C))).hom_inv_id
  rw [e₃, e₄] at e₅
  simp only [Category.assoc, reassoc_of% e₁, reassoc_of% e₂] at e₅
  rw [← MonoidalCategory.whiskerLeft_comp] at e₅
  have e₆ : 𝟙_ C ◁ ((leftDualUnitIso C).hom† ≫ (leftDualUnitIso C).hom) = 𝟙 _ := by
    rw [← cancel_epi ((leftDualUnitIso C).hom ▷ 𝟙_ C), ← whisker_exchange, e₅, Category.id_comp,
      Category.comp_id]
  have e₇ : (leftDualUnitIso C).hom† ≫ (leftDualUnitIso C).hom = 𝟙 _ := by
    simpa using congrArg (fun s => (λ_ (𝟙_ C)).inv ≫ s ≫ (λ_ (𝟙_ C)).hom) e₆
  have e₈ : (leftDualUnitIso C).hom† = (leftDualUnitIso C).inv := by
    rw [← cancel_mono (leftDualUnitIso C).hom, e₇, Iso.inv_hom_id]
  exact ⟨by rw [e₈, Iso.hom_inv_id], e₇⟩

end Pivotal

/-- The isomorphism of an object with its double dual that the adjoint duality gives. -/
def pivotIso (A : C) : A ≅ ᘁ(ᘁA) :=
  leftDualIso (adjointPairing A) HasLeftDual.exact

/-- The adjoint of a coevaluation is the evaluation of the dual object, after the isomorphism of an
object with its double dual. -/
theorem dagger_coevaluation (A : C) :
    (η_ (ᘁA) A)† = (ᘁA) ◁ (pivotIso A).hom ≫ ε_ (ᘁ(ᘁA)) (ᘁA) := by
  have e : (ᘁA) ◁ (pivotIso A).hom ≫ ε_ (ᘁ(ᘁA)) (ᘁA) = 𝟙 (ᘁA) ▷ A ≫ (η_ (ᘁA) A)† :=
    areMates_leftDualIso_hom (adjointPairing A) HasLeftDual.exact
  rw [e, id_whiskerRight, Category.id_comp]

/-- If the adjoint of the mate of a morphism is always the mate of its adjoint, and the isomorphisms
`ᘁ(A ⊗ B) ≅ ᘁB ⊗ ᘁA` are unitary, then the adjoints of the dualities give a pivotal structure. -/
@[instance_reducible]
def pivotalCategory (h₁ : ∀ {A B : C} (f : A ⟶ B), (ᘁf)† = ᘁ(f†))
    (h₂ : ∀ A B : C, IsUnitary (leftDualTensorIso A B).hom) : PivotalCategory C where
  pivot := pivotIso
  pivot_naturality {A B} f := by
    have e := areMates_dagger_leftAdjointMate_dagger f
    rw [h₁, DaggerCategory.dagger_dagger] at e
    exact (e.comp (areMates_leftDualIso_hom _ _)).ext
      ((areMates_leftDualIso_hom _ _).comp (areMates_leftAdjointMate (ᘁf)))
      (by rw [Category.id_comp, Category.comp_id])
  pivot_tensor A B := by
    have e := ((areMates_id_iff A B).2 (h₂ A B).dagger_hom).comp
      (areMates_leftDualIso_hom (adjointPairing (A ⊗ B)) HasLeftDual.exact)
    have e' := ((((areMates_leftDualIso_hom (adjointPairing A) HasLeftDual.exact).whiskerRight
      (X₃ := B) (Y₃ := ᘁB)).comp
        ((areMates_leftDualIso_hom (adjointPairing B) HasLeftDual.exact).whiskerLeft
          (X₃ := ᘁ(ᘁA)) (Y₃ := ᘁA))).comp (areMates_leftDualTensorIso_inv (ᘁB) (ᘁA))).comp
            (areMates_leftAdjointMate (leftDualTensorIso A B).hom)
    have := e.ext e' (by simp)
    simpa [pivotIso, MonoidalCategory.tensorHom_def] using this

end ComplementaryLemmas.DaggerDuals
