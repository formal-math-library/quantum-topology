import Canon.Lemmas.ComparisonTheorems.CStarModule.FiniteSimples
import Canon.Lemmas.TensorCat.CStarModels
import Canon.Lemmas.TensorCat.ModuleCategory
import Canon.Lemmas.TensorCat.SignedLine
import Canon.Lemmas.TensorCat.VecG.Tensor
import Canon.Lemmas.TensorCat.VecG.Unitary
import Canon.TensorCat.UnitaryModule
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Models for `*`-equivalences and unitary module categories

Functors between small `*`-categories, an action on spaces of even dimension, and the laws that
graded vector spaces and actions with unitary constraints satisfy.

* `ComparisonTheorems.CStarModule.ofRingHom φ`: a homomorphism of rings between two algebras, as a functor
  between categories with one object.
* `ComparisonTheorems.CStarModule.conjDiag t`: the conjugation of the 2 × 2 matrices with the diagonal
  matrix with entries `1` and `t`.
* `ComparisonTheorems.CStarModule.positiveLine`: the inclusion of the positive one of two lines with a
  signed conjugation.
* `ComparisonTheorems.CStarModule.evenAction`: the action of the vector spaces on those of even dimension.
* `ComparisonTheorems.CStarModule.isSemisimpleCStarCategory_vecG`: graded vector spaces are a semisimple
  C*-category.
* `ComparisonTheorems.CStarModule.exists_inverse_actionLeft_unit`: the unit object acts by a functor with
  an inverse up to unitary isomorphisms.
-/

universe u₁ u₂

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat DaggerCategory

namespace ComparisonTheorems.CStarModule

section OneObject

variable {A : Type u₁} [Ring A] [Algebra ℂ A] {B : Type u₂} [Ring B] [Algebra ℂ B]

/-- A homomorphism of rings between two algebras, as a functor between categories with one
object. -/
def ofRingHom (φ : A →+* B) : OneObject A ⥤ OneObject B where
  obj _ := ⟨⟩
  map f := OneObject.ofElem _ _ (φ (OneObject.toElem f))
  map_id _ := φ.map_one
  map_comp f g := φ.map_mul (OneObject.toElem g) (OneObject.toElem f)

instance (φ : A →+* B) : (ofRingHom φ).Additive :=
  ⟨fun {_ _ f g} => φ.map_add (OneObject.toElem f) (OneObject.toElem g)⟩

/-- A homomorphism with an inverse on one side gives a functor with an inverse on one side; the
isomorphism has identities as components. -/
def ofRingHomCompIso {φ : A →+* B} {ψ : B →+* A} (h : ∀ a, ψ (φ a) = a) :
    ofRingHom φ ⋙ ofRingHom ψ ≅ 𝟭 (OneObject A) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f =>
    (Category.comp_id _).trans ((h (OneObject.toElem f)).trans (Category.id_comp f).symm)

end OneObject

/-- The conjugation of the 2 × 2 matrices with the diagonal matrix with entries `1` and `t`. -/
noncomputable def conjDiag (t : ℂˣ) : Matrix (Fin 2) (Fin 2) ℂ →+* Matrix (Fin 2) (Fin 2) ℂ where
  toFun a := !![a 0 0, a 0 1 * (t : ℂ)⁻¹; t * a 1 0, a 1 1]
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' a b := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
  map_zero' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_add' a b := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Conjugation with the inverse matrix is the inverse. -/
theorem conjDiag_inv_conjDiag (t : ℂˣ) (a : Matrix (Fin 2) (Fin 2) ℂ) :
    conjDiag t⁻¹ (conjDiag t a) = a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [conjDiag]

/-- The inclusion of the positive line in the category of the two lines. -/
def positiveLine : OneObject ℂ ⥤ SignedLine where
  obj _ := ⟨false⟩
  map f := SignedLine.ofComplex _ _ (OneObject.toElem f)
  map_id _ := rfl
  map_comp f g := mul_comm (OneObject.toElem g) (OneObject.toElem f)

/-- The inclusion of the positive line is linear and commutes with the daggers. -/
theorem isStarFunctor_positiveLine :
    positiveLine.Additive ∧ positiveLine.Linear ℂ ∧ IsDaggerFunctor positiveLine := by
  refine ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩, fun X Y f => ?_⟩
  change starRingEnd ℂ (OneObject.toElem f) = 1 * 1 * starRingEnd ℂ (OneObject.toElem f)
  rw [mul_one, one_mul]

/-- The two lines are isomorphic, so the inclusion of the positive one is an equivalence of
categories. -/
instance : positiveLine.IsEquivalence where
  faithful := ⟨fun h => h⟩
  full := ⟨fun f => ⟨OneObject.ofElem _ _ (SignedLine.toComplex f), rfl⟩⟩
  essSurj := ⟨fun _ => ⟨⟨⟩, ⟨⟨SignedLine.ofComplex _ _ 1, SignedLine.ofComplex _ _ 1,
    mul_one (1 : ℂ), mul_one (1 : ℂ)⟩⟩⟩⟩

/-- An isomorphism of the underlying spaces is one of spaces of even dimension. -/
def evenIso {X Y : EvenDim} (e : X.space ≅ Y.space) : X ≅ Y where
  hom := e.hom
  inv := e.inv
  hom_inv_id := e.hom_inv_id
  inv_hom_id := e.inv_hom_id

/-- The vector spaces act on the vector spaces of even dimension by the tensor product. -/
@[instance_reducible]
noncomputable def evenAction : MonoidalLeftAction PlainVec EvenDim where
  actionObj V X := ⟨V ⊗ X.space, by
    change Even (Fintype.card (V.ι × X.space.ι))
    rw [Fintype.card_prod]
    exact X.even.mul_left _⟩
  actionHomLeft f X := f ▷ X.space
  actionHomRight V X Y g := whiskerLeft (C := PlainVec) V (Y₁ := X.space) (Y₂ := Y.space) g
  actionHom {_ _ X Y} f g := tensorHom (C := PlainVec) (X₂ := X.space) (Y₂ := Y.space) f g
  actionAssocIso V W X := evenIso (α_ V W X.space)
  actionUnitIso X := evenIso (λ_ X.space)
  actionHom_def {_ _ X Y} f g := tensorHom_def (C := PlainVec) (X₂ := X.space) (Y₂ := Y.space) f g
  actionHomRight_id V X := whiskerLeft_id V X.space
  id_actionHomLeft V X := id_whiskerRight V X.space
  actionHom_comp {_ _ _ X Y Z} f₁ f₂ g₁ g₂ := (tensorHom_comp_tensorHom (C := PlainVec)
    (X₂ := X.space) (Y₂ := Y.space) (Z₂ := Z.space) f₁ g₁ f₂ g₂).symm
  actionAssocIso_hom_naturality {_ _ _ _ X Y} f g h :=
    associator_naturality (C := PlainVec) (X₃ := X.space) (Y₃ := Y.space) f g h
  actionUnitIso_hom_naturality {X Y} f :=
    (leftUnitor_naturality (C := PlainVec) (X := X.space) (Y := Y.space) f).symm
  whiskerLeft_actionHomLeft V _ _ f X := whisker_assoc V f X.space
  whiskerRight_actionHomLeft {V V'} W f X :=
    have h : (f ▷ W) ▷ X.space =
        (α_ V W X.space).hom ≫ f ▷ (W ⊗ X.space) ≫ (α_ V' W X.space).inv := by simp
    h
  associator_actionHom U V W X := pentagon U V W X.space
  leftUnitor_actionHom V X := leftUnitor_whiskerRight V X.space
  rightUnitor_actionHom V X := (triangle V X.space).symm

attribute [local instance] evenAction in
/-- This action is bilinear on morphisms. -/
theorem actionLinear_evenAction : ActionLinear ℂ PlainVec EvenDim :=
  have h := actionLinear_self ℂ PlainVec
  { add_actionHomLeft := fun f g X => h.add_actionHomLeft f g X.space
    actionHomRight_add := fun V X Y f g =>
      h.actionHomRight_add V (m := X.space) (m' := Y.space) f g
    smul_actionHomLeft := fun r _ _ f X => h.smul_actionHomLeft r f X.space
    actionHomRight_smul := fun r V X Y f =>
      h.actionHomRight_smul r V (m := X.space) (m' := Y.space) f }

section Graded

open VecG groupCohomology

variable {G : Type} [Group G] (ω : mulCocycles₃ G ℂˣ)

/-- Vector spaces graded by a group are a semisimple C*-category. -/
theorem isSemisimpleCStarCategory_vecG : IsSemisimpleCStarCategory (VecG ℂ ω) :=
  have : IsLocallyFinite ℂ (VecG ℂ ω) := isTensor.toIsLocallyFinite
  have : IsSemisimple (VecG ℂ ω) := isSemisimple ω
  have : IsCStarCat (VecG ℂ ω) := isCStarCat ω
  IsSemisimpleCStarCategory.of_isCStarCat _

/-- If the group is finite, there are finitely many simple objects. -/
theorem exists_scalar_simples_vecG [Finite G] : ∃ (n : ℕ) (S : Fin n → VecG ℂ ω),
    ∀ X : VecG ℂ ω, Function.Bijective (algebraMap ℂ (End X)) → ∃ i, Nonempty (X ≅ S i) := by
  have := isSemisimpleCStarCategory_vecG ω
  obtain ⟨n, S, -, hS⟩ := (inferInstance : IsFiniteAbelian ℂ (VecG ℂ ω)).finite_simples
  exact ⟨n, S, fun X hX => hS X ((simple_iff_bijective_algebraMap_end X).2 hX)⟩

end Graded

section Action

universe v₁ v₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [Preadditive M] [Linear ℂ M] [DaggerCategory M] [MonoidalLeftAction C M]

/-- When an action commutes with the daggers, every object acts by a functor that does. -/
theorem isDaggerFunctor_actionLeft [Preadditive C] [Linear ℂ C] [DaggerCategory C]
    (h : ∀ {c c' : C} {m m' : M} (f : c ⟶ c') (g : m ⟶ m'),
      dagger (f ⊙ₗₘ g) = dagger f ⊙ₗₘ dagger g) (c : C) : IsDaggerFunctor (actionLeft M c) := by
  intro _ _ f
  have hf := h (𝟙 c) f
  rw [dagger_id, id_actionHom, id_actionHom] at hf
  exact hf.symm

/-- When the unit constraint of an action is unitary and the unit object acts by a `*`-functor, this
functor has an inverse `*`-functor up to unitary isomorphisms, the identity. -/
theorem exists_inverse_actionLeft_unit (h₁ : (actionLeft M (𝟙_ C)).Additive)
    (h₂ : (actionLeft M (𝟙_ C)).Linear ℂ) (h₃ : IsDaggerFunctor (actionLeft M (𝟙_ C)))
    (h₄ : ∀ m : M, dagger (λₗ[C] m).hom = (λₗ[C] m).inv) :
    ((actionLeft M (𝟙_ C)).Additive ∧ (actionLeft M (𝟙_ C)).Linear ℂ ∧
      IsDaggerFunctor (actionLeft M (𝟙_ C))) ∧
      ∃ G : M ⥤ M, (G.Additive ∧ G.Linear ℂ ∧ IsDaggerFunctor G) ∧
        (∃ e : actionLeft M (𝟙_ C) ⋙ G ≅ 𝟭 M, ∀ X, dagger (e.hom.app X) = e.inv.app X) ∧
          ∃ e : G ⋙ actionLeft M (𝟙_ C) ≅ 𝟭 M, ∀ X, dagger (e.hom.app X) = e.inv.app X :=
  ⟨⟨h₁, h₂, h₃⟩, 𝟭 M, ⟨inferInstance, inferInstance, fun _ _ _ => rfl⟩,
    ⟨actionUnitNatIso C M, h₄⟩, actionUnitNatIso C M, h₄⟩

end Action

end ComparisonTheorems.CStarModule
