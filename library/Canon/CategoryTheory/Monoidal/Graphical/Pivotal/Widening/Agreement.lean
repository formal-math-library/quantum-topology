import Canon.CategoryTheory.Monoidal.Graphical.Pivotal
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.LinearAlgebra.Coevaluation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

namespace CategoryTheory

namespace PivotalAgreement

open MonoidalCategory BraidedCategory PivotalCategory

universe u v

section Pairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Maps into the first component of an exact pairing are determined by their transposes. -/
theorem pairing_hom_ext {X Y Z : C} (p : ExactPairing X Y) {g h : Z ⟶ X}
    (w : Y ◁ g ≫ ε_ X Y = Y ◁ h ≫ ε_ X Y) : g = h := by
  let _ : HasLeftDual Y := ⟨X⟩
  have hg := tensorLeftHomEquiv_whiskerLeft_comp_evaluation (Z := Y) g
  have hh := tensorLeftHomEquiv_whiskerLeft_comp_evaluation (Z := Y) h
  have := hg.symm.trans ((congrArg _ w).trans hh)
  exact (cancel_mono _).1 this

/-- The transpose of the inverse of the comparison of two left duals is the evaluation. -/
theorem leftDualIso_inv_spec {X₁ X₂ Y : C} (p₁ : ExactPairing X₁ Y) (p₂ : ExactPairing X₂ Y) :
    Y ◁ (leftDualIso p₁ p₂).inv ≫ @ExactPairing.evaluation C _ _ X₁ Y p₁ =
      @ExactPairing.evaluation C _ _ X₂ Y p₂ := by
  have := @leftAdjointMate_comp_evaluation C _ _ Y Y ⟨X₁⟩ ⟨X₂⟩ (𝟙 Y)
  rw [id_whiskerRight, Category.id_comp] at this
  exact this

/-- The transpose of the comparison of two left duals is the evaluation. -/
theorem leftDualIso_hom_spec {X₁ X₂ Y : C} (p₁ : ExactPairing X₁ Y) (p₂ : ExactPairing X₂ Y) :
    Y ◁ (leftDualIso p₁ p₂).hom ≫ @ExactPairing.evaluation C _ _ X₂ Y p₂ =
      @ExactPairing.evaluation C _ _ X₁ Y p₁ := by
  have := @leftAdjointMate_comp_evaluation C _ _ Y Y ⟨X₂⟩ ⟨X₁⟩ (𝟙 Y)
  rw [id_whiskerRight, Category.id_comp] at this
  exact this

/-- The comparison of two left duals carries the first unit to the second. -/
theorem leftDualIso_hom_coevaluation {X₁ X₂ Y : C} (p₁ : ExactPairing X₁ Y)
    (p₂ : ExactPairing X₂ Y) :
    @ExactPairing.coevaluation C _ _ X₁ Y p₁ ≫ (leftDualIso p₁ p₂).hom ▷ Y =
      @ExactPairing.coevaluation C _ _ X₂ Y p₂ := by
  have := @coevaluation_comp_leftAdjointMate C _ _ Y Y ⟨X₂⟩ ⟨X₁⟩ (𝟙 Y)
  rw [MonoidalCategory.whiskerLeft_id, Category.comp_id] at this
  exact this

end Pairing

section Functor

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u₂ v₂

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]

/-- The unit of the pairing that a strong monoidal functor carries is the printed composite
`F̂η = φ₂⁻¹ ∘ Fη ∘ φ₀ : I → F I → F(X ⊗ Y) → F X ⊗ F Y`, the factors in the order of `X ⊗ Y`.
See more: Selinger, A survey of graphical languages for monoidal categories, §4.1, unnumbered. -/
theorem mapExactPairing_coevaluation (X Y : C) [ExactPairing X Y] :
    @ExactPairing.coevaluation D _ _ (F.obj X) (F.obj Y) (F.mapExactPairing X Y) =
      ε F ≫ F.map (η_ X Y) ≫ δ F X Y :=
  rfl

/-- The counit of the pairing that a strong monoidal functor carries is the printed composite
`F̂ε = φ₀⁻¹ ∘ Fε ∘ φ₂ : F Y ⊗ F X → F(Y ⊗ X) → F I → I`.
See more: Selinger, A survey of graphical languages for monoidal categories, §4.1, unnumbered. -/
theorem mapExactPairing_evaluation (X Y : C) [ExactPairing X Y] :
    @ExactPairing.evaluation D _ _ (F.obj X) (F.obj Y) (F.mapExactPairing X Y) =
      μ F Y X ≫ F.map (ε_ X Y) ≫ η F :=
  rfl

variable (A : C) [HasLeftDual A] [HasLeftDual (F.obj A)]

/-- The unit triangle of the canonical `F(A*) ≅ (F A)*` (Selinger's `A*` is `ᘁA`): the image
`F̂η_A` of the unit, followed by the isomorphism on the dual factor, is the unit `η_{F A}`.
See more: Selinger, A survey of graphical languages for monoidal categories, §4.1, unnumbered. -/
theorem mapLeftDualIso_coevaluation :
    (ε F ≫ F.map (η_ (ᘁA) A) ≫ δ F (ᘁA) A) ≫ (F.mapLeftDualIso A).hom ▷ F.obj A =
      η_ (ᘁ(F.obj A)) (F.obj A) :=
  leftDualIso_hom_coevaluation (F.mapExactPairing (ᘁA) A) HasLeftDual.exact

/-- The counit triangle of the canonical `F(A*) ≅ (F A)*`: the isomorphism on the dual factor,
followed by the counit `ε_{F A}`, is the image `F̂ε_A` of the counit.
See more: Selinger, A survey of graphical languages for monoidal categories, §4.1, unnumbered. -/
theorem mapLeftDualIso_evaluation :
    F.obj A ◁ (F.mapLeftDualIso A).hom ≫ ε_ (ᘁ(F.obj A)) (F.obj A) =
      μ F A (ᘁA) ≫ F.map (ε_ (ᘁA) A) ≫ η F :=
  leftDualIso_hom_spec (F.mapExactPairing (ᘁA) A) HasLeftDual.exact

/-- Uniqueness: a morphism `F(A*) → (F A)*` whose counit triangle commutes is the canonical
isomorphism.
See more: Selinger, A survey of graphical languages for monoidal categories, §4.1, unnumbered. -/
theorem mapLeftDualIso_hom_unique (φ : F.obj (ᘁA) ⟶ ᘁ(F.obj A))
    (hφ : F.obj A ◁ φ ≫ ε_ (ᘁ(F.obj A)) (F.obj A) = μ F A (ᘁA) ≫ F.map (ε_ (ᘁA) A) ≫ η F) :
    φ = (F.mapLeftDualIso A).hom :=
  pairing_hom_ext HasLeftDual.exact (hφ.trans (mapLeftDualIso_evaluation F A).symm)

end Functor

section Symmetric

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- A braiding identity in a symmetric category, used for `braiding_evaluation_evaluation`. -/
theorem braiding_whisker_evaluation {P Q S : C} (h : P ⊗ S ⟶ 𝟙_ C) :
    (𝟙 _ ⊗≫ P ◁ (β_ Q S).hom ⊗≫ h ▷ Q ⊗≫ 𝟙 _ : (P ⊗ Q) ⊗ S ⟶ Q) =
      (β_ P Q).hom ▷ S ⊗≫ Q ◁ h ⊗≫ 𝟙 _ := by
  have e1 : h ▷ Q = (β_ (P ⊗ S) Q).hom ≫ Q ◁ h ≫ (β_ (𝟙_ C) Q).inv := by
    rw [← braiding_naturality_left_assoc, Iso.hom_inv_id, Category.comp_id]
  calc _ = 𝟙 _ ⊗≫ P ◁ ((β_ Q S).hom ≫ (β_ S Q).hom) ⊗≫ (β_ P Q).hom ▷ S ⊗≫ Q ◁ h ⊗≫
        (β_ (𝟙_ C) Q).inv ⊗≫ 𝟙 _ := by
          rw [e1, braiding_tensor_left_hom]; monoidal
    _ = _ := by
      rw [SymmetricCategory.symmetry, braiding_inv_tensorUnit_left]; monoidal

/-- In a symmetric category, the braiding of two pairs of strands past two evaluations. -/
theorem braiding_evaluation_evaluation {P Q R S : C} (eS : S ⊗ P ⟶ 𝟙_ C)
    (eR : R ⊗ Q ⟶ 𝟙_ C) :
    (β_ (P ⊗ Q) (R ⊗ S)).hom ≫ (𝟙 _ ⊗≫ R ◁ (eS ▷ Q) ⊗≫ eR) =
      𝟙 _ ⊗≫ P ◁ (((β_ Q R).hom ≫ eR) ▷ S) ⊗≫ ((β_ P S).hom ≫ eS) := by
  calc _ = 𝟙 _ ⊗≫ P ◁ (β_ Q R).hom ▷ S ⊗≫
        ((P ⊗ R) ◁ (β_ Q S).hom ≫ (β_ P R).hom ▷ (S ⊗ Q)) ⊗≫ R ◁ (β_ P S).hom ▷ Q ⊗≫
          R ◁ eS ▷ Q ⊗≫ eR := by
          rw [braiding_tensor_left_hom, braiding_tensor_right_hom, braiding_tensor_right_hom]
          monoidal
    _ = 𝟙 _ ⊗≫ P ◁ (β_ Q R).hom ▷ S ⊗≫
        ((β_ P R).hom ▷ (Q ⊗ S) ≫ (R ⊗ P) ◁ (β_ Q S).hom) ⊗≫ R ◁ (β_ P S).hom ▷ Q ⊗≫
          R ◁ eS ▷ Q ⊗≫ eR := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ P ◁ (β_ Q R).hom ▷ S ⊗≫ (β_ P R).hom ▷ (Q ⊗ S) ⊗≫
          R ◁ (𝟙 _ ⊗≫ P ◁ (β_ Q S).hom ⊗≫ ((β_ P S).hom ≫ eS) ▷ Q ⊗≫ 𝟙 _ :
            (P ⊗ Q) ⊗ S ⟶ Q) ⊗≫
          eR := by monoidal
    _ = 𝟙 _ ⊗≫ P ◁ (β_ Q R).hom ▷ S ⊗≫ (β_ P R).hom ▷ (Q ⊗ S) ⊗≫
          R ◁ ((β_ P Q).hom ▷ S ⊗≫ Q ◁ ((β_ P S).hom ≫ eS) ⊗≫ 𝟙 _ : (P ⊗ Q) ⊗ S ⟶ Q) ⊗≫
          eR := by
          rw [braiding_whisker_evaluation]
    _ = 𝟙 _ ⊗≫ P ◁ (β_ Q R).hom ▷ S ⊗≫ (β_ P R).hom ▷ (Q ⊗ S) ⊗≫ R ◁ (β_ P Q).hom ▷ S ⊗≫
          ((R ⊗ Q) ◁ ((β_ P S).hom ≫ eS) ≫ eR ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ P ◁ (β_ Q R).hom ▷ S ⊗≫ (β_ P R).hom ▷ (Q ⊗ S) ⊗≫ R ◁ (β_ P Q).hom ▷ S ⊗≫
          (eR ▷ (P ⊗ S) ≫ 𝟙_ C ◁ ((β_ P S).hom ≫ eS)) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ P ◁ (β_ Q R).hom ▷ S ⊗≫ (((β_ P (R ⊗ Q)).hom ≫ eR ▷ P) ▷ S) ⊗≫
          ((β_ P S).hom ≫ eS) := by rw [braiding_tensor_right_hom]; monoidal
    _ = 𝟙 _ ⊗≫ P ◁ (β_ Q R).hom ▷ S ⊗≫ ((P ◁ eR ≫ (β_ P (𝟙_ C)).hom) ▷ S) ⊗≫
          ((β_ P S).hom ≫ eS) := by rw [braiding_naturality_right]
    _ = _ := by rw [braiding_tensorUnit_right]; monoidal

variable [LeftRigidCategory C]

/-- A family `i_A : A ⟶ ᘁᘁA` whose transpose is the braided evaluation is natural. -/
theorem pivot_naturality_of_transpose (i : ∀ A : C, A ⟶ (ᘁ(ᘁA) : C))
    (hi : ∀ A : C, (ᘁA) ◁ i A ≫ ε_ (ᘁ(ᘁA)) (ᘁA) = (β_ (ᘁA) A).hom ≫ ε_ (ᘁA) A)
    {A B : C} (f : A ⟶ B) : f ≫ i B = i A ≫ leftAdjointMate (leftAdjointMate f) := by
  apply pairing_hom_ext (inferInstance : ExactPairing (ᘁ(ᘁB)) (ᘁB))
  rw [whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc, hi,
    leftAdjointMate_comp_evaluation, whisker_exchange_assoc, hi,
    BraidedCategory.braiding_naturality_left_assoc, leftAdjointMate_comp_evaluation,
    BraidedCategory.braiding_naturality_right_assoc]

/-- A family `i_A : A ⟶ ᘁᘁA` whose transpose is the braided evaluation satisfies the monoidality
square (4.3). -/
theorem pivot_tensor_of_transpose (i : ∀ A : C, A ⟶ (ᘁ(ᘁA) : C))
    (hi : ∀ A : C, (ᘁA) ◁ i A ≫ ε_ (ᘁ(ᘁA)) (ᘁA) = (β_ (ᘁA) A).hom ≫ ε_ (ᘁA) A) (A B : C) :
    i (A ⊗ B) = (i A ⊗ₘ i B) ≫ (leftDualTensorIso (ᘁB) (ᘁA)).inv ≫
      leftAdjointMate (leftDualTensorIso A B).hom := by
  apply pairing_hom_ext (inferInstance : ExactPairing (ᘁ(ᘁ(A ⊗ B))) (ᘁ(A ⊗ B)))
  have hL := leftDualIso_hom_spec (inferInstance : ExactPairing (ᘁ(A ⊗ B)) (A ⊗ B))
    (ExactPairing.tensor (X₁ := (ᘁB : C)) (Y₁ := B) (X₂ := (ᘁA : C)) (Y₂ := A))
  have hD := leftDualIso_inv_spec
    (inferInstance : ExactPairing (ᘁ((ᘁB : C) ⊗ (ᘁA : C)) : C) ((ᘁB : C) ⊗ (ᘁA : C)))
    (ExactPairing.tensor (X₁ := (ᘁ(ᘁA) : C)) (Y₁ := (ᘁA : C)) (X₂ := (ᘁ(ᘁB) : C))
      (Y₂ := (ᘁB : C)))
  rw [ExactPairing.tensor_evaluation] at hL hD
  simp only [whiskerLeft_comp, Category.assoc]
  rw [hi, leftAdjointMate_comp_evaluation, whisker_exchange_assoc,
    whisker_exchange_assoc]
  erw [hD]
  rw [← hL, ← braiding_naturality_left_assoc, braiding_evaluation_evaluation]
  congr 1
  rw [← hi A, ← hi B, MonoidalCategory.tensorHom_def]
  symm
  calc _ = 𝟙 _ ⊗≫ (ᘁB : C) ◁ ((ᘁA : C) ◁ i A) ▷ B ⊗≫
        (ᘁB : C) ◁ (((ᘁA : C) ⊗ (ᘁ(ᘁA) : C)) ◁ i B ≫
          ε_ (ᘁ(ᘁA) : C) (ᘁA : C) ▷ (ᘁ(ᘁB) : C)) ⊗≫ ε_ (ᘁ(ᘁB) : C) (ᘁB : C) := by
        monoidal
    _ = 𝟙 _ ⊗≫ (ᘁB : C) ◁ ((ᘁA : C) ◁ i A) ▷ B ⊗≫
        (ᘁB : C) ◁ (ε_ (ᘁ(ᘁA) : C) (ᘁA : C) ▷ B ≫ 𝟙_ C ◁ i B) ⊗≫
          ε_ (ᘁ(ᘁB) : C) (ᘁB : C) := by rw [whisker_exchange]
    _ = _ := by monoidal

end Symmetric

/-- EGNO's left categorical trace of `a : V → V**` (their `V*` is Mathlib's right dual `Vᘁ`):
`Tr^L(a) = ev_{V*} ∘ (a ⊗ id_{V*}) ∘ coev_V : 1 → V ⊗ V* → V** ⊗ V* → 1`.
See more: Etingof, Gelaki, Nikshych, Ostrik, Tensor categories, Definition 4.7.1, (4.8). -/
def egnoLeftTrace {C : Type u} [Category.{v} C] [MonoidalCategory C] (V : C) [HasRightDual V]
    [HasRightDual (Vᘁ)] (a : V ⟶ (Vᘁ)ᘁ) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ V (Vᘁ) ≫ a ▷ (Vᘁ) ≫ ε_ (Vᘁ) ((Vᘁ)ᘁ)

/-- Selinger's left loop of `i_A`: `ε_{A*} ∘ (1_{A*} ⊗ i_A) ∘ η_A : I → A* ⊗ A → A* ⊗ A** → I`,
with Selinger's `A*` Mathlib's left dual `ᘁA`; the left-hand side of the spherical axiom (4.6)
at the identity.
See more: Selinger, A survey of graphical languages for monoidal categories, §4.4, unnumbered
(the spherical axiom (4.6)). -/
def selingerLeftLoop {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]
    [PivotalCategory C] (A : C) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ (ᘁA) A ≫ (ᘁA) ◁ (pivot A).hom ≫ ε_ (ᘁ(ᘁA)) (ᘁA)

section Vec

/-- Finite-dimensional rational vector spaces are left rigid: the left dual of `V` is the dual
space, paired with `V` through the symmetric braiding. -/
noncomputable local instance vecLeftRigid : LeftRigidCategory (FGModuleCat.{0} ℚ) :=
  BraidedCategory.leftRigidCategoryOfRightRigidCategory

/-- The canonical isomorphism of a finite-dimensional vector space with its double dual,
`v ↦ (φ ↦ φ v)`, built from `Module.evalEquiv` and read as an isomorphism in
`FGModuleCat ℚ` between `V` and `ᘁ(ᘁV)`.
See more: Etingof, Gelaki, Nikshych, Ostrik, Tensor categories, Example 4.7.10. -/
noncomputable def canonicalDoubleDual (V : FGModuleCat.{0} ℚ) :
    V ≅ (ᘁ(ᘁV) : FGModuleCat.{0} ℚ) :=
  (Module.evalEquiv ℚ V).toFGModuleCatIso

/-- The transpose of the canonical isomorphism `V → V**` is the braided evaluation. -/
theorem canonicalDoubleDual_transpose (X : FGModuleCat.{0} ℚ) :
    (ᘁX) ◁ (canonicalDoubleDual X).hom ≫ ε_ (ᘁ(ᘁX)) (ᘁX) = (β_ (ᘁX) X).hom ≫ ε_ (ᘁX) X := by
  apply FGModuleCat.hom_ext
  apply TensorProduct.ext'
  intro φ x
  rfl

/-- See more: Etingof, Gelaki, Nikshych, Ostrik, Tensor categories, Example 4.7.10. -/
@[instance_reducible]
noncomputable def vecPivotal : PivotalCategory (FGModuleCat.{0} ℚ) where
  pivot := canonicalDoubleDual
  pivot_naturality f := pivot_naturality_of_transpose (fun A => (canonicalDoubleDual A).hom)
    canonicalDoubleDual_transpose f
  pivot_tensor A B := pivot_tensor_of_transpose (fun A => (canonicalDoubleDual A).hom)
    canonicalDoubleDual_transpose A B

attribute [local instance] vecPivotal

/-- In this example the two double duals coincide: Selinger's `A** = ᘁ(ᘁV)` (EGNO's `**V`) and
EGNO's `V** = (Vᘁ)ᘁ` are both the double dual space. -/
theorem leftDual_leftDual_eq_rightDual_rightDual (V : FGModuleCat.{0} ℚ) :
    (ᘁ(ᘁV) : FGModuleCat.{0} ℚ) = (Vᘁ)ᘁ ∧
      (ᘁ(ᘁV) : FGModuleCat.{0} ℚ) = FGModuleCat.of ℚ (Module.Dual ℚ (Module.Dual ℚ V)) :=
  ⟨rfl, rfl⟩

/-- The pivot of the canonical structure sends `v` to evaluation at `v`: `i_V(v)(φ) = φ(v)`. -/
theorem vecPivotal_pivot_apply (V : FGModuleCat.{0} ℚ) (v : V) (φ : Module.Dual ℚ V) :
    (show Module.Dual ℚ (Module.Dual ℚ V) from (pivot V).hom.hom.hom v) φ = φ v :=
  rfl

/-- Selinger's left loop of the canonical pivot at `V` is `dim V`. -/
theorem selingerLeftLoop_vec (X : FGModuleCat.{0} ℚ) :
    selingerLeftLoop X = (Module.finrank ℚ X : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) := by
  apply FGModuleCat.hom_ext
  apply LinearMap.ext_ring
  show contractLeft ℚ (Module.Dual ℚ X)
      (TensorProduct.comm ℚ (Module.Dual ℚ X) (Module.Dual ℚ (Module.Dual ℚ X))
        (((Module.evalEquiv ℚ X).toLinearMap.lTensor (Module.Dual ℚ X))
          ((TensorProduct.comm ℚ (Module.Dual ℚ X) X).symm (coevaluation ℚ X 1)))) =
    (Module.finrank ℚ X : ℚ) • (1 : ℚ)
  rw [coevaluation_apply_one]
  simp only [map_sum, TensorProduct.comm_symm_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
    TensorProduct.comm_tmul, contractLeft_apply, Module.evalEquiv_apply, Module.Dual.eval_apply,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul]
  rw [← Module.finrank_eq_card_basis (Module.Basis.ofVectorSpace ℚ X)]

/-- EGNO's left trace of the canonical pivot at `V`, read with EGNO's duals, is `dim V`. -/
theorem egnoLeftTrace_vec (X : FGModuleCat.{0} ℚ) :
    egnoLeftTrace X (pivot X).hom = (Module.finrank ℚ X : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) := by
  apply FGModuleCat.hom_ext
  apply LinearMap.ext_ring
  show contractLeft ℚ (Module.Dual ℚ X)
      (((Module.evalEquiv ℚ X).toLinearMap.rTensor (Module.Dual ℚ X)) (coevaluation ℚ X 1)) =
    (Module.finrank ℚ X : ℚ) • (1 : ℚ)
  rw [coevaluation_apply_one]
  simp only [map_sum, LinearMap.rTensor_tmul, LinearEquiv.coe_coe, contractLeft_apply,
    Module.evalEquiv_apply, Module.Dual.eval_apply, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_eq_same, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, smul_eq_mul]
  rw [← Module.finrank_eq_card_basis (Module.Basis.ofVectorSpace ℚ X)]

/-- The plane `ℚ²`. -/
noncomputable abbrev plane : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ (Fin 2 → ℚ)

/-- The plane has dimension `2`. -/
theorem finrank_plane : (Module.finrank ℚ plane : ℚ) = 2 := by
  exact_mod_cast Module.finrank_fin_fun ℚ

/-- The sign at `ℚ²`: Selinger's left loop of the canonical pivot is `+2`, the dimension. -/
theorem selingerLeftLoop_plane :
    selingerLeftLoop plane = (2 : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) := by
  rw [selingerLeftLoop_vec, finrank_plane]

/-- The sign at `ℚ²`, in EGNO's form: `dim_a(ℚ²) = Tr^L(a_{ℚ²}) = +2` for the canonical pivotal
structure, read with EGNO's duals (`(ℚ²)** = ((ℚ²)ᘁ)ᘁ`, here the same object as `ᘁ(ᘁℚ²)`).
The left trace of the pivotal isomorphism at `ℚ²` is `2` times the identity of the unit object,
using the left trace and dimension of Definition 4.7.11.
See more: Etingof, Gelaki, Nikshych, Ostrik, Tensor categories, Definition 4.7.11. -/
theorem egnoLeftTrace_plane :
    egnoLeftTrace plane (pivot plane).hom = (2 : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) := by
  rw [egnoLeftTrace_vec, finrank_plane]

end Vec

/-- The unit condition of the source's definition of a pivotal structure, derived from the
class's naturality and its square (4.3): `pivot (𝟙_ C)` is the canonical isomorphism of `𝟙_ C`
with the left dual of its left dual, the rigid instance pinned at both levels. The canonical
isomorphism is the comparison of two left duals of `ᘁ𝟙`: `𝟙_ C`, paired with `ᘁ𝟙` through the
unit's own pairing and the comparison `ᘁ𝟙 ≅ 𝟙_ C`, and `ᘁ(ᘁ𝟙)` with its rigid pairing.
See more: Selinger, A survey of graphical languages for monoidal categories, §4.2, unnumbered, p. 23.
Catalogue: qt-def-pivotal-structure. -/
theorem pivot_tensorUnit_hom_eq_canonical {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [LeftRigidCategory C] [PivotalCategory C] :
    (pivot (𝟙_ C)).hom =
      (leftDualIso
        (@exactPairingCongrRight C _ _ (𝟙_ C) _ (𝟙_ C) exactPairingUnit
          (leftDualIso (@HasLeftDual.exact C _ _ (𝟙_ C) (LeftRigidCategory.leftDual (𝟙_ C)))
            exactPairingUnit))
        (@HasLeftDual.exact C _ _ _ (LeftRigidCategory.leftDual
          (@HasLeftDual.leftDual C _ _ (𝟙_ C) (LeftRigidCategory.leftDual (𝟙_ C)))))).hom := by
  have key : ∀ {Z : C} (p c : 𝟙_ C ≅ Z) (M : Z ⊗ Z ⟶ Z),
      (λ_ (𝟙_ C)).hom ≫ p.hom = (p.hom ⊗ₘ p.hom) ≫ M →
      (λ_ (𝟙_ C)).hom ≫ c.hom = (c.hom ⊗ₘ c.hom) ≫ M → p.hom = c.hom := by
    intro Z p c M hp hc
    have hq : ∀ q : 𝟙_ C ⟶ 𝟙_ C, (q ⊗ₘ q) ≫ (λ_ _).hom = (λ_ _).hom ≫ q ≫ q := by
      intro q
      rw [tensorHom_def, Category.assoc, leftUnitor_naturality, ← Category.assoc, unitors_equal,
        rightUnitor_naturality, Category.assoc]
    have hpq : p.hom = (p.hom ≫ c.inv) ≫ c.hom := by simp
    have hp' : (λ_ (𝟙_ C)).hom ≫ (p.hom ≫ c.inv) ≫ c.hom =
        ((p.hom ≫ c.inv) ⊗ₘ (p.hom ≫ c.inv)) ≫ (c.hom ⊗ₘ c.hom) ≫ M := by
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
        tensorHom_comp_tensorHom_assoc]
      exact hp
    rw [← hc, ← Category.assoc (_ ⊗ₘ _), hq, Category.assoc, Category.assoc] at hp'
    have h1 : (λ_ (𝟙_ C)).hom ≫ (p.hom ≫ c.inv) =
        (λ_ (𝟙_ C)).hom ≫ (p.hom ≫ c.inv) ≫ (p.hom ≫ c.inv) :=
      (cancel_mono c.hom).1 (by simpa only [Category.assoc] using hp')
    have h2 := (cancel_epi _).1 h1
    have h3 : p.hom ≫ c.inv = 𝟙 _ :=
      (cancel_epi (p.hom ≫ c.inv)).1 (by rw [Category.comp_id]; exact h2.symm)
    rw [hpq, h3, Category.id_comp]
  have aux : ∀ {D E : C} (w : D ⟶ 𝟙_ C) (c : 𝟙_ C ⟶ E) (e : D ⊗ E ⟶ 𝟙_ C)
      (ε₁ : D ⊗ 𝟙_ C ⟶ 𝟙_ C) (ε₀ : 𝟙_ C ⊗ D ⟶ 𝟙_ C) (ε₂ : (𝟙_ C ⊗ 𝟙_ C) ⊗ (D ⊗ D) ⟶ 𝟙_ C)
      (σ : D ⟶ D ⊗ D),
      w ▷ 𝟙_ C ≫ (ρ_ _).hom = ε₁ → 𝟙_ C ◁ w ≫ (ρ_ _).hom = ε₀ → D ◁ c ≫ e = ε₁ →
      ε₂ = 𝟙 _ ⊗≫ 𝟙_ C ◁ (ε₀ ▷ D) ⊗≫ ε₀ →
      (𝟙_ C ⊗ 𝟙_ C) ◁ σ ≫ ε₂ = (λ_ _).hom ▷ D ≫ ε₀ →
      D ◁ (λ_ _).hom ≫ ε₁ =
        σ ▷ (𝟙_ C ⊗ 𝟙_ C) ≫ (D ⊗ D) ◁ (c ⊗ₘ c) ≫ (𝟙 _ ⊗≫ D ◁ (e ▷ E) ⊗≫ e) := by
    intro D E w c e ε₁ ε₀ ε₂ σ h1 h0 hc hT hσ
    subst h1 h0 hT
    have hcc : (D ⊗ D) ◁ (c ⊗ₘ c) ≫ (𝟙 _ ⊗≫ D ◁ (e ▷ E) ⊗≫ e) =
        𝟙 _ ⊗≫ D ◁ ((D ◁ c ≫ e) ▷ 𝟙_ C) ⊗≫ (D ◁ c ≫ e) := by
      calc _ = 𝟙 _ ⊗≫ D ◁ ((D ◁ c) ▷ 𝟙_ C ≫ ((D ⊗ E) ◁ c ≫ e ▷ E)) ⊗≫ e := by
              rw [tensorHom_def]; monoidal
        _ = 𝟙 _ ⊗≫ D ◁ ((D ◁ c) ▷ 𝟙_ C ≫ (e ▷ 𝟙_ C ≫ 𝟙_ C ◁ c)) ⊗≫ e := by
              rw [whisker_exchange]
        _ = _ := by monoidal
    rw [hcc, hc]
    symm
    calc _ = 𝟙 (D ⊗ (𝟙_ C ⊗ 𝟙_ C)) ⊗≫ (𝟙_ C ⊗ 𝟙_ C) ◁ (σ ≫ D ◁ w ≫ w ▷ 𝟙_ C) ⊗≫
          𝟙 (𝟙_ C) := by monoidal
      _ = 𝟙 (D ⊗ (𝟙_ C ⊗ 𝟙_ C)) ⊗≫ (𝟙_ C ⊗ 𝟙_ C) ◁ (σ ≫ w ▷ D ≫ 𝟙_ C ◁ w) ⊗≫
          𝟙 (𝟙_ C) := by rw [whisker_exchange]
      _ = 𝟙 (D ⊗ (𝟙_ C ⊗ 𝟙_ C)) ⊗≫ ((𝟙_ C ⊗ 𝟙_ C) ◁ σ ≫
          (𝟙 _ ⊗≫ 𝟙_ C ◁ ((𝟙_ C ◁ w ≫ (ρ_ _).hom) ▷ D) ⊗≫ (𝟙_ C ◁ w ≫ (ρ_ _).hom))) := by
            monoidal
      _ = 𝟙 (D ⊗ (𝟙_ C ⊗ 𝟙_ C)) ⊗≫ ((λ_ _).hom ▷ D ≫ 𝟙_ C ◁ w ≫ (ρ_ _).hom) := by rw [hσ]
      _ = _ := by monoidal
  have hn := pivot_naturality (C := C) (λ_ (𝟙_ C)).hom
  rw [pivot_tensor, Category.assoc] at hn
  refine key (pivot (𝟙_ C)) _ _ hn ?_
  apply pairing_hom_ext (@HasLeftDual.exact C _ _ _ (LeftRigidCategory.leftDual
    (@HasLeftDual.leftDual C _ _ (𝟙_ C) (LeftRigidCategory.leftDual (𝟙_ C)))))
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [leftDualIso_hom_spec, leftAdjointMate_comp_evaluation, whisker_exchange_assoc,
    leftAdjointMate_comp_evaluation]
  simp only [whisker_exchange_assoc]
  rw [leftDualTensorIso, leftDualTensorIso, leftDualIso_inv_spec, ExactPairing.tensor_evaluation,
    ← comp_whiskerRight_assoc]
  let P := @HasLeftDual.exact C _ _ (𝟙_ C) (LeftRigidCategory.leftDual (𝟙_ C))
  refine aux _ _ _ _ _
    (@ExactPairing.evaluation C _ _ _ _ (@ExactPairing.tensor C _ _ _ _ _ _ P P))
    _ rfl (leftDualIso_hom_spec _ _) (leftDualIso_hom_spec _ _)
    (by rw [ExactPairing.tensor_evaluation]; monoidal) ?_
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, leftDualIso_hom_spec]
  exact @leftAdjointMate_comp_evaluation C _ _ (𝟙_ C ⊗ 𝟙_ C) (𝟙_ C) _
    (LeftRigidCategory.leftDual _) (λ_ _).hom

end PivotalAgreement

end CategoryTheory
