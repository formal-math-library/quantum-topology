import Canon.CategoryTheory.Monoidal.Basic
import Canon.CategoryTheory.Monoidal.Graphical.Pivotal
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.CategoryTheory.Simple
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Dimension.Finrank

namespace CategoryTheory.MonoidalCategory

open Opposite

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

variable (C) in
def tensorTupleFunctor : (n : ℕ) → (Fin n → C) ⥤ C
  | 0 => (Functor.const _).obj (𝟙_ C)
  | 1 => Pi.eval (fun _ => C) 0
  | n + 2 => (Pi.eval (fun _ => C) 0).prod'
      (Pi.comap (fun _ => C) Fin.succ ⋙ tensorTupleFunctor (n + 1)) ⋙ tensor C

abbrev tensorList (l : List C) : C := (tensorTupleFunctor C l.length).obj l.get

@[simp] lemma tensorList_nil : tensorList ([] : List C) = 𝟙_ C := rfl
@[simp] lemma tensorList_singleton (X : C) : tensorList [X] = X := rfl
@[simp] lemma tensorList_cons_cons (X Y : C) (l : List C) :
    tensorList (X :: Y :: l) = X ⊗ tensorList (Y :: l) := rfl

def tensorListAppendIso : (l l' : List C) → tensorList (l ++ l') ≅ tensorList l ⊗ tensorList l'
  | [], l' => (λ_ (tensorList l')).symm
  | [a], [] => (ρ_ a).symm
  | [_], _ :: _ => Iso.refl _
  | a :: b :: l, l' => whiskerLeftIso a (tensorListAppendIso (b :: l) l') ≪≫
      (α_ a (tensorList (b :: l)) (tensorList l')).symm

abbrev MultiplicitySpace (l : List C) : Type v := 𝟙_ C ⟶ tensorList l

variable (k : Type w) [Field k] [Preadditive C] [Linear k C]

variable (C) in
def multiplicityFunctor (n : ℕ) : (Fin n → C) ⥤ ModuleCat.{v} k :=
  tensorTupleFunctor C n ⋙ (linearCoyoneda k C).obj (op (𝟙_ C))

noncomputable def fusionMultiplicity (l : List C) : ℕ := Module.finrank k (MultiplicitySpace l)

variable [MonoidalPreadditive C] [MonoidalLinear k C]

def compositionMap (V W : List C) (X : C) [HasLeftDual X] :
    MultiplicitySpace (V ++ [X]) →ₗ[k] MultiplicitySpace ((ᘁX : C) :: W) →ₗ[k]
      MultiplicitySpace (V ++ W) :=
  LinearMap.mk₂ k (fun φ ψ => (λ_ (𝟙_ C)).inv ≫
      ((φ ≫ (tensorListAppendIso V [X]).hom) ⊗ₘ (ψ ≫ (tensorListAppendIso [(ᘁX : C)] W).hom)) ≫
      (α_ (tensorList V) X ((ᘁX : C) ⊗ tensorList W)).hom ≫
      tensorList V ◁ (α_ X (ᘁX : C) (tensorList W)).inv ≫
      tensorList V ◁ (ε_ (ᘁX : C) X ▷ tensorList W) ≫ tensorList V ◁ (λ_ (tensorList W)).hom ≫
      (tensorListAppendIso V W).inv)
    (by intros; simp only [tensorList_singleton, Preadditive.add_comp, List.cons_append,
      List.nil_append, tensorHom_def, whiskerRight_id, Category.assoc, Preadditive.comp_add,
      whiskerLeft_comp, tensor_whiskerLeft, Iso.inv_hom_id_assoc])
    (by intros; simp only [tensorList_singleton, Linear.smul_comp, List.cons_append,
      List.nil_append, tensorHom_def, whiskerRight_id, Category.assoc, Linear.comp_smul,
      whiskerLeft_comp, tensor_whiskerLeft, Iso.inv_hom_id_assoc])
    (by intros; simp only [tensorList_singleton, List.cons_append, List.nil_append,
      Preadditive.add_comp, tensorHom_def, whiskerRight_id, Category.assoc,
      MonoidalPreadditive.whiskerLeft_add, whiskerLeft_comp, tensor_whiskerLeft,
      Iso.inv_hom_id_assoc, Preadditive.comp_add])
    (by intros; simp only [tensorList_singleton, List.cons_append, List.nil_append,
      Linear.smul_comp, tensorHom_def, whiskerRight_id, Category.assoc,
      MonoidalLinear.whiskerLeft_smul, whiskerLeft_comp, tensor_whiskerLeft,
      Iso.inv_hom_id_assoc, Linear.comp_smul])

def rotateMultiplicity (l : List C) (B : C) [HasLeftDual B] [HasLeftDual (ᘁB : C)]
    (p : B ≅ (ᘁ(ᘁB : C) : C)) : MultiplicitySpace (l ++ [B]) →ₗ[k] MultiplicitySpace (B :: l) where
  toFun φ := η_ (ᘁ(ᘁB : C) : C) (ᘁB : C) ≫ (ᘁ(ᘁB : C) : C) ◁ ((λ_ (ᘁB : C)).inv ≫
      (φ ≫ (tensorListAppendIso l [B]).hom) ▷ (ᘁB : C) ≫ (α_ (tensorList l) B (ᘁB : C)).hom ≫
      tensorList l ◁ ε_ (ᘁB : C) B ≫ (ρ_ (tensorList l)).hom) ≫
      p.inv ▷ tensorList l ≫ (tensorListAppendIso [B] l).inv
  map_add' := by
    intros
    simp only [tensorList_singleton, Preadditive.add_comp, MonoidalPreadditive.add_whiskerRight,
      comp_whiskerRight, Category.assoc, Preadditive.comp_add, MonoidalPreadditive.whiskerLeft_add,
      whiskerLeft_comp, whiskerLeft_rightUnitor, List.cons_append, List.nil_append]
  map_smul' := by
    intros
    simp only [tensorList_singleton, Linear.smul_comp, MonoidalLinear.smul_whiskerRight,
      comp_whiskerRight, Category.assoc, Linear.comp_smul, MonoidalLinear.whiskerLeft_smul,
      whiskerLeft_comp, whiskerLeft_rightUnitor, List.cons_append, List.nil_append,
      RingHom.id_apply]

def homPairing {A B : C} [HasLeftDual A] [HasLeftDual B] [HasLeftDual (ᘁA : C)]
    (p : A ≅ (ᘁ(ᘁA : C) : C)) : (A ⟶ B) →ₗ[k] ((ᘁA : C) ⟶ (ᘁB : C)) →ₗ[k] (𝟙_ C ⟶ 𝟙_ C) :=
  LinearMap.mk₂ k (fun φ φ' => η_ (ᘁ(ᘁA : C) : C) (ᘁA : C) ≫ p.inv ▷ (ᘁA : C) ≫ (φ ⊗ₘ φ') ≫
      ε_ (ᘁB : C) B)
    (by intros; simp only [tensorHom_def, MonoidalPreadditive.add_whiskerRight,
      Preadditive.add_comp, Category.assoc, Preadditive.comp_add])
    (by intros; simp only [tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      Category.assoc, Linear.comp_smul])
    (by intros; simp only [tensorHom_def, MonoidalPreadditive.whiskerLeft_add,
      Preadditive.comp_add, Preadditive.add_comp, Category.assoc])
    (by intros; simp only [tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul,
      Linear.smul_comp, Category.assoc])

structure HomDualBases {A B : C} [HasLeftDual A] [HasLeftDual B] [HasLeftDual (ᘁA : C)]
    (p : A ≅ (ᘁ(ᘁA : C) : C)) (ι : Type*) [Fintype ι] [DecidableEq ι] where
  basis : Module.Basis ι k (A ⟶ B)
  dualBasis : Module.Basis ι k ((ᘁA : C) ⟶ (ᘁB : C))
  pairing_eq : ∀ i j, homPairing k p (basis i) (dualBasis j) = if i = j then 𝟙 (𝟙_ C) else 0

noncomputable def HomDualBases.sum {A B : C} [HasLeftDual A] [HasLeftDual B] [HasLeftDual (ᘁA : C)]
    {p : A ≅ (ᘁ(ᘁA : C) : C)} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : HomDualBases k (B := B) p ι)
    {M : Type*} [AddCommMonoid M] [Module k M]
    (D : (A ⟶ B) →ₗ[k] ((ᘁA : C) ⟶ (ᘁB : C)) →ₗ[k] M) : M :=
  ∑ i, D (d.basis i) (d.dualBasis i)

end CategoryTheory.MonoidalCategory
