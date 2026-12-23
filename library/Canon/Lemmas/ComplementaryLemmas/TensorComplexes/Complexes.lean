import Canon.Lemmas.ComplementaryLemmas.TensorComplexes.GradedBraiding
import Mathlib.Algebra.Homology.Monoidal

/-!
# Cochain complexes form a symmetric monoidal category

With the sign rule of Koszul the tensor product of cochain complexes in a symmetric monoidal
category with additive tensor product is symmetric.
-/

open CategoryTheory Limits MonoidalCategory HomologicalComplex

noncomputable section

namespace ComplementaryLemmas.TensorComplexes

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]

/-- The differential of the tensor product of two complexes on the summand `K^p ⊗ L^q`. -/
@[reassoc]
lemma ι_tensorObj_d (K L : CochainComplex C ℤ) [HasTensor K L] (p q n : ℤ) (h : p + q = n) :
    ιTensorObj K L p q n h ≫ (HomologicalComplex.tensorObj K L).d n (n + 1) =
      (K.d p (p + 1) ▷ L.X q) ≫ ιTensorObj K L (p + 1) q (n + 1) (by omega) +
        p.negOnePow • ((K.X p ◁ L.d q (q + 1)) ≫
          ιTensorObj K L p (q + 1) (n + 1) (by omega)) := by
  have hp : (ComplexShape.up ℤ).Rel p (p + 1) := rfl
  have hq : (ComplexShape.up ℤ).Rel q (q + 1) := rfl
  rw [mapBifunctor.d_eq, Preadditive.comp_add, mapBifunctor.ι_D₁,
    mapBifunctor.ι_D₂, mapBifunctor.d₁_eq _ _ _ _ hp q _ (by simp; omega),
    mapBifunctor.d₂_eq _ _ _ _ p hq _ (by simp; omega),
    show ComplexShape.ε₁ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (p, q) =
      1 from rfl, one_smul]
  rfl

section Braided

variable [BraidedCategory C] [∀ X Y : GradedObject ℤ C, GradedObject.HasTensor X Y]

/-- The Koszul braiding of two complexes in one degree. -/
def braidingX (K L : CochainComplex C ℤ) (n : ℤ) :
    (HomologicalComplex.tensorObj K L).X n ≅ (HomologicalComplex.tensorObj L K).X n :=
  (GradedObject.eval n).mapIso (gradedBraiding K.X L.X)

/-- The Koszul braiding of two complexes on the summand `K^p ⊗ L^q`. -/
@[reassoc]
lemma ι_braidingX_hom (K L : CochainComplex C ℤ) (p q n : ℤ) (h : p + q = n) :
    ιTensorObj K L p q n h ≫ (braidingX K L n).hom =
      (p * q).negOnePow •
        ((β_ (K.X p) (L.X q)).hom ≫ ιTensorObj L K q p n (by rw [add_comm]; exact h)) :=
  ι_gradedBraiding_hom K.X L.X p q n h

/-- The Koszul braiding of two complexes. -/
def complexBraiding (K L : CochainComplex C ℤ) :
    HomologicalComplex.tensorObj K L ≅ HomologicalComplex.tensorObj L K :=
  Hom.isoOfComponents (braidingX K L) (by
    rintro n _ rfl
    apply mapBifunctor.hom_ext
    intro p q h
    rw [ι_braidingX_hom_assoc K L p q n h, ι_tensorObj_d_assoc K L p q n h]
    simp only [Linear.units_smul_comp, Category.assoc, Preadditive.add_comp, ι_braidingX_hom,
      ι_tensorObj_d, Preadditive.comp_add, Linear.comp_units_smul, smul_add, smul_smul]
    refine (add_comm _ _).trans (congrArg₂ _ ?_ ?_)
    · rw [BraidedCategory.braiding_naturality_left_assoc, add_mul, one_mul, Int.negOnePow_add]
    · rw [BraidedCategory.braiding_naturality_right_assoc, mul_add, mul_one, Int.negOnePow_add,
        mul_left_comm, Int.units_mul_self, mul_one])

variable [HasZeroObject C]
  [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
  [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
  [∀ X Y Z T : GradedObject ℤ C, GradedObject.HasTensor₄ObjExt X Y Z T]
  [∀ X : C, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X)]
  [∀ X : C, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X)]

/-- Cochain complexes with the Koszul sign rule form a braided monoidal category. -/
@[implicit_reducible]
def complexBraided : BraidedCategory (CochainComplex C ℤ) where
  braiding := complexBraiding
  braiding_naturality_right K _ _ f := HomologicalComplex.hom_ext _ _ fun n =>
    congrFun (gradedBraiding_naturality_right K.X f.f) n
  braiding_naturality_left f M := HomologicalComplex.hom_ext _ _ fun n =>
    congrFun (gradedBraiding_naturality_left f.f M.X) n
  hexagon_forward K L M := HomologicalComplex.hom_ext _ _ fun n =>
    congrFun (gradedBraiding_hexagon_forward K.X L.X M.X) n
  hexagon_reverse K L M := HomologicalComplex.hom_ext _ _ fun n =>
    congrFun (gradedBraiding_hexagon_reverse K.X L.X M.X) n

end Braided

/-- Cochain complexes with the Koszul sign rule form a symmetric monoidal category. -/
@[implicit_reducible]
def complexSymmetric [SymmetricCategory C] [HasZeroObject C]
    [∀ X Y : GradedObject ℤ C, GradedObject.HasTensor X Y]
    [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensor₁₂Tensor X Y Z]
    [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensorTensor₂₃ X Y Z]
    [∀ X Y Z T : GradedObject ℤ C, GradedObject.HasTensor₄ObjExt X Y Z T]
    [∀ X : C, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X)]
    [∀ X : C, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X)] :
    SymmetricCategory (CochainComplex C ℤ) where
  toBraidedCategory := complexBraided
  symmetry K L := HomologicalComplex.hom_ext _ _ fun n =>
    congrFun (gradedBraiding_symmetry K.X L.X) n

end ComplementaryLemmas.TensorComplexes
