import Canon.BraidedDualizability.Invertible
import Canon.PrTensor.IndCompletion
import Canon.TensorCat.LinearFunctor
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Presentable.LocallyPresentable

/-!
# Invertible braided tensor categories

The hypothesis of Freed and Teleman on the value of a theory at the bounding circle is that it be
invertible in the Morita 4-category of braided tensor categories in the 2-category of finitely
cocomplete linear categories and right exact functors.  Ind-completion identifies that 2-category,
with its tensor product, with the locally finitely presentable categories and the cocontinuous
functors that preserve compact objects.  So the Morita 4-category consists of those cells of the
presentable Morita 4-category of the library whose categories are compactly generated and whose
structure functors preserve compact objects, and invertibility is read on these cells.

## Main definitions

* `HigherFusion.IsInvertibleBraidedCategory k B`: the braided tensor category `B` is invertible in
  the Morita 4-category of finitely cocomplete braided tensor categories.
* `HigherFusion.IsInvertibleBraidedCategory.IsObj`, `IsOne`, `IsTwo`: the objects, 1-morphisms and
  2-morphisms of the presentable Morita 4-category that come from finitely cocomplete categories.
* `HigherFusion.IsInvertibleBraidedCategory.AreEquivalentOne`: equivalence of two 1-morphisms by
  such 2-morphisms.
* `HigherFusion.IsInvertibleBraidedCategory.HasInverse`: invertibility of an object by such cells.
-/

universe u

open CategoryTheory MonoidalCategory PrTensor BraidedDualizability

open scoped MonoidalLeftAction MonoidalRightAction

attribute [local instance] Cardinal.fact_isRegular_aleph0

namespace HigherFusion.IsInvertibleBraidedCategory

variable {k : Type u} [Field k]

/-- A tensor category in the presentable setting is the ind-completion of one in finitely
cocomplete categories when its category is locally finitely presentable, its unit object is
compact and the tensor product of two compact objects is compact. -/
def IsTensor (C : TensCat k) : Prop :=
  IsLocallyFinitelyPresentable.{u} C.carrier ∧
    IsFinitelyPresentable.{u} (𝟙_ C.carrier) ∧
      ∀ x y : C.carrier, IsFinitelyPresentable.{u} x → IsFinitelyPresentable.{u} y →
        IsFinitelyPresentable.{u} (x ⊗ y)

/-- An object of the presentable Morita 4-category comes from a braided tensor category in
finitely cocomplete categories when its tensor category does. -/
def IsObj (X : BrTensCat k) : Prop :=
  IsTensor X.toTensCat

/-- A 1-morphism comes from finitely cocomplete categories when its tensor category does and its
central functor carries each pair of compact objects to a compact object. -/
def IsOne {X Y : BrTensCat k} (C : CentralAlg X Y) : Prop :=
  IsTensor C.toTensCat ∧
    ∀ (x : X.carrier) (y : Y.carrier), IsFinitelyPresentable.{u} x →
      IsFinitelyPresentable.{u} y → IsFinitelyPresentable.{u} (C.functor.obj (x, y)).1

/-- A 2-morphism comes from finitely cocomplete categories when its category is locally finitely
presentable and both actions carry compact objects to compact objects. -/
def IsTwo {X Y : BrTensCat k} {C D : CentralAlg X Y} (M : CenteredBimod C D) : Prop :=
  IsLocallyFinitelyPresentable.{u} M.carrier ∧
    (∀ (c : C.carrier) (m : M.carrier), IsFinitelyPresentable.{u} c →
      IsFinitelyPresentable.{u} m → IsFinitelyPresentable.{u} (c ⊙ₗ m)) ∧
      ∀ (m : M.carrier) (d : D.carrier), IsFinitelyPresentable.{u} m →
        IsFinitelyPresentable.{u} d → IsFinitelyPresentable.{u} (m ⊙ᵣ d)

/-- The 1-morphisms `C` and `D` are equivalent in the Morita 4-category of finitely cocomplete
braided tensor categories: 2-morphisms `M` and `N` that come from finitely cocomplete categories
have composites, also of that kind, that are equivalent to the identity 2-morphisms. An
equivalence of categories preserves compact objects, so nothing is asked of the 3-morphisms. -/
def AreEquivalentOne {X Y : BrTensCat k} (C D : CentralAlg X Y) : Prop :=
  ∃ (M : CenteredBimod C D) (N : CenteredBimod D C) (P : CenteredBimod C C)
    (Q : CenteredBimod D D),
    (IsTwo M ∧ IsTwo N ∧ IsTwo P ∧ IsTwo Q) ∧
      Nonempty (CenteredBimod.Composite M N P) ∧
        Nonempty (Bicategory.Equivalence P (CenteredBimod.regular C)) ∧
          Nonempty (CenteredBimod.Composite N M Q) ∧
            Nonempty (Bicategory.Equivalence Q (CenteredBimod.regular D))

/-- The object `X` is invertible in the Morita 4-category of finitely cocomplete braided tensor
categories: an object `Y` and a Deligne–Kelly product `P` of `X` and `Y`, both coming from
finitely cocomplete categories, are such that there are 1-morphisms of that kind from `P` to the
vector spaces and back with composites equivalent to the identity 1-morphisms. -/
def HasInverse (X : BrTensCat k) : Prop :=
  ∃ Y P : BrTensCat k, (IsObj Y ∧ IsObj P) ∧ Nonempty (BrTensCat.Product X Y P) ∧
    ∃ (C : CentralAlg P (BrTensCat.vect k)) (D : CentralAlg (BrTensCat.vect k) P)
      (E : CentralAlg P P) (F : CentralAlg (BrTensCat.vect k) (BrTensCat.vect k)),
      (IsOne C ∧ IsOne D ∧ IsOne E ∧ IsOne F) ∧
        Nonempty (CentralAlg.Composite C D E) ∧ AreEquivalentOne E (CentralAlg.regular P) ∧
          Nonempty (CentralAlg.Composite D C F) ∧
            AreEquivalentOne F (CentralAlg.regular (BrTensCat.vect k))

end HigherFusion.IsInvertibleBraidedCategory

namespace HigherFusion

/-- The braided `k`-linear monoidal category `B` is **invertible in the Morita 4-category of
braided tensor categories** in finitely cocomplete `k`-linear categories and right exact functors.
By `HigherFusion.isInvertibleBraidedCategory_iff_algTwoCatC` this is invertibility in `Alg₂(Cat_k)`
itself, with its cells built directly from finitely cocomplete categories and right exact functors:
`B` is an object of that 4-category and some object is inverse to it. The definition reads the same
through ind-completion: `B` has finite colimits and a tensor product that is linear and right exact
in each variable, some braided `k`-linear functor exhibits a braided tensor category `X` in the
presentable setting as the ind-completion of `B`, and some `Y` has `X ⊠ Y` equivalent to the vector
spaces, by compactly generated cells that preserve compact objects. The last clause, invertibility
of an ind-completion in the whole presentable Morita 4-category, follows from this and is recorded
for use; it restricts nothing.

See more: freed-teleman-gapped-boundary-3d p.5
See more: bjss-invertible-braided-tensor-categories p.25
See more: freed-teleman-gapped-boundary-3d p.8
Convention: Alg₂ of finitely cocomplete categories is read inside presentable BrTens through ind-completion, as its compactly generated cells preserving compact objects; objects of Cat_ℂ are essentially small, so a category with no such completion there, such as one not essentially small, is not invertible. -/
def IsInvertibleBraidedCategory (k : Type u) [Field k] (B : Type (u + 1)) [Category.{u} B]
    [Preadditive B] [Linear k B] [MonoidalCategory B] [BraidedCategory B] : Prop :=
  Limits.HasFiniteColimits B ∧
    (TensorCat.IsRightExactBilinear k (curriedTensor B) ∧
      ∃ (X : BrTensCat k) (I : B ⥤ X.carrier) (_ : I.Braided) (_ : I.Additive) (_ : I.Linear k),
        IsIndCompletion I ∧ IsInvertibleBraidedCategory.IsObj X ∧
          IsInvertibleBraidedCategory.HasInverse X) ∧
  ∃ (X : BrTensCat k) (I : B ⥤ X.carrier) (_ : I.Braided) (_ : I.Additive) (_ : I.Linear k),
    IsIndCompletion I ∧ IsInvertibleObject (⊤ : SubBrTens k) ⟨X, trivial⟩

end HigherFusion
