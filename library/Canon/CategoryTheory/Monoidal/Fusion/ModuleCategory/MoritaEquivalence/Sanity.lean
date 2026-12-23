/-
Tests for categorical Morita equivalence.
-/
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.MoritaEquivalence
import Canon.Lemmas.TensorCat.SmallModuleCategory
import Canon.TensorCat.Morita.Sanity

/-!
# Tests for categorical Morita equivalence

* Link: the relation is `TensorCat.IsMoritaEquivalent`, the same condition under the name
  that the results on fusion categories use.
* Examples. A fusion category is Morita equivalent to itself through its regular module
  category. For a finite group `G`, the representations of `G` and the `G`-graded vector
  spaces are Morita equivalent, in both orders, through the module category of vector
  spaces. For the symmetric group on three letters these two categories are not tensor
  equivalent, and for the group with two elements in characteristic two the first of them is
  not a fusion category.
* Failures. The Fibonacci category is not Morita equivalent to the vector spaces, nor to any
  pointed fusion category; a braided fusion category with the Ising fusion rules is not
  Morita equivalent to a pointed fusion category; a category whose objects are all zero is
  not Morita equivalent to the vector spaces.
* Properties. Both categories are tensor categories; the relation depends on each of them
  only up to tensor equivalence, and it holds between tensor equivalent fusion categories;
  the module category may lie in any universe when the first category is a fusion category;
  a braided fusion category that is Morita equivalent to a pointed fusion category is
  integral.
-/

namespace CategoryTheory

namespace MoritaEquivalenceSanity

open MonoidalCategory TensorCat FSymbol FSymbol.Fibonacci

universe w v u v₁ u₁ v₂ u₂ v₃ u₃

section General

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

variable (k C D) in
/-- Link. Categorical Morita equivalence is the relation `TensorCat.IsMoritaEquivalent`. -/
theorem categoricalMoritaEquivalent_iff_isMoritaEquivalent :
    CategoricalMoritaEquivalent k C D ↔ IsMoritaEquivalent k C D :=
  Iff.rfl

/-- Property. Categorically Morita equivalent categories are tensor categories. -/
theorem CategoricalMoritaEquivalent.isTensor (h : CategoricalMoritaEquivalent k C D) :
    IsTensor k C ∧ IsTensor k D :=
  ⟨h.1.1, h.2.1⟩

/-- Property. The relation depends on the second category only up to tensor equivalence. -/
theorem CategoricalMoritaEquivalent.of_isTensorEquivalent {D' : Type u₃} [Category.{v₃} D']
    [Preadditive D'] [Linear k D'] [MonoidalCategory D']
    (h : CategoricalMoritaEquivalent k C D) (h' : IsTensorEquivalent k D' D) :
    CategoricalMoritaEquivalent k C D' :=
  IsMoritaEquivalent.of_isTensorEquivalent h h'

/-- Property. The relation depends on the first category only up to tensor equivalence. -/
theorem CategoricalMoritaEquivalent.of_isTensorEquivalent_left {C' : Type u₁}
    [Category.{v₁} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
    (h : CategoricalMoritaEquivalent k C D) (h' : IsTensorEquivalent k C' C) :
    CategoricalMoritaEquivalent k C' D :=
  IsMoritaEquivalent.of_isTensorEquivalent_left h h'

/-- Property. Tensor equivalent fusion categories are categorically Morita equivalent. -/
theorem categoricalMoritaEquivalent_of_isTensorEquivalent [IsFusion k C]
    (h : IsTensorEquivalent k D C) : CategoricalMoritaEquivalent k C D :=
  IsTensorEquivalent.isMoritaEquivalent h

end General

section Examples

/-- Example. A fusion category is categorically Morita equivalent to itself: its regular
module category is exact, with dual category the category itself with the opposite tensor
product. -/
theorem categoricalMoritaEquivalent_self (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C] :
    CategoricalMoritaEquivalent k C C :=
  isMoritaEquivalent_self k C

/-- Property. The module category may lie in any universe when the first category is a
fusion category: a semisimple finite exact module category `M` over `C` whose dual category
is tensor equivalent to `D` with the opposite tensor product makes `C` and `D` categorically
Morita equivalent. -/
theorem categoricalMoritaEquivalent_of_isExactModuleCategory {k : Type w} [Field k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [IsFusion k C] {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] (hD : IsTensor k D) (M : Type u₃) [Category.{v} M] [Preadditive M]
    [Linear k M] [MonoidalLeftAction C M] [IsExactModuleCategory k C M] (hss : IsSemisimple M)
    (hfin : IsFiniteAbelian k M) (h : IsTensorEquivalent k D (ModuleEnd k C M)ᴹᵒᵖ) :
    CategoricalMoritaEquivalent k C D := by
  obtain ⟨M₀, _, _, _, _, _, hM₀⟩ :=
    exists_small_isExactModuleCategory k (IsTensorEquivalent.refl (k := k) (C := C)) M hss hfin
  exact ⟨⟨inferInstance, inferInstance⟩, hD, M₀, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, h.trans hM₀⟩

/-- Example. For a finite group `G`, the finite-dimensional representations of `G` are
categorically Morita equivalent to the `G`-graded vector spaces: the vector spaces, on which
a representation acts through its underlying space, form an exact module category whose
dual category is `Vec_G` with the opposite tensor product. -/
theorem categoricalMoritaEquivalent_fdRep_vecG (k : Type u) [Field k] (G : Type u) [Group G]
    [Finite G] :
    CategoricalMoritaEquivalent k (FDRep k G)
      (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) :=
  isMoritaEquivalent_fdRep_vecG k G

/-- Example. For a finite group `G`, the `G`-graded vector spaces are categorically Morita
equivalent to the representations of `G`: for this pair the relation holds in both
orders. -/
theorem categoricalMoritaEquivalent_vecG_fdRep (k : Type) [Field k] (G : Type) [Group G]
    [Finite G] :
    CategoricalMoritaEquivalent k (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))
      (FDRep k G) :=
  isMoritaEquivalent_vecG_fdRep k G

/-- Example. The relation holds between tensor categories that are not fusion categories:
over the field with two elements the representations of the group with two elements are
categorically Morita equivalent to the vector spaces graded by this group, and they are not
a fusion category. -/
theorem categoricalMoritaEquivalent_fdRep_vecG_cyclicTwo_not_isFusion :
    CategoricalMoritaEquivalent (ZMod 2) (FDRep (ZMod 2) (Multiplicative (ZMod 2)))
        (VecG (ZMod 2)
          (1 : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) (ZMod 2)ˣ)) ∧
      ¬ IsFusion (ZMod 2) (FDRep (ZMod 2) (Multiplicative (ZMod 2))) :=
  isMoritaEquivalent_fdRep_vecG_cyclicTwo_not_isFusion

/-- Example. The relation is weaker than tensor equivalence: the complex representations of
the symmetric group on three letters are categorically Morita equivalent to the vector
spaces graded by this group, and the two categories are not tensor equivalent, in either
order, since only the second is pointed. -/
theorem categoricalMoritaEquivalent_not_isTensorEquivalent_fdRep_dihedralThree :
    CategoricalMoritaEquivalent ℂ (FDRep ℂ (DihedralGroup 3))
        (VecG ℂ (1 : groupCohomology.mulCocycles₃ (DihedralGroup 3) ℂˣ)) ∧
      ¬ IsTensorEquivalent ℂ (FDRep ℂ (DihedralGroup 3))
        (VecG ℂ (1 : groupCohomology.mulCocycles₃ (DihedralGroup 3) ℂˣ)) ∧
      ¬ IsTensorEquivalent ℂ (VecG ℂ (1 : groupCohomology.mulCocycles₃ (DihedralGroup 3) ℂˣ))
        (FDRep ℂ (DihedralGroup 3)) :=
  isMoritaEquivalent_not_isTensorEquivalent_fdRep_dihedralThree

end Examples

section Failures

/-- Non-example. The modules over the zero ring, a linear monoidal category in which every
object is zero, are not categorically Morita equivalent to the vector spaces. -/
theorem not_categoricalMoritaEquivalent_moduleCat_punit (k : Type u) [Field k] :
    ¬ CategoricalMoritaEquivalent k (ModuleCat.{u} PUnit.{u + 1}) (FGModuleCat.{u} k) :=
  not_isMoritaEquivalent_moduleCat_punit k

/-- Non-example. The complex Fibonacci category, the fusion category with simple objects `𝟙`
and `τ` and `τ ⊗ τ ≅ 𝟙 ⊕ τ`, is not categorically Morita equivalent to the vector
spaces. -/
theorem not_categoricalMoritaEquivalent_fib_fgModuleCat :
    ¬ CategoricalMoritaEquivalent ℂ (Fib complexDatum) (FGModuleCat ℂ) :=
  not_isMoritaEquivalent_fib_fgModuleCat

/-- Non-example. A Fibonacci category over an algebraically closed field is not
categorically Morita equivalent to any pointed fusion category, whatever braiding it is
given. -/
theorem not_categoricalMoritaEquivalent_fib {k : Type v} [Field k] [IsAlgClosed k]
    (d : Datum k) [BraidedCategory (Fib d)] {D : Type u₂} [Category.{v₂} D] [Preadditive D]
    [Linear k D] [MonoidalCategory D] [IsFusion k D] (hD : IsPointed D) :
    ¬ CategoricalMoritaEquivalent k (Fib d) D :=
  not_isMoritaEquivalent_fib d hD

/-- Non-example. The first category is finite: the complex representations of the group of
sequences of signs are a tensor category with infinitely many simple objects, and they are not
categorically Morita equivalent to themselves. -/
theorem not_categoricalMoritaEquivalent_fdRep_signs :
    IsTensor ℂ (FDRep ℂ (ℕ → ℤˣ)) ∧
      ¬ CategoricalMoritaEquivalent ℂ (FDRep ℂ (ℕ → ℤˣ)) (FDRep ℂ (ℕ → ℤˣ)) :=
  not_isMoritaEquivalent_fdRep_signs

end Failures

section Pointed

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [IsFusion k D]

/-- Property. A braided fusion category over an algebraically closed field that is
categorically Morita equivalent to a pointed fusion category is integral: the
Frobenius–Perron dimension of each of its objects is an integer. -/
theorem CategoricalMoritaEquivalent.isIntegral_of_isPointed
    (h : CategoricalMoritaEquivalent k C D) (hD : IsPointed D) : IsIntegral k C :=
  IsMoritaEquivalent.isIntegral_of_isPointed h hD

/-- Non-example. A braided fusion category over an algebraically closed field with the
Ising fusion rules is not categorically Morita equivalent to any pointed fusion category. -/
theorem not_categoricalMoritaEquivalent_of_isIsing (hI : IsIsing C) (hD : IsPointed D) :
    ¬ CategoricalMoritaEquivalent k C D :=
  not_isMoritaEquivalent_of_isIsing hI hD

end Pointed

end MoritaEquivalenceSanity

end CategoryTheory
