/-
Tests for sifted infinity-categories.
-/
import Canon.InfinityCat.Cofinal.Sanity
import Canon.InfinityCat.SiftedCategory
import Canon.Lemmas.FoundationalLemmas.Sifted.HomotopyCategory
import Canon.Lemmas.FoundationalLemmas.Sifted.TerminalObject
import Canon.Lemmas.FoundationalLemmas.SiftedCategory.NotSifted
import Canon.Lemmas.FoundationalLemmas.SiftedCategory.SimplexCategoryOp
import Canon.Lemmas.InfinityCat.NerveQCat
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Tests for `InfinityCat.IsSiftedCategory`

The nerve of a category `C` is an ∞-category, written `nerveQCat C` here.

* The notion is `InfinityCat.IsSifted` for the underlying simplicial set
  (`isSiftedCategory_iff_isSifted`).
* Examples: the nerve of the natural numbers, of every nonempty join-semilattice and of every
  nonempty category with binary coproducts is sifted; the nerve of the category of free
  `ℕ`-sets is sifted although this category is not filtered.
* The nerve of the opposite of the simplex category is sifted: geometric realisations are sifted
  colimits.
* Non-examples: the empty ∞-category is not sifted, although its diagonal functor is final;
  the nerve of a disjoint union of two nonempty preorders is not sifted; the nerve of the
  preorder with a least element and two incomparable elements above it is not sifted, although
  its map to the point is final.
* Properties: a sifted ∞-category has an object and exactly one connected component; a preorder
  whose nerve is sifted is directed; a small category whose nerve is sifted is a sifted
  category in the sense of Mathlib.
* Binary coproducts are not necessary: the nerve of a category with a terminal object is sifted,
  and there is such a poset with two elements without a least upper bound.
* Siftedness is not a property of the homotopy category: a sifted ∞-groupoid is contractible,
  and `K(ℤ/2, 2)`, whose homotopy category is the point, is not sifted. Nor is the converse of
  the comparison with ordinary category theory true: some sifted category has a non-sifted nerve.
-/

namespace InfinityCat.SiftedCategorySanity

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory CofinalSanity

universe v u

/-! ### The notion for simplicial sets -/

/-- An ∞-category is sifted exactly when its underlying simplicial set is sifted. -/
theorem isSiftedCategory_iff_isSifted (K : SSet.QCat.{u}) :
    IsSiftedCategory K ↔ IsSifted K.obj :=
  Iff.rfl

/-! ### Examples -/

/-- The nerve of the natural numbers is a sifted ∞-category. -/
theorem isSiftedCategory_nerve_nat : IsSiftedCategory (nerveQCat ℕ) :=
  isSifted_nerve_nat

/-- The nerve of a nonempty join-semilattice is a sifted ∞-category. -/
theorem isSiftedCategory_nerve_of_semilatticeSup (P : Type u) [SemilatticeSup P] [Nonempty P] :
    IsSiftedCategory (nerveQCat P) :=
  isSifted_nerve_of_semilatticeSup P

/-- The nerve of a nonempty category with binary coproducts is a sifted ∞-category. -/
theorem isSiftedCategory_nerve_of_hasBinaryCoproducts (C : Type u) [Category.{v} C] [Nonempty C]
    [Limits.HasBinaryCoproducts C] : IsSiftedCategory (nerveQCat C) :=
  isSifted_nerve_of_hasBinaryCoproducts C

/-- The nerve of the category of free `ℕ`-sets is a sifted ∞-category, although this category
is not filtered. -/
theorem isSiftedCategory_nerve_freeNatSet :
    IsSiftedCategory (nerveQCat FreeNatSet) ∧ ¬ IsFiltered FreeNatSet :=
  isSifted_nerve_freeNatSet

/-- The nerve of a small category with a terminal object is a sifted ∞-category. -/
theorem isSiftedCategory_nerve_of_isTerminal {C : Type u} [SmallCategory C] {T : C}
    (hT : Limits.IsTerminal T) : IsSiftedCategory (nerveQCat C) :=
  FoundationalLemmas.Sifted.isSifted_nerve_of_isTerminal hT

/-- Binary coproducts are not necessary: the nerve of some poset in which two elements have no
least upper bound is a sifted ∞-category. -/
theorem exists_isSiftedCategory_nerve_not_isLUB :
    ∃ (P : Type) (_ : PartialOrder P), IsSiftedCategory (nerveQCat P) ∧
      ∃ a b : P, ∀ c, ¬ IsLUB {a, b} c :=
  FoundationalLemmas.Sifted.exists_isSifted_nerve_not_isLUB

/-- The nerve of the opposite of the simplex category, the shape of geometric realisations, is a
sifted ∞-category. -/
theorem isSiftedCategory_nerve_simplexCategory_op :
    IsSiftedCategory (nerveQCat SimplexCategoryᵒᵖ) :=
  FoundationalLemmas.SiftedCategory.isSifted_nerve_simplexCategory_op

/-! ### Non-examples -/

/-- The empty ∞-category is not sifted, because it has no object, although its diagonal
functor is final: it is an isomorphism of empty simplicial sets. -/
theorem not_isSiftedCategory_nerve_pempty :
    IsCofinal (lift (𝟙 (nerve (Discrete PEmpty.{u + 1}))) (𝟙 (nerve (Discrete PEmpty.{u + 1})))) ∧
      ¬ IsSiftedCategory (nerveQCat (Discrete PEmpty.{u + 1})) := by
  have hiso : IsIso (lift (𝟙 (nerve (Discrete PEmpty.{u + 1})))
      (𝟙 (nerve (Discrete PEmpty.{u + 1})))) :=
    ⟨⟨fst _ _, lift_fst _ _, NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x =>
      (((ConcreteCategory.hom ((fst (nerve (Discrete PEmpty.{u + 1}))
        (nerve (Discrete PEmpty.{u + 1}))).app n)) x).obj 0).as.elim)⟩⟩
  exact ⟨isCofinal_of_isIso _, fun h => h.1.elim fun x => (nerveEquiv x).as.elim⟩

/-- The nerve of a disjoint union of two nonempty preorders is not a sifted ∞-category. -/
theorem not_isSiftedCategory_nerve_sum {α β : Type u} [Preorder α] [Preorder β] [Nonempty α]
    [Nonempty β] : ¬ IsSiftedCategory (nerveQCat (α ⊕ β)) :=
  not_isSifted_nerve_sum

/-- It does not suffice that the functor to the point be final: the nerve of the preorder with
a least element and two incomparable elements above it has a final map to the point, but it is
not a sifted ∞-category. -/
theorem not_isSiftedCategory_nerve_withBot_sum
    (p : nerve (WithBot (PUnit.{u + 1} ⊕ PUnit.{u + 1})) ⟶ Δ[0]) :
    IsCofinal p ∧ ¬ IsSiftedCategory (nerveQCat (WithBot (PUnit.{u + 1} ⊕ PUnit.{u + 1}))) :=
  not_isSifted_nerve_withBot_sum p

/-- The simplicial set of two-cocycles, a model of `K(ℤ/2, 2)`, is an ∞-category with one object
and one edge, so its homotopy category is a point; but it is not sifted. -/
theorem not_isSiftedCategory_twoCocycles (h : Quasicategory (HigherCat.twoCocycles : SSet.{0})) :
    ¬ IsSiftedCategory ⟨HigherCat.twoCocycles, h⟩ :=
  FoundationalLemmas.Sifted.not_isSifted_twoCocycles

/-- The notion is stronger than siftedness of ordinary category theory: the one-object category of
the monoid `{1, x, y}` with `a b = b` for `a, b` in `{x, y}` is a sifted category, and its nerve is
not a sifted ∞-category. -/
theorem not_isSiftedCategory_nerve_rightZeroBand :
    CategoryTheory.IsSifted (SingleObj FoundationalLemmas.SiftedCategory.RightZeroBand) ∧
      ¬ IsSiftedCategory
        (nerveQCat (SingleObj FoundationalLemmas.SiftedCategory.RightZeroBand)) :=
  ⟨FoundationalLemmas.SiftedCategory.isSifted_rightZeroBand,
    FoundationalLemmas.SiftedCategory.not_isSifted_nerve_rightZeroBand⟩

/-! ### Properties -/

/-- A sifted ∞-groupoid is contractible: its identity is homotopic to each constant map. -/
theorem nonempty_homotopy_const_id_of_isSiftedCategory {K : SSet.QCat.{u}} [KanComplex K.obj]
    (hK : IsSiftedCategory K) (v : K.obj _⦋0⦌) :
    Nonempty (SSet.Homotopy (const v : K.obj ⟶ K.obj) (𝟙 K.obj)) :=
  FoundationalLemmas.Sifted.nonempty_homotopy_const_id_of_isSifted hK v

/-- A sifted ∞-category has an object. -/
theorem nonempty_of_isSiftedCategory {K : SSet.QCat.{u}} (hK : IsSiftedCategory K) :
    Nonempty (K.obj _⦋0⦌) :=
  hK.1

/-- A sifted ∞-category has exactly one connected component. -/
theorem isConnected_of_isSiftedCategory {K : SSet.QCat.{u}} (hK : IsSiftedCategory K) :
    K.obj.IsConnected :=
  isConnected_of_isSifted hK

/-- A preorder whose nerve is a sifted ∞-category is directed. -/
theorem exists_upper_bound_of_isSiftedCategory_nerve {P : Type u} [Preorder P]
    (hP : IsSiftedCategory (nerveQCat P)) (x y : P) : ∃ z, x ≤ z ∧ y ≤ z :=
  exists_upper_bound_of_isSifted_nerve hP x y

/-- The nerve of a linear order is a sifted ∞-category exactly when the order is nonempty. -/
theorem isSiftedCategory_nerve_iff_nonempty_of_linearOrder (P : Type u) [LinearOrder P] :
    IsSiftedCategory (nerveQCat P) ↔ Nonempty P :=
  isSifted_nerve_iff_nonempty_of_linearOrder P

/-- A small category whose nerve is a sifted ∞-category is a sifted category in the sense of
ordinary category theory. -/
theorem isSifted_of_isSiftedCategory_nerve {C : Type u} [Category.{u} C]
    (h : IsSiftedCategory (nerveQCat C)) : CategoryTheory.IsSifted C :=
  isSifted_of_isSifted_nerve h

end InfinityCat.SiftedCategorySanity
