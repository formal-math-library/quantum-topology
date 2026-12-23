/-
Tests for presemisimple 2-categories, their components, squared norms and dimensions.
-/
import Canon.CategoryTheory.Bicategory.Linear.Presemisimple
import Canon.CategoryTheory.Bicategory.Linear.PresemisimpleTwoCategory.Sanity
import Canon.CategoryTheory.Linear.FiniteSemisimple.Sanity
import Canon.Lemmas.Bicategory.Presemisimple.DeloopGradedLines
import Canon.Lemmas.Bicategory.Presemisimple.VectPairDeloop
import Canon.Lemmas.Bicategory.Presemisimple.HomDimUniform
import Canon.Lemmas.Bicategory.Presemisimple.LinearisationDim
import Canon.Lemmas.Bicategory.Presemisimple.RepPresemisimple
import Canon.Lemmas.Bicategory.Presemisimple.SumOfSimples
import Canon.Lemmas.Bicategory.Presemisimple.TemperleyLiebDim
import Canon.Lemmas.CategoryTheory.Bicategory.LocallyDiscreteAdditive
import Canon.Lemmas.CategoryTheory.Bicategory.PresemisimpleVect
import Canon.Lemmas.CategoryTheory.Bicategory.SameComponent
import Canon.Lemmas.CategoryTheory.Bicategory.VecCopiesPresemisimple
import Canon.Lemmas.Bicategory.GradedWords.Lines
import Canon.Lemmas.TwoVectorSpace.SimpleObject
import Mathlib.Algebra.Field.ZMod

/-!
# Tests for presemisimple 2-categories

The example throughout is the one-object bicategory `B(Vec_ℚ)` of finite-dimensional rational
vector spaces: it is a finite presemisimple 2-category with one component, its simple
1-morphisms are the lines, of squared norm `1`, and its dimension is `1`.  The general tests say
that lying in the same component is an equivalence relation on the simple objects of a
presemisimple 2-category, that the squared norm does not depend on the adjoints and on the
isomorphism chosen to compute it, and that the two dimensions are the expected finite sums.
A second example, the one-object bicategory of the `ℤ/2`-graded lines over `ℚ`, has a category
of endomorphisms of dimension `2`, and so has dimension `1 / 2`.

Squared norms other than `1` are tested in the one-object bicategory of the Temperley–Lieb
category over `ℚ` with loop value `δ`, whose 1-morphisms are rows of points and whose
2-morphisms are combinations of planar diagrams.  Its strand is a simple 1-morphism, its own
adjoint through the cup and the cap, of squared norm `δ ^ 2`; for `δ = 2` the two classes of
simple 1-morphisms have squared norms `1` and `4`, and the category of 1-morphisms has
dimension `5`.

The values of a fusion category are tested in the one-object bicategory of the representations
of a finite group `G` over an algebraically closed field in which the order of `G` is not zero.
It is a finite presemisimple 2-category; its simple 1-morphisms are the simple representations,
its category of 1-morphisms has dimension the order of `G`, and its dimension is the inverse of
that order.  For the dihedral group of order six over `ℂ` there are three classes of simple
1-morphisms, the plane representation has squared norm `4`, the category of 1-morphisms has
dimension `6` and the 2-category has dimension `1 / 6`.

Direct sums with two summands are tested in the 2-category of 2-vector spaces over `ℚ`, whose
object `2` is a direct sum of two copies of the simple object `1`.

The linearisation over `ℚ` of a category has the objects of the category, its morphisms as
1-morphisms, the rational numbers as 2-morphisms from a 1-morphism to itself and only zero
between two different 1-morphisms.  Three such bicategories, none of them presemisimple, are
used: that of the multiplicative monoid of natural numbers, whose object is not a direct sum of
simple objects; and those of the orbit category of the group with two elements and of the join
of two copies of that group, each with two simple objects that are not equivalent and lie in
one component.

Finiteness is tested by its two failures: infinitely many copies of `B(Vec_ℚ)`, pairwise not
equivalent, have too many simple objects, and the one-object bicategory of the words of
`ℤ`-graded finite sets is presemisimple with too many simple 1-morphisms, one line in each
degree.  The one-object bicategory of pairs of rational vector spaces, whose identity
1-morphism is not simple, has finite semisimple categories of 1-morphisms and is not finite
presemisimple.  Both finiteness clauses are also stated in terms of simple objects of the linear
2-category and of the class `CategoryTheory.IsFiniteSemisimpleCategory`.
-/

namespace CategoryTheory.Bicategory.PresemisimpleSanity

universe w' w v u u₁

open Limits MonoidalCategory ZeroObject

section General

variable {C : Type u} [Bicategory.{w, v} C]

/-! ### Components -/

/-- A simple object lies in its own component. -/
theorem sameComponent_refl (X : {X : C // IsSimple X}) : SameComponent X X :=
  SameComponent.refl X

/-- Two simple objects lie in the same component exactly when the category of 1-morphisms
between them is not a zero category: not all of its objects are zero. -/
theorem sameComponent_iff_not_forall_isZero (X Y : {X : C // IsSimple X}) :
    SameComponent X Y ↔ ¬ ∀ f : X.1 ⟶ Y.1, IsZero f :=
  not_forall.symm

/-- A bicategory without simple objects has no components. -/
theorem isEmpty_simpleComponents (h : ∀ X : C, ¬ IsSimple X) : IsEmpty (SimpleComponents C) :=
  ⟨fun q => Quot.ind (β := fun _ => False) (fun X => h X.1 X.2) q⟩

/-- Every component is the component of a simple object. -/
theorem exists_simpleComponents_eq_mk (q : SimpleComponents C) :
    ∃ X : {X : C // IsSimple X}, Quot.mk SameComponent X = q :=
  Quot.exists_rep q

variable [∀ a b : C, Preadditive (a ⟶ b)]

section Presemisimple

variable {k : Type w'} [Field k] [∀ a b : C, Linear k (a ⟶ b)] [LocallyLinear k C]
  (hC : Presemisimple k C) {X Y Z : {X : C // IsSimple X}}

include hC

/-- In a presemisimple 2-category, lying in the same component is symmetric. -/
theorem sameComponent_symm (h : SameComponent X Y) : SameComponent Y X :=
  h.symm hC

/-- In a presemisimple 2-category, lying in the same component is transitive. -/
theorem sameComponent_trans (h₁ : SameComponent X Y) (h₂ : SameComponent Y Z) :
    SameComponent X Z :=
  h₁.trans hC h₂

/-- In a presemisimple 2-category, lying in the same component is an equivalence relation on
the simple objects. -/
theorem equivalence_sameComponent : _root_.Equivalence (SameComponent (C := C)) :=
  Bicategory.sameComponent_equivalence C hC

/-- In a presemisimple 2-category, two simple objects define the same element of the set of
components exactly when they lie in the same component. -/
theorem mk_eq_mk_iff_sameComponent :
    (Quot.mk SameComponent X : SimpleComponents C) = Quot.mk SameComponent Y ↔
      SameComponent X Y :=
  simpleComponents_mk_eq_iff hC

/-! ### Presemisimple 2-categories -/

/-- In a presemisimple 2-category every 1-morphism has a left adjoint and a right adjoint. -/
theorem exists_adjoints {a b : C} (f : a ⟶ b) :
    ∃ l r : b ⟶ a, Nonempty (l ⊣ f) ∧ Nonempty (f ⊣ r) := by
  obtain ⟨⟨r, adj⟩⟩ := (hC.isLeftAdjoint f).nonempty
  obtain ⟨⟨l, adj'⟩⟩ := (hC.isRightAdjoint f).nonempty
  exact ⟨l, r, ⟨adj'⟩, ⟨adj⟩⟩

/-- In a presemisimple 2-category, the category of endomorphisms of a simple object is
semisimple and its unit, the identity 1-morphism, is simple. -/
theorem isSemisimpleCategory_end_and_simple_id {A : C} (hA : IsSimple A) :
    IsSemisimpleCategory (A ⟶ A) ∧ Simple (𝟙 A) :=
  ⟨hC.1 A A, hC.simple_id_of_isSimple hA⟩

end Presemisimple

/-- A simple object of a locally additive bicategory is a direct sum of finitely many simple
objects. -/
theorem exists_isDirectSum_of_simple [IsLocallyAdditive C] {A : C} (hA : IsSimple A) :
    ∃ (n : ℕ) (Y : Fin n → C), (∀ i, IsSimple (Y i)) ∧ IsDirectSum Y A :=
  exists_isDirectSum_of_isSimple hA

/-- An object whose identity 1-morphism is zero is a direct sum of finitely many simple objects:
the empty family is allowed. -/
theorem exists_isDirectSum_of_isZero_id {A : C} (hA : IsZero (𝟙 A)) :
    ∃ (n : ℕ) (Y : Fin n → C), (∀ i, IsSimple (Y i)) ∧ IsDirectSum Y A :=
  exists_isDirectSum_of_isZero hA

/-! ### Squared norms and dimensions -/

section Linear

variable (k : Type u₁) [Field k] [∀ a b : C, Linear k (a ⟶ b)]
  (hl : ∀ {a b c : C} (p : a ⟶ b) {q r : b ⟶ c} (t : k) (η : q ⟶ r), p ◁ (t • η) = t • p ◁ η)
  (hr : ∀ {a b c : C} {p q : a ⟶ b} (t : k) (η : p ⟶ q) (r : b ⟶ c), (t • η) ▷ r = t • η ▷ r)
  {A B : C}

include hl hr

/-- The squared norm does not depend on the choices: for a 1-morphism `f` whose 2-endomorphisms
are the scalars, two right adjoints of `f`, right adjoints of these and isomorphisms with `f`
give the same product of scalars. -/
theorem squaredNormWith_eq_squaredNormWith {f : A ⟶ B} {g g' : B ⟶ A} {h h' : A ⟶ B}
    (adj₁ : f ⊣ g) (adj₂ : g ⊣ h) (i : f ≅ h) (adj₁' : f ⊣ g') (adj₂' : g' ⊣ h') (i' : f ≅ h')
    (hf : ∀ φ : f ⟶ f, ∃ c : k, φ = c • 𝟙 f) :
    squaredNormWith k adj₁' adj₂' i' = squaredNormWith k adj₁ adj₂ i :=
  squaredNormWith_eq_of_iso k hl hr adj₁ adj₂ i adj₁' adj₂' i' (Iso.refl f) hf

/-- The squared norm of a 1-morphism whose 2-endomorphisms are the scalars is computed by any
right adjoint, any right adjoint of it and any isomorphism. -/
theorem squaredNorm_eq {f : A ⟶ B} {g : B ⟶ A} {h : A ⟶ B} (adj₁ : f ⊣ g) (adj₂ : g ⊣ h)
    (i : f ≅ h) (hf : ∀ φ : f ⟶ f, ∃ c : k, φ = c • 𝟙 f) :
    squaredNorm k f = endScalar k (adj₁.unit ≫ i.hom ▷ g ≫ adj₂.counit) *
      endScalar k (adj₂.unit ≫ g ◁ i.inv ≫ adj₁.counit) :=
  squaredNorm_eq_squaredNormWith k hl hr adj₁ adj₂ i hf

/-- Isomorphic 1-morphisms whose 2-endomorphisms are the scalars have the same squared norm. -/
theorem squaredNorm_congr {f f' : A ⟶ B} (e : f ≅ f')
    (hf : ∀ φ : f ⟶ f, ∃ c : k, φ = c • 𝟙 f) : squaredNorm k f' = squaredNorm k f :=
  squaredNorm_eq_of_iso k hl hr e hf

/-- The squared norm of the identity 1-morphism of an object is `1`, when the 2-endomorphisms of
that identity are the scalars and are not all zero. -/
theorem squaredNorm_id_eq_one (A : C) (h0 : 𝟙 (𝟙 A) ≠ 0)
    (hs : ∀ φ : 𝟙 A ⟶ 𝟙 A, ∃ c : k, φ = c • 𝟙 (𝟙 A)) : squaredNorm k (𝟙 A) = 1 :=
  squaredNorm_id k hl hr A h0 hs

/-- The dimension of a category of 1-morphisms is the sum of the squared norms of its simple
objects, one for each isomorphism class: here the classes are listed by a finite family. -/
theorem homDim_eq_sum_squaredNorm {ι : Type*} [Fintype ι] (s : ι → (A ⟶ B))
    (hs : ∀ i, Simple (s i)) (hinj : ∀ i j, Nonempty (s i ≅ s j) → i = j)
    (hsurj : ∀ g : A ⟶ B, Simple g → ∃ i, Nonempty (g ≅ s i))
    (hsc : ∀ i (φ : s i ⟶ s i), ∃ c : k, φ = c • 𝟙 (s i)) :
    homDim k A B = ∑ i, squaredNorm k (s i) :=
  homDim_eq_sum k hl hr s hs hinj hsurj hsc

omit hl hr

/-- The scalar of a 2-endomorphism `c • 𝟙` of a 1-morphism with non-zero identity is `c`. -/
theorem endScalar_smul_id_eq {g : A ⟶ B} (hg : 𝟙 g ≠ 0) (c : k) : endScalar k (c • 𝟙 g) = c :=
  endScalar_smul_id k hg c

/-- The squared norm of `f` is the product of the two scalars computed from a right adjoint of
`f`, a right adjoint of it and an isomorphism, when all such choices give the same product: no
choice is preferred, and nothing is asked of the bicategory or of `f`. -/
theorem squaredNorm_eq_of_forall_eq {f : A ⟶ B} {g : B ⟶ A} {h : A ⟶ B} (adj₁ : f ⊣ g)
    (adj₂ : g ⊣ h) (i : f ≅ h)
    (hall : ∀ (g' : B ⟶ A) (h' : A ⟶ B) (adj₁' : f ⊣ g') (adj₂' : g' ⊣ h') (i' : f ≅ h'),
      squaredNormWith k adj₁' adj₂' i' = squaredNormWith k adj₁ adj₂ i) :
    squaredNorm k f = squaredNormWith k adj₁ adj₂ i :=
  squaredNorm_eq_of_forall k adj₁ adj₂ i hall

/-- The squared norm is `0`, by convention, when two choices of a right adjoint, of a right
adjoint of it and of an isomorphism give different products of the two scalars. -/
theorem squaredNorm_eq_zero_of_squaredNormWith_ne {f : A ⟶ B} {g g' : B ⟶ A} {h h' : A ⟶ B}
    (adj₁ : f ⊣ g) (adj₂ : g ⊣ h) (i : f ≅ h) (adj₁' : f ⊣ g') (adj₂' : g' ⊣ h') (i' : f ≅ h')
    (hne : squaredNormWith k adj₁ adj₂ i ≠ squaredNormWith k adj₁' adj₂' i') :
    squaredNorm k f = 0 :=
  squaredNorm_eq_zero_of_ne k adj₁ adj₂ i adj₁' adj₂' i' hne

/-- A 1-morphism without a right adjoint has squared norm `0`, by convention. -/
theorem squaredNorm_eq_zero_of_not_isLeftAdjoint (f : A ⟶ B) (hf : ¬ IsLeftAdjoint f) :
    squaredNorm k f = 0 :=
  squaredNorm_eq_zero_of_forall_isEmpty k fun _ _ adj _ => absurd (IsLeftAdjoint.mk adj) hf

/-- A category of 1-morphisms without simple objects has dimension `0`. -/
theorem homDim_eq_zero (h : ∀ g : A ⟶ B, ¬ Simple g) : homDim k A B = 0 :=
  homDim_eq_zero_of_forall_not_simple k h

/-- A bicategory without simple objects has dimension `0`. -/
theorem dim_eq_zero (h : ∀ X : C, ¬ IsSimple X) : dim C k = 0 :=
  dim_eq_zero_of_forall_not_isSimple C k h

/-- The dimension of a component is the dimension of the category of endomorphisms of each of its
simple objects, when these dimensions are all equal: no simple object of the component is
preferred. -/
theorem componentDim_eq_homDim (X : {X : C // IsSimple X})
    (h : ∀ Y : {X : C // IsSimple X}, (Quot.mk _ Y : SimpleComponents C) = Quot.mk _ X →
      homDim k Y.1 Y.1 = homDim k X.1 X.1) :
    componentDim k (Quot.mk _ X : SimpleComponents C) = homDim k X.1 X.1 :=
  componentDim_eq k h

/-- The dimension of a component is `0`, by convention, when two of its simple objects have
categories of endomorphisms of different dimensions. -/
theorem componentDim_eq_zero_of_ne (X Y : {X : C // IsSimple X})
    (hXY : (Quot.mk _ Y : SimpleComponents C) = Quot.mk _ X)
    (hne : homDim k X.1 X.1 ≠ homDim k Y.1 Y.1) :
    componentDim k (Quot.mk _ X : SimpleComponents C) = 0 :=
  componentDim_eq_zero k X Y rfl hXY hne

/-- The dimension of a bicategory with one component, on which the dimension of the category of
endomorphisms of a simple object is constant, is the inverse of that dimension. -/
theorem dim_eq_inv_homDim (X : {X : C // IsSimple X})
    (hone : ∀ Y : {X : C // IsSimple X}, (Quot.mk _ Y : SimpleComponents C) = Quot.mk _ X)
    (hdim : ∀ Y : {X : C // IsSimple X}, homDim k Y.1 Y.1 = homDim k X.1 X.1) :
    dim C k = (homDim k X.1 X.1)⁻¹ := by
  have : Unique (SimpleComponents C) :=
    ⟨⟨Quot.mk _ X⟩, fun q => Quot.inductionOn q hone⟩
  rw [dim, finsum_unique]
  exact congrArg (·⁻¹) (componentDim_eq k fun Y _ => hdim Y)

/-- The dimension of a presemisimple 2-category is the sum over its components of the inverse of
the dimension of the category of endomorphisms of a simple object of the component: here the
components are listed by a finite family of simple objects, and the dimension of the category of
endomorphisms is supposed not to depend on the simple object of a component. -/
theorem dim_eq_sum_inv_homDim [LocallyLinear k C] (hC : Presemisimple k C) {ι : Type*}
    [Fintype ι]
    (s : ι → {X : C // IsSimple X}) (hinj : ∀ i j, SameComponent (s i) (s j) → i = j)
    (hsurj : ∀ X : {X : C // IsSimple X}, ∃ i, SameComponent X (s i))
    (hdim : ∀ X Y : {X : C // IsSimple X}, SameComponent X Y →
      homDim k X.1 X.1 = homDim k Y.1 Y.1) :
    dim C k = ∑ i, (homDim k (s i).1 (s i).1)⁻¹ :=
  dim_eq_sum hC s hinj hsurj hdim

/-- In a finite presemisimple 2-category over an algebraically closed field the categories of
1-morphisms between the simple objects of one component all have the same dimension
(Proposition 1.2.27 of Douglas and Reutter). -/
theorem homDim_uniform_of_isFinitePresemisimple [IsAlgClosed k] [LocallyLinear k C]
    [IsFinitePresemisimple k C] {X Y Z : {X : C // IsSimple X}} (hXY : SameComponent X Y)
    (hXZ : SameComponent X Z) : homDim k Y.1 Z.1 = homDim k X.1 X.1 :=
  IsFinitePresemisimple.homDim_eq_of_sameComponent hXY hXZ

/-- In a finite presemisimple 2-category over an algebraically closed field the dimension of a
component is that of the category of endomorphisms of any of its simple objects, so the value
`0` of `componentDim` for a component without a common dimension never occurs. -/
theorem componentDim_mk_of_isFinitePresemisimple [IsAlgClosed k] [LocallyLinear k C]
    [IsFinitePresemisimple k C] (X : {X : C // IsSimple X}) :
    componentDim k (Quot.mk _ X : SimpleComponents C) = homDim k X.1 X.1 :=
  IsFinitePresemisimple.componentDim_mk X

/-- The dimension of a finite presemisimple 2-category over an algebraically closed field is the
sum of the inverse dimensions of the categories of endomorphisms of arbitrary representatives,
one simple object in each component, with no assumption on the other simple objects. -/
theorem dim_eq_sum_inv_homDim_of_isFinitePresemisimple [IsAlgClosed k] [LocallyLinear k C]
    [IsFinitePresemisimple k C] {ι : Type*} [Fintype ι] (s : ι → {X : C // IsSimple X})
    (hinj : ∀ i j, SameComponent (s i) (s j) → i = j)
    (hsurj : ∀ X : {X : C // IsSimple X}, ∃ i, SameComponent X (s i)) :
    dim C k = ∑ i, (homDim k (s i).1 (s i).1)⁻¹ :=
  dim_eq_sum IsFinitePresemisimple.presemisimple s hinj hsurj fun _ _ hXY =>
    (IsFinitePresemisimple.homDim_eq_of_sameComponent hXY hXY).symm

end Linear

end General

/-! ### The one-object bicategory of finite-dimensional rational vector spaces -/

section DeloopVect

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom
  DeloopVect.locallyLinear

/-- The one-object bicategory `B(Vec_ℚ)` of finite-dimensional rational vector spaces. -/
abbrev BVec : Type := MonoidalSingleObj (FGModuleCat.{0} ℚ)

/-- The object of `B(Vec_ℚ)`, as a simple object. -/
abbrev pt : {X : BVec // IsSimple X} :=
  ⟨MonoidalSingleObj.star _, MonoidalSingleObj.isSimple_fgModuleCat ℚ _⟩

/-- `B(Vec_ℚ)` is a presemisimple 2-category. -/
theorem isPresemisimple_bVec : Presemisimple ℚ BVec :=
  MonoidalSingleObj.isPresemisimple_fgModuleCat ℚ

/-- `B(Vec_ℚ)` is a finite presemisimple 2-category. -/
theorem isFinitePresemisimple_bVec : IsFinitePresemisimple ℚ BVec :=
  MonoidalSingleObj.isFinitePresemisimple_fgModuleCat ℚ

/-- The object of `B(Vec_ℚ)` lies in its own component: the line is a non-zero 1-morphism. -/
theorem sameComponent_pt : SameComponent pt pt :=
  SameComponent.refl pt

/-- `B(Vec_ℚ)` has exactly one component. -/
theorem card_simpleComponents_bVec : Nat.card (SimpleComponents BVec) = 1 := by
  have : Subsingleton BVec := MonoidalSingleObj.subsingleton _
  have : Unique (SimpleComponents BVec) :=
    ⟨⟨Quot.mk _ pt⟩, fun q => Quot.ind (β := fun q => q = Quot.mk _ pt)
      (fun Y => congrArg (Quot.mk _) (Subtype.ext (Subsingleton.elim Y.1 pt.1))) q⟩
  exact Nat.card_unique

/-- The zero vector space is a 1-morphism of `B(Vec_ℚ)` that is zero: not every 1-morphism
between simple objects in one component is non-zero. -/
theorem exists_isZero_hom_bVec : ∃ V : pt.1 ⟶ pt.1, IsZero V :=
  ⟨(0 : FGModuleCat.{0} ℚ), isZero_zero (FGModuleCat.{0} ℚ)⟩

/-- The squared norm of the line, the identity 1-morphism of `B(Vec_ℚ)`, is `1`. -/
theorem squaredNorm_id_bVec : squaredNorm ℚ (𝟙 pt.1) = 1 :=
  have := MonoidalSingleObj.simple_unit_fgModuleCat ℚ
  MonoidalSingleObj.squaredNorm_fgModuleCat ℚ (𝟙_ (FGModuleCat.{0} ℚ))

/-- The squared norm of any simple 1-morphism of `B(Vec_ℚ)` is `1`. -/
theorem squaredNorm_simple_bVec (V : pt.1 ⟶ pt.1) (hV : Simple V) : squaredNorm ℚ V = 1 :=
  MonoidalSingleObj.squaredNorm_fgModuleCat ℚ V

/-- The automorphism `c • 𝟙` of the line, for a non-zero rational number `c`. -/
def smulIso (c : ℚ) (hc : c ≠ 0) : 𝟙 pt.1 ≅ 𝟙 pt.1 where
  hom := c • 𝟙 (𝟙 pt.1)
  inv := c⁻¹ • 𝟙 (𝟙 pt.1)
  hom_inv_id := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, mul_inv_cancel₀ hc,
      one_smul]
  inv_hom_id := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, inv_mul_cancel₀ hc,
      one_smul]

/-- The squared norm of the line computed from the identity adjunctions and the automorphism
`c • 𝟙` is `1` for every non-zero `c`: the two scalars are `c` and `c⁻¹`, and only their product
is independent of the isomorphism chosen. -/
theorem squaredNormWith_smulIso_bVec (c : ℚ) (hc : c ≠ 0) :
    squaredNormWith ℚ (Adjunction.id pt.1) (Adjunction.id pt.1) (smulIso c hc) = 1 := by
  have h := squaredNormWith_eq_of_iso (C := BVec) ℚ
    (MonoidalSingleObj.whiskerLeft_smul (FGModuleCat.{0} ℚ) ℚ)
    (MonoidalSingleObj.smul_whiskerRight (FGModuleCat.{0} ℚ) ℚ)
    (Adjunction.id pt.1) (Adjunction.id pt.1) (Iso.refl _)
    (Adjunction.id pt.1) (Adjunction.id pt.1) (smulIso c hc) (Iso.refl _)
    (MonoidalSingleObj.exists_eq_smul_id_unit_fgModuleCat ℚ)
  have h' := squaredNorm_eq_squaredNormWith (C := BVec) ℚ
    (MonoidalSingleObj.whiskerLeft_smul (FGModuleCat.{0} ℚ) ℚ)
    (MonoidalSingleObj.smul_whiskerRight (FGModuleCat.{0} ℚ) ℚ)
    (Adjunction.id pt.1) (Adjunction.id pt.1) (Iso.refl _)
    (MonoidalSingleObj.exists_eq_smul_id_unit_fgModuleCat ℚ)
  rw [h, ← h']
  exact squaredNorm_id_bVec

/-- The squared norm of the line is the value computed from the identity adjunctions and any
automorphism `c • 𝟙` of the line: it does not depend on `c`, though each of the two scalars
does. -/
theorem squaredNorm_id_bVec_eq_squaredNormWith (c : ℚ) (hc : c ≠ 0) :
    squaredNorm ℚ (𝟙 pt.1) =
      squaredNormWith ℚ (Adjunction.id pt.1) (Adjunction.id pt.1) (smulIso c hc) := by
  rw [squaredNormWith_smulIso_bVec, squaredNorm_id_bVec]

/-- The category of 1-morphisms of `B(Vec_ℚ)` has dimension `1`. -/
theorem homDim_bVec : homDim ℚ pt.1 pt.1 = 1 :=
  MonoidalSingleObj.homDim_fgModuleCat ℚ _ _

/-- `B(Vec_ℚ)` has dimension `1`. -/
theorem dim_bVec : dim BVec ℚ = 1 :=
  MonoidalSingleObj.dim_fgModuleCat ℚ

end DeloopVect

/-! ### The one-object bicategory of graded lines -/

section GradedLines

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

/-- The one-object bicategory of the `ℤ/2`-graded lines over `ℚ`: its 1-morphisms are the two
lines, of degrees `0` and `1`, of the category of `ℤ/2`-graded rational vector spaces, composed
by the tensor product, and its 2-morphisms are the linear maps between them. -/
abbrev BLines : Type :=
  MonoidalSingleObj (GradedLines.Lines (0 : ZMod 2 →+ ZMod 2 →+ Additive ℚˣ))

/-- The object of the bicategory of graded lines, as a simple object. -/
abbrev linesPt : {X : BLines // IsSimple X} :=
  ⟨MonoidalSingleObj.star _, GradedLines.Deloop.isSimple _⟩

/-- The bicategory of graded lines has exactly one component. -/
theorem card_simpleComponents_bLines : Nat.card (SimpleComponents BLines) = 1 :=
  Nat.card_unique

/-- The two lines are simple 1-morphisms which are not isomorphic. -/
theorem simple_and_not_nonempty_iso_bLines :
    Simple (GradedLines.Lines.of _ 0 : linesPt.1 ⟶ linesPt.1) ∧
      Simple (GradedLines.Lines.of _ 1 : linesPt.1 ⟶ linesPt.1) ∧
      ¬ Nonempty ((GradedLines.Lines.of _ 0 : linesPt.1 ⟶ linesPt.1) ≅
        (GradedLines.Lines.of _ 1 : linesPt.1 ⟶ linesPt.1)) :=
  ⟨GradedLines.Lines.simple _, GradedLines.Lines.simple _, fun ⟨e⟩ =>
    absurd (congrArg GradedLines.Lines.deg (GradedLines.Lines.eq_of_iso e)) (by decide)⟩

/-- Every 1-morphism of the bicategory of graded lines has squared norm `1`. -/
theorem squaredNorm_bLines (g : linesPt.1 ⟶ linesPt.1) : squaredNorm ℚ g = 1 :=
  GradedLines.Deloop.squaredNorm_eq_one g

/-- The category of endomorphisms of the object of the bicategory of graded lines has dimension
`2`: it has two simple objects up to isomorphism, each of squared norm `1`. -/
theorem homDim_bLines : homDim ℚ linesPt.1 linesPt.1 = 2 := by
  rw [GradedLines.Deloop.homDim_eq_card, ZMod.card, Nat.cast_ofNat]

/-- The bicategory of `ℤ/2`-graded lines over `ℚ` has dimension `1 / 2`: the inverse of the
dimension `2` of the category of endomorphisms of its simple object, and not that dimension. -/
theorem dim_bLines : dim BLines ℚ = 1 / 2 := by
  rw [GradedLines.Deloop.dim_eq_inv_card, ZMod.card, Nat.cast_ofNat, one_div]

end GradedLines

/-! ### The one-object bicategory of the Temperley–Lieb category -/

section TemperleyLieb

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

/-- The object of the one-object bicategory of the Temperley–Lieb category over `ℚ` with loop
value `δ`.  The 1-morphisms of this bicategory are the natural numbers, rows of points, composed
by addition; its 2-morphisms are the rational combinations of planar diagrams without crossings,
composed by stacking, where each closed loop is replaced by the factor `δ`. -/
noncomputable abbrev tlPt (δ : ℚ) : MonoidalSingleObj (TemperleyLiebB.TLCat ℚ δ) :=
  MonoidalSingleObj.star _

/-- The strand, a single point, as a 1-morphism of the bicategory of the Temperley–Lieb
category.  It is its own adjoint on both sides, through the cup and the cap. -/
noncomputable abbrev tlStrand (δ : ℚ) : tlPt δ ⟶ tlPt δ :=
  TemperleyLiebB.TLCat.obj ℚ δ 1

/-- The strand of the Temperley–Lieb category with loop value `δ` is a simple 1-morphism, not
isomorphic to the identity 1-morphism, and its squared norm is `δ ^ 2`: each of the two loops is
a circle, worth `δ`. -/
theorem squaredNorm_tlStrand (δ : ℚ) :
    Simple (tlStrand δ) ∧ ¬ Nonempty (tlStrand δ ≅ 𝟙 (tlPt δ)) ∧
      squaredNorm ℚ (tlStrand δ) = δ ^ 2 :=
  ⟨TemperleyLiebB.TLCat.simple_one,
    fun ⟨e⟩ => (TemperleyLiebB.TLCat.isEmpty_iso_of_odd (m := 1) (n := 0) (by decide)).false e,
    MonoidalSingleObj.squaredNorm_strand ℚ δ⟩

/-- For the loop value `2` the squared norm of the strand is `4`: it is the product of the two
circles, not one of them, and not the square or the inverse of the product. -/
theorem squaredNorm_tlStrand_two : squaredNorm ℚ (tlStrand 2) = 4 := by
  rw [(squaredNorm_tlStrand 2).2.2]
  norm_num

/-- For a non-zero loop value `δ`, the category of endomorphisms of the object of the bicategory
of the Temperley–Lieb category has dimension `1 + δ ^ 2`: its simple objects are, up to
isomorphism, the identity, of squared norm `1`, and the strand, of squared norm `δ ^ 2`. -/
theorem homDim_tlPt (δ : ℚ) (hδ : δ ≠ 0) : homDim ℚ (tlPt δ) (tlPt δ) = 1 + δ ^ 2 :=
  MonoidalSingleObj.homDim_temperleyLieb ℚ δ hδ _ _

/-- For the loop value `2` there are two isomorphism classes of simple 1-morphisms, with loop
values `1` and `2`, and the dimension of the category of 1-morphisms is `5`: neither the number
of the classes nor the sum of the loop values, but the sum of the squared norms `1` and `4`. -/
theorem homDim_tlPt_two :
    Nat.card {x : _root_.Quotient (isIsomorphicSetoid (tlPt 2 ⟶ tlPt 2)) // Simple x.out} = 2 ∧
      homDim ℚ (tlPt 2) (tlPt 2) = 5 := by
  refine ⟨TemperleyLiebB.TLCat.natCard_simple_classes two_ne_zero, ?_⟩
  rw [homDim_tlPt 2 two_ne_zero]
  norm_num

end TemperleyLieb

/-! ### Representations of a finite group -/

section Representations

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom
  MonoidalSingleObj.locallyLinear_fdRep

/-- The one-object bicategory of the representations of a finite group `G`, over a field in which
the order of `G` is not zero, is a finite presemisimple 2-category: the representations form a
semisimple category with duals, with finitely many simple objects up to isomorphism and a simple
unit. -/
theorem isFinitePresemisimple_fdRep (K : Type u) [Field K] (G : Type u) [Group G] [Finite G]
    [NeZero (Nat.card G : K)] : IsFinitePresemisimple K (MonoidalSingleObj (FDRep K G)) :=
  MonoidalSingleObj.isFinitePresemisimple_fdRep K G

/-- The category of 1-morphisms of the one-object bicategory of the representations of a finite
group `G`, over an algebraically closed field in which the order of `G` is not zero, has dimension
the order of `G`: the squared norm of a simple representation is the square of its dimension,
and these squares add up to the order of the group. -/
theorem homDim_fdRep (K : Type u) [Field K] [IsAlgClosed K] (G : Type u) [Group G] [Finite G]
    [NeZero (Nat.card G : K)] (X Y : MonoidalSingleObj (FDRep K G)) :
    homDim K X Y = (Nat.card G : K) :=
  MonoidalSingleObj.homDim_fdRep K G X Y

/-- The one-object bicategory of the representations of a finite group `G`, over an algebraically
closed field in which the order of `G` is not zero, has dimension the inverse of the order of
`G`: it has one component, whose category of endomorphisms has dimension the order of `G`. -/
theorem dim_fdRep (K : Type u) [Field K] [IsAlgClosed K] (G : Type u) [Group G] [Finite G]
    [NeZero (Nat.card G : K)] : dim (MonoidalSingleObj (FDRep K G)) K = (Nat.card G : K)⁻¹ :=
  MonoidalSingleObj.dim_fdRep K G

/-- The object of the one-object bicategory of the complex representations of the dihedral group
of order six: its 1-morphisms are the finite-dimensional representations, composed by the tensor
product, and its 2-morphisms are the equivariant linear maps. -/
noncomputable abbrev repPt : MonoidalSingleObj (FDRep ℂ (DihedralGroup 3)) :=
  MonoidalSingleObj.star _

/-- The representation of the dihedral group of order six on the plane, by the symmetries of a
triangle, as a 1-morphism. -/
noncomputable abbrev repPlane : repPt ⟶ repPt :=
  FDRep.of TensorCat.dihedralThreeRep

/-- The plane representation of the dihedral group of order six is a simple 1-morphism of
squared norm `4`, the square of its dimension. -/
theorem squaredNorm_repPlane : Simple repPlane ∧ squaredNorm ℂ repPlane = 4 :=
  ⟨TensorCat.dihedralThreeRep_simple, MonoidalSingleObj.squaredNorm_dihedralThreeRep⟩

/-- The dihedral group of order six has three isomorphism classes of simple representations, of
dimensions `1`, `1` and `2`, and the dimension of the category of 1-morphisms is `6`, the order
of the group: the sum of the squared norms `1`, `1` and `4`. -/
theorem homDim_repPt :
    Nat.card {x : _root_.Quotient (isIsomorphicSetoid (repPt ⟶ repPt)) // Simple x.out} = 3 ∧
      homDim ℂ repPt repPt = 6 :=
  ⟨MonoidalSingleObj.natCard_simple_fdRep_dihedralThree,
    MonoidalSingleObj.homDim_fdRep_dihedralThree _ _⟩

/-- The one-object bicategory of the complex representations of the dihedral group of order six
is a finite presemisimple 2-category of dimension `1 / 6`. -/
theorem dim_rep_dihedralThree :
    IsFinitePresemisimple ℂ (MonoidalSingleObj (FDRep ℂ (DihedralGroup 3))) ∧
      dim (MonoidalSingleObj (FDRep ℂ (DihedralGroup 3))) ℂ = 1 / 6 := by
  refine ⟨isFinitePresemisimple_fdRep ℂ (DihedralGroup 3), ?_⟩
  rw [dim_fdRep, Nat.card_eq_fintype_card, DihedralGroup.card]
  norm_num

end Representations

/-! ### Copies of the bicategory of finite-dimensional vector spaces -/

section Copies

attribute [local instance] VecCopies.locallyLinear

/-- Two copies of `B(Vec_ℚ)` with no non-zero 1-morphism between them. -/
abbrev TwoVec : Type := VecCopies ℚ (⊥ : Setoid Bool)

/-- Two equivalent copies of `B(Vec_ℚ)`: two objects joined by invertible 1-morphisms. -/
abbrev ThickVec : Type := VecCopies ℚ (⊤ : Setoid Bool)

/-- Copies of `B(Vec_ℚ)`, glued along any equivalence relation, form a presemisimple
2-category. -/
theorem isPresemisimple_vecCopies {I : Type} (r : Setoid I) : Presemisimple ℚ (VecCopies ℚ r) :=
  VecCopies.isPresemisimple

/-- Infinitely many copies of `B(Vec_ℚ)`, pairwise not equivalent, form a presemisimple
2-category that is not finite, although its categories of 1-morphisms are finite semisimple. -/
theorem not_isFinitePresemisimple_nat :
    ¬ IsFinitePresemisimple ℚ (VecCopies ℚ (⊥ : Setoid ℕ)) := fun h => by
  have := VecCopies.isFinitePresemisimple_iff.1 h
  have : Finite ℕ := Finite.of_equiv _ (Setoid.quotientBotEquiv (α := ℕ))
  exact not_finite ℕ

/-- Infinitely many copies of `B(Vec_ℚ)`, all equivalent, form a finite presemisimple
2-category: it has infinitely many simple objects, but one up to equivalence. -/
theorem isFinitePresemisimple_thick_nat :
    IsFinitePresemisimple ℚ (VecCopies ℚ (⊤ : Setoid ℕ)) :=
  VecCopies.isFinitePresemisimple_iff.2 <|
    have : Subsingleton (_root_.Quotient (⊤ : Setoid ℕ)) := Quotient.subsingleton_iff.2 rfl
    Finite.of_subsingleton

/-- The two objects of two disjoint copies of `B(Vec_ℚ)` do not lie in the same component. -/
theorem not_sameComponent_twoVec :
    ¬ SameComponent (⟨⟨true⟩, VecCopies.isSimple _⟩ : {X : TwoVec // IsSimple X})
      ⟨⟨false⟩, VecCopies.isSimple _⟩ := fun h => by
  have h' := (VecCopies.sameComponent_iff _ _).1 h
  rw [Setoid.bot_def] at h'
  exact Bool.noConfusion h'

/-- Two disjoint copies of `B(Vec_ℚ)` have two components. -/
theorem card_simpleComponents_twoVec : Nat.card (SimpleComponents TwoVec) = 2 := by
  rw [Nat.card_congr (VecCopies.simpleComponentsEquiv.trans Setoid.quotientBotEquiv),
    Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Two equivalent copies of `B(Vec_ℚ)` have two simple objects but one component. -/
theorem card_simpleComponents_thickVec : Nat.card (SimpleComponents ThickVec) = 1 := by
  have : Subsingleton (_root_.Quotient (⊤ : Setoid Bool)) := Quotient.subsingleton_iff.2 rfl
  have : Unique (_root_.Quotient (⊤ : Setoid Bool)) :=
    ⟨⟨_root_.Quotient.mk _ true⟩, fun _ => Subsingleton.elim _ _⟩
  rw [Nat.card_congr VecCopies.simpleComponentsEquiv, Nat.card_unique]

/-- Between the two objects of two disjoint copies of `B(Vec_ℚ)` there is no simple
1-morphism, and the category of 1-morphisms has dimension `0`. -/
theorem homDim_twoVec_true_false : homDim ℚ (⟨true⟩ : TwoVec) ⟨false⟩ = 0 :=
  VecCopies.homDim_eq_zero fun h => by
    rw [Setoid.bot_def] at h
    exact Bool.noConfusion h

/-- The category of endomorphisms of an object of two disjoint copies of `B(Vec_ℚ)` has
dimension `1`. -/
theorem homDim_twoVec_true_true : homDim ℚ (⟨true⟩ : TwoVec) ⟨true⟩ = 1 :=
  VecCopies.homDim_eq_one ((⊥ : Setoid Bool).refl _)

/-- Two disjoint copies of `B(Vec_ℚ)` have dimension `2`: each component contributes `1`. -/
theorem dim_twoVec : dim TwoVec ℚ = 2 := by
  rw [VecCopies.dim_eq, Nat.card_congr Setoid.quotientBotEquiv, Nat.card_eq_fintype_card,
    Fintype.card_bool, Nat.cast_ofNat]

/-- Two equivalent copies of `B(Vec_ℚ)` have dimension `1`: the sum runs over the components,
not over the simple objects. -/
theorem dim_thickVec : dim ThickVec ℚ = 1 := by
  have : Subsingleton (_root_.Quotient (⊤ : Setoid Bool)) := Quotient.subsingleton_iff.2 rfl
  have : Unique (_root_.Quotient (⊤ : Setoid Bool)) :=
    ⟨⟨_root_.Quotient.mk _ true⟩, fun _ => Subsingleton.elim _ _⟩
  rw [VecCopies.dim_eq, Nat.card_unique, Nat.cast_one]

/-- The empty 2-category has dimension `0`. -/
theorem dim_empty : dim (VecCopies ℚ (⊥ : Setoid Empty)) ℚ = 0 :=
  dim_eq_zero_of_forall_not_isSimple _ ℚ fun X => X.as.elim

/-- Over the field with two elements, two disjoint copies of `B(Vec)` have dimension `0`,
although each of their categories of endomorphisms has dimension `1`. -/
theorem dim_twoVec_zmod_two : dim (VecCopies (ZMod 2) (⊥ : Setoid Bool)) (ZMod 2) = 0 := by
  rw [VecCopies.dim_eq, Nat.card_congr Setoid.quotientBotEquiv, Nat.card_eq_fintype_card,
    Fintype.card_bool]
  exact CharTwo.two_eq_zero

end Copies

/-! ### Locally discrete bicategories -/

section Discrete

attribute [local instance] LocallyDiscrete.preadditiveHomBool LocallyDiscrete.linearHomBool
  LocallyDiscrete.locallyLinear_bool

/-- The locally discrete bicategory of a set with two points is not presemisimple: there is no
1-morphism between the two points, and a category without objects is not semisimple. -/
theorem not_isPresemisimple_locallyDiscrete_bool :
    ¬ Presemisimple ℚ (LocallyDiscrete (Discrete Bool)) := fun h => by
  have := h.isLocallySemisimple.homBiproducts (⟨⟨true⟩⟩ : LocallyDiscrete (Discrete Bool)) ⟨⟨false⟩⟩
  let f : (⟨⟨true⟩⟩ : LocallyDiscrete (Discrete Bool)) ⟶ ⟨⟨false⟩⟩ := ⨁ (Fin.elim0 : Fin 0 → _)
  exact Bool.noConfusion f.as.down.down

end Discrete

section Zero

attribute [local instance] LocallyDiscrete.preadditiveHomPUnit LocallyDiscrete.linearHomPUnit
  LocallyDiscrete.locallyLinear_punit

/-- The zero 2-category, with one object whose identity 1-morphism is zero, is presemisimple:
its object is the direct sum of the empty family, and it has no simple object. -/
theorem isPresemisimple_zero : Presemisimple ℚ (LocallyDiscrete (Discrete Unit)) :=
  Presemisimple.mk_of_isLocallySemisimple
    (LocallyDiscrete.isLocallyFiniteSemisimple
      LocallyDiscrete.nonempty_hom_unit).toIsLocallySemisimple
    (fun {a b} f =>
      IsLeftAdjoint.mk
        (LocallyDiscrete.adjunction f (LocallyDiscrete.nonempty_hom_unit b a).some))
    (fun {a b} f =>
      IsRightAdjoint.mk
        (LocallyDiscrete.adjunction (LocallyDiscrete.nonempty_hom_unit b a).some f))
    (fun X => exists_isDirectSum_of_isZero (LocallyDiscrete.isZero_hom (𝟙 X)))
    fun hX => absurd hX (LocallyDiscrete.not_isSimple _)

/-- The object of the zero 2-category is not simple. -/
theorem not_isSimple_zero (X : LocallyDiscrete (Discrete Unit)) : ¬ IsSimple X :=
  LocallyDiscrete.not_isSimple X

/-- The zero 2-category has no component and dimension `0`. -/
theorem dim_zero :
    IsEmpty (SimpleComponents (LocallyDiscrete (Discrete Unit))) ∧
      dim (LocallyDiscrete (Discrete Unit)) ℚ = 0 :=
  ⟨isEmpty_simpleComponents LocallyDiscrete.not_isSimple,
    dim_eq_zero_of_forall_not_isSimple _ ℚ LocallyDiscrete.not_isSimple⟩

end Zero

/-! ### Direct sums of simple objects -/

section DirectSums

/-- The point of a direct sum of two simple objects is a direct sum of finitely many simple
objects: of the two summands. -/
theorem exists_isDirectSum_pt {C : Type u} [Bicategory.{w, v} C]
    [∀ a b : C, Preadditive (a ⟶ b)] {X₁ X₂ : C} (S : BinaryDirectSum X₁ X₂) (h₁ : IsSimple X₁)
    (h₂ : IsSimple X₂) : ∃ (n : ℕ) (Y : Fin n → C), (∀ i, IsSimple (Y i)) ∧ IsDirectSum Y S.pt :=
  S.exists_isDirectSum_simples h₁ h₂

/-- In the 2-category of 2-vector spaces over `ℚ`, the object `2` is a direct sum of finitely
many simple objects, namely of two copies of the object `1`.  It is not simple and its identity
1-morphism is not zero: a direct sum of simple objects need be neither simple nor zero. -/
theorem exists_isDirectSum_two :
    (∃ (n : ℕ) (Y : Fin n → KV2Vect.{0} ℚ),
        (∀ i, IsSimple (Y i)) ∧ IsDirectSum Y (⟨2⟩ : KV2Vect.{0} ℚ)) ∧
      ¬ IsSimple (⟨2⟩ : KV2Vect.{0} ℚ) ∧ ¬ IsZero (𝟙 (⟨2⟩ : KV2Vect.{0} ℚ)) :=
  ⟨KV2Vect.directSumOneOne.exists_isDirectSum_simples KV2Vect.isSimple_one KV2Vect.isSimple_one,
    KV2Vect.not_isSimple_two, KV2Vect.not_isZero_id ⟨2⟩ 0⟩

/-- The object of the linearisation over `ℚ` of the multiplicative monoid of natural numbers is
not a direct sum of finitely many simple objects: this bicategory has no simple object, and the
identity 1-morphism of its object is not zero, so that not even the empty family will do. -/
theorem not_exists_isDirectSum_nat (a : Linearisation ℚ (SingleObj ℕ)) :
    ¬ ∃ (n : ℕ) (Y : Fin n → Linearisation ℚ (SingleObj ℕ)),
      (∀ i, IsSimple (Y i)) ∧ IsDirectSum Y a :=
  not_exists_isDirectSum_of_forall_not_isSimple
    (Linearisation.not_isSimple_singleObj_nat ℚ) (Linearisation.not_isZero _)

/-- The linearisation over `ℚ` of the multiplicative monoid of natural numbers is not a
presemisimple 2-category. -/
theorem not_isPresemisimple_nat :
    haveI := Linearisation.locallyLinear ℚ (SingleObj ℕ)
    ¬ Presemisimple ℚ (Linearisation ℚ (SingleObj ℕ)) :=
  haveI := Linearisation.locallyLinear ℚ (SingleObj ℕ)
  fun h => not_exists_isDirectSum_nat ⟨SingleObj.star ℕ⟩ ((presemisimple_iff.1 h).2.2.1 _)

end DirectSums

/-! ### Simple objects that are not equivalent, in one component

The orbit category of the group with two elements has two objects, the free orbit and the point:
the free orbit has two endomorphisms, the point has one, there is one map from the free orbit to
the point and none back.  The join of two copies of the group has two objects with two
endomorphisms each, one morphism from the first to the second and none back.  In the
linearisations every 1-morphism is simple, and the invertible ones have squared norm `1`. -/

section Linearisation

/-- In the linearisation over `ℚ` of the orbit category of the group with two elements, the free
orbit and the point are simple objects that are not equivalent and lie in the same component:
the map from the free orbit to the point is a non-zero 1-morphism. -/
theorem sameComponent_orbit :
    SameComponent (OrbitZ2.freeObj ℚ) (OrbitZ2.pointObj ℚ) ∧
      IsEmpty (Bicategory.Equivalence (OrbitZ2.freeObj ℚ).1 (OrbitZ2.pointObj ℚ).1) :=
  ⟨OrbitZ2.sameComponent, OrbitZ2.isEmpty_equivalence⟩

/-- There is no 1-morphism from the point to the free orbit: in a bicategory that is not
presemisimple, where 1-morphisms need not have adjoints, the relation of lying in the same
component need not be symmetric. -/
theorem not_sameComponent_orbit : ¬ SameComponent (OrbitZ2.pointObj ℚ) (OrbitZ2.freeObj ℚ) :=
  OrbitZ2.not_sameComponent

/-- The linearisation of the orbit category has one component, containing its two simple objects,
although they are not equivalent. -/
theorem card_simpleComponents_orbit :
    Nat.card (SimpleComponents (Linearisation ℚ OrbitZ2)) = 1 :=
  Nat.card_unique

/-- The categories of endomorphisms of the free orbit and of the point have dimensions `2` and
`1`: the 1-morphisms are the equivariant maps, each simple of squared norm `1`. -/
theorem homDim_orbit :
    homDim ℚ (OrbitZ2.freeObj ℚ).1 (OrbitZ2.freeObj ℚ).1 = 2 ∧
      homDim ℚ (OrbitZ2.pointObj ℚ).1 (OrbitZ2.pointObj ℚ).1 = 1 :=
  ⟨OrbitZ2.homDim_free, OrbitZ2.homDim_point⟩

/-- The linearisation of the orbit category has dimension `0`, by convention: its component has
two simple objects whose categories of endomorphisms have different dimensions. -/
theorem dim_orbit : dim (Linearisation ℚ OrbitZ2) ℚ = 0 :=
  OrbitZ2.dim_eq_zero

/-- In the linearisation over `ℚ` of the join of two copies of the group with two elements, the
two objects are simple objects that are not equivalent and lie in the same component. -/
theorem sameComponent_join :
    SameComponent (JoinZ2.leftObj ℚ) (JoinZ2.rightObj ℚ) ∧
      IsEmpty (Bicategory.Equivalence (JoinZ2.leftObj ℚ).1 (JoinZ2.rightObj ℚ).1) :=
  ⟨JoinZ2.sameComponent, JoinZ2.isEmpty_equivalence⟩

/-- The category of endomorphisms of each of the two objects of the linearisation of the join has
dimension `2`. -/
theorem homDim_join (X : Linearisation ℚ JoinZ2) : homDim ℚ X X = 2 :=
  JoinZ2.homDim_eq X

/-- The linearisation of the join has dimension `1 / 2`: its two simple objects, which are not
equivalent, lie in one component, which is counted once. -/
theorem dim_join : dim (Linearisation ℚ JoinZ2) ℚ = 1 / 2 := by
  rw [JoinZ2.dim_eq, one_div]

end Linearisation

/-! ### The two finiteness conditions -/

section Words

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom
  GradedWords.locallyLinear_deloop

open GradedWords in
/-- The one-object bicategory of the words of `ℤ`-graded finite sets over `ℚ` is presemisimple
and has one object, but it is not finite: the lines of the different degrees are pairwise non
isomorphic simple 1-morphisms, so its category of 1-morphisms is not finite semisimple. -/
theorem isPresemisimple_and_not_isFinitePresemisimple_words_int :
    Presemisimple ℚ (Deloop ℤ ℚ) ∧ ¬ IsFinitePresemisimple ℚ (Deloop ℤ ℚ) := by
  refine ⟨isPresemisimple_deloop ℤ ℚ, fun h => ?_⟩
  obtain ⟨-, -, s, hs⟩ :=
    h.isFiniteSemisimple (MonoidalSingleObj.star (Word ℤ ℚ)) (MonoidalSingleObj.star _)
  have hex : ∀ g : ℤ, ∃ S : s, Nonempty ((line g : Word ℤ ℚ) ≅ S.1) := fun g =>
    let ⟨S, hS, hi⟩ := hs (line g) (simple_line g)
    ⟨⟨S, hS⟩, hi⟩
  choose F hF using hex
  have : Finite ℤ := Finite.of_injective F fun g g' hgg' =>
    eq_of_line_iso_line ((hF g).some ≪≫ eqToIso (congrArg Subtype.val hgg') ≪≫ (hF g').some.symm)
  exact not_finite ℤ

end Words

section Pairs

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom
  VectPair.preadditive VectPair.linear
  VectPair.locallyLinear_deloop

/-- The one-object bicategory of pairs of rational vector spaces, tensored part by part, has
finite semisimple categories of 1-morphisms and one object, but it is not finite presemisimple:
its identity 1-morphism (a line in each part) is not simple. -/
theorem not_isFinitePresemisimple_vectPair :
    ¬ IsFinitePresemisimple ℚ (MonoidalSingleObj VectPair) := fun h =>
  VectPair.not_presemisimple_deloop h.presemisimple

end Pairs

/-! ### The clauses over the field -/

section OverAField

variable {k : Type u₁} [Field k] {C : Type u} [Bicategory.{w, v} C]
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [LocallyLinear k C]
  [LocallyPointed C]

/-- A linear 2-category over `k` is finite presemisimple exactly when it is presemisimple, its
categories of 1-morphisms are semisimple with finite-dimensional spaces of 2-morphisms and
finitely many isomorphism classes of simple objects, and finitely many classes of equivalent
objects contain all the simple objects of the linear 2-category. -/
theorem isFinitePresemisimple_iff_presemisimple_and_finite :
    IsFinitePresemisimple k C ↔ Presemisimple k C ∧
      (∀ a b : C, IsFiniteSemisimpleCategory (a ⟶ b) k) ∧
      Finite (Quot fun X Y : {X : C // IsSimpleObject k X} =>
        Nonempty (Bicategory.Equivalence X.1 Y.1)) := by
  let e : (Quot fun X Y : {X : C // IsSimpleObject k X} =>
        Nonempty (Bicategory.Equivalence X.1 Y.1)) ≃
      Quot fun X Y : {X : C // IsSimple X} => Nonempty (Bicategory.Equivalence X.1 Y.1) :=
    Quot.congr (Equiv.subtypeEquivRight (isSimpleObject_iff_isSimple k)) fun _ _ => Iff.rfl
  constructor
  · intro h
    have := h.finite_equivalenceClasses
    exact ⟨h.presemisimple, fun a b =>
      (isFiniteSemisimple_iff_isFiniteSemisimpleCategory k).1 (h.isFiniteSemisimple a b),
      Finite.of_equiv _ e.symm⟩
  · rintro ⟨h, hf, he⟩
    exact ⟨h, fun a b => (isFiniteSemisimple_iff_isFiniteSemisimpleCategory k).2 (hf a b),
      Finite.of_equiv _ e⟩

end OverAField

end CategoryTheory.Bicategory.PresemisimpleSanity
