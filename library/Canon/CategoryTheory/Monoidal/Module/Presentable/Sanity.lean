import Canon.CategoryTheory.Monoidal.Module.Presentable
import Canon.CategoryTheory.Linear.LocallyPresentable.Sanity
import Canon.Lemmas.PrTensor.Basic
import Canon.Lemmas.PrTensor.BimoduleProdAction
import Canon.Lemmas.PrTensor.BimoduleTriangle
import Canon.Lemmas.PrTensor.CyclicLineator
import Canon.Lemmas.PrTensor.Fusion
import Canon.Lemmas.PrTensor.RelativeUnit
import Canon.Lemmas.PrTensor.Tensor
import Canon.Lemmas.TensorCat.TrivialAction
import Canon.TensorCat.Balanced
import Canon.TensorCat.Bimodule
import Mathlib.CategoryTheory.Monoidal.OfHasFiniteProducts

/-!
# Tests for module categories, bimodule categories and balanced functors in `Pr`

Vector spaces over a field, with the tensor product, are a tensor category in `Pr`, a left and
a right module category over themselves and a bimodule category with the associator as middle
associativity isomorphism; the tensor product is a balanced functor with the associator as
balancing. In a tensor category in `Pr` the tensor product is additive and linear in each
variable, preserves colimits in each variable and has a zero object as value at a zero object;
the direct sum of vector spaces, a monoidal structure with the zero space as unit, is not one.
Modules over a commutative algebra, with the tensor product over it, are a tensor category, and
for the polynomials in one variable this tensor product is not exact.
The trivial action, in which every vector space acts as the identity functor, is an
action but not a module category in `Pr`, and no balanced functor is a projection.
The three failing structures are also put on named copies of the object of vector spaces
(`vectCoproduct k`, `vectTrivialLeft k`, `vectTrivialRight k`), with their values, so that the
statements show which structure fails.
In a left or right module category in `Pr` the action is additive and linear in the acting
object and in the module variable, preserves colimits in each of the two and has a zero object
as value as soon as one of the two objects is zero.
`Pr.BimoduleCategory` and `Pr.BalancedFunctor` give the structures
`TensorCat.BimoduleCategory` and `TensorCat.BalancedFunctor` with the same isomorphisms.
Every monoidal category is a bimodule over itself with the associator, and no other scalar
multiple of the associator of vector spaces is a middle associativity isomorphism, of a
bimodule action or of a bimodule category in `Pr`. The two triangles of a bimodule action
follow from the naturality and the two pentagons of the middle associativity isomorphism.
A natural transformation of functors of two variables intertwines two balancings: identities
do, composites do, the zero transformation does, and so do the whiskerings of a balanced
functor with the 2-morphisms of `Pr`; an invertible one carries a balancing to at most one
family; the identity of the tensor product intertwines the associator with `c • α`
only for `c = 1`, and no balanced functor is isomorphic, compatibly with the balancings, to the
tensor product with `c • α`, `c ≠ 1`, as balancing.
A bimodule action of `A` and `B` on `M` is an action of one monoidal category: the product of
`A` with `B` with the reversed tensor product acts on `M` from the left, a pair `(a, b)` sending
`m` to `(a ⊙ₗ m) ⊙ᵣ b`; for a monoidal category over itself this is `(a ⊗ m) ⊗ b`.
The relative tensor product: for a left module category `N` over a tensor category `A` the
action is a universal balanced functor `A ⊠ N ⟶ N`, so `A ⊠_A N` is `N`; two relative products
are equivalent; the balanced transformations are exactly those induced from the product; and
the product of vector spaces with itself over vector spaces is not zero.
Module functors: the identity, with identities as lineators, and tensoring with a vector space
on the other side, with the associator as lineator; the lineator at the unit object is
determined by the unit isomorphisms. For representations of the cyclic group of order three, a
left and a right linear structure on the identity functor need not form a bimodule functor.
-/

namespace CategoryTheory.Pr.Sanity

open Limits MonoidalCategory MonoidalLeftAction MonoidalRightAction
  Functor.LaxLeftLinear Functor.LaxRightLinear

universe u

/-! ### Vector spaces as a tensor category -/

/-- The tensor product of vector spaces, as the monoidal structure of the object `vect k`. -/
noncomputable instance vectMonoidalCategory (k : Type u) [Field k] : MonoidalCategory (vect k) :=
  inferInstanceAs (MonoidalCategory (ModuleCat.{u} k))

/-- Vector spaces are a tensor category in `Pr`. -/
instance vectIsTensorCategory (k : Type u) [Field k] : IsTensorCategory k (vect k) :=
  have h := (PrTensor.isPrTensor_moduleCat k).isCocontinuousBilinear_curriedTensor
  ⟨⟨fun X => ⟨(h.1 X).1, (h.1 X).2.1, (h.1 X).2.2⟩,
    fun Y => ⟨(h.2 Y).1, (h.2 Y).2.1, (h.2 Y).2.2⟩⟩⟩

/-! ### Tensor categories: the tensor product is linear and cocontinuous in each variable -/

/-- In a tensor category in `Pr` the tensor product is additive in the first variable: a zero
morphism tensored with an object is zero. -/
theorem zero_whiskerRight {k : Type u} [Field k] {A : Pr.{u, u, u + 1} k} [MonoidalCategory A]
    [IsTensorCategory k A] (a a' b : A) : (0 : a ⟶ a') ▷ b = 0 := by
  obtain ⟨h, -⟩ := (IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := A)).2 b
  exact ((curriedTensor A).flip.obj b).map_zero a a'

/-- In a tensor category in `Pr` the tensor product is additive in the second variable. -/
theorem whiskerLeft_zero {k : Type u} [Field k] {A : Pr.{u, u, u + 1} k} [MonoidalCategory A]
    [IsTensorCategory k A] (a b b' : A) : a ◁ (0 : b ⟶ b') = 0 := by
  obtain ⟨h, -⟩ := (IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := A)).1 a
  exact ((curriedTensor A).obj a).map_zero b b'

/-- In a tensor category in `Pr` the tensor product is `k`-linear in the first variable. -/
theorem smul_whiskerRight {k : Type u} [Field k] {A : Pr.{u, u, u + 1} k} [MonoidalCategory A]
    [IsTensorCategory k A] (c : k) {a a' : A} (f : a ⟶ a') (b : A) :
    (c • f) ▷ b = c • f ▷ b := by
  obtain ⟨h, h', -⟩ := (IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := A)).2 b
  exact ((curriedTensor A).flip.obj b).map_smul c f

/-- In a tensor category in `Pr` the tensor product is `k`-linear in the second variable. -/
theorem whiskerLeft_smul {k : Type u} [Field k] {A : Pr.{u, u, u + 1} k} [MonoidalCategory A]
    [IsTensorCategory k A] (c : k) (a : A) {b b' : A} (g : b ⟶ b') :
    a ◁ (c • g) = c • a ◁ g := by
  obtain ⟨h, h', -⟩ := (IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := A)).1 a
  exact ((curriedTensor A).obj a).map_smul c g

/-- In a tensor category in `Pr` tensoring on the left with an object preserves all small
colimits. -/
theorem preservesColimits_tensorLeft {k : Type u} [Field k] {A : Pr.{u, u, u + 1} k}
    [MonoidalCategory A] [IsTensorCategory k A] (a : A) :
    PreservesColimitsOfSize.{u, u} (tensorLeft a) := by
  obtain ⟨_, _, h⟩ := (IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := A)).1 a
  exact h

/-- In a tensor category in `Pr` tensoring on the right with an object preserves all small
colimits. -/
theorem preservesColimits_tensorRight {k : Type u} [Field k] {A : Pr.{u, u, u + 1} k}
    [MonoidalCategory A] [IsTensorCategory k A] (a : A) :
    PreservesColimitsOfSize.{u, u} (tensorRight a) := by
  obtain ⟨_, _, h⟩ := (IsTensorCategory.isBilinearCocontinuous_tensor (k := k) (A := A)).2 a
  exact h

/-- In a tensor category in `Pr` the tensor product of an object with a zero object is a zero
object, on either side. -/
theorem isZero_tensorObj {k : Type u} [Field k] {A : Pr.{u, u, u + 1} k} [MonoidalCategory A]
    [IsTensorCategory k A] (a : A) {z : A} (hz : IsZero z) : IsZero (a ⊗ z) ∧ IsZero (z ⊗ a) := by
  have hz' : 𝟙 z = 0 := hz.eq_of_src _ _
  constructor
  · rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.whiskerLeft_id, hz', whiskerLeft_zero (k := k)]
  · rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.id_whiskerRight, hz', zero_whiskerRight (k := k)]

/-- The direct sum of vector spaces, with the zero space as unit (Mathlib's
`monoidalOfHasFiniteCoproducts`), is a second monoidal structure on the category of vector
spaces, but with it vector spaces are not a tensor category in `Pr`: the direct sum is not
additive in either variable. -/
theorem not_isTensorCategory_coproduct (k : Type u) [Field k] :
    ¬ @IsTensorCategory k _ (vect k) (monoidalOfHasFiniteCoproducts (ModuleCat.{u} k)) := by
  intro h
  have h₁ : coprod.map (0 : ModuleCat.of k k ⟶ ModuleCat.of k k) (𝟙 (ModuleCat.of k k)) = 0 :=
    @zero_whiskerRight k _ (vect k) (monoidalOfHasFiniteCoproducts (ModuleCat.{u} k)) h
      (ModuleCat.of k k) (ModuleCat.of k k) (ModuleCat.of k k)
  have h₂ : (coprod.inr : ModuleCat.of k k ⟶ ModuleCat.of k k ⨿ ModuleCat.of k k) = 0 := by
    have := congrArg (fun f => coprod.inr ≫ f) h₁
    simpa using this
  have h₃ := congrArg (fun f => f ≫ coprod.desc (0 : ModuleCat.of k k ⟶ ModuleCat.of k k)
    (𝟙 (ModuleCat.of k k))) h₂
  simp only [coprod.inr_desc, zero_comp] at h₃
  exact PrTensorLemmas.id_moduleCat_unit_ne_zero k h₃

/-- A second copy of the object of vector spaces, which carries the direct sum as monoidal
structure. -/
noncomputable def vectCoproduct (k : Type u) [Field k] : Pr.{u, u, u + 1} k :=
  vect k

/-- The direct sum of vector spaces, with the zero space as unit (Mathlib's
`monoidalOfHasFiniteCoproducts`), as the monoidal structure of the object `vectCoproduct k`. -/
noncomputable instance vectCoproductMonoidalCategory (k : Type u) [Field k] :
    MonoidalCategory (vectCoproduct k) :=
  monoidalOfHasFiniteCoproducts (ModuleCat.{u} k)

/-- The object `vectCoproduct k` has finite coproducts, the direct sums of vector spaces. -/
instance vectCoproductHasFiniteCoproducts (k : Type u) [Field k] :
    HasFiniteCoproducts (vectCoproduct k) :=
  inferInstanceAs (HasFiniteCoproducts (ModuleCat.{u} k))

/-- The monoidal product of `vectCoproduct k` is the direct sum, on objects and on maps, and
its unit is the initial object, the zero space. -/
theorem vectCoproduct_tensor (k : Type u) [Field k] {X X' Y Y' : vectCoproduct k} (f : X ⟶ X')
    (g : Y ⟶ Y') :
    X ⊗ Y = (X ⨿ Y) ∧ f ⊗ₘ g = coprod.map f g ∧ 𝟙_ (vectCoproduct k) = ⊥_ (vectCoproduct k) :=
  ⟨rfl, rfl, rfl⟩

/-- The object `vectCoproduct k`, vector spaces with the direct sum as monoidal structure, is
not a tensor category in `Pr`: the statement of `not_isTensorCategory_coproduct` on a named
object. -/
theorem not_isTensorCategory_vectCoproduct (k : Type u) [Field k] :
    ¬ IsTensorCategory k (vectCoproduct k) :=
  not_isTensorCategory_coproduct k

/-! ### A tensor category whose tensor product is not exact -/

/-- The tensor product over a commutative `k`-algebra `R`, as the monoidal structure of the object
`modules k R`. -/
noncomputable instance modulesMonoidalCategory (k R : Type u) [Field k] [CommRing R]
    [Algebra k R] : MonoidalCategory (modules k R) :=
  inferInstanceAs (MonoidalCategory (ModuleCat.{u} R))

/-- Modules over a commutative `k`-algebra `R`, with the tensor product over `R`, are a tensor
category in `Pr`. -/
instance modulesIsTensorCategory (k R : Type u) [Field k] [CommRing R] [Algebra k R] :
    IsTensorCategory k (modules k R) :=
  have h := (PrTensorLemmas.isPrTensor_moduleCat_algebra k R).isCocontinuousBilinear_curriedTensor
  ⟨⟨fun X => ⟨(h.1 X).1, (h.1 X).2.1, (h.1 X).2.2⟩,
    fun Y => ⟨(h.2 Y).1, (h.2 Y).2.1, (h.2 Y).2.2⟩⟩⟩

open Polynomial in
/-- The tensor product of a tensor category in `Pr` need not be exact: among the modules over
`k[X]` the multiplication by `X` on `k[X]` is a monomorphism, and its tensor product with
`k[X]/(X)` is zero. -/
theorem exists_not_preservesMonomorphisms_tensorLeft (k : Type u) [Field k] :
    ∃ (A : Pr.{u, u, u + 1} k) (_ : MonoidalCategory A), IsTensorCategory k A ∧
      ∃ a : A, ¬ (tensorLeft a).PreservesMonomorphisms := by
  refine ⟨modules k k[X], inferInstance, inferInstance,
    ModuleCat.of k[X] (k[X] ⧸ Ideal.span {(X : k[X])}), fun h => ?_⟩
  let a : ModuleCat.{u} k[X] := ModuleCat.of k[X] (k[X] ⧸ Ideal.span {(X : k[X])})
  let f : 𝟙_ (ModuleCat.{u} k[X]) ⟶ 𝟙_ (ModuleCat.{u} k[X]) := (X : k[X]) • 𝟙 _
  have hf : Mono f := (ModuleCat.mono_iff_injective f).2
    (mul_right_injective₀ X_ne_zero : Function.Injective fun p : k[X] => X * p)
  have ha : (X : k[X]) • 𝟙 a = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.mul_mem_right x _ (Ideal.mem_span_singleton_self X))
  have h₀ : a ◁ f = 0 := by
    rw [MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, ← id_whiskerRight,
      ← MonoidalLinear.smul_whiskerRight, ha, MonoidalPreadditive.zero_whiskerRight]
  have h₁ : Mono (a ◁ f) := (show (tensorLeft a).PreservesMonomorphisms from h).preserves f
  rw [h₀] at h₁
  have h₂ : IsZero a := (IsZero.of_mono_zero (a ⊗ 𝟙_ (ModuleCat.{u} k[X]))
    (a ⊗ 𝟙_ (ModuleCat.{u} k[X]))).of_iso (ρ_ a).symm
  have h₃ : Subsingleton (k[X] ⧸ Ideal.span {(X : k[X])}) := ModuleCat.subsingleton_of_isZero h₂
  exact not_isUnit_X (Ideal.span_singleton_eq_top.1 (Ideal.Quotient.subsingleton_iff.1 h₃))

/-! ### Module categories -/

/-- Vector spaces are a left module category over themselves, acting by the tensor
product. -/
instance vectIsLeftModuleCategory (k : Type u) [Field k] :
    IsLeftModuleCategory k (vect k) (vect k) :=
  have h := (PrTensor.isPrTensor_moduleCat k).isCocontinuousBilinear_curriedTensor
  ⟨⟨fun X => ⟨(h.1 X).1, (h.1 X).2.1, (h.1 X).2.2⟩,
    fun Y => ⟨(h.2 Y).1, (h.2 Y).2.1, (h.2 Y).2.2⟩⟩⟩

/-- Vector spaces are a right module category over themselves, acting by the tensor
product. -/
instance vectIsRightModuleCategory (k : Type u) [Field k] :
    IsRightModuleCategory k (vect k) (vect k) :=
  have h := (PrTensor.isPrTensor_moduleCat k).isCocontinuousBilinear_curriedTensor
  ⟨⟨fun X => ⟨(h.1 X).1, (h.1 X).2.1, (h.1 X).2.2⟩,
    fun Y => ⟨(h.2 Y).1, (h.2 Y).2.1, (h.2 Y).2.2⟩⟩⟩

/-- In a left module category the action is additive in the acting object: a zero morphism
acts as zero. -/
theorem zero_actionHomLeft {k : Type u} [Field k] {A M : Pr.{u, u, u + 1} k} [MonoidalCategory A]
    [IsTensorCategory k A] [MonoidalLeftAction A M] [IsLeftModuleCategory k A M] (a a' : A)
    (m : M) : (0 : a ⟶ a') ⊵ₗ m = 0 := by
  obtain ⟨h, -⟩ := (IsLeftModuleCategory.isBilinearCocontinuous_leftAction (k := k) (A := A)
    (M := M)).2 m
  exact ((curriedAction A M).flip.obj m).map_zero a a'

/-- In a right module category the action is additive in the acting object. -/
theorem actionHomRight_zero {k : Type u} [Field k] {A M : Pr.{u, u, u + 1} k}
    [MonoidalCategory A] [IsTensorCategory k A] [MonoidalRightAction A M]
    [IsRightModuleCategory k A M] (a a' : A) (m : M) : m ⊴ᵣ (0 : a ⟶ a') = 0 := by
  obtain ⟨h, -⟩ := (IsRightModuleCategory.isBilinearCocontinuous_rightAction (k := k) (A := A)
    (M := M)).1 m
  exact ((MonoidalRightAction.curriedAction A M).flip.obj m).map_zero a a'

/-- The trivial left action of vector spaces on themselves, where every vector space acts as
the identity functor, is an action in Mathlib's sense but not a module category in `Pr`: it is
not additive in the acting vector space. -/
theorem not_isLeftModuleCategory_trivialLeftAction (k : Type u) [Field k] :
    ¬ @IsLeftModuleCategory k _ (vect k) _ _ (vect k)
      (TensorCat.trivialLeftAction (vect k) (vect k)) := by
  intro h
  let _ : MonoidalLeftAction (vect k) (vect k) :=
    TensorCat.trivialLeftAction (vect k) (vect k)
  exact PrTensorLemmas.id_moduleCat_unit_ne_zero k
    (zero_actionHomLeft (A := vect k) (M := vect k) (ModuleCat.of k k) (ModuleCat.of k k)
      (ModuleCat.of k k))

/-- The trivial right action of vector spaces on themselves is not a module category in
`Pr`. -/
theorem not_isRightModuleCategory_trivialRightAction (k : Type u) [Field k] :
    ¬ @IsRightModuleCategory k _ (vect k) _ _ (vect k)
      (TensorCat.trivialRightAction (vect k) (vect k)) := by
  intro h
  let _ : MonoidalRightAction (vect k) (vect k) :=
    TensorCat.trivialRightAction (vect k) (vect k)
  exact PrTensorLemmas.id_moduleCat_unit_ne_zero k
    (actionHomRight_zero (A := vect k) (M := vect k) (ModuleCat.of k k) (ModuleCat.of k k)
      (ModuleCat.of k k))

/-! ### Module categories: the action is linear and cocontinuous in each variable -/

section

variable {k : Type u} [Field k] {A M : Pr.{u, u, u + 1} k} [MonoidalCategory A]
  [IsTensorCategory k A]

/-- In a left module category the action is additive in the module variable: an object acts on
a zero morphism as zero. -/
theorem leftAction_actionHomRight_zero [MonoidalLeftAction A M] [IsLeftModuleCategory k A M]
    (a : A) (m m' : M) : a ⊴ₗ (0 : m ⟶ m') = 0 := by
  obtain ⟨h, -⟩ := (IsLeftModuleCategory.isBilinearCocontinuous_leftAction (k := k) (A := A)
    (M := M)).1 a
  exact ((MonoidalLeftAction.curriedAction A M).obj a).map_zero m m'

/-- In a left module category the action is `k`-linear in the acting object. -/
theorem leftAction_smul_actionHomLeft [MonoidalLeftAction A M] [IsLeftModuleCategory k A M]
    (c : k) {a a' : A} (f : a ⟶ a') (m : M) : (c • f) ⊵ₗ m = c • f ⊵ₗ m := by
  obtain ⟨h, h', -⟩ := (IsLeftModuleCategory.isBilinearCocontinuous_leftAction (k := k)
    (A := A) (M := M)).2 m
  exact ((MonoidalLeftAction.curriedAction A M).flip.obj m).map_smul c f

/-- In a left module category the action is `k`-linear in the module variable. -/
theorem leftAction_actionHomRight_smul [MonoidalLeftAction A M] [IsLeftModuleCategory k A M]
    (c : k) (a : A) {m m' : M} (g : m ⟶ m') : a ⊴ₗ (c • g) = c • a ⊴ₗ g := by
  obtain ⟨h, h', -⟩ := (IsLeftModuleCategory.isBilinearCocontinuous_leftAction (k := k)
    (A := A) (M := M)).1 a
  exact ((MonoidalLeftAction.curriedAction A M).obj a).map_smul c g

/-- In a left module category acting with a fixed object preserves all small colimits of the
module category. -/
theorem preservesColimits_leftAction_actionLeft [MonoidalLeftAction A M]
    [IsLeftModuleCategory k A M] (a : A) :
    PreservesColimitsOfSize.{u, u} (MonoidalLeftAction.actionLeft M a) := by
  obtain ⟨_, _, h⟩ := (IsLeftModuleCategory.isBilinearCocontinuous_leftAction (k := k)
    (A := A) (M := M)).1 a
  exact h

/-- In a left module category acting on a fixed object preserves all small colimits of the
tensor category. -/
theorem preservesColimits_leftAction_actionRight [MonoidalLeftAction A M]
    [IsLeftModuleCategory k A M] (m : M) :
    PreservesColimitsOfSize.{u, u} (MonoidalLeftAction.actionRight A m) := by
  obtain ⟨_, _, h⟩ := (IsLeftModuleCategory.isBilinearCocontinuous_leftAction (k := k)
    (A := A) (M := M)).2 m
  exact h

/-- In a left module category a zero object acts as a zero object, and every object acts on a
zero object as a zero object. -/
theorem isZero_leftAction_obj [MonoidalLeftAction A M] [IsLeftModuleCategory k A M] (a : A)
    (m : M) {z : A} {w : M} (hz : IsZero z) (hw : IsZero w) :
    IsZero (z ⊙ₗ m) ∧ IsZero (a ⊙ₗ w) := by
  have hz' : 𝟙 z = 0 := hz.eq_of_src _ _
  have hw' : 𝟙 w = 0 := hw.eq_of_src _ _
  constructor
  · rw [IsZero.iff_id_eq_zero, ← MonoidalLeftAction.id_actionHomLeft, hz',
      zero_actionHomLeft (k := k)]
  · rw [IsZero.iff_id_eq_zero, ← MonoidalLeftAction.actionHomRight_id, hw',
      leftAction_actionHomRight_zero (k := k)]

/-- In a right module category the action is additive in the module variable. -/
theorem rightAction_zero_actionHomLeft [MonoidalRightAction A M] [IsRightModuleCategory k A M]
    (m m' : M) (a : A) : (0 : m ⟶ m') ⊵ᵣ a = 0 := by
  obtain ⟨h, -⟩ := (IsRightModuleCategory.isBilinearCocontinuous_rightAction (k := k) (A := A)
    (M := M)).2 a
  exact ((MonoidalRightAction.curriedAction A M).flip.flip.obj a).map_zero m m'

/-- In a right module category the action is `k`-linear in the acting object. -/
theorem rightAction_actionHomRight_smul [MonoidalRightAction A M] [IsRightModuleCategory k A M]
    (c : k) (m : M) {a a' : A} (f : a ⟶ a') : m ⊴ᵣ (c • f) = c • m ⊴ᵣ f := by
  obtain ⟨h, h', -⟩ := (IsRightModuleCategory.isBilinearCocontinuous_rightAction (k := k)
    (A := A) (M := M)).1 m
  exact ((MonoidalRightAction.curriedAction A M).flip.obj m).map_smul c f

/-- In a right module category the action is `k`-linear in the module variable. -/
theorem rightAction_smul_actionHomLeft [MonoidalRightAction A M] [IsRightModuleCategory k A M]
    (c : k) {m m' : M} (g : m ⟶ m') (a : A) : (c • g) ⊵ᵣ a = c • g ⊵ᵣ a := by
  obtain ⟨h, h', -⟩ := (IsRightModuleCategory.isBilinearCocontinuous_rightAction (k := k)
    (A := A) (M := M)).2 a
  exact ((MonoidalRightAction.curriedAction A M).flip.flip.obj a).map_smul c g

/-- In a right module category acting with a fixed object preserves all small colimits of the
module category. -/
theorem preservesColimits_rightAction_actionRight [MonoidalRightAction A M]
    [IsRightModuleCategory k A M] (a : A) :
    PreservesColimitsOfSize.{u, u} (MonoidalRightAction.actionRight M a) := by
  obtain ⟨_, _, h⟩ := (IsRightModuleCategory.isBilinearCocontinuous_rightAction (k := k)
    (A := A) (M := M)).2 a
  exact h

/-- In a right module category acting on a fixed object preserves all small colimits of the
tensor category. -/
theorem preservesColimits_rightAction_actionLeft [MonoidalRightAction A M]
    [IsRightModuleCategory k A M] (m : M) :
    PreservesColimitsOfSize.{u, u} (MonoidalRightAction.actionLeft A m) := by
  obtain ⟨_, _, h⟩ := (IsRightModuleCategory.isBilinearCocontinuous_rightAction (k := k)
    (A := A) (M := M)).1 m
  exact h

/-- In a right module category a zero object acts as a zero object, and every object acts on a
zero object as a zero object. -/
theorem isZero_rightAction_obj [MonoidalRightAction A M] [IsRightModuleCategory k A M] (a : A)
    (m : M) {z : A} {w : M} (hz : IsZero z) (hw : IsZero w) :
    IsZero (m ⊙ᵣ z) ∧ IsZero (w ⊙ᵣ a) := by
  have hz' : 𝟙 z = 0 := hz.eq_of_src _ _
  have hw' : 𝟙 w = 0 := hw.eq_of_src _ _
  constructor
  · rw [IsZero.iff_id_eq_zero, ← MonoidalRightAction.actionHomRight_id, hz',
      actionHomRight_zero (k := k)]
  · rw [IsZero.iff_id_eq_zero, ← MonoidalRightAction.id_actionHomLeft, hw',
      rightAction_zero_actionHomLeft (k := k)]

end

/-! ### Bimodule categories -/

/-- Vector spaces are a bimodule category over themselves on both sides: both actions are the
tensor product and the middle associativity isomorphism is the associator. -/
noncomputable instance vectBimoduleCategory (k : Type u) [Field k] :
    BimoduleCategory (vect k) (vect k) (vect k) where
  middleAssoc a m b := α_ a m b
  middleAssoc_naturality_left := by intros; simp
  middleAssoc_naturality_mid := by intros; simp
  middleAssoc_naturality_right := by intros; simp
  pentagon_left := by intros; simp
  pentagon_right := by intros; simp
  triangle_left := by intros; simp
  triangle_right := by intros; simp

/-- The middle associativity isomorphism of `vectBimoduleCategory` is the associator. -/
theorem vectBimoduleCategory_middleAssoc (k : Type u) [Field k] (a m b : ModuleCat.{u} k) :
    BimoduleAction.middleAssoc (A := vect k) (B := vect k) (M := vect k) a m b = α_ a m b :=
  rfl

/-- In a bimodule category the middle associativity isomorphism at the unit object of the left
action is determined by the unit isomorphisms of that action. -/
theorem middleAssoc_unit_left {k : Type u} [Field k] {A B M : Pr.{u, u, u + 1} k}
    [MonoidalCategory A] [IsTensorCategory k A] [MonoidalCategory B] [IsTensorCategory k B]
    [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M] (m : M) (b : B) :
    (BimoduleAction.middleAssoc (𝟙_ A) m b).hom = (λₗ m).hom ⊵ᵣ b ≫ (λₗ (m ⊙ᵣ b)).inv := by
  rw [← BimoduleAction.triangle_left, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Every monoidal category is a bimodule over itself on both sides, with no linearity asked:
both actions are the tensor product and the middle associativity isomorphism is the
associator. -/
@[reducible]
def selfBimoduleAction (C : Type*) [Category C] [MonoidalCategory C] : BimoduleAction C C C where
  middleAssoc a m b := α_ a m b
  middleAssoc_naturality_left := by intros; simp
  middleAssoc_naturality_mid := by intros; simp
  middleAssoc_naturality_right := by intros; simp
  pentagon_left := by intros; simp
  pentagon_right := by intros; simp
  triangle_left := by intros; simp
  triangle_right := by intros; simp

/-- The middle associativity isomorphism of `selfBimoduleAction` is the associator. -/
theorem selfBimoduleAction_middleAssoc (C : Type*) [Category C] [MonoidalCategory C]
    (a m b : C) : (selfBimoduleAction C).middleAssoc a m b = α_ a m b :=
  rfl

/-- Rescaling the associator of vector spaces by a scalar `c ≠ 1` never gives the middle
associativity isomorphism of a bimodule action of vector spaces on themselves by the tensor
product: the family `c • α` is natural in all three variables, but the triangle with the unit
isomorphism of the left action forces `c = 1`. -/
theorem middleAssoc_ne_smul_associator (k : Type u) [Field k] (c : k) (hc : c ≠ 1)
    (h : BimoduleAction (ModuleCat.{u} k) (ModuleCat.{u} k) (ModuleCat.{u} k)) :
    ¬ ∀ a m b : ModuleCat.{u} k, (h.middleAssoc a m b).hom = c • (α_ a m b).hom := by
  intro H
  have h₁ := h.triangle_left (𝟙_ (ModuleCat.{u} k)) (𝟙_ (ModuleCat.{u} k))
  rw [H] at h₁
  have h₂ : c • (λ_ (𝟙_ (ModuleCat.{u} k))).hom ▷ 𝟙_ (ModuleCat.{u} k) =
      (λ_ (𝟙_ (ModuleCat.{u} k))).hom ▷ 𝟙_ (ModuleCat.{u} k) := by
    refine Eq.trans ?_ h₁
    change _ = (c • (α_ _ _ _).hom) ≫ (λ_ (𝟙_ (ModuleCat.{u} k) ⊗ 𝟙_ (ModuleCat.{u} k))).hom
    rw [leftUnitor_tensor_hom, Linear.smul_comp, Iso.hom_inv_id_assoc]
  have h₃ : c • 𝟙 (𝟙_ (ModuleCat.{u} k)) = 𝟙 (𝟙_ (ModuleCat.{u} k)) := by
    have h₄ := congrArg (fun f => (λ_ (𝟙_ (ModuleCat.{u} k))).inv ≫
      (λ_ (𝟙_ (ModuleCat.{u} k))).inv ▷ 𝟙_ (ModuleCat.{u} k) ≫ f ≫
        (λ_ (𝟙_ (ModuleCat.{u} k))).hom) h₂
    simpa using h₄
  have h₅ : (c - 1) • 𝟙 (ModuleCat.of k k) = 0 := by
    rw [sub_smul, one_smul]
    exact sub_eq_zero.2 h₃
  exact PrTensorLemmas.id_moduleCat_unit_ne_zero k
    ((smul_eq_zero.1 h₅).resolve_left (sub_ne_zero.2 hc))

/-- The two triangles of a bimodule action follow from the rest: a family of isomorphisms
`(a ⊙ₗ m) ⊙ᵣ b ≅ a ⊙ₗ (m ⊙ᵣ b)` that is natural in the three variables and satisfies the two
pentagons, the definition of Etingof–Gelaki–Nikshych–Ostrik, is the middle associativity
isomorphism of a bimodule action (Kelly's argument for the unit, in
`PrTensorLemmas.middleAssoc_triangle_left` and `PrTensorLemmas.middleAssoc_triangle_right`). -/
theorem exists_bimoduleAction_of_pentagons {A B M : Type*} [Category A] [MonoidalCategory A]
    [Category B] [MonoidalCategory B] [Category M] [MonoidalLeftAction A M]
    [MonoidalRightAction B M]
    (γ : ∀ (a : A) (m : M) (b : B), (a ⊙ₗ m) ⊙ᵣ b ≅ a ⊙ₗ (m ⊙ᵣ b))
    (naturality_left : ∀ {a a' : A} (f : a ⟶ a') (m : M) (b : B),
      (f ⊵ₗ m) ⊵ᵣ b ≫ (γ a' m b).hom = (γ a m b).hom ≫ f ⊵ₗ (m ⊙ᵣ b))
    (naturality_mid : ∀ (a : A) {m m' : M} (g : m ⟶ m') (b : B),
      (a ⊴ₗ g) ⊵ᵣ b ≫ (γ a m' b).hom = (γ a m b).hom ≫ a ⊴ₗ (g ⊵ᵣ b))
    (naturality_right : ∀ (a : A) (m : M) {b b' : B} (h : b ⟶ b'),
      (a ⊙ₗ m) ⊴ᵣ h ≫ (γ a m b').hom = (γ a m b).hom ≫ a ⊴ₗ (m ⊴ᵣ h))
    (pentagon_left : ∀ (a a' : A) (m : M) (b : B),
      (γ (a ⊗ a') m b).hom ≫ (αₗ a a' (m ⊙ᵣ b)).hom =
        (αₗ a a' m).hom ⊵ᵣ b ≫ (γ a (a' ⊙ₗ m) b).hom ≫ a ⊴ₗ (γ a' m b).hom)
    (pentagon_right : ∀ (a : A) (m : M) (b b' : B),
      (γ a m (b ⊗ b')).hom ≫ a ⊴ₗ (αᵣ m b b').hom =
        (αᵣ (a ⊙ₗ m) b b').hom ≫ (γ a m b).hom ⊵ᵣ b' ≫ (γ a (m ⊙ᵣ b) b').hom) :
    ∃ h : BimoduleAction A B M, ∀ (a : A) (m : M) (b : B), h.middleAssoc a m b = γ a m b :=
  ⟨{ middleAssoc := γ
     middleAssoc_naturality_left := naturality_left
     middleAssoc_naturality_mid := naturality_mid
     middleAssoc_naturality_right := naturality_right
     pentagon_left := pentagon_left
     pentagon_right := pentagon_right
     triangle_left := PrTensorLemmas.middleAssoc_triangle_left γ naturality_left naturality_mid
       pentagon_left
     triangle_right := PrTensorLemmas.middleAssoc_triangle_right γ naturality_mid
       naturality_right pentagon_right }, fun _ _ _ => rfl⟩

/-- A bimodule action is an action of one monoidal category: if `A` acts on `M` from the left
and `B` from the right with a middle associativity isomorphism, then the product of `A` with
`B` with the reversed tensor product acts on `M` from the left, the pair `(a, mop b)` sending
`m` to `(a ⊙ₗ m) ⊙ᵣ b`. The associativity isomorphism of this action is composed of the
associativity isomorphisms of the two actions and the middle associativity isomorphism; its
naturality rests on the three naturalities of the latter, its pentagon on both pentagons and
its unit triangles on both triangles of the bimodule action. -/
@[reducible]
def prodMopLeftAction (A B M : Type*) [Category A] [MonoidalCategory A] [Category B]
    [MonoidalCategory B] [Category M] [MonoidalLeftAction A M] [MonoidalRightAction B M]
    [BimoduleAction A B M] : MonoidalLeftAction (A × Bᴹᵒᵖ) M where
  actionObj x m := (x.1 ⊙ₗ m) ⊙ᵣ x.2.unmop
  actionHomLeft f m := (f.1 ⊵ₗ m) ⊙ᵣₘ f.2.unmop
  actionHomRight x _ _ h := (x.1 ⊴ₗ h) ⊵ᵣ x.2.unmop
  actionHom f h := (f.1 ⊙ₗₘ h) ⊙ᵣₘ f.2.unmop
  actionAssocIso x y m := αᵣ ((x.1 ⊗ y.1) ⊙ₗ m) y.2.unmop x.2.unmop ≪≫
    (MonoidalRightAction.actionRight M x.2.unmop).mapIso
      ((MonoidalRightAction.actionRight M y.2.unmop).mapIso (αₗ x.1 y.1 m) ≪≫
        BimoduleAction.middleAssoc x.1 (y.1 ⊙ₗ m) y.2.unmop)
  actionUnitIso m := ρᵣ (𝟙_ A ⊙ₗ m) ≪≫ λₗ m
  actionHom_def f g := PrTensorLemmas.prodMop_actionHom_def f.1 f.2.unmop g
  actionHomRight_id x m :=
    (congrArg (· ⊵ᵣ x.2.unmop) (MonoidalLeftAction.actionHomRight_id x.1 m)).trans
      (MonoidalRightAction.id_actionHomLeft _ _)
  id_actionHomLeft x m :=
    (congrArg (· ⊙ᵣₘ 𝟙 x.2.unmop) (MonoidalLeftAction.id_actionHomLeft x.1 m)).trans
      ((MonoidalRightAction.actionHom_id _ _).trans (MonoidalRightAction.id_actionHomLeft _ _))
  actionHom_comp f₁ f₂ g₁ g₂ :=
    (congrArg (· ⊙ᵣₘ (f₁.2.unmop ≫ f₂.2.unmop))
      (MonoidalLeftAction.actionHom_comp f₁.1 f₂.1 g₁ g₂)).trans
        (MonoidalRightAction.actionHom_comp _ _ _ _)
  actionAssocIso_hom_naturality f g h :=
    PrTensorLemmas.prodMopAssoc_naturality f.1 g.1 f.2.unmop g.2.unmop h
  actionUnitIso_hom_naturality f := PrTensorLemmas.prodMop_unit_naturality f
  whiskerLeft_actionHomLeft x _ _ f m :=
    PrTensorLemmas.prodMop_whiskerLeft x.1 x.2.unmop f.1 f.2.unmop m
  whiskerRight_actionHomLeft y f m :=
    PrTensorLemmas.prodMop_whiskerRight y.1 y.2.unmop f.1 f.2.unmop m
  associator_actionHom x y z m :=
    PrTensorLemmas.prodMop_pentagon x.1 y.1 z.1 x.2.unmop y.2.unmop z.2.unmop m
  leftUnitor_actionHom x m := PrTensorLemmas.prodMop_leftUnitor x.1 x.2.unmop m
  rightUnitor_actionHom x m := PrTensorLemmas.prodMop_rightUnitor x.1 x.2.unmop m

/-- The regular bimodule of a monoidal category `C` as a module over one monoidal category:
`C × Cᴹᵒᵖ` acts on `C` by `(a, mop b) ⊙ₗ m = (a ⊗ m) ⊗ b`, and the associativity isomorphism
of this action is composed of three associators of `C`. -/
theorem prodMopLeftAction_self (C : Type*) [Category C] [MonoidalCategory C] (a a' b b' m : C) :
    (@prodMopLeftAction C C C _ _ _ _ _ _ _ (selfBimoduleAction C)).actionObj
        (a, MonoidalOpposite.mop b) m = (a ⊗ m) ⊗ b ∧
      ((@prodMopLeftAction C C C _ _ _ _ _ _ _ (selfBimoduleAction C)).actionAssocIso
        (a, MonoidalOpposite.mop b) (a', MonoidalOpposite.mop b') m).hom =
        (α_ ((a ⊗ a') ⊗ m) b' b).inv ≫ ((α_ a a' m).hom ▷ b' ≫ (α_ a (a' ⊗ m) b').hom) ▷ b :=
  ⟨rfl, rfl⟩

/-- A bimodule category is a left module category over the first tensor category and a right
module category over the second. -/
theorem isModuleCategory_of_bimoduleCategory {k : Type u} [Field k] {A B M : Pr.{u, u, u + 1} k}
    [MonoidalCategory A] [IsTensorCategory k A] [MonoidalCategory B] [IsTensorCategory k B]
    [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M] :
    IsLeftModuleCategory k A M ∧ IsRightModuleCategory k B M :=
  ⟨inferInstance, inferInstance⟩

/-- A second copy of the object of vector spaces, on which vector spaces act by the tensor
product from the left and trivially from the right. -/
noncomputable def vectTrivialRight (k : Type u) [Field k] : Pr.{u, u, u + 1} k :=
  vect k

/-- The left action of vector spaces on `vectTrivialRight k`: the tensor product. -/
noncomputable instance vectTrivialRightLeftAction (k : Type u) [Field k] :
    MonoidalLeftAction (vect k) (vectTrivialRight k) :=
  selfLeftAction (vect k)

/-- The right action of vector spaces on `vectTrivialRight k`: every vector space acts as the
identity functor. -/
noncomputable instance vectTrivialRightRightAction (k : Type u) [Field k] :
    MonoidalRightAction (vect k) (vectTrivialRight k) :=
  TensorCat.trivialRightAction (vect k) (vect k)

/-- A second copy of the object of vector spaces, on which vector spaces act trivially from
the left. -/
noncomputable def vectTrivialLeft (k : Type u) [Field k] : Pr.{u, u, u + 1} k :=
  vect k

/-- The left action of vector spaces on `vectTrivialLeft k`: every vector space acts as the
identity functor. -/
noncomputable instance vectTrivialLeftLeftAction (k : Type u) [Field k] :
    MonoidalLeftAction (vect k) (vectTrivialLeft k) :=
  TensorCat.trivialLeftAction (vect k) (vect k)

/-- The two trivial actions leave objects and maps of the module as they are: a vector space
`a` sends `m` to `m`, and a linear map `f` of the acting variable acts as the identity. -/
theorem trivialAction_apply (k : Type u) [Field k] {a a' : vect k} (f : a ⟶ a')
    (m : vectTrivialLeft k) (m' : vectTrivialRight k) :
    a ⊙ₗ m = m ∧ f ⊵ₗ m = 𝟙 m ∧ m' ⊙ᵣ a = m' ∧ m' ⊴ᵣ f = 𝟙 m' :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The object `vectTrivialLeft k`, on which every vector space acts as the identity functor
from the left, is not a left module category in `Pr` over vector spaces: the statement of
`not_isLeftModuleCategory_trivialLeftAction` on a named object. -/
theorem not_isLeftModuleCategory_vectTrivialLeft (k : Type u) [Field k] :
    ¬ IsLeftModuleCategory k (vect k) (vectTrivialLeft k) :=
  not_isLeftModuleCategory_trivialLeftAction k

/-- The object `vectTrivialRight k`, on which every vector space acts as the identity functor
from the right, is not a right module category in `Pr` over vector spaces: the statement of
`not_isRightModuleCategory_trivialRightAction` on a named object. -/
theorem not_isRightModuleCategory_vectTrivialRight (k : Type u) [Field k] :
    ¬ IsRightModuleCategory k (vect k) (vectTrivialRight k) :=
  not_isRightModuleCategory_trivialRightAction k

/-- No bimodule category structure in `Pr` on vector spaces, acting on themselves by the tensor
product from both sides, has a rescaled associator `c • α`, `c ≠ 1`, as middle associativity
isomorphism: a bimodule category in `Pr` carries the pentagons and triangles of a bimodule
action, and the triangle with the unit isomorphism of the left action forces `c = 1`. -/
theorem bimoduleCategory_middleAssoc_ne_smul_associator (k : Type u) [Field k] (c : k)
    (hc : c ≠ 1) (h : BimoduleCategory (vect k) (vect k) (vect k)) :
    ¬ ∀ a m b : ModuleCat.{u} k, (h.middleAssoc a m b).hom = c • (α_ a m b).hom :=
  middleAssoc_ne_smul_associator k c hc h.toBimoduleAction

/-- With the tensor product as left action and the trivial right action, vector spaces carry
no bimodule category structure in `Pr`: the right action is not additive. -/
theorem isEmpty_bimoduleCategory_vectTrivialRight (k : Type u) [Field k] :
    IsEmpty (BimoduleCategory (vect k) (vect k) (vectTrivialRight k)) :=
  ⟨fun _ => not_isRightModuleCategory_trivialRightAction k
    (isModuleCategory_of_bimoduleCategory (A := vect k) (B := vect k)
      (M := vectTrivialRight k)).2⟩

/-- A bimodule category in `Pr` is a bimodule category in the sense of
`TensorCat.BimoduleCategory`, with the same middle associativity isomorphism. -/
theorem exists_tensorCatBimoduleCategory {k : Type u} [Field k] (A B M : Pr.{u, u, u + 1} k)
    [MonoidalCategory A] [IsTensorCategory k A] [MonoidalCategory B] [IsTensorCategory k B]
    [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M] :
    ∃ h : TensorCat.BimoduleCategory A B M, ∀ (a : A) (m : M) (b : B),
      h.middleAssocIso a m b = BimoduleAction.middleAssoc a m b :=
  ⟨{ middleAssocIso := BimoduleAction.middleAssoc
     middleAssocIso_hom_naturality := fun {c c' m m' d d'} f g h => by
      have h₁ := BimoduleAction.middleAssoc_naturality_left (B := B) f m d
      have h₂ := BimoduleAction.middleAssoc_naturality_mid (A := A) (B := B) c' g d
      have h₃ := BimoduleAction.middleAssoc_naturality_right (A := A) c' m' h
      rw [MonoidalRightAction.actionHom_def, MonoidalLeftAction.actionHom_def,
        MonoidalRightAction.comp_actionHomLeft, Category.assoc, Category.assoc, h₃,
        reassoc_of% h₂, reassoc_of% h₁, MonoidalLeftAction.actionHom_def,
        MonoidalRightAction.actionHom_def, MonoidalLeftAction.actionHomRight_comp]
     pentagon_left := fun c c' m d => (BimoduleAction.pentagon_left c c' m d).symm
     pentagon_right := fun c m d d' => BimoduleAction.pentagon_right c m d d'
     triangle_left := fun m d => BimoduleAction.triangle_left m d
     triangle_right := fun c m => BimoduleAction.triangle_right c m }, fun _ _ _ => rfl⟩

/-! ### Balanced functors -/

/-- The tensor product of vector spaces is balanced over vector spaces: the balancing
`(m ⊗ a) ⊗ n ≅ m ⊗ (a ⊗ n)` is the associator. -/
noncomputable def tensorBalanced (k : Type u) [Field k] :
    BalancedFunctor (vect k) (vect k) (vect k) (vect k) where
  functor := tensorBifunctor k
  isBilinearCocontinuous := isBilinearCocontinuous_tensorBifunctor k
  balancing m a n := α_ m a n
  naturality_left f a n := associator_naturality_left (C := ModuleCat.{u} k) f a n
  naturality_mid m _ _ g n := associator_naturality_middle (C := ModuleCat.{u} k) m g n
  naturality_right m a _ _ h := associator_naturality_right (C := ModuleCat.{u} k) m a h
  balancing_assoc m a a' n := by
    have h := pentagon (C := ModuleCat.{u} k) m a a' n
    exact ((inv_hom_whiskerRight_assoc (α_ m a a') n _).symm.trans
      (congrArg ((α_ m a a').inv ▷ n ≫ ·) h)).trans rfl
  balancing_unit m n := triangle (C := ModuleCat.{u} k) m n

/-- The values of `tensorBalanced`: the functor is the tensor product and the balancing is the
associator. -/
theorem tensorBalanced_balancing (k : Type u) [Field k] (m a n : ModuleCat.{u} k) :
    (((tensorBalanced k).functor.obj m).obj n : ModuleCat.{u} k) = m ⊗ n ∧
      (tensorBalanced k).balancing m a n = α_ m a n :=
  ⟨rfl, rfl⟩

section

variable {k : Type u} [Field k] {A M N E : Pr.{u, u, u + 1} k} [MonoidalCategory A]
  [IsTensorCategory k A] [MonoidalRightAction A M] [MonoidalLeftAction A N]
  [IsRightModuleCategory k A M] [IsLeftModuleCategory k A N]

/-- The balancing of a balanced functor at the unit object is determined by the unit
isomorphisms of the two actions. -/
theorem balancing_unit_hom (F : BalancedFunctor A M N E) (m : M) (n : N) :
    (F.balancing m (𝟙_ A) n).hom =
      (F.functor.map (ρᵣ m).hom).app n ≫ (F.functor.obj m).map (λₗ n).inv := by
  rw [← F.balancing_unit, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, Functor.map_id,
    Category.comp_id]

/-- The functor of a balanced functor is additive in each variable: it sends zero morphisms
of either variable to zero. -/
theorem map_zero_app (F : BalancedFunctor A M N E) (m m' : M) (n n' : N) :
    (F.functor.map (0 : m ⟶ m')).app n = 0 ∧ (F.functor.obj m).map (0 : n ⟶ n') = 0 := by
  obtain ⟨h₁, -⟩ := F.isBilinearCocontinuous.2 n
  obtain ⟨h₂, -⟩ := F.isBilinearCocontinuous.1 m
  exact ⟨(F.functor.flip.obj n).map_zero m m', (F.functor.obj m).map_zero n n'⟩

/-- Composing a balanced functor with a 1-morphism of `Pr` gives a balanced functor, whose
balancing is the image of the balancing. -/
def postcomp (F : BalancedFunctor A M N E) {E' : Pr.{u, u, u + 1} k} (G : E ⟶ E') :
    BalancedFunctor A M N E' where
  functor := (precomp F.functor E').obj G
  isBilinearCocontinuous := isBilinearCocontinuous_precomp_obj F.functor F.isBilinearCocontinuous G
  balancing m a n := G.functor.mapIso (F.balancing m a n)
  naturality_left f a n :=
    (G.functor.map_comp _ _).symm.trans ((congrArg G.functor.map (F.naturality_left f a n)).trans
      (G.functor.map_comp _ _))
  naturality_mid m _ _ g n :=
    (G.functor.map_comp _ _).symm.trans ((congrArg G.functor.map (F.naturality_mid m g n)).trans
      (G.functor.map_comp _ _))
  naturality_right m a _ _ h :=
    (G.functor.map_comp _ _).symm.trans ((congrArg G.functor.map (F.naturality_right m a h)).trans
      (G.functor.map_comp _ _))
  balancing_assoc m a a' n :=
    (G.functor.map_comp _ _).symm.trans
      ((congrArg G.functor.map (F.balancing_assoc m a a' n)).trans
        ((G.functor.map_comp _ _).trans (congrArg (_ ≫ ·) (G.functor.map_comp _ _))))
  balancing_unit m n :=
    (G.functor.map_comp _ _).symm.trans (congrArg G.functor.map (F.balancing_unit m n))

/-- A balanced functor in `Pr` is a balanced functor in the sense of
`TensorCat.BalancedFunctor`, with the same functor and the same balancing: a cocontinuous
functor is right exact. -/
def toTensorCat (F : BalancedFunctor A M N E) : TensorCat.BalancedFunctor k A M N E where
  functor := F.functor
  isRightExactBilinear :=
    ⟨fun m => by
      obtain ⟨h₁, h₂, h₃⟩ := F.isBilinearCocontinuous.1 m
      exact ⟨h₁, h₂, inferInstance⟩,
    fun n => by
      obtain ⟨h₁, h₂, h₃⟩ := F.isBilinearCocontinuous.2 n
      exact ⟨h₁, h₂, inferInstance⟩⟩
  balancing := F.balancing
  balancing_naturality {m m' c c' n n'} f g h := by
    have h₁ := F.naturality_left f c n
    have h₂ := F.naturality_mid m' g n
    have h₃ := F.naturality_right m' c' h
    rw [MonoidalRightAction.actionHom_def, Functor.map_comp, NatTrans.comp_app, Category.assoc,
      h₃, reassoc_of% h₂, reassoc_of% h₁, MonoidalLeftAction.actionHom_def, Functor.map_comp]
  pentagon m c c' n := (F.balancing_assoc m c c' n).symm
  triangle := F.balancing_unit

/-- The functor and the balancing of `toTensorCat F` are those of `F`. -/
theorem toTensorCat_balancing (F : BalancedFunctor A M N E) (m : M) (a : A) (n : N) :
    (toTensorCat F).functor = F.functor ∧ (toTensorCat F).balancing m a n = F.balancing m a n :=
  ⟨rfl, rfl⟩

end

/-- No balanced functor over vector spaces has the projection `(m, n) ↦ m` as its functor:
the projection is not additive in the second variable. -/
theorem functor_ne_const (k : Type u) [Field k]
    (F : BalancedFunctor (vect k) (vect k) (vect k) (vect k)) :
    F.functor ≠ Functor.const (ModuleCat.{u} k) := by
  intro h
  have h₁ := (map_zero_app F (ModuleCat.of k k) (ModuleCat.of k k) (ModuleCat.of k k)
    (ModuleCat.of k k)).2
  rw [h] at h₁
  exact PrTensorLemmas.id_moduleCat_unit_ne_zero k h₁

/-! ### Natural transformations that intertwine balancings -/

/-- The identity of the functor of a balanced functor intertwines its balancing with
itself. -/
theorem isBalancedNatTrans_id {k : Type u} [Field k] {A M N E : Pr.{u, u, u + 1} k}
    [MonoidalCategory A] [IsTensorCategory k A] [MonoidalRightAction A M]
    [MonoidalLeftAction A N] [IsRightModuleCategory k A M] [IsLeftModuleCategory k A N]
    (F : BalancedFunctor A M N E) :
    IsBalancedNatTrans A (𝟙 F.functor) F.balancing F.balancing := fun m a n => by
  simp

/-- Natural transformations that intertwine balancings compose. -/
theorem isBalancedNatTrans_comp {k : Type u} [Field k] {A M N E : Pr.{u, u, u + 1} k}
    [MonoidalCategory A] [MonoidalRightAction A M] [MonoidalLeftAction A N]
    {P Q R : M ⥤ N ⥤ E} {η : P ⟶ Q} {θ : Q ⟶ R}
    {β : ∀ (m : M) (a : A) (n : N), (P.obj (m ⊙ᵣ a)).obj n ≅ (P.obj m).obj (a ⊙ₗ n)}
    {β' : ∀ (m : M) (a : A) (n : N), (Q.obj (m ⊙ᵣ a)).obj n ≅ (Q.obj m).obj (a ⊙ₗ n)}
    {β'' : ∀ (m : M) (a : A) (n : N), (R.obj (m ⊙ᵣ a)).obj n ≅ (R.obj m).obj (a ⊙ₗ n)}
    (h : IsBalancedNatTrans A η β β') (h' : IsBalancedNatTrans A θ β' β'') :
    IsBalancedNatTrans A (η ≫ θ) β β'' := fun m a n => by
  rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app,
    ← Category.assoc, h m a n, Category.assoc, h' m a n, Category.assoc]

section

variable {k : Type u} [Field k] {A M N E : Pr.{u, u, u + 1} k} [MonoidalCategory A]
  [MonoidalRightAction A M] [MonoidalLeftAction A N]

/-- The zero transformation intertwines any two families of isomorphisms: a transformation
that intertwines balancings need not be invertible. -/
theorem isBalancedNatTrans_zero {P Q : M ⥤ N ⥤ E}
    (β : ∀ (m : M) (a : A) (n : N), (P.obj (m ⊙ᵣ a)).obj n ≅ (P.obj m).obj (a ⊙ₗ n))
    (β' : ∀ (m : M) (a : A) (n : N), (Q.obj (m ⊙ᵣ a)).obj n ≅ (Q.obj m).obj (a ⊙ₗ n)) :
    IsBalancedNatTrans A (0 : P ⟶ Q) β β' := by
  intro m a n
  simp

/-- An invertible transformation carries a family of isomorphisms to at most one family: two
families that it intertwines with the same one are equal. -/
theorem isBalancedNatTrans_unique {P Q : M ⥤ N ⥤ E} (e : P ≅ Q)
    (β : ∀ (m : M) (a : A) (n : N), (P.obj (m ⊙ᵣ a)).obj n ≅ (P.obj m).obj (a ⊙ₗ n))
    (β' β'' : ∀ (m : M) (a : A) (n : N), (Q.obj (m ⊙ᵣ a)).obj n ≅ (Q.obj m).obj (a ⊙ₗ n))
    (h : IsBalancedNatTrans A e.hom β β') (h' : IsBalancedNatTrans A e.hom β β'') :
    β' = β'' := by
  funext m a n
  ext
  exact (cancel_epi ((e.app (m ⊙ᵣ a)).app n).hom).1 ((h m a n).symm.trans (h' m a n))

/-- Whiskering a balanced functor `F` with a 2-morphism `θ : G ⟶ G'` of `Pr` gives a
transformation that intertwines the balancings of `postcomp F G` and `postcomp F G'`. -/
theorem isBalancedNatTrans_precomp_map [IsTensorCategory k A] [IsRightModuleCategory k A M]
    [IsLeftModuleCategory k A N] (F : BalancedFunctor A M N E) {E' : Pr.{u, u, u + 1} k}
    {G G' : E ⟶ E'} (θ : G ⟶ G') :
    IsBalancedNatTrans A ((precomp F.functor E').map θ) (postcomp F G).balancing
      (postcomp F G').balancing :=
  fun m a n => (show G.functor ⟶ G'.functor from θ).naturality (F.balancing m a n).hom

end

/-- A scalar that fixes an isomorphism between vector spaces isomorphic to the ground field
is `1`. -/
theorem eq_one_of_smul_iso_hom_eq {k : Type u} [Field k] {c : k} {X Y : ModuleCat.{u} k}
    (f : X ≅ Y) (g : X ≅ 𝟙_ (ModuleCat.{u} k)) (h : c • f.hom = f.hom) : c = 1 := by
  by_contra hc
  have h₁ : (c - 1) • f.hom = 0 := by rw [sub_smul, one_smul, h, sub_self]
  have h₂ : f.hom = 0 := (smul_eq_zero.1 h₁).resolve_left (sub_ne_zero.2 hc)
  have h₃ : 𝟙 X = 0 := by rw [← f.hom_inv_id, h₂, zero_comp]
  have h₄ : 𝟙 (𝟙_ (ModuleCat.{u} k)) = 0 := by
    rw [← g.inv_hom_id, ← Category.id_comp g.hom, h₃, zero_comp, comp_zero]
  exact PrTensorLemmas.id_moduleCat_unit_ne_zero k h₄

/-- The identity of the tensor product of vector spaces intertwines the associator with a
family of isomorphisms `c • α` exactly when `c = 1`. -/
theorem isBalancedNatTrans_id_smul_associator_iff (k : Type u) [Field k] (c : k)
    (β : ∀ m a n : ModuleCat.{u} k, (m ⊗ a) ⊗ n ≅ m ⊗ (a ⊗ n))
    (hβ : ∀ m a n, (β m a n).hom = c • (α_ m a n).hom) :
    IsBalancedNatTrans (vect k) (𝟙 (tensorBalanced k).functor) (tensorBalanced k).balancing β ↔
      c = 1 := by
  constructor
  · intro h
    have h₁ := h (𝟙_ (ModuleCat.{u} k)) (𝟙_ (ModuleCat.{u} k)) (𝟙_ (ModuleCat.{u} k))
    refine eq_one_of_smul_iso_hom_eq (α_ (𝟙_ (ModuleCat.{u} k)) (𝟙_ (ModuleCat.{u} k))
      (𝟙_ (ModuleCat.{u} k))) (ρ_ _ ≪≫ ρ_ _) ?_
    rw [← hβ]
    exact (Category.id_comp _).symm.trans (h₁.symm.trans (Category.comp_id _))
  · rintro rfl m a n
    have h₁ := hβ m a n
    rw [one_smul] at h₁
    exact (Category.comp_id _).trans (h₁.symm.trans (Category.id_comp _).symm)

/-- No balanced functor is isomorphic, by a natural isomorphism that intertwines the
balancings, to the tensor product of vector spaces with a rescaled associator `c • α`,
`c ≠ 1`, as balancing: the compatibility of a balancing with the unit isomorphisms of the two
actions fixes its scale. -/
theorem not_isBalancedNatTrans_smul_associator (k : Type u) [Field k] (c : k) (hc : c ≠ 1)
    (F : BalancedFunctor (vect k) (vect k) (vect k) (vect k))
    (e : F.functor ≅ tensorBifunctor k)
    (β : ∀ m a n : ModuleCat.{u} k, (m ⊗ a) ⊗ n ≅ m ⊗ (a ⊗ n))
    (hβ : ∀ m a n, (β m a n).hom = c • (α_ m a n).hom) :
    ¬ IsBalancedNatTrans (vect k) e.hom F.balancing β := by
  intro h
  have h₁ := h (𝟙_ (ModuleCat.{u} k)) (𝟙_ (ModuleCat.{u} k)) (𝟙_ (ModuleCat.{u} k))
  have h₂ := F.balancing_unit (𝟙_ (ModuleCat.{u} k)) (𝟙_ (ModuleCat.{u} k))
  have n₁ := (e.hom.app (𝟙_ (ModuleCat.{u} k))).naturality (λ_ (𝟙_ (ModuleCat.{u} k))).hom
  have n₂ := congrArg (fun t => t.app (𝟙_ (ModuleCat.{u} k)))
    (e.hom.naturality (ρ_ (𝟙_ (ModuleCat.{u} k))).hom)
  have a₁ := congrArg (· ≫ 𝟙_ (ModuleCat.{u} k) ◁ (λ_ (𝟙_ (ModuleCat.{u} k))).hom) h₁
  have a₂ := congrArg ((F.balancing (𝟙_ (ModuleCat.{u} k)) (𝟙_ (ModuleCat.{u} k))
    (𝟙_ (ModuleCat.{u} k))).hom ≫ ·) n₁
  have a₃ := congrArg (· ≫ (e.hom.app (𝟙_ (ModuleCat.{u} k))).app (𝟙_ (ModuleCat.{u} k))) h₂
  simp only [Category.assoc] at a₁ a₂ a₃
  have key : (e.hom.app (𝟙_ (ModuleCat.{u} k) ⊗ 𝟙_ (ModuleCat.{u} k))).app
        (𝟙_ (ModuleCat.{u} k)) ≫
      ((β (𝟙_ (ModuleCat.{u} k)) (𝟙_ (ModuleCat.{u} k)) (𝟙_ (ModuleCat.{u} k))).hom ≫
        𝟙_ (ModuleCat.{u} k) ◁ (λ_ (𝟙_ (ModuleCat.{u} k))).hom) =
      (e.hom.app (𝟙_ (ModuleCat.{u} k) ⊗ 𝟙_ (ModuleCat.{u} k))).app (𝟙_ (ModuleCat.{u} k)) ≫
        (ρ_ (𝟙_ (ModuleCat.{u} k))).hom ▷ 𝟙_ (ModuleCat.{u} k) :=
    a₁.symm.trans (a₂.symm.trans (a₃.trans n₂))
  have h₃ : (β (𝟙_ (ModuleCat.{u} k)) (𝟙_ (ModuleCat.{u} k)) (𝟙_ (ModuleCat.{u} k))).hom ≫
      𝟙_ (ModuleCat.{u} k) ◁ (λ_ (𝟙_ (ModuleCat.{u} k))).hom =
      (ρ_ (𝟙_ (ModuleCat.{u} k))).hom ▷ 𝟙_ (ModuleCat.{u} k) := by
    exact (Iso.cancel_iso_hom_left ((e.app (𝟙_ (ModuleCat.{u} k) ⊗ 𝟙_ (ModuleCat.{u} k))).app
      (𝟙_ (ModuleCat.{u} k))) _ _).1 key
  rw [hβ, Linear.smul_comp, triangle] at h₃
  exact hc (eq_one_of_smul_iso_hom_eq
    (whiskerRightIso (ρ_ (𝟙_ (ModuleCat.{u} k))) (𝟙_ (ModuleCat.{u} k)))
    (whiskerRightIso (ρ_ (𝟙_ (ModuleCat.{u} k))) (𝟙_ (ModuleCat.{u} k)) ≪≫ ρ_ _) h₃)

/-! ### The relative tensor product -/

section

variable {k : Type u} [Field k] {A M N E : Pr.{u, u, u + 1} k} [MonoidalCategory A]
  [IsTensorCategory k A] [MonoidalRightAction A M] [MonoidalLeftAction A N]
  [IsRightModuleCategory k A M] [IsLeftModuleCategory k A N]

/-- The unit law `A ⊠_A N ≃ N`: a left module category is the relative tensor product of the
regular right module with itself, the universal functor being the action, balanced by the
associativity constraint of the action. -/
theorem exists_relativeTensor_regular (A N : Pr.{u, u, u + 1} k) [MonoidalCategory A]
    [IsTensorCategory k A] [MonoidalLeftAction A N] [IsLeftModuleCategory k A N] :
    letI : IsRightModuleCategory k A A := RelativeUnit.isRightModuleCategory_self
    ∃ T : RelativeDeligneKellyTensor A A N, T.pt = N ∧
      (∀ (a : A) (n : N), HEq ((T.ι.functor.obj a).obj n) (a ⊙ₗ n)) ∧
      ∀ (m a : A) (n : N), HEq (T.ι.balancing m a n) (αₗ m a n) :=
  ⟨RelativeUnit.regularTensor A N, rfl, fun _ _ => HEq.rfl, fun _ _ _ => HEq.rfl⟩

/-- A transformation between two functors induced from a relative tensor product intertwines
the balancings exactly when it is induced by one transformation out of the product. -/
theorem isBalancedNatTrans_iff_induced (T : RelativeDeligneKellyTensor A M N)
    (F F' : T.pt ⟶ E) (η : (precomp T.ι.functor E).obj F ⟶ (precomp T.ι.functor E).obj F') :
    IsBalancedNatTrans A η (fun m a n => F.functor.mapIso (T.ι.balancing m a n))
        (fun m a n => F'.functor.mapIso (T.ι.balancing m a n)) ↔
      ∃! θ : F ⟶ F', (precomp T.ι.functor E).map θ = η :=
  ⟨T.existsUnique_hom E F F' η, fun ⟨θ, hθ, _⟩ => hθ ▸ fun m a n =>
    (show F.functor ⟶ F'.functor from θ).naturality (T.ι.balancing m a n).hom⟩

/-- Two relative tensor products of the same modules are equivalent, by an equivalence that
carries one universal functor to the other. -/
theorem relativeTensor_unique (T T' : RelativeDeligneKellyTensor A M N) :
    ∃ (F : T.pt ⟶ T'.pt) (G : T'.pt ⟶ T.pt),
      Nonempty ((precomp T.ι.functor T'.pt).obj F ≅ T'.ι.functor) ∧
      Nonempty (F ≫ G ≅ 𝟙 T.pt) ∧ Nonempty (G ≫ F ≅ 𝟙 T'.pt) :=
  RelativeUnit.exists_equivalence T T'

/-- A transformation that intertwines balancings is a balanced transformation in the sense of
`TensorCat.BalancedFunctor.Hom`, and conversely. -/
theorem isBalancedNatTrans_iff_hom (F G : BalancedFunctor A M N E) (η : F.functor ⟶ G.functor) :
    IsBalancedNatTrans A η F.balancing G.balancing ↔
      ∃ φ : TensorCat.BalancedFunctor.Hom (toTensorCat F) (toTensorCat G), φ.natTrans = η :=
  ⟨fun h => ⟨⟨η, h⟩, rfl⟩, fun ⟨φ, hφ⟩ => hφ ▸ φ.comm⟩

end

/-- Vector spaces have a relative tensor product with themselves over vector spaces, namely
vector spaces with the tensor product. -/
theorem exists_relativeTensor_vect (k : Type u) [Field k] :
    ∃ T : RelativeDeligneKellyTensor (vect k) (vect k) (vect k), T.pt = vect k :=
  ⟨RelativeUnit.regularTensor (vect k) (vect k), rfl⟩

/-- No relative tensor product of vector spaces with themselves sends the pair of lines to a
zero object: the zero functor is not universal, although it is balanced. -/
theorem not_isZero_relativeTensor_vect (k : Type u) [Field k]
    (T : RelativeDeligneKellyTensor (vect k) (vect k) (vect k)) :
    ¬ IsZero ((T.ι.functor.obj (𝟙_ (ModuleCat.{u} k))).obj (𝟙_ (ModuleCat.{u} k))) := by
  intro h
  obtain ⟨F, e, -⟩ := T.exists_iso (vect k) (tensorBalanced k)
  have : F.functor.Additive := F.additive
  have h₁ := (F.functor.map_isZero h).of_iso
    ((e.app (𝟙_ (ModuleCat.{u} k))).app (𝟙_ (ModuleCat.{u} k))).symm
  have h₂ : IsZero (𝟙_ (ModuleCat.{u} k)) :=
    h₁.of_iso (λ_ (𝟙_ (ModuleCat.{u} k))).symm
  exact PrTensorLemmas.id_moduleCat_unit_ne_zero k (h₂.eq_of_src _ _)

/-! ### Module functors -/

section

variable {k : Type u} [Field k] {A B : Pr.{u, u, u + 1} k} [MonoidalCategory A]
  [IsTensorCategory k A] [MonoidalCategory B] [IsTensorCategory k B]

/-- The identity 1-morphism of a left module category is a left module functor, with identities
as lineator. -/
def idLeftModuleFunctor (M : Pr.{u, u, u + 1} k) [MonoidalLeftAction A M]
    [IsLeftModuleCategory k A M] : LeftModuleFunctor A M M :=
  @LeftModuleFunctor.mk k _ A _ _ M M _ _ _ _ (𝟙 M)
    { μₗ := fun a m => 𝟙 (a ⊙ₗ m)
      δₗ := fun a m => 𝟙 (a ⊙ₗ m)
      μₗ_comp_δₗ := fun _ _ => Category.id_comp _
      δₗ_comp_μₗ := fun _ _ => Category.id_comp _ }

/-- The identity 1-morphism of a right module category is a right module functor, with
identities as lineator. -/
def idRightModuleFunctor (M : Pr.{u, u, u + 1} k) [MonoidalRightAction B M]
    [IsRightModuleCategory k B M] : RightModuleFunctor B M M :=
  @RightModuleFunctor.mk k _ B _ _ M M _ _ _ _ (𝟙 M)
    { μᵣ := fun m b => 𝟙 (m ⊙ᵣ b)
      δᵣ := fun m b => 𝟙 (m ⊙ᵣ b)
      μᵣ_comp_δᵣ := fun _ _ => Category.id_comp _
      δᵣ_comp_μᵣ := fun _ _ => Category.id_comp _ }

/-- The identity 1-morphism of a bimodule category is a bimodule functor. -/
def idBimoduleFunctor (M : Pr.{u, u, u + 1} k) [MonoidalLeftAction A M]
    [MonoidalRightAction B M] [BimoduleCategory A B M] : BimoduleFunctor A B M M :=
  @BimoduleFunctor.mk k _ A B _ _ _ _ M M _ _ _ _ _ _ (idLeftModuleFunctor M)
    (idRightModuleFunctor (B := B) M).rightLinear (fun a m b => by
      change 𝟙 _ ⊵ᵣ b ≫ 𝟙 _ ≫ (BimoduleAction.middleAssoc a m b).hom =
        (BimoduleAction.middleAssoc a m b).hom ≫ a ⊴ₗ 𝟙 _ ≫ 𝟙 _
      simp)

/-- The lineators of the identity module functors are identities. -/
theorem idModuleFunctor_μ (M : Pr.{u, u, u + 1} k) [MonoidalLeftAction A M]
    [MonoidalRightAction B M] [BimoduleCategory A B M] (a : A) (m : M) (b : B) :
    μₗ (idLeftModuleFunctor (A := A) M).functor a m = 𝟙 (a ⊙ₗ m) ∧
      μᵣ (idRightModuleFunctor (B := B) M).functor m b = 𝟙 (m ⊙ᵣ b) ∧
      (idBimoduleFunctor (A := A) (B := B) M).functor = 𝟭 M :=
  ⟨rfl, rfl, rfl⟩

/-- The lineator of a left module functor at the unit object is determined by the unit
isomorphisms of the two actions, and every lineator is invertible. -/
theorem μₗ_unit {M N : Pr.{u, u, u + 1} k} [MonoidalLeftAction A M] [MonoidalLeftAction A N]
    [IsLeftModuleCategory k A M] [IsLeftModuleCategory k A N] (F : LeftModuleFunctor A M N)
    (a : A) (m : M) :
    μₗ F.functor (𝟙_ A) m = (λₗ (F.functor.obj m)).hom ≫ F.functor.map (λₗ m).inv ∧
      IsIso (μₗ F.functor a m) := by
  refine ⟨?_, inferInstance⟩
  rw [μₗ_unitality F.functor m, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
    Functor.map_id, Category.comp_id]

/-- The lineator of a right module functor at the unit object is determined by the unit
isomorphisms of the two actions, and every lineator is invertible. -/
theorem μᵣ_unit {M N : Pr.{u, u, u + 1} k} [MonoidalRightAction B M] [MonoidalRightAction B N]
    [IsRightModuleCategory k B M] [IsRightModuleCategory k B N] (F : RightModuleFunctor B M N)
    (m : M) (b : B) :
    μᵣ F.functor m (𝟙_ B) = (ρᵣ (F.functor.obj m)).hom ≫ F.functor.map (ρᵣ m).inv ∧
      IsIso (μᵣ F.functor m b) := by
  refine ⟨?_, inferInstance⟩
  rw [μᵣ_unitality F.functor m, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
    Functor.map_id, Category.comp_id]

/-- A left module functor commutes with the action on objects, up to isomorphism: so a functor
that only has comparison morphisms `a ⊙ₗ F m ⟶ F (a ⊙ₗ m)` need not be one. -/
theorem nonempty_leftAction_obj_iso {M N : Pr.{u, u, u + 1} k} [MonoidalLeftAction A M]
    [MonoidalLeftAction A N] [IsLeftModuleCategory k A M] [IsLeftModuleCategory k A N]
    (F : LeftModuleFunctor A M N) (a : A) (m : M) :
    Nonempty (a ⊙ₗ F.functor.obj m ≅ F.functor.obj (a ⊙ₗ m)) :=
  ⟨Functor.LeftLinear.μₗIso F.functor a m⟩

/-- A right module functor commutes with the action on objects, up to isomorphism: so a functor
that only has comparison morphisms `F m ⊙ᵣ b ⟶ F (m ⊙ᵣ b)` need not be one. -/
theorem nonempty_rightAction_obj_iso {M N : Pr.{u, u, u + 1} k} [MonoidalRightAction B M]
    [MonoidalRightAction B N] [IsRightModuleCategory k B M] [IsRightModuleCategory k B N]
    (F : RightModuleFunctor B M N) (m : M) (b : B) :
    Nonempty (F.functor.obj m ⊙ᵣ b ≅ F.functor.obj (m ⊙ᵣ b)) :=
  ⟨Functor.RightLinear.μᵣIso F.functor m b⟩

end

/-- Tensoring on the right with a vector space `V`, a 1-morphism of `Pr` from vector spaces to
themselves. -/
noncomputable def tensorRightHom (k : Type u) [Field k] (V : ModuleCat.{u} k) :
    vect k ⟶ vect k :=
  @Pr.Hom.mk k _ (vect k) (vect k) (show ModuleCat.{u} k ⥤ ModuleCat.{u} k from tensorRight V)
    (inferInstance : (tensorRight V).Additive) (inferInstance : (tensorRight V).Linear k)
    (PrTensorLemmas.preservesColimits_tensorRight_moduleCat k V)

/-- Tensoring on the right with `V` is a left module functor of vector spaces: it commutes
with the left action through the associator `a ⊗ (m ⊗ V) ≅ (a ⊗ m) ⊗ V`. -/
noncomputable def tensorRightLeftModuleFunctor (k : Type u) [Field k] (V : ModuleCat.{u} k) :
    LeftModuleFunctor (vect k) (vect k) (vect k) :=
  @LeftModuleFunctor.mk k _ (vect k) _ _ (vect k) (vect k) _ _ _ _ (tensorRightHom k V)
    (show (tensorRight V).LeftLinear (ModuleCat.{u} k) from
      { μₗ := fun a m => (α_ a m V).inv
        δₗ := fun a m => (α_ a m V).hom
        μₗ_comp_δₗ := fun _ _ => Iso.inv_hom_id _
        δₗ_comp_μₗ := fun _ _ => Iso.hom_inv_id _ })

/-- Tensoring on the left with `V` is a right module functor of vector spaces: it commutes
with the right action through the associator `(V ⊗ m) ⊗ b ≅ V ⊗ (m ⊗ b)`. -/
noncomputable def tensorLeftRightModuleFunctor (k : Type u) [Field k] (V : ModuleCat.{u} k) :
    RightModuleFunctor (vect k) (vect k) (vect k) :=
  @RightModuleFunctor.mk k _ (vect k) _ _ (vect k) (vect k) _ _ _ _ (tensorHom k V)
    (show (tensorLeft V).RightLinear (ModuleCat.{u} k) from
      { μᵣ := fun m b => (α_ V m b).hom
        δᵣ := fun m b => (α_ V m b).inv
        μᵣ_comp_δᵣ := fun _ _ => Iso.hom_inv_id _
        δᵣ_comp_μᵣ := fun _ _ => Iso.inv_hom_id _ })

/-- The lineators of the two module functors given by tensoring with `V` are associators. -/
theorem tensorModuleFunctor_μ (k : Type u) [Field k] (V : ModuleCat.{u} k) (a m : vect k) :
    μₗ (tensorRightLeftModuleFunctor k V).functor a m = (α_ (a : ModuleCat.{u} k) m V).inv ∧
      μᵣ (tensorLeftRightModuleFunctor k V).functor m a = (α_ V (m : ModuleCat.{u} k) a).hom :=
  ⟨rfl, rfl⟩

section

open PrTensor.CyclicRep

/-- Representations of the cyclic group of order three over the field with seven elements are a
tensor category in `Pr`. -/
instance cyclicIsTensorCategory : IsTensorCategory (ZMod 7) PrTensor.CyclicRep.category :=
  ⟨⟨fun a => ⟨(curriedTensor_obj a).1, (curriedTensor_obj a).2⟩,
    fun b => ⟨(curriedTensor_flip_obj b).1, (curriedTensor_flip_obj b).2⟩⟩⟩

/-- These representations are a left module category over themselves. -/
instance cyclicIsLeftModuleCategory :
    IsLeftModuleCategory (ZMod 7) PrTensor.CyclicRep.category PrTensor.CyclicRep.category :=
  ⟨⟨fun a => ⟨(curriedTensor_obj a).1, (curriedTensor_obj a).2⟩,
    fun b => ⟨(curriedTensor_flip_obj b).1, (curriedTensor_flip_obj b).2⟩⟩⟩

/-- These representations are a right module category over themselves. -/
instance cyclicIsRightModuleCategory :
    IsRightModuleCategory (ZMod 7) PrTensor.CyclicRep.category PrTensor.CyclicRep.category :=
  ⟨⟨fun a => ⟨(curriedTensor_obj a).1, (curriedTensor_obj a).2⟩,
    fun b => ⟨(curriedTensor_flip_obj b).1, (curriedTensor_flip_obj b).2⟩⟩⟩

/-- These representations are a bimodule category over themselves, with the associator. -/
instance cyclicBimoduleCategory : BimoduleCategory PrTensor.CyclicRep.category
    PrTensor.CyclicRep.category PrTensor.CyclicRep.category where
  middleAssoc a m b := α_ a m b
  middleAssoc_naturality_left := by intros; simp
  middleAssoc_naturality_mid := by intros; simp
  middleAssoc_naturality_right := by intros; simp
  pentagon_left := by intros; simp
  pentagon_right := by intros; simp
  triangle_left := by intros; simp
  triangle_right := by intros; simp

/-- The identity of these representations with the lineator given by `1 + g`, `g` a generator of
the group, is a left module functor. -/
noncomputable def cyclicTwistedLeftModuleFunctor : LeftModuleFunctor PrTensor.CyclicRep.category
    PrTensor.CyclicRep.category PrTensor.CyclicRep.category :=
  @LeftModuleFunctor.mk _ _ PrTensor.CyclicRep.category _ _ PrTensor.CyclicRep.category
    PrTensor.CyclicRep.category _ _ _ _ (𝟙 PrTensor.CyclicRep.category)
    (PrTensor.twistedIdLeftLinear oneAddTwist)

/-- A left and a right module structure on one functor need not form a bimodule functor: no
bimodule functor has this left module functor beneath it and identities as right lineators. -/
theorem not_exists_bimoduleFunctor_cyclicTwisted :
    ¬ ∃ F : BimoduleFunctor PrTensor.CyclicRep.category PrTensor.CyclicRep.category
        PrTensor.CyclicRep.category PrTensor.CyclicRep.category,
      F.toLeftModuleFunctor = cyclicTwistedLeftModuleFunctor ∧
        HEq F.rightLinear (PrTensor.idRightLinear Obj) := by
  rintro ⟨⟨L, hμ⟩, hL, hR⟩
  cases hL
  cases eq_of_heq hR
  have h := hμ seven (𝟙_ Obj) seven
  refine twistedLineator_ne ?_
  change (seven ◁ oneAddTwist.inv.app (𝟙_ Obj) ≫ oneAddTwist.hom.app (seven ⊗ 𝟙_ Obj)) ▷ seven ≫
      𝟙 ((seven ⊗ 𝟙_ Obj) ⊗ seven) ≫ (α_ seven (𝟙_ Obj) seven).hom =
    (α_ seven (𝟙_ Obj) seven).hom ≫ seven ◁ 𝟙 (𝟙_ Obj ⊗ seven) ≫
      seven ◁ oneAddTwist.inv.app (𝟙_ Obj ⊗ seven) ≫
        oneAddTwist.hom.app (seven ⊗ 𝟙_ Obj ⊗ seven) at h
  simpa using h

end

end CategoryTheory.Pr.Sanity
