import Canon.CategoryTheory.Monoidal.TensorCategory.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.GradedObject.Braiding
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Finite-dimensional graded vector spaces

For an additive monoid `Λ`, usually a lattice, and a field `k`, the `Λ`-graded vector spaces of
finite total dimension, with the tensor product in which degrees add and the plain symmetry
`v ⊗ w ↦ w ⊗ v`, without signs.  This is the category of finite-dimensional representations of the
diagonalisable group with character group `Λ`.

## Main definitions

* `LanglandsStatement.FinGradedVec`: the monoidal category of these spaces.
* `LanglandsStatement.FinGradedVec.plainSymmetry`: its symmetry without signs.
* `LanglandsStatement.FinGradedVec.forgetGrading`: the underlying vector space.
* `LanglandsStatement.FinGradedVec.character`: the ground field in one degree.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Limits

namespace LanglandsStatement

variable {k : Type u} [Field k] {Λ : Type u} [AddMonoid Λ] [DecidableEq Λ]

/-- A graded vector space has finite total dimension: its parts are finite-dimensional and almost
all of them are zero.

See more: zhu-intro-affine-grassmannians p.64 -/
def IsFiniteFamily : ObjectProperty (GradedObject Λ (ModuleCat.{u} k)) := fun A =>
  (∀ l, Module.Finite k (A l)) ∧ {l | Nontrivial (A l)}.Finite

omit [AddMonoid Λ] [DecidableEq Λ] in
/-- Finite total dimension does not change under isomorphisms. -/
theorem IsFiniteFamily.of_iso {A B : GradedObject Λ (ModuleCat.{u} k)} (e : A ≅ B)
    (h : IsFiniteFamily A) : IsFiniteFamily B := by
  have e' : ∀ l, (A l : Type u) ≃ₗ[k] B l := fun l =>
    ((GradedObject.eval l).mapIso e).toLinearEquiv
  refine ⟨fun l => ?_, h.2.subset fun l hl => (e' l).toEquiv.nontrivial_congr.2 hl⟩
  have := h.1 l
  exact Module.Finite.equiv (e' l)

instance : (IsFiniteFamily (k := k) (Λ := Λ)).IsClosedUnderIsomorphisms :=
  ⟨IsFiniteFamily.of_iso⟩

omit [DecidableEq Λ] in
open GradedObject.Monoidal in
/-- A stalk of a tensor product is spanned by the images of the products of stalks. -/
theorem iSup_range_ιTensorObj_eq_top
    (A B : GradedObject (Λ) (ModuleCat.{u} k))
    (y : Λ) :
    ⨆ p : {p : Λ × Λ // p.1 + p.2 = y},
      (ιTensorObj A B p.1.1 p.1.2 y p.2).hom.range = ⊤ := by
  set P := ⨆ p : {p : Λ × Λ // p.1 + p.2 = y},
    (ιTensorObj A B p.1.1 p.1.2 y p.2).hom.range
  have h : ModuleCat.ofHom P.mkQ = 0 := by
    refine tensorObj_ext _ _ fun a b hab => ?_
    ext v
    simp only [comp_zero, ModuleCat.hom_comp, ModuleCat.hom_zero, ModuleCat.hom_ofHom,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply]
    exact (Submodule.Quotient.mk_eq_zero P).2
      (le_iSup (fun p : {p : Λ × Λ //
        p.1 + p.2 = y} => (ιTensorObj A B p.1.1 p.1.2 y p.2).hom.range) ⟨(a, b), hab⟩ ⟨v, rfl⟩)
  have h' : P.mkQ = 0 := by simpa using congrArg ModuleCat.Hom.hom h
  simpa using congrArg LinearMap.ker h'

/-- The tensor unit, the ground field in degree zero, has finite total dimension. -/
theorem isFiniteFamily_tensorUnit :
    IsFiniteFamily (k := k) (Λ := Λ) (𝟙_ (GradedObject Λ (ModuleCat.{u} k))) := by
  have hz : ∀ y : Λ, y ≠ 0 → Subsingleton
      ((𝟙_ (GradedObject (Λ) (ModuleCat.{u} k))) y) := fun y hy =>
    ModuleCat.subsingleton_of_isZero ((GradedObject.Monoidal.isInitialTensorUnitApply y hy).isZero)
  refine ⟨fun y => ?_, (Set.finite_singleton 0).subset fun y hy => ?_⟩
  · by_cases hy : y = 0
    · subst hy
      exact Module.Finite.equiv
        (GradedObject.Monoidal.tensorUnit₀ (I := Λ)
          (C := ModuleCat.{u} k)).toLinearEquiv.symm
    · have := hz y hy
      infer_instance
  · by_contra h0
    have := hz y h0
    exact not_nontrivial _ hy

/-- A tensor product of two families of finite total dimension has finite total dimension. -/
theorem IsFiniteFamily.tensor {A B : GradedObject Λ (ModuleCat.{u} k)} (hA : IsFiniteFamily A)
    (hB : IsFiniteFamily B) : IsFiniteFamily (A ⊗ B) := by
  have hz : ∀ a b, ¬ (Nontrivial (A a) ∧ Nontrivial (B b)) →
      Subsingleton ((A a ⊗ B b : ModuleCat.{u} k)) := fun a b h => by
    simp only [not_and_or, not_nontrivial_iff_subsingleton] at h
    rcases h with h | h <;>
      exact inferInstanceAs (Subsingleton (TensorProduct k (A a) (B b)))
  have hsub : ∀ y a b (hab : a + b = y), ¬ (Nontrivial (A a) ∧ Nontrivial (B b)) →
      (GradedObject.Monoidal.ιTensorObj A B a b y hab).hom.range = ⊥ := fun y a b hab h => by
    have := hz a b h
    exact LinearMap.range_eq_bot.2 (LinearMap.ext fun v => by
      rw [Subsingleton.elim v 0]; simp)
  refine ⟨fun y => ⟨?_⟩, ((hA.2.prod hB.2).image fun p => p.1 + p.2).subset fun y hy => ?_⟩
  · have hfin : {p : {p : Λ × Λ //
        p.1 + p.2 = y} | Nontrivial (A p.1.1) ∧ Nontrivial (B p.1.2)}.Finite :=
      (hA.2.prod hB.2).preimage Subtype.val_injective.injOn
    change (⊤ : Submodule k ↥((A ⊗ B) y : ModuleCat.{u} k)).FG
    rw [← iSup_range_ιTensorObj_eq_top A B y]
    suffices h : (⨆ p ∈ hfin.toFinset,
        (GradedObject.Monoidal.ιTensorObj A B p.1.1 p.1.2 y p.2).hom.range) =
        ⨆ p : {p : Λ × Λ // p.1 + p.2 = y},
          (GradedObject.Monoidal.ιTensorObj A B p.1.1 p.1.2 y p.2).hom.range by
      rw [← h]
      refine Submodule.fg_biSup _ _ fun p _ => ?_
      have := hA.1 p.1.1
      have := hB.1 p.1.2
      have : Module.Finite k ((A p.1.1 ⊗ B p.1.2 : ModuleCat.{u} k)) :=
        inferInstanceAs (Module.Finite k (TensorProduct k (A p.1.1) (B p.1.2)))
      exact Module.Finite.iff_fg.1 inferInstance
    refine le_antisymm (iSup₂_le fun p _ => le_iSup (fun p : {p : Λ ×
        Λ // p.1 + p.2 = y} =>
          (GradedObject.Monoidal.ιTensorObj A B p.1.1 p.1.2 y p.2).hom.range) p)
      (iSup_le fun p => ?_)
    by_cases hp : Nontrivial (A p.1.1) ∧ Nontrivial (B p.1.2)
    · exact le_iSup₂_of_le p (hfin.mem_toFinset.2 hp) le_rfl
    · rw [hsub _ _ _ _ hp]; exact bot_le
  · by_contra hn
    refine (not_subsingleton_iff_nontrivial.2 hy)
      ((Submodule.subsingleton_iff k).1 ⟨fun P Q => ?_⟩)
    have htop : (⊤ : Submodule k ↥((A ⊗ B) y : ModuleCat.{u} k)) = ⊥ := by
      rw [← iSup_range_ιTensorObj_eq_top A B y]
      exact iSup_eq_bot.2 fun p => hsub _ _ _ _ fun h => hn ⟨p.1, ⟨h.1, h.2⟩, p.2⟩
    exact le_antisymm (le_trans le_top (htop.le.trans bot_le))
      (le_trans le_top (htop.le.trans bot_le))

instance isMonoidal_isFiniteFamily : (IsFiniteFamily (k := k) (Λ := Λ)).IsMonoidal where
  prop_unit := isFiniteFamily_tensorUnit
  prop_tensor _ _ hA hB := IsFiniteFamily.tensor hA hB

/-- All maps of families of finite total dimension form a class closed under tensor products. -/
instance : MorphismProperty.IsMonoidalStable
    (⊤ : MorphismProperty (IsFiniteFamily (k := k) (Λ := Λ)).FullSubcategory) :=
  (MonoidalSubcategory.full IsFiniteFamily.{u}).isMonoidalStable

variable (k Λ) in
/-- The monoidal category of `Λ`-graded vector spaces over `k` of finite total dimension: the full
monoidal subcategory of all graded vector spaces on them, with the same tensor product, unit and
constraints.  Degrees add, and the unit is the ground field in degree zero.  With the symmetry
`v ⊗ w ↦ w ⊗ v`, without signs, these are the representations of finite dimension of the torus with
character lattice `Λ`.

See more: zhu-intro-affine-grassmannians p.64
Convention: the degrees may form any additive monoid; the source's case is a lattice, and the symmetry needs them commutative; the coefficients are any field `k`, in the source the `ℓ`-adic numbers. -/
abbrev FinGradedVec : Type (u + 1) :=
  (MonoidalSubcategory.mk (IsFiniteFamily (k := k) (Λ := Λ)) ⊤).obj.FullSubcategory

/-- The plain symmetry of finite-dimensional graded vector spaces: `v ⊗ w` goes to `w ⊗ v`, with no
sign, whatever the degrees of `v` and `w`.

See more: loday-vallette-algebraic-operads p.36; zhu-intro-affine-grassmannians p.62 -/
instance FinGradedVec.plainSymmetry {Λ : Type u} [AddCommMonoid Λ] [DecidableEq Λ] :
    SymmetricCategory (FinGradedVec k Λ) :=
  ObjectProperty.fullSymmetricSubcategory _

/-- Finite-dimensional graded vector spaces are braided by their plain symmetry. -/
instance {Λ : Type u} [AddCommMonoid Λ] [DecidableEq Λ] : BraidedCategory (FinGradedVec k Λ) :=
  FinGradedVec.plainSymmetry.toBraidedCategory

/-- The underlying vector space of a graded one, the sum of its parts: the functor that forgets
the grading.

See more: zhu-intro-affine-grassmannians p.64 -/
def FinGradedVec.forgetGrading {Λ : Type u} [AddMonoid Λ] [DecidableEq Λ] :
    FinGradedVec k Λ ⥤ ModuleCat.{u} k where
  obj A := ∐ (A.obj : Λ → ModuleCat.{u} k)
  map f := Limits.Sigma.map fun l => f.hom l

omit [AddMonoid Λ] in
/-- The one-dimensional space in degree `l`: the character `l`. -/
theorem isFiniteFamily_single (l : Λ) :
    IsFiniteFamily ((GradedObject.single l).obj (𝟙_ (ModuleCat.{u} k))) := by
  have hz : ∀ z, z ≠ l → Subsingleton
      ↥((GradedObject.single l).obj (𝟙_ (ModuleCat.{u} k)) z : ModuleCat.{u} k) := fun z hz =>
    ModuleCat.subsingleton_of_isZero
      (GradedObject.isInitialSingleObjApply l (𝟙_ (ModuleCat.{u} k)) z hz).isZero
  refine ⟨fun z => ?_, (Set.finite_singleton l).subset fun z hy => ?_⟩
  · by_cases h : z = l
    · exact Module.Finite.equiv
        (GradedObject.singleObjApplyIsoOfEq l (𝟙_ (ModuleCat.{u} k)) z h).toLinearEquiv.symm
    · have := hz z h
      infer_instance
  · by_contra h
    have := hz z h
    exact not_nontrivial _ hy

/-- The character `l` as a graded vector space: the ground field in degree `l`.

See more: zhu-intro-affine-grassmannians p.64 -/
def FinGradedVec.character {Λ : Type u} [AddMonoid Λ] [DecidableEq Λ] (l : Λ) : FinGradedVec k Λ :=
  ⟨(GradedObject.single l).obj (𝟙_ (ModuleCat.{u} k)), isFiniteFamily_single l⟩

end LanglandsStatement
