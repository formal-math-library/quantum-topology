import Canon.Algebra.Homology.DerivedCategory.Complex
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.Noetherian

namespace Given_7d0cbeeb

namespace GivenExample

def target : Prop :=
    (∃ (C : Type)
      (inst1 : CategoryTheory.Category.{0, 0} C),
      Nontrivial.{0} C ∧
      CategoryTheory.IsArtinianCategory.{0, 0} C) ∧
    (∃ (C : Type)
      (inst1 : CategoryTheory.Category.{0, 0} C),
      Nontrivial.{0} C ∧
      ¬ (CategoryTheory.IsArtinianCategory.{0, 0} C))

end GivenExample

namespace GivenExample

open CategoryTheory

namespace Aux

/-- In the preorder category `ℕ`, every object is Artinian. -/
theorem isArtinianObject_nat (X : ℕ) : IsArtinianObject X := by
  rw [isArtinianObject_iff_not_strictAnti]
  intro f hf
  have hg : StrictAnti (fun n : ℕ => ((f n : ℕ))) := by
    intro a b hab
    have hlt : f b < f a := hf hab
    have h1 : (f b : ℕ) ≤ (f a : ℕ) := leOfHom (Subobject.ofLE _ _ hlt.le)
    refine lt_of_le_of_ne h1 ?_
    intro heq
    have h2 : (f a : ℕ) ≤ (f b : ℕ) := heq.ge
    exact (not_le_of_gt hlt) (Subobject.le_of_comm (homOfLE h2) (Subsingleton.elim _ _))
  exact not_strictAnti_of_wellFoundedLT _ hg

/-- The preorder category `ℕ` is Artinian. -/
theorem isArtinianCategory_nat : IsArtinianCategory.{0, 0} ℕ :=
  ⟨isArtinianObject_nat⟩

/-- In the preorder category `ℤ`, the object `0` is not Artinian: the subobjects `-n ⟶ 0`
form a strictly descending chain. -/
theorem not_isArtinianObject_int_zero : ¬ IsArtinianObject (0 : ℤ) := by
  rw [isArtinianObject_iff_not_strictAnti]
  intro h
  refine h (fun n : ℕ => Subobject.mk (homOfLE (show -(n : ℤ) ≤ 0 by omega))) ?_
  intro a b hab
  have hle : Subobject.mk (homOfLE (show -(b : ℤ) ≤ 0 by omega)) ≤
      Subobject.mk (homOfLE (show -(a : ℤ) ≤ 0 by omega)) :=
    Subobject.mk_le_mk_of_comm (homOfLE (show -(b : ℤ) ≤ -(a : ℤ) by omega))
      (Subsingleton.elim _ _)
  refine lt_of_le_not_ge hle ?_
  intro hge
  have h' : -(a : ℤ) ≤ -(b : ℤ) := leOfHom (Subobject.ofMkLEMk _ _ hge)
  omega

/-- The preorder category `ℤ` is not Artinian. -/
theorem not_isArtinianCategory_int : ¬ IsArtinianCategory.{0, 0} ℤ :=
  fun h => not_isArtinianObject_int_zero (h.isArtinianObject 0)

end Aux

theorem solution : GivenExample.target :=
  ⟨⟨ℕ, Preorder.smallCategory ℕ, inferInstance, Aux.isArtinianCategory_nat⟩,
   ⟨ℤ, Preorder.smallCategory ℤ, inferInstance, Aux.not_isArtinianCategory_int⟩⟩

end GivenExample

end Given_7d0cbeeb

universe w v u

open CategoryTheory Limits ZeroObject

namespace DerivedCategory.Minus

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- `H^0(D(X)) ≅ X`: the embedding places `X` in degree `0`.
Catalogue: rt-con-embedding-module-complex-concentrated-degree-0-sanity-1. -/
theorem nonempty_homology_zero_singleFunctor_zero (X : C) :
    Nonempty ((homologyFunctor C 0).obj (Minus.ι.obj ((singleFunctor C 0).obj X)) ≅ X) :=
  ⟨(singleFunctorCompHomologyFunctorIso C 0).app X⟩

/-- `H^i(D(X)) = 0` for every `i ≠ 0`: `D(X)` is concentrated in degree `0`.
Catalogue: rt-con-embedding-module-complex-concentrated-degree-0-sanity-2. -/
theorem isZero_homology_singleFunctor_zero (X : C) (i : ℤ) (hi : i ≠ 0) :
    IsZero ((homologyFunctor C i).obj (Minus.ι.obj ((singleFunctor C 0).obj X))) := by
  change IsZero ((homologyFunctor C i).obj ((DerivedCategory.singleFunctor C 0).obj X))
  rcases lt_or_gt_of_ne hi with h | h
  · exact DerivedCategory.isZero_of_isGE _ 0 i h
  · exact DerivedCategory.isZero_of_isLE _ 0 i h

/-- `D : C ⥤ D^-(C)` is full and faithful.
Catalogue: rt-con-embedding-module-complex-concentrated-degree-0-sanity-3. -/
theorem full_and_faithful_singleFunctor_zero :
    (singleFunctor C 0).Full ∧ (singleFunctor C 0).Faithful := by
  have : (singleFunctor C 0 ⋙ Minus.ι).Full :=
    inferInstanceAs (DerivedCategory.singleFunctor C 0).Full
  have : (singleFunctor C 0 ⋙ Minus.ι).Faithful :=
    inferInstanceAs (DerivedCategory.singleFunctor C 0).Faithful
  exact ⟨Functor.Full.of_comp_faithful _ Minus.ι, Functor.Faithful.of_comp _ Minus.ι⟩

end DerivedCategory.Minus

namespace CategoryTheory

/-- Mathlib's `Artinian` is `IsArtinianCategory` together with essential smallness.
Catalogue: rt-def-artinian-abelian-category-sanity-1. -/
theorem artinian_iff_essentiallySmall_and_isArtinianCategory (C : Type u) [Category.{v} C] :
    Artinian.{v, u, w} C ↔ EssentiallySmall.{w} C ∧ IsArtinianCategory C :=
  ⟨fun _ ↦ ⟨inferInstance, ⟨fun _ ↦ inferInstance⟩⟩,
    fun ⟨h₁, h₂⟩ ↦ { toEssentiallySmall := h₁, isArtinianObject := h₂.isArtinianObject }⟩

/-- Mathlib's `Noetherian` is `IsNoetherianCategory` together with essential smallness.
Catalogue: rt-def-artinian-abelian-category-sanity-2. -/
theorem noetherian_iff_essentiallySmall_and_isNoetherianCategory (C : Type u)
    [Category.{v} C] :
    Noetherian.{v, u, w} C ↔ EssentiallySmall.{w} C ∧ IsNoetherianCategory C :=
  ⟨fun _ ↦ ⟨inferInstance, ⟨fun _ ↦ inferInstance⟩⟩,
    fun ⟨h₁, h₂⟩ ↦ { toEssentiallySmall := h₁, isNoetherianObject := h₂.isNoetherianObject }⟩

/-- In the discrete category on `Type u` every subobject is `⊤`, so `Subobject X` is a
singleton.
Catalogue: rt-def-artinian-abelian-category-sanity-3. -/
instance subsingleton_subobject_discrete_type (X : Discrete (Type u)) :
    Subsingleton (Subobject X) :=
  ⟨fun P Q ↦ by rw [Subobject.eq_top_of_isIso_arrow P, Subobject.eq_top_of_isIso_arrow Q]⟩

/-- The discrete category on `Type u`, which has a proper class of isomorphism classes and so
is not essentially small, is Artinian and Noetherian in the source's sense.
Catalogue: rt-def-artinian-abelian-category-sanity-3. -/
theorem isArtinianCategory_and_isNoetherianCategory_discrete_type :
    IsArtinianCategory (Discrete (Type u)) ∧ IsNoetherianCategory (Discrete (Type u)) :=
  ⟨⟨fun _ ↦ ObjectProperty.is_of_prop _ Finite.to_wellFoundedLT⟩,
    ⟨fun _ ↦ ObjectProperty.is_of_prop _ Finite.to_wellFoundedGT⟩⟩

/-- In an Artinian abelian category every nonzero object has a simple subobject.
Catalogue: rt-def-artinian-abelian-category-sanity-4. -/
theorem IsArtinianCategory.exists_simple_subobject {C : Type u} [Category.{v} C] [Abelian C]
    [IsArtinianCategory C] {X : C} (h : ¬ IsZero X) : ∃ Y : Subobject X, Simple (Y : C) :=
  CategoryTheory.exists_simple_subobject h

end CategoryTheory

namespace CategoryTheory

/-- The preorder category `ℤ` is Noetherian: the subobjects of `x` are the `y ≤ x`, and a
strictly ascending chain of integers bounded above by `x` cannot go on for ever. Its subobject
lattices are infinite, so the chain condition does not hold vacuously.
Catalogue: rt-def-artinian-abelian-category-sanity-5. -/
theorem isNoetherianCategory_int : IsNoetherianCategory.{0, 0} ℤ := by
  refine ⟨fun X ↦ ?_⟩
  rw [isNoetherianObject_iff_not_strictMono]
  intro f hf
  have hg : StrictMono (fun n : ℕ => ((f n : ℤ))) := by
    intro a b hab
    have hlt : f a < f b := hf hab
    have h1 : (f a : ℤ) ≤ (f b : ℤ) := leOfHom (Subobject.ofLE _ _ hlt.le)
    refine lt_of_le_of_ne h1 ?_
    intro heq
    have h2 : (f b : ℤ) ≤ (f a : ℤ) := heq.ge
    exact (not_le_of_gt hlt) (Subobject.le_of_comm (homOfLE h2) (Subsingleton.elim _ _))
  have hb : ∀ n, (f n : ℤ) ≤ X := fun n ↦ leOfHom (f n).arrow
  have key : ∀ n : ℕ, (f 0 : ℤ) + n ≤ (f n : ℤ) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have : (f k : ℤ) < (f (k + 1) : ℤ) := hg (Nat.lt_succ_self k)
      push_cast
      omega
  have h3 := key (X - (f 0 : ℤ) + 1).toNat
  have h4 := hb (X - (f 0 : ℤ) + 1).toNat
  omega

/-- The preorder category `ℤ` is Noetherian and not Artinian: a reading that swaps the ascending
and the descending chain condition fails this statement.
Catalogue: rt-def-artinian-abelian-category-sanity-5. -/
theorem isNoetherianCategory_int_and_not_isArtinianCategory_int :
    IsNoetherianCategory.{0, 0} ℤ ∧ ¬ IsArtinianCategory.{0, 0} ℤ :=
  ⟨isNoetherianCategory_int, Given_7d0cbeeb.GivenExample.Aux.not_isArtinianCategory_int⟩

end CategoryTheory

