/-
The one-object linear 2-category of finite-dimensional vector spaces.
-/
import Canon.CategoryTheory.Linear.FiniteSemisimple
import Canon.Lemmas.Bicategory.Presemisimple.ZeroObject
import Canon.Lemmas.Bicategory.VectFiniteSemisimple
import Canon.Lemmas.CategoryTheory.Bicategory.MonoidalSingleObjLinear
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The one-object 2-category of finite-dimensional vector spaces

For a field `K`, the bicategory `MonoidalSingleObj (FGModuleCat K)` has one object, the
finite-dimensional vector spaces as 1-morphisms, composed by the tensor product, and the linear
maps as 2-morphisms.  It is a linear 2-category with zero 1-morphisms.  This file collects what
the tests of the notions about linear 2-categories need of it: dimensions multiply under
composition of 1-morphisms; the object is not a zero object; a 1-morphism is fully faithful
exactly when it is an equivalence, exactly when it is a line; composition with a nonzero
1-morphism is faithful.

## Main results

* `CategoryTheory.DeloopVect.locallyLinear`, `CategoryTheory.DeloopVect.locallyPointed`: the
  linear 2-category structure.
* `CategoryTheory.DeloopVect.isSemisimpleCategory_hom`,
  `CategoryTheory.DeloopVect.isFiniteSemisimple_hom`: its category of 1-morphisms is finite
  semisimple.
* `CategoryTheory.DeloopVect.not_isZeroObject`: the object is not a zero object.
* `CategoryTheory.DeloopVect.finrank_eq_one_of_isFullyFaithful`,
  `CategoryTheory.DeloopVect.isEquivalence_iff_finrank_eq_one`: the fully faithful 1-morphisms
  and the equivalences are the lines.
-/

open CategoryTheory MonoidalCategory

universe u

namespace CategoryTheory.DeloopVect

variable (K : Type u) [Field K]

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

/-- The one-object bicategory of finite-dimensional vector spaces is a linear 2-category. -/
theorem locallyLinear : Bicategory.LocallyLinear K (MonoidalSingleObj (FGModuleCat.{u} K)) :=
  MonoidalSingleObj.locallyLinear K _ fun _ _ => inferInstance

/-- Each category of 1-morphisms of the one-object bicategory of finite-dimensional vector
spaces has a zero object, the zero vector space. -/
theorem locallyPointed : Bicategory.LocallyPointed (MonoidalSingleObj (FGModuleCat.{u} K)) :=
  ⟨fun _ _ => inferInstanceAs (Limits.HasZeroObject (FGModuleCat.{u} K))⟩

/-- The category of 1-morphisms of the one-object bicategory of finite-dimensional vector
spaces, which is the category of finite-dimensional vector spaces, is semisimple. -/
theorem isSemisimpleCategory_hom (a b : MonoidalSingleObj (FGModuleCat.{u} K)) :
    IsSemisimpleCategory (a ⟶ b) :=
  (FinSemisimpleLinCat.isFiniteSemisimpleCategory_fgModuleCat K).toIsSemisimpleCategory

/-- The category of 1-morphisms of the one-object bicategory of finite-dimensional vector
spaces is finite semisimple: every simple object is isomorphic to the line. -/
theorem isFiniteSemisimple_hom (a b : MonoidalSingleObj (FGModuleCat.{u} K)) :
    Linear.IsFiniteSemisimple K (a ⟶ b) :=
  ⟨isSemisimpleCategory_hom K a b,
    ((locallyLinear K).homFinite a b).finiteDimensional_hom,
    {(FGModuleCat.of K K : FGModuleCat.{u} K)}, fun T _ => ⟨_, Finset.mem_singleton_self _,
      FinSemisimpleLinCat.nonempty_iso_fgModuleCat_self K T⟩⟩

/-- A finite-dimensional vector space as a 1-endomorphism of the object of the one-object
bicategory of finite-dimensional vector spaces. -/
abbrev oneCell (V : FGModuleCat.{u} K) :
    MonoidalSingleObj.star (FGModuleCat.{u} K) ⟶ MonoidalSingleObj.star (FGModuleCat.{u} K) :=
  V

variable {K}

/-- The dimension of a tensor product of finite-dimensional vector spaces is the product of the
dimensions. -/
theorem finrank_tensorObj (V W : FGModuleCat.{u} K) :
    Module.finrank K (V ⊗ W : FGModuleCat.{u} K) = Module.finrank K V * Module.finrank K W :=
  Module.finrank_tensorProduct

/-- Isomorphic finite-dimensional vector spaces have the same dimension. -/
theorem finrank_eq_of_iso {V W : FGModuleCat.{u} K} (e : V ≅ W) :
    Module.finrank K V = Module.finrank K W :=
  ((forget₂ (FGModuleCat.{u} K) (ModuleCat.{u} K)).mapIso e).toLinearEquiv.finrank_eq

/-- The unit of the tensor product, the line `K`, has dimension one. -/
theorem finrank_tensorUnit : Module.finrank K (𝟙_ (FGModuleCat.{u} K)) = 1 :=
  Module.finrank_self K

/-- The morphisms between two finite-dimensional vector spaces, as the space of linear maps. -/
noncomputable def homLinearEquiv (V W : FGModuleCat.{u} K) : (V ⟶ W) ≃ₗ[K] (V →ₗ[K] W) :=
  InducedCategory.homLinearEquiv.trans ModuleCat.homLinearEquiv

/-- The space of morphisms between two finite-dimensional vector spaces has the product of
their dimensions as its dimension. -/
theorem finrank_hom (V W : FGModuleCat.{u} K) :
    Module.finrank K (V ⟶ W) = Module.finrank K V * Module.finrank K W := by
  rw [(homLinearEquiv V W).finrank_eq, Module.finrank_linearMap]

/-- A finite-dimensional vector space of dimension one is isomorphic to the line. -/
theorem nonempty_iso_tensorUnit_of_finrank_eq_one {V : FGModuleCat.{u} K}
    (h : Module.finrank K V = 1) : Nonempty (V ≅ 𝟙_ (FGModuleCat.{u} K)) :=
  ⟨(LinearEquiv.ofFinrankEq V K (h.trans (Module.finrank_self K).symm)).toFGModuleCatIso⟩

/-- The identity of the line is not the zero morphism. -/
theorem id_tensorUnit_ne_zero : (𝟙 (𝟙_ (FGModuleCat.{u} K))) ≠ 0 := by
  intro h
  have h1 : Module.finrank K (𝟙_ (FGModuleCat.{u} K) ⟶ 𝟙_ (FGModuleCat.{u} K)) = 1 := by
    rw [finrank_hom, finrank_tensorUnit]
  have h2 : Subsingleton (𝟙_ (FGModuleCat.{u} K) ⟶ 𝟙_ (FGModuleCat.{u} K)) :=
    ⟨fun a b => by rw [← Category.id_comp a, ← Category.id_comp b, h, Limits.zero_comp,
      Limits.zero_comp]⟩
  rw [Module.finrank_zero_of_subsingleton] at h1
  exact zero_ne_one h1

variable (K) in
/-- The object of the one-object bicategory of finite-dimensional vector spaces is not a zero
object: the identity of the line, a 2-endomorphism of the identity 1-morphism, is not zero. -/
theorem not_isZeroObject :
    ¬Bicategory.IsZeroObject (MonoidalSingleObj.star (FGModuleCat.{u} K)) := fun h =>
  id_tensorUnit_ne_zero (K := K)
    (h.hom_ext (f := oneCell K (𝟙_ _)) (g := oneCell K (𝟙_ _)) (𝟙 _) 0)

/-- A fully faithful 1-morphism of the one-object bicategory of finite-dimensional vector spaces
is a line: tensoring with it is a bijection from the scalars to its endomorphisms. -/
theorem finrank_eq_one_of_isFullyFaithful {V : FGModuleCat.{u} K}
    (h : Bicategory.IsFullyFaithful (oneCell K V)) : Module.finrank K V = 1 := by
  obtain ⟨hfull, hfaith⟩ := h (MonoidalSingleObj.star (FGModuleCat.{u} K))
  let I : FGModuleCat.{u} K := 𝟙_ (FGModuleCat.{u} K)
  let w : (I ⟶ I) →ₗ[K] (I ⊗ V ⟶ I ⊗ V) :=
    { toFun := fun φ => φ ▷ V
      map_add' := fun φ ψ => MonoidalPreadditive.add_whiskerRight φ ψ
      map_smul' := fun r φ => MonoidalLinear.smul_whiskerRight r φ V }
  have hw : Function.Bijective w :=
    ⟨fun φ ψ e => (Bicategory.postcomp (MonoidalSingleObj.star (FGModuleCat.{u} K))
        (oneCell K V)).map_injective (X := oneCell K I) (Y := oneCell K I) e,
      fun θ => (Bicategory.postcomp (MonoidalSingleObj.star (FGModuleCat.{u} K))
        (oneCell K V)).map_surjective (X := oneCell K I) (Y := oneCell K I) θ⟩
  have e := (LinearEquiv.ofBijective w hw).finrank_eq
  rw [finrank_hom, finrank_hom, finrank_tensorObj, finrank_tensorUnit, one_mul, one_mul] at e
  exact Nat.eq_one_of_mul_eq_one_right e.symm

/-- A 1-morphism of the one-object bicategory of finite-dimensional vector spaces is an
equivalence exactly when it is a line. -/
theorem isEquivalence_iff_finrank_eq_one (V : FGModuleCat.{u} K) :
    Bicategory.IsEquivalence (oneCell K V) ↔ Module.finrank K V = 1 := by
  constructor
  · rintro ⟨g, ⟨e⟩, -⟩
    have h := finrank_eq_of_iso (K := K) (V := 𝟙_ (FGModuleCat.{u} K)) (W := V ⊗ g) e
    rw [finrank_tensorUnit, finrank_tensorObj] at h
    exact Nat.eq_one_of_mul_eq_one_right h.symm
  · intro h
    obtain ⟨e⟩ := nonempty_iso_tensorUnit_of_finrank_eq_one h
    exact ⟨oneCell K (𝟙_ _), ⟨show 𝟙_ (FGModuleCat.{u} K) ≅ V ⊗ 𝟙_ (FGModuleCat.{u} K) from
      e.symm ≪≫ (ρ_ V).symm⟩, ⟨show 𝟙_ (FGModuleCat.{u} K) ⊗ V ≅ 𝟙_ (FGModuleCat.{u} K) from
      λ_ V ≪≫ e⟩⟩

/-- A nonzero finite-dimensional vector space has the line as a retract. -/
theorem exists_retract_tensorUnit {V : FGModuleCat.{u} K} (h : Module.finrank K V ≠ 0) :
    ∃ (i : 𝟙_ (FGModuleCat.{u} K) ⟶ V) (p : V ⟶ 𝟙_ (FGModuleCat.{u} K)), i ≫ p = 𝟙 _ := by
  let b := Module.finBasis K V
  let j : Fin (Module.finrank K V) := ⟨0, Nat.pos_of_ne_zero h⟩
  refine ⟨FGModuleCat.ofHom (LinearMap.toSpanSingleton K V (b j)),
    FGModuleCat.ofHom (b.coord j), ?_⟩
  ext
  change b.coord j ((1 : K) • b j) = 1
  rw [one_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]

/-- Tensoring on the right with a nonzero finite-dimensional vector space is injective on linear
maps. -/
theorem whiskerRight_injective_of_finrank_ne_zero {V : FGModuleCat.{u} K}
    (h : Module.finrank K V ≠ 0) {X Y : FGModuleCat.{u} K} (φ ψ : X ⟶ Y)
    (e : φ ▷ V = ψ ▷ V) : φ = ψ := by
  obtain ⟨i, p, hip⟩ := exists_retract_tensorUnit h
  have key : ∀ θ : X ⟶ Y, θ = (ρ_ X).inv ≫ (X ◁ i) ≫ (θ ▷ V) ≫ (Y ◁ p) ≫ (ρ_ Y).hom := by
    intro θ
    rw [← whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hip,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, rightUnitor_naturality,
      Iso.inv_hom_id_assoc]
  rw [key φ, key ψ, e]

/-- Composition with a nonzero 1-morphism of the one-object bicategory of finite-dimensional
vector spaces is a faithful functor. -/
theorem faithful_postcomp_of_finrank_ne_zero (V : FGModuleCat.{u} K)
    (h : Module.finrank K V ≠ 0) (a : MonoidalSingleObj (FGModuleCat.{u} K)) :
    (Bicategory.postcomp a (oneCell K V)).Faithful :=
  ⟨fun {X Y} φ ψ e => whiskerRight_injective_of_finrank_ne_zero h (X := X) (Y := Y) φ ψ e⟩

end CategoryTheory.DeloopVect
