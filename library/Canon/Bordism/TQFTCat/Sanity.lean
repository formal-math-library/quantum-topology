/-
Tests for the category of topological quantum field theories over a field.
-/
import Canon.Bordism.TQFTCat
import Canon.Bordism.TQFT.Sanity

/-!
# Tests for the category `nTQFT_k`

* Objects: the type of objects is `BordismB.TQFT m (ModuleCat k)`; every object is a symmetric
  monoidal functor from the bordism category to vector spaces over `k`, and every such functor
  is an object; an object takes the empty manifold to a vector space of dimension one, a
  disjoint union to a tensor product and every manifold to a vector space of finite dimension;
  the trivial theory and the colouring theories are objects.
* Morphisms: a morphism is a natural transformation compatible with the units and the tensor
  comparisons of the two functors, and every such natural transformation is a morphism; two
  morphisms with the same components are equal; identities and composites are taken
  componentwise; the doubling maps of the trivial theory are a natural transformation which is
  no morphism.
* The category: every morphism is an isomorphism; over the rational numbers there are an object
  with a morphism to itself other than the identity, and two objects without any morphism from
  the first to the second.
-/

namespace BordismB

namespace TQFTCatSanity

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open ClosedOrientedManifold

universe u

/-! ### Objects -/

section Objects

variable (k : Type u) [Field k] (m : ℕ)

/-- The objects of `nTQFT_k` are the theories with values in the vector spaces over `k`. -/
theorem coe_tqftCat : (tqftCat k m : Type (u + 1)) = TQFT m (ModuleCat.{u} k) :=
  rfl

/-- Every object of `nTQFT_k` is a symmetric monoidal functor from the bordism category to the
vector spaces over `k`. -/
theorem nonempty_braided (Z : tqftCat k m) : Nonempty Z.toFunctor.Braided :=
  ⟨TQFT.toFunctorBraided Z⟩

/-- Every symmetric monoidal functor from the bordism category to the vector spaces over `k` is
an object of `nTQFT_k`. -/
theorem exists_toFunctor_eq (F : ClosedOrientedManifold m ⥤ ModuleCat.{u} k) [F.Braided] :
    ∃ Z : tqftCat k m, Z.toFunctor = F :=
  TQFTSanity.exists_toFunctor_eq F

/-- An object of `nTQFT_k` takes the empty manifold to a vector space of dimension one. -/
theorem finrank_obj_empty (Z : tqftCat k m) : Module.finrank k (Z.obj (empty m)) = 1 :=
  TQFTSanity.finrank_obj_empty Z

/-- An object of `nTQFT_k` takes a disjoint union of two manifolds to the tensor product of its
values on them, up to isomorphism. -/
theorem tensor_iso (Z : tqftCat k m) (M N : ClosedOrientedManifold m) :
    Nonempty (Z.obj (M.sum N) ≅ Z.obj M ⊗ Z.obj N) :=
  TQFTSanity.tensor_iso Z M N

/-- The values of an object of `nTQFT_k` are vector spaces of finite dimension. -/
theorem finite_obj (Z : tqftCat k m) (M : ClosedOrientedManifold m) :
    Module.Finite k (Z.obj M) :=
  TQFTSanity.finite_obj Z M

/-- The trivial theory is an object of `nTQFT_k`: it takes every manifold to `k`. -/
theorem exists_obj_trivial :
    ∃ Z : tqftCat k m, ∀ M : ClosedOrientedManifold m, Z.obj M = 𝟙_ (ModuleCat.{u} k) :=
  ⟨TQFTSanity.trivial m (ModuleCat.{u} k), fun _ => rfl⟩

/-- The colouring theory with a finite set `κ` of colours is an object of `nTQFT_k`, for `m = 0`
an object of `1TQFT_k`: it takes the point to a vector space whose dimension is the number of
colours. -/
theorem exists_obj_finrank_point (κ : Type) [Finite κ] :
    ∃ Z : tqftCat k 0, Module.finrank k (Z.obj point) = Nat.card κ :=
  ⟨colouringTQFT k κ 0, TQFTSanity.finrank_colouringTQFT_obj_point k κ⟩

end Objects

/-! ### Morphisms -/

section Morphisms

variable {k : Type u} [Field k] {m : ℕ}

/-- A theory with values in the vector spaces over `k`, as an object of `nTQFT_k`; every object
is of this form. -/
def obj (Z : TQFT m (ModuleCat.{u} k)) : tqftCat k m :=
  Z

/-- Every object of `nTQFT_k` is the object of a theory. -/
theorem obj_surjective : Function.Surjective (obj : TQFT m (ModuleCat.{u} k) → tqftCat k m) :=
  fun Z => ⟨Z, rfl⟩

/-- A morphism of `nTQFT_k` is a natural transformation which is compatible with the units. -/
theorem hom_unit {Z Z' : TQFT m (ModuleCat.{u} k)} (f : obj Z ⟶ obj Z') :
    ε Z.toFunctor ≫ f.hom.hom.app (empty m) = ε Z'.toFunctor :=
  TQFTSanity.hom_unit f

/-- A morphism of `nTQFT_k` is compatible with the tensor comparisons. -/
theorem hom_tensor {Z Z' : TQFT m (ModuleCat.{u} k)} (f : obj Z ⟶ obj Z')
    (M N : ClosedOrientedManifold m) :
    μ Z.toFunctor M N ≫ f.hom.hom.app (M.sum N) =
      (f.hom.hom.app M ⊗ₘ f.hom.hom.app N) ≫ μ Z'.toFunctor M N :=
  TQFTSanity.hom_tensor f M N

/-- A morphism of `nTQFT_k` is natural with respect to classes of bordisms. -/
theorem hom_naturality {Z Z' : TQFT m (ModuleCat.{u} k)} (f : obj Z ⟶ obj Z')
    {M N : ClosedOrientedManifold m} (W : BordismB M N) :
    Z.map (Hom.mk W : M ⟶ N) ≫ f.hom.hom.app N = f.hom.hom.app M ≫ Z'.map (Hom.mk W : M ⟶ N) :=
  TQFTSanity.hom_naturality f W

/-- Every monoidal natural transformation between two objects of `nTQFT_k` is a morphism. -/
theorem exists_hom_of_isMonoidal {Z Z' : TQFT m (ModuleCat.{u} k)}
    (τ : Z.toFunctor ⟶ Z'.toFunctor) (hτ : NatTrans.IsMonoidal τ) :
    ∃ f : obj Z ⟶ obj Z', f.hom.hom = τ :=
  TQFTSanity.exists_hom_of_isMonoidal τ hτ

/-- Two morphisms of `nTQFT_k` with the same components are equal. -/
theorem hom_ext {Z Z' : TQFT m (ModuleCat.{u} k)} (f g : obj Z ⟶ obj Z')
    (h : ∀ M, f.hom.hom.app M = g.hom.hom.app M) : f = g :=
  TQFTSanity.hom_ext f g h

/-- The components of an identity of `nTQFT_k` are identities. -/
theorem id_app (Z : TQFT m (ModuleCat.{u} k)) (M : ClosedOrientedManifold m) :
    (𝟙 (obj Z) : obj Z ⟶ obj Z).hom.hom.app M = 𝟙 (Z.obj M) :=
  rfl

/-- Morphisms of `nTQFT_k` are composed componentwise. -/
theorem comp_app {Z Z' Z'' : TQFT m (ModuleCat.{u} k)} (f : obj Z ⟶ obj Z')
    (g : obj Z' ⟶ obj Z'') (M : ClosedOrientedManifold m) :
    (f ≫ g).hom.hom.app M = f.hom.hom.app M ≫ g.hom.hom.app M :=
  rfl

/-- The doubling maps of the ground field form a natural transformation of the trivial theory
over the rational numbers which is no morphism of `nTQFT_ℚ`: it is not monoidal. -/
theorem not_exists_hom_two_smul (m : ℕ) :
    ¬ ∃ f : obj (TQFTSanity.trivial m (ModuleCat.{0} ℚ)) ⟶
        obj (TQFTSanity.trivial m (ModuleCat.{0} ℚ)),
      ∀ M, (f.hom.hom.app M).hom = (2 : ℚ) • LinearMap.id :=
  TQFTSanity.not_exists_hom_trivial_two_smul m

end Morphisms

/-! ### The category -/

section Category

/-- Every morphism of `nTQFT_k` is an isomorphism. -/
theorem isIso_hom (k : Type u) [Field k] (m : ℕ) (Z Z' : tqftCat k m) (f : Z ⟶ Z') : IsIso f :=
  TQFTSanity.isIso_hom f

/-- Every morphism of `1TQFT_ℚ` is an isomorphism. -/
theorem isIso_hom_rat (Z Z' : tqftCat ℚ 0) (f : Z ⟶ Z') : IsIso f :=
  isIso_hom ℚ 0 Z Z' f

/-- In `1TQFT_ℚ` there is an object with a morphism to itself which is not the identity: the
colouring theory with two colours and the exchange of the colours. -/
theorem exists_hom_ne_id : ∃ (Z : tqftCat ℚ 0) (f : Z ⟶ Z), f ≠ 𝟙 Z :=
  ⟨colouringTQFT ℚ (Fin 2) 0, TQFTSanity.rename ℚ (Equiv.swap (0 : Fin 2) 1) 0,
    TQFTSanity.rename_swap_ne_id⟩

/-- In `1TQFT_ℚ` there are two objects without a morphism from the first to the second: the
colouring theory with two colours and the trivial theory. -/
theorem exists_isEmpty_hom : ∃ Z Z' : tqftCat ℚ 0, IsEmpty (Z ⟶ Z') :=
  ⟨colouringTQFT ℚ (Fin 2) 0, TQFTSanity.trivial 0 (ModuleCat.{0} ℚ),
    TQFTSanity.isEmpty_hom_colouringTQFT_trivial 0⟩

end Category

end TQFTCatSanity

end BordismB
