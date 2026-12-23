import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Additive maps from a ring to abelian groups

The additive maps from a ring `κ` to an abelian group form a module over `κ`. If `κ` is a finite
ring of prime characteristic `ℓ`, this makes sheaves of `κ`-modules from sheaves of groups, without
change of exactness for the elements that `ℓ` kills.

## Main definitions

* `EtaleDuality.HomModule κ M`: the module of the additive maps from `κ` to `M`.
* `EtaleDuality.homFunctor κ`: the functor `M ↦ HomModule κ M`.

## Main results

* `EtaleDuality.imageSieve_homFunctor_mem`: additive maps come locally from a presheaf if their
  values do.
-/

universe v v' u u'

open CategoryTheory Opposite

noncomputable section

namespace EtaleDuality

section Lift

variable {ℓ : ℕ} [Fact ℓ.Prime] {κ A B : Type*} [AddCommGroup κ] [Module (ZMod ℓ) κ]
  [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) (x : κ →+ B)

/-- Additive maps from a vector space over a prime field lift to another one if their values do. -/
theorem exists_addMonoidHom_comp_eq_of_module [Module (ZMod ℓ) A] (h : ∀ a, ∃ y, φ y = x a) :
    ∃ y : κ →+ A, φ.comp y = x := by
  choose y hy using h
  let b := Module.Basis.ofVectorSpace (ZMod ℓ) κ
  let z := b.constr ℕ fun i ↦ y (b i)
  let K := AddSubgroup.toZModSubmodule ℓ ((φ.comp z.toAddMonoidHom).eqLocus x)
  have hK : K = ⊤ := by
    rw [← top_le_iff, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change φ (z (b i)) = x (b i)
    rw [b.constr_basis, hy]
  exact ⟨z.toAddMonoidHom, AddMonoidHom.ext fun a ↦ (hK.ge trivial : a ∈ K)⟩

/-- Additive maps from a vector space over the prime field of `ℓ` elements lift along a homomorphism
if their values come from elements that `ℓ` kills. -/
theorem exists_addMonoidHom_comp_eq (h : ∀ a, ∃ y, ℓ • y = 0 ∧ φ y = x a) :
    ∃ y : κ →+ A, φ.comp y = x := by
  let A' := (nsmulAddMonoidHom (α := A) ℓ).ker
  let : Module (ZMod ℓ) A' := AddCommGroup.zmodModule fun a ↦ Subtype.ext a.2
  obtain ⟨y, hy⟩ := exists_addMonoidHom_comp_eq_of_module (ℓ := ℓ) (φ.comp A'.subtype) x fun a ↦ by
    obtain ⟨y, hy, hyx⟩ := h a
    exact ⟨⟨y, hy⟩, hyx⟩
  exact ⟨A'.subtype.comp y, hy⟩

end Lift

/-- The additive maps from a ring `κ` to an abelian group, as a module over `κ`. -/
def HomModule (κ : Type u) [CommRing κ] (M : Type v) [AddCommGroup M] := κ →+ M
deriving AddCommGroup, FunLike

namespace HomModule

variable {κ : Type u} [CommRing κ] {M N : Type v} [AddCommGroup M] [AddCommGroup N]

@[ext] lemma ext {f g : HomModule κ M} (h : ∀ a, f a = g a) : f = g := DFunLike.ext _ _ h

instance : AddMonoidHomClass (HomModule κ M) κ M :=
  inferInstanceAs (AddMonoidHomClass (κ →+ M) κ M)

instance : Module κ (HomModule κ M) where
  smul c f := AddMonoidHom.comp f (AddMonoidHom.mulLeft c)
  one_smul f := ext fun a ↦ congrArg f (one_mul a)
  mul_smul c d f := ext fun a ↦ congrArg f ((mul_comm c d ▸ mul_assoc d c a))
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul c d f := ext fun a ↦ (congrArg f (add_mul c d a)).trans (map_add f _ _)
  zero_smul f := ext fun a ↦ (congrArg f (zero_mul a)).trans (map_zero f)

variable (κ) in
/-- The map of modules for a map of abelian groups. -/
def map (φ : M →+ N) : HomModule κ M →ₗ[κ] HomModule κ N where
  toFun f := φ.comp (f : κ →+ M)
  map_add' _ _ := ext fun _ ↦ map_add φ _ _
  map_smul' _ _ := rfl

/-- Additive maps with values in the range of an injective homomorphism. -/
theorem exists_map_eq {φ : M →+ N} (hφ : Function.Injective φ) (x : HomModule κ N)
    (h : ∀ a, ∃ b, φ b = x a) : ∃ y, map κ φ y = x :=
  ⟨(AddMonoidHom.ofInjective hφ).symm.toAddMonoidHom.comp ((x : κ →+ N).codRestrict φ.range h),
    ext fun a ↦ congrArg Subtype.val
      ((AddMonoidHom.ofInjective hφ).apply_symm_apply ⟨x a, h a⟩)⟩

/-- The characteristic of `κ` kills the values of additive maps. -/
lemma nsmul_apply (ℓ : ℕ) [Algebra (ZMod ℓ) κ] (x : HomModule κ M) (a : κ) : ℓ • x a = 0 := by
  have h : (ℓ : κ) = 0 := by
    rw [← map_natCast (algebraMap (ZMod ℓ) κ), ZMod.natCast_self, map_zero]
  rw [← map_nsmul, nsmul_eq_mul, h, zero_mul, map_zero]

end HomModule

/-- The additive maps from a ring `κ` to abelian groups, as a functor. -/
def homFunctor (κ : Type u) [CommRing κ] : AddCommGrpCat.{u} ⥤ ModuleCat.{u} κ where
  obj M := .of κ (HomModule κ M)
  map φ := ModuleCat.ofHom (HomModule.map κ φ.hom)

/-- Let `d : F ⟶ G` be a morphism of presheaves of groups, and `κ` finite of characteristic `ℓ`. An
additive map from `κ` to the sections of `G` comes locally from `F` if its values come locally from
sections of `F` that `ℓ` kills. -/
theorem imageSieve_homFunctor_mem {ℓ : ℕ} [Fact ℓ.Prime] {κ : Type u} [CommRing κ] [Finite κ]
    [Algebra (ZMod ℓ) κ] {C : Type u'} [Category.{v'} C] {K : GrothendieckTopology C}
    {F G : Cᵒᵖ ⥤ AddCommGrpCat.{u}} (d : F ⟶ G) {U : C} (x : HomModule κ (G.obj (op U)))
    (h : ∀ a, ∃ S ∈ K U, ∀ ⦃V : C⦄ (f : V ⟶ U), S f →
      ∃ y, ℓ • y = 0 ∧ d.app _ y = G.map f.op (x a)) :
    Presheaf.imageSieve (Functor.whiskerRight d (homFunctor κ)) x ∈ K U := by
  choose S hS hSx using h
  have := Fintype.ofFinite κ
  have hS' : Finset.univ.inf S ∈ K U := Finset.inf_induction (GrothendieckTopology.top_mem _ _)
    (fun _ h _ h' ↦ GrothendieckTopology.intersection_covering _ h h') fun a _ ↦ hS a
  refine GrothendieckTopology.superset_covering _ (fun V f hf ↦ ?_) hS'
  exact exists_addMonoidHom_comp_eq (ℓ := ℓ) (d.app (op V)).hom
    (HomModule.map κ (G.map f.op).hom x : κ →+ _) fun a ↦
      have h : Finset.univ.inf S ≤ S a := Finset.inf_le (Finset.mem_univ a)
      hSx a f (h f hf)

end EtaleDuality
