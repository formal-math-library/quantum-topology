import Canon.CategoryTheory.Category.SetsGroupsAb
import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Basic

/-!
# Tests for the categories of sets, groups and abelian groups

* **Sets**: morphisms are exactly the functions, with the usual identities and composition;
  no function goes from a one-point set to the empty set.
* **Groups**: every group is an object, morphisms are exactly the group homomorphisms; the
  symmetric group on three letters is an object, and every homomorphism from `ℤ/2` to `ℤ/3` is
  trivial.
* **Ab**: every abelian group is an object; it is a full subcategory of **Groups**; the symmetric
  group on three letters is not isomorphic to an abelian group; additive notation gives an
  equivalent category.
-/

namespace CategoryTheory.SetsGroupsAbSanity

universe u

/-! ### Sets -/

/-- The morphisms of **Sets** from `X` to `Y` are exactly the functions `X → Y`. -/
theorem sets_hom_bijective (X Y : Sets.{u}) :
    Function.Bijective fun f : X ⟶ Y => (f : X → Y) :=
  (TypeCat.homEquiv (X := X) (Y := Y)).bijective

/-- The identity morphism of **Sets** is the identity function. -/
theorem sets_id_apply (X : Sets.{u}) (x : X) : (𝟙 X : X ⟶ X) x = x :=
  rfl

/-- Composition in **Sets** is composition of functions. -/
theorem sets_comp_apply {X Y Z : Sets.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g) x = g (f x) :=
  rfl

/-- The successor function is an endomorphism of the object `ℕ` of **Sets**, and its composite
with itself sends `0` to `2`. -/
theorem sets_succ_comp_succ :
    ((TypeCat.ofHom Nat.succ : (ℕ : Sets.{0}) ⟶ ℕ) ≫ TypeCat.ofHom Nat.succ) (0 : ℕ) = 2 :=
  rfl

/-- There is no morphism of **Sets** from a one-point set to the empty set. -/
theorem sets_isEmpty_hom_punit_pempty : IsEmpty ((PUnit.{u + 1} : Sets.{u}) ⟶ PEmpty.{u + 1}) :=
  ⟨fun f => (f PUnit.unit).elim⟩

/-! ### Groups -/

/-- Every group is the underlying group of an object of **Groups**. -/
theorem groups_coe_of (G : Type u) [Group G] : ((GrpCat.of G : Groups.{u}) : Type u) = G :=
  rfl

/-- The morphisms of **Groups** from `G` to `H` are exactly the group homomorphisms. -/
theorem groups_hom_bijective (G H : Groups.{u}) :
    Function.Bijective fun f : G ⟶ H => (f.hom : G →* H) :=
  ⟨fun _ _ h => GrpCat.hom_ext h, fun φ => ⟨GrpCat.ofHom φ, rfl⟩⟩

/-- Composition in **Groups** is composition of homomorphisms. -/
theorem groups_hom_comp {G H K : Groups.{u}} (f : G ⟶ H) (g : H ⟶ K) :
    (f ≫ g).hom = g.hom.comp f.hom :=
  rfl

/-- Every homomorphism from the cyclic group of order two to the cyclic group of order three is
trivial: the group of morphisms between these objects of **Groups** has one element. -/
theorem groups_hom_zmod_two_zmod_three
    (f : (GrpCat.of (Multiplicative (ZMod 2)) : Groups.{0}) ⟶
      GrpCat.of (Multiplicative (ZMod 3))) : f.hom = 1 := by
  have h2 : ∀ y : ZMod 2, y + y = 0 := by decide
  have h3 : ∀ z : ZMod 3, z + z = 0 → z = 0 := by decide
  refine MonoidHom.ext fun x => ?_
  have hx : x * x = 1 := congrArg Multiplicative.ofAdd (h2 x.toAdd)
  have hfx : f.hom x * f.hom x = 1 := by rw [← map_mul, hx, map_one]
  exact congrArg Multiplicative.ofAdd (h3 (f.hom x).toAdd (congrArg Multiplicative.toAdd hfx))

/-! ### Ab -/

/-- Every abelian group is the underlying group of an object of **Ab**. -/
theorem ab_coe_of (A : Type u) [CommGroup A] : ((CommGrpCat.of A : Ab.{u}) : Type u) = A :=
  rfl

/-- **Ab** is a full subcategory of **Groups**: for abelian groups `A` and `B` the morphisms from
`A` to `B` in **Ab** are the same as the morphisms between the underlying groups in **Groups**. -/
theorem ab_forget_map_bijective (A B : Ab.{u}) :
    Function.Bijective
      ((forget₂ Ab.{u} Groups.{u}).map : (A ⟶ B) →
        ((forget₂ Ab.{u} Groups.{u}).obj A ⟶ (forget₂ Ab.{u} Groups.{u}).obj B)) :=
  ⟨(forget₂ CommGrpCat.{u} GrpCat.{u}).map_injective,
    (forget₂ CommGrpCat.{u} GrpCat.{u}).map_surjective⟩

/-- The symmetric group on three letters is an object of **Groups** that is not isomorphic to
the underlying group of any object of **Ab**. -/
theorem ab_not_iso_perm_three (A : Ab.{0}) :
    IsEmpty ((forget₂ Ab.{0} Groups.{0}).obj A ≅ GrpCat.of (Equiv.Perm (Fin 3))) := by
  refine ⟨fun e => ?_⟩
  have hcomm : ∀ σ τ : Equiv.Perm (Fin 3), σ * τ = τ * σ := by
    intro σ τ
    have hσ : e.hom (e.inv σ) = σ := by
      have := congrArg (fun f : GrpCat.of (Equiv.Perm (Fin 3)) ⟶ _ => f σ) e.inv_hom_id
      exact this
    have hτ : e.hom (e.inv τ) = τ := by
      have := congrArg (fun f : GrpCat.of (Equiv.Perm (Fin 3)) ⟶ _ => f τ) e.inv_hom_id
      exact this
    have hc : e.inv σ * e.inv τ = e.inv τ * e.inv σ := mul_comm (G := A) _ _
    have := congrArg e.hom hc
    rwa [map_mul, map_mul, hσ, hτ] at this
  exact absurd (hcomm (Equiv.swap 0 1) (Equiv.swap 1 2)) (by decide)

/-- Writing abelian groups additively gives an equivalent category. -/
theorem ab_nonempty_equivalence_addCommGrpCat : Nonempty (Ab.{u} ≌ AddCommGrpCat.{u}) :=
  ⟨commGroupAddCommGroupEquivalence⟩

end CategoryTheory.SetsGroupsAbSanity
