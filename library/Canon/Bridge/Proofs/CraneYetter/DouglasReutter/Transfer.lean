import Canon.Bridge.Proofs.CraneYetter.DouglasReutter.Trace
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.CategoryTheory.Simple

/-!
# Morphisms of a one-object 2-category as morphisms of a category

Let a 2-category have a single object and let an additive linear equivalence go from a category
`C` to the category of 1-endomorphisms of its unit object.  Then every 1-morphism is, up to
isomorphism, the image of an object of `C`, the 2-morphisms between two of them are the morphisms
of `C` between these objects, and simplicity is kept.

## Main results

* `DouglasReutter.exists_iso_obj`: the object of a 1-morphism.
* `DouglasReutter.exists_homLinearEquiv`: the spaces of 2-morphisms.
* `DouglasReutter.simple_iff_simple_of_iso`: simplicity.
-/

universe w' w v u v₁ u₁

namespace DouglasReutter

open CategoryTheory Bicategory SemistrictMonoidal MonoidalOpposite

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  [Subsingleton B]

/-- Every 1-morphism of a 2-category with one object is a 1-endomorphism of the unit object. -/
theorem exists_heq_unmop {A X : B} (f : A ⟶ X) :
    ∃ Y : EndUnit M, HEq f (Y.unmop : M.tensorUnit ⟶ M.tensorUnit) := by
  obtain rfl := Subsingleton.elim A M.tensorUnit
  obtain rfl := Subsingleton.elim X M.tensorUnit
  exact ⟨mop f, HEq.rfl⟩

variable {C : Type u₁} [Category.{v₁} C] (F : C ⥤ EndUnit M)

/-- Every 1-morphism is, up to isomorphism, the image of an object. -/
theorem exists_iso_obj [F.EssSurj] {A X : B} (f : A ⟶ X) :
    ∃ (W : C) (Y : EndUnit M), HEq f (Y.unmop : M.tensorUnit ⟶ M.tensorUnit) ∧
      Nonempty (F.obj W ≅ Y) := by
  obtain ⟨Y, hY⟩ := exists_heq_unmop (M := M) f
  exact ⟨F.objPreimage Y, Y, hY, ⟨F.objObjPreimageIso Y⟩⟩

variable {k : Type w'} [Field k] [Preadditive C] [Linear k C] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)]
  (hadd : ∀ {X Y : C} (α β : X ⟶ Y),
    ((F.map (α + β)).unmop : (F.obj X).unmop ⟶ (F.obj Y).unmop) =
      (F.map α).unmop + (F.map β).unmop)
  (hsmul : ∀ {X Y : C} (r : k) (α : X ⟶ Y),
    ((F.map (r • α)).unmop : (F.obj X).unmop ⟶ (F.obj Y).unmop) = r • (F.map α).unmop)
  {W V : C} {Y Z : EndUnit M} (e : F.obj W ≅ Y) (e' : F.obj V ≅ Z)
  {A X : B} {f g : A ⟶ X}

include hadd hsmul in
/-- The 2-morphisms between two 1-morphisms are the morphisms between their objects. -/
theorem exists_homLinearEquiv [F.Full] [F.Faithful]
    (hf : HEq f (Y.unmop : M.tensorUnit ⟶ M.tensorUnit))
    (hg : HEq g (Z.unmop : M.tensorUnit ⟶ M.tensorUnit)) :
    ∃ φ : (W ⟶ V) ≃ₗ[k] (f ⟶ g), ∀ a, CellEq (φ a) (e.inv ≫ F.map a ≫ e'.hom).unmop := by
  obtain rfl := Subsingleton.elim A M.tensorUnit
  obtain rfl := Subsingleton.elim X M.tensorUnit
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  let φ : (W ⟶ V) →ₗ[k] ((Y.unmop : M.tensorUnit ⟶ M.tensorUnit) ⟶ Z.unmop) :=
    { toFun := fun a => (e.inv ≫ F.map a ≫ e'.hom).unmop
      map_add' := fun a b => by
        change e.inv.unmop ≫ (F.map (a + b)).unmop ≫ e'.hom.unmop = _
        rw [hadd, Preadditive.add_comp, Preadditive.comp_add]
        rfl
      map_smul' := fun r a => by
        change e.inv.unmop ≫ (F.map (r • a)).unmop ≫ e'.hom.unmop = _
        rw [hsmul, Linear.smul_comp, Linear.comp_smul]
        rfl }
  refine ⟨LinearEquiv.ofBijective φ ⟨fun a b h => F.map_injective ?_, fun β => ?_⟩,
    fun a => CellEq.rfl' _⟩
  · simpa using (Quiver.Hom.unmop_inj h : e.inv ≫ F.map a ≫ e'.hom = e.inv ≫ F.map b ≫ e'.hom)
  · refine ⟨F.preimage (e.hom ≫ Quiver.Hom.mop β ≫ e'.inv), ?_⟩
    show (e.inv ≫ F.map _ ≫ e'.hom).unmop = β
    simp

include e in
/-- A 1-morphism is simple exactly when its object is simple. -/
theorem simple_iff_simple_of_iso [F.IsEquivalence]
    (hf : HEq f (Y.unmop : M.tensorUnit ⟶ M.tensorUnit)) : Simple f ↔ Simple W := by
  obtain rfl := Subsingleton.elim A M.tensorUnit
  obtain rfl := Subsingleton.elim X M.tensorUnit
  obtain rfl := eq_of_heq hf
  let G : C ⥤ (M.tensorUnit ⟶ M.tensorUnit) := F ⋙ (mopEquiv _).inverse
  have := (mopEquiv (EndMonoidal M.toGrayMonoid.tensorUnit)).symm.isEquivalence_functor
  have : G.IsEquivalence := Functor.isEquivalence_trans F (mopEquiv _).symm.functor
  exact (Simple.iff_of_iso ((mopEquiv _).inverse.mapIso e).symm).trans (simple_obj_iff G W)

end DouglasReutter
