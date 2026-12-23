/-
Natural isomorphisms rescaled by automorphisms of the unit object.
-/
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Rescaling by automorphisms of the unit object

* `CategoryTheory.MonoidalCategory.unitScaling`: an automorphism of the unit object acts on every
  object.
* `CategoryTheory.MonoidalCategory.exists_iso_of_tensorUnit`: a natural isomorphism can be rescaled
  to match given isomorphisms of two values with the unit object.
-/

namespace CategoryTheory.MonoidalCategory

variable {A C : Type*} [Category* A] [Category* C] [MonoidalCategory C]

/-- The automorphism of the identity functor given by an automorphism of the unit object. -/
def unitScaling (u : 𝟙_ C ≅ 𝟙_ C) : 𝟭 C ≅ 𝟭 C :=
  NatIso.ofComponents (fun X => (λ_ X).symm ≪≫ whiskerRightIso u X ≪≫ λ_ X) fun {X Y} f => by
    change f ≫ (λ_ Y).inv ≫ u.hom ▷ Y ≫ (λ_ Y).hom =
      ((λ_ X).inv ≫ u.hom ▷ X ≫ (λ_ X).hom) ≫ f
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, leftUnitor_naturality,
      Category.assoc, Category.assoc]

theorem unitScaling_hom_app_tensorUnit (u : 𝟙_ C ≅ 𝟙_ C) :
    (unitScaling u).hom.app (𝟙_ C) = u.hom := by
  change (λ_ (𝟙_ C)).inv ≫ u.hom ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom = u.hom
  rw [unitors_equal, rightUnitor_naturality, ← unitors_equal, Iso.inv_hom_id_assoc]

/-- A natural isomorphism can be rescaled to match given isomorphisms of two values with the unit
object. -/
theorem exists_iso_of_tensorUnit {F G : A ⥤ C} (e : F ≅ G) {X : A} (a : 𝟙_ C ≅ F.obj X)
    (b : 𝟙_ C ≅ G.obj X) : ∃ e' : F ≅ G, a.hom ≫ e'.hom.app X = b.hom := by
  let u := b ≪≫ (a ≪≫ e.app X).symm
  refine ⟨e ≪≫ Functor.isoWhiskerLeft G (unitScaling u), ?_⟩
  have h : b.hom ≫ (unitScaling u).hom.app (G.obj X) = u.hom ≫ b.hom :=
    ((unitScaling u).hom.naturality b.hom).trans
      (congrArg (· ≫ b.hom) (unitScaling_hom_app_tensorUnit u))
  change a.hom ≫ e.hom.app X ≫ (unitScaling u).hom.app (G.obj X) = b.hom
  have h' : a.hom ≫ e.hom.app X = u.inv ≫ b.hom := by simp [u]
  rw [reassoc_of% h', h, Iso.inv_hom_id_assoc]

end CategoryTheory.MonoidalCategory
