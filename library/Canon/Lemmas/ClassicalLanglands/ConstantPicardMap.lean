import Canon.ClassicalLanglands.Picard.Maps

/-!
# The constant map to the Picard prestack

A point of a prestack in groupoids over the ground ring gives one over every algebra.  At the
trivial line bundle this is a map from a scheme to its Picard prestack.

## Main definitions

* `ClassicalLanglands.constantPicardMap X`: the constant map at the trivial line bundle.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite DerivedGeometry
open scoped CategoryTheory.Bicategory

namespace ClassicalLanglands.ConstantPicardMap

section PushedFunctor

variable {k : Type u} [CommRing k] (F : LocallyDiscrete (CommAlgCat.{u} k) ⥤ᵖ Cat.{u, u + 1})
  (hF : ∀ R, IsGroupoid (F.obj R)) (x : F.obj ⟨CommAlgCat.of k k⟩)

/-- The structure map of an algebra. -/
def fromGround (R : CommAlgCat.{u} k) : CommAlgCat.of k k ⟶ R :=
  CommAlgCat.ofHom (Algebra.ofId k R)

/-- Structure maps are kept by algebra maps. -/
theorem fromGround_comp {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    fromGround R ≫ f = fromGround S := by
  apply CommAlgCat.hom_ext
  exact Subsingleton.elim _ _

/-- A point over the ground ring as an object of the prestack. -/
abbrev groundPoint : Pseudofunctor.Grothendieck F := ⟨CommAlgCat.of k k, x⟩

/-- Its image over an algebra. -/
abbrev pushedPoint (R : CommAlgCat.{u} k) : Pseudofunctor.Grothendieck F :=
  ⟨R, (F.map (fromGround R).toLoc).toFunctor.obj x⟩

/-- The map to the image. -/
def pushTo (R : CommAlgCat.{u} k) : groundPoint F x ⟶ pushedPoint F x R :=
  { base := fromGround R, fiber := 𝟙 _ }

include hF in
/-- Maps of images under the point are unique. -/
theorem existsUnique_pushed {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    ∃! χ : pushedPoint F x R ⟶ pushedPoint F x S, χ.base = f ∧ pushTo F x R ≫ χ = pushTo F x S :=
  ClassicalPrestack.existsUnique_grothendieck_factorisation F hF (c := pushedPoint F x S)
    (pushTo F x R) f (pushTo F x S) (fromGround_comp f).symm

/-- A point over the ground ring gives a point over every algebra, functorially. -/
def pushedFunctor : CommAlgCat.{u} k ⥤ Pseudofunctor.Grothendieck F where
  obj := pushedPoint F x
  map f := (existsUnique_pushed F hF x f).choose
  map_id R := ((existsUnique_pushed F hF x (𝟙 R)).choose_spec.2 _ ⟨rfl, Category.comp_id _⟩).symm
  map_comp {R S T} f g := by
    obtain ⟨⟨hf, hf'⟩, -⟩ := (existsUnique_pushed F hF x f).choose_spec
    obtain ⟨⟨hg, hg'⟩, -⟩ := (existsUnique_pushed F hF x g).choose_spec
    refine ((existsUnique_pushed F hF x (f ≫ g)).choose_spec.2 _ ⟨?_, ?_⟩).symm
    · exact congrArg₂ (· ≫ ·) hf hg
    · rw [← Category.assoc, hf', hg']

/-- The images lie over their algebras. -/
theorem pushedFunctor_base :
    pushedFunctor F hF x ⋙ Pseudofunctor.Grothendieck.forget F = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f =>
    ((existsUnique_pushed F hF x f).choose_spec.1.1).trans
      ((Category.comp_id _).symm.trans (Category.id_comp _).symm)

end PushedFunctor

variable {k : CommRingCat.{u}} (X : Over (Spec k))

/-- The trivial line bundle on `X`. -/
def trivialPoint : (picardPoints X).obj ⟨CommAlgCat.of k k⟩ :=
  ⟨⟨_, (Scheme.LineBundle.trivial (X ⊗ (algSpec k).obj (op (CommAlgCat.of k k))).left).2⟩⟩

end ClassicalLanglands.ConstantPicardMap

namespace ClassicalLanglands

open ConstantPicardMap in
/-- The constant map from `X` to its Picard prestack at the trivial line bundle. -/
def constantPicardMap {k : CommRingCat.{u}} (X : Over (Spec k)) :
    (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory where
  toFunctor := CategoryOfElements.π ((Scheme.schemePoints k).obj X) ⋙
    pushedFunctor (picardPoints X) (isGroupoid_picardPoints X) (trivialPoint X)
  w := by
    change (CategoryOfElements.π _ ⋙ pushedFunctor _ _ _) ⋙
      Pseudofunctor.Grothendieck.forget (picardPoints X) = CategoryOfElements.π _
    rw [Functor.assoc, pushedFunctor_base, Functor.comp_id]

end ClassicalLanglands

end
