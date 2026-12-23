import Canon.ClassicalLanglands.Picard.Stack
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.LineClass

/-!
# Classes of objects of a stack of line bundles

The objects of `lineBundleStack F` over `c` up to isomorphism are the classes of line bundles on
`F c`, which form a commutative group under the tensor product, and the maps of the stack are the
homomorphisms of inverse image.

## Main results

* `AlgebraicGeometry.stackClass`: the class of an object.
* `AlgebraicGeometry.stackClassEquiv`: the bijection from isomorphism classes of objects.
* `AlgebraicGeometry.stackClass_map`: the maps of the stack on classes.
-/

universe w v u

open CategoryTheory Opposite
open scoped CategoryTheory.Bicategory

noncomputable section

namespace AlgebraicGeometry

open Scheme

variable {C : Type w} [Category.{v} C] {F : C ⥤ Scheme.{u}} {c d : C}

/-- The class of the line bundle given by an object over `c`. -/
def stackClass (x : (lineBundleStack F).obj ⟨op c⟩) : (F.obj c).LineClass :=
  .mk x.of.1 x.of.2

theorem stackClass_eq_iff {x y : (lineBundleStack F).obj ⟨op c⟩} :
    stackClass x = stackClass y ↔ Nonempty (x ≅ y) :=
  LineClass.mk_eq_mk_iff.trans
    ⟨fun ⟨e⟩ ↦ ⟨(Groupoid.isoEquivHom (C := Core _) x y).symm ⟨ObjectProperty.isoMk _ e⟩⟩,
      fun ⟨e⟩ ↦ ⟨(ObjectProperty.ι _).mapIso e.hom.iso⟩⟩

theorem stackClass_surjective :
    Function.Surjective (stackClass : (lineBundleStack F).obj ⟨op c⟩ → _) := fun a ↦ by
  obtain ⟨L, hL, rfl⟩ := LineClass.mk_surjective a
  exact ⟨⟨⟨L, hL⟩⟩, rfl⟩

variable (F c) in
/-- The objects over `c` up to isomorphism are the classes of line bundles on `F c`. -/
def stackClassEquiv :
    Quotient (isIsomorphicSetoid ((lineBundleStack F).obj ⟨op c⟩)) ≃ (F.obj c).LineClass :=
  .ofBijective (Quotient.lift stackClass fun _ _ ↦ stackClass_eq_iff.2)
    ⟨fun a b ↦ Quotient.inductionOn₂ a b fun _ _ h ↦ Quotient.sound (stackClass_eq_iff.1 h),
      fun a ↦ (stackClass_surjective a).imp' (Quotient.mk _) fun _ ↦ id⟩

/-- A map of the base category acts on classes by inverse image, which is a homomorphism. -/
theorem stackClass_map (g : c ⟶ d) (x : (lineBundleStack F).obj ⟨op d⟩) :
    stackClass (((lineBundleStack F).map g.op.toLoc).toFunctor.obj x) =
      LineClass.pullback (F.map g) (stackClass x) :=
  rfl

end AlgebraicGeometry
