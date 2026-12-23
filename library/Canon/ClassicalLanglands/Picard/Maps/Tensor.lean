import Canon.Lemmas.LanglandsStatement.RankOne.TensorMapExists

/-!
# Tensor product maps of the Picard stack

The tensor product of line bundles is a morphism from the square of the Picard stack of a scheme to
the Picard stack.  It is determined up to isomorphism by its values on pairs of line bundles and on
pairs of isomorphisms.

## Main definitions

* `ClassicalLanglands.pairPoint L M`: the pair `(L, M)`, as a point of the square.
* `ClassicalLanglands.tensorPoint L M`: the line bundle `L ⊗ M`, as a point of the Picard stack.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite DerivedGeometry
open scoped CategoryTheory.Bicategory

namespace ClassicalLanglands

variable {k : CommRingCat.{u}} {X : Over (Spec k)} {R S : CommAlgCat.{u} k}

/-- The inverse image on `X_S` of a line bundle on `X_R`, for a map of algebras `f : R ⟶ S`. -/
abbrev bundlePullback (f : R ⟶ S) (L : (picardPoints X).obj ⟨R⟩) : (picardPoints X).obj ⟨S⟩ :=
  ((picardPoints X).map f.toLoc).toFunctor.obj L

/-- The pair `(L, M)` of line bundles on `X_R`, as a point of the square over `R`. -/
def pairPoint (L M : (picardPoints X).obj ⟨R⟩) : (picardSquare X).obj where
  fst := (⟨R, L⟩ : Pseudofunctor.Grothendieck (picardPoints X))
  snd := (⟨R, M⟩ : Pseudofunctor.Grothendieck (picardPoints X))
  iso := Iso.refl R
  isHomLift := IsHomLift.map (𝟭 _) (𝟙 R)

/-- The pair `(u, v)` of isomorphisms `f^* L ≅ L'` and `f^* M ≅ M'`, as a morphism of pairs. -/
def pairPointHom (f : R ⟶ S) {L M : (picardPoints X).obj ⟨R⟩} {L' M' : (picardPoints X).obj ⟨S⟩}
    (u : bundlePullback f L ⟶ L') (v : bundlePullback f M ⟶ M') :
    pairPoint L M ⟶ pairPoint L' M' where
  fst := (⟨f, u⟩ : (⟨R, L⟩ : Pseudofunctor.Grothendieck (picardPoints X)) ⟶ ⟨S, L'⟩)
  snd := (⟨f, v⟩ : (⟨R, M⟩ : Pseudofunctor.Grothendieck (picardPoints X)) ⟶ ⟨S, M'⟩)
  w := (Category.comp_id f).trans (Category.id_comp f).symm

/-- The line bundle `L ⊗ M` on `X_R`, as a point of the Picard stack over `R`. -/
def tensorPoint (L M : (picardPoints X).obj ⟨R⟩) : (picardPrestack X).obj :=
  (⟨R, LineBundleTensor.tensorFiber (F := tensorLeft X ⋙ Over.forget (Spec k))
    (H := (algSpec k).rightOp) L M⟩ : Pseudofunctor.Grothendieck (picardPoints X))

/-- The isomorphism `f^* (L ⊗ M) ≅ f^* L ⊗ f^* M ≅ L' ⊗ M'` given by `u` and `v`, as a morphism of
points. -/
def tensorPointHom (f : R ⟶ S) {L M : (picardPoints X).obj ⟨R⟩} {L' M' : (picardPoints X).obj ⟨S⟩}
    (u : bundlePullback f L ⟶ L') (v : bundlePullback f M ⟶ M') :
    tensorPoint L M ⟶ tensorPoint L' M' :=
  (⟨f, LineBundleTensor.tensorFiberHom (F := tensorLeft X ⋙ Over.forget (Spec k))
    (H := (algSpec k).rightOp) f u v⟩ : Pseudofunctor.Grothendieck.Hom (F := picardPoints X)
      ⟨R, LineBundleTensor.tensorFiber L M⟩ ⟨S, LineBundleTensor.tensorFiber L' M'⟩)

end ClassicalLanglands

end
