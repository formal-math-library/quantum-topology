import Canon.Lemmas.DerivedGeometry.FunctorPrestack

/-!
# The points of the prestack of a functor

The points over `A` of the prestack of a functor `F` on commutative algebras are the elements of
`F (π₀ A)`, and a natural transformation acts on them as on elements.

## Main definitions and results

* `DerivedGeometry.functorPoint F A a`: the point over `A` of an element.
* `DerivedGeometry.exists_functorPoint_eq`, `DerivedGeometry.functorPoint_injective`: every point is
  that of one element.
* `DerivedGeometry.functorPrestackMap_functorPoint`: naturality.
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] (F : CommAlgCat.{u} k ⥤ Type u)

/-- The point over `A` of an element of `F (π₀ A)`. -/
def functorPoint (A : (animatedAlgebras k) _⦋0⦌) (a : F.obj (piZeroObj A)) :
    (functorPrestack F).points _⦋0⦌ :=
  ⟨((ComposableArrows.mk₀ ⟨piZeroObj A, a⟩ : (nerve F.Elements : SSet.{u + 1}) _⦋0⦌), A),
    ComposableArrows.ext₀ rfl⟩

theorem proj_functorPoint (A : (animatedAlgebras k) _⦋0⦌) (a : F.obj (piZeroObj A)) :
    (functorPrestack F).proj.app _ (functorPoint F A a) = A :=
  rfl

variable {F}

/-- Every point is that of an element. -/
theorem exists_functorPoint_eq (x : (functorPrestack F).points _⦋0⦌) :
    ∃ a : F.obj (piZeroObj ((functorPrestack F).proj.app _ x)), functorPoint F _ a = x := by
  obtain ⟨⟨x, B⟩, hx⟩ := x
  obtain ⟨⟨R, r⟩, rfl⟩ := nerveEquiv.symm.surjective x
  obtain rfl : R = piZeroObj B :=
    congrArg (fun z : ComposableArrows (CommAlgCat.{u} k) 0 => z.obj 0) hx
  exact ⟨r, Subtype.ext rfl⟩

/-- Different elements give different points. -/
theorem functorPoint_injective (A : (animatedAlgebras k) _⦋0⦌) :
    Function.Injective (functorPoint F A) := fun a b h => by
  have h' := congrArg (fun z => (show ComposableArrows F.Elements 0 from z.1.1).obj 0) h
  exact eq_of_heq (Sigma.mk.inj h').2

/-- The map of prestacks of a natural transformation acts on elements. -/
theorem functorPrestackMap_functorPoint {G : CommAlgCat.{u} k ⥤ Type u} (α : F ⟶ G)
    (A : (animatedAlgebras k) _⦋0⦌) (a : F.obj (piZeroObj A)) :
    (Prestack.Hom.points (functorPrestackMap α)).app _ (functorPoint F A a) =
      functorPoint G A (α.app _ a) :=
  Subtype.ext (Prod.ext (ComposableArrows.ext₀ rfl) rfl)

end DerivedGeometry

end
