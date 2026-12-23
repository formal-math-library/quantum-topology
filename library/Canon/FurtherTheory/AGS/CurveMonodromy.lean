import Canon.DefectTQFT.AGS.CurveMonodromy
import Canon.Lemmas.FurtherTheory.AGS.LoopUnit
import Canon.TensorCat.Ribbon

/-!
# Monodromies of elements of the fundamental group, after Alekseev and Schomerus

The quantum monodromy of a product of elements of the fundamental group of a fat graph with one
vertex is the product of the monodromies times `κ` to the weight of the passage from the first to
the second, `κ` being a square root of the ribbon element.  An automorphism of the fundamental
group acts on the loop algebra by carrying the monodromy of an element to that of its image.

## Main definitions

* `FurtherTheory.AGS.IsPathMonodromy κ P F w M`: `M` is the monodromy `M(w)`.
* `FurtherTheory.AGS.IsMonodromyEndomorphism θ P F ρ φ`: `φ` carries `M(w)` to `M(ρ w)`.
-/

universe v u

open CategoryTheory MonoidalCategory
open DefectTQFT.AGS (turnSum)

namespace FurtherTheory.AGS

variable {n : ℕ} {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [∀ X : C, (tensorLeft X).IsLeftAdjoint]

/-- The normalised matrices `κ⁻¹ M^V` of the `i`-th loop as an invertible element: they have an
inverse for the product of matrices by `FurtherTheory.AGS.isUnit_loopMonodromy`. -/
noncomputable def loopUnit (κ : 𝟭 C ≅ 𝟭 C) (P : GluingPattern n)
    (F : BraidedCategory.CoendAlgebra C) (i : Fin n) :
    (_root_.AGS.Monodromy (GluingPattern.algebra P F).X)ˣ :=
  (isUnit_loopMonodromy κ P F i : IsUnit (_root_.AGS.loopMonodromy κ P F i)).unit

/-- `M` is the quantum monodromy `M(w)` of the element `w` of the fundamental group of a fat
graph with one vertex, for a square root `κ` of the ribbon element: the product along the reduced
word of `w` of the normalised matrices `κ⁻¹ M^V` of the loops and, for inverse letters, of their
inverse matrices, times `κ` to the sum, over the pairs of neighbouring letters, of the weight `1`
when one arrives by the first before one leaves by the second, counted from the cilium, and `-1`
otherwise.  Another root multiplies the monodromies of all elements but the trivial one by the same
factor of square `1`, so the positivity by which the source picks its root is not asked for.

See more: alekseev-schomerus-representation-theory-chern p.38; alekseev-schomerus-representation-theory-chern p.7
Convention: `v` acts as the inverse twist, so `(κκ)⁻¹` is required to be a ribbon structure; a loop runs from the first foot of its handle to the second; an inverse letter has the inverse matrix, which exists, and the trivial element the unit matrix; any one-vertex pattern is allowed. -/
def IsPathMonodromy (κ : 𝟭 C ≅ 𝟭 C) (P : GluingPattern n) (F : BraidedCategory.CoendAlgebra C)
    (w : FreeGroup (Fin n)) (M : _root_.AGS.Monodromy (GluingPattern.algebra P F).X) : Prop :=
  TensorCat.IsRibbon (κ ≪≫ κ).symm ∧
    M = _root_.AGS.Monodromy.scale κ (turnSum P w.toWord) (FreeGroup.lift (loopUnit κ P F) w).1

/-- The endomorphism `φ` of the loop algebra lifts `ρ`: for a square root `κ` of the ribbon
element every element `w` has its monodromy `M(w)`, and `φ` carries `M(w)` to `M(ρ w)`.

See more: alekseev-schomerus-representation-theory-chern p.39
Convention: the twist `θ` is `v⁻¹`; an endomorphism of algebras, for any endomorphism `ρ` of the free group; for those of mapping classes, which fix the element around the cilium, any root gives the same, and uniqueness and invertibility are no part of the notion. -/
def IsMonodromyEndomorphism (θ : 𝟭 C ≅ 𝟭 C) (P : GluingPattern n)
    (F : BraidedCategory.CoendAlgebra C) (ρ : FreeGroup (Fin n) →* FreeGroup (Fin n))
    (φ : GluingPattern.algebra P F ⟶ GluingPattern.algebra P F) : Prop :=
  ∃ κ : 𝟭 C ≅ 𝟭 C, κ ≪≫ κ = θ.symm ∧
    ∃ M : FreeGroup (Fin n) → _root_.AGS.Monodromy (GluingPattern.algebra P F).X,
      (∀ w, IsPathMonodromy κ P F w (M w)) ∧ ∀ w V, M w V ≫ φ.hom = M (ρ w) V

end FurtherTheory.AGS
