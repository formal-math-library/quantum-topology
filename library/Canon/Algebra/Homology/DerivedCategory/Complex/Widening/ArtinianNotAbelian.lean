import Canon.Algebra.Homology.DerivedCategory.Complex
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Order.WellFounded

namespace ArtinianNotAbelianWidening

open CategoryTheory

/-- In the order category `ℕ` every object is Artinian: a strictly descending chain of
subobjects of `X` would have strictly decreasing underlying objects in `ℕ`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §5.3, unnumbered (prose), p. 84.
Catalogue: rt-def-artinian-abelian-category. -/
theorem isArtinianObject_nat (X : ℕ) : IsArtinianObject X := by
  rw [isArtinianObject_iff_not_strictAnti]
  intro f hf
  have hg : StrictAnti (fun n : ℕ => ((f n : ℕ))) := by
    intro a b hab
    have hlt : f b < f a := hf hab
    have h1 : (f b : ℕ) ≤ (f a : ℕ) := leOfHom (Subobject.ofLE _ _ hlt.le)
    refine lt_of_le_of_ne h1 ?_
    intro heq
    have h2 : (f a : ℕ) ≤ (f b : ℕ) := heq.ge
    exact (not_le_of_gt hlt) (Subobject.le_of_comm (homOfLE h2) (Subsingleton.elim _ _))
  exact not_strictAnti_of_wellFoundedLT _ hg

/-- In the order category `ℕ` every object is Noetherian: a strictly ascending chain of
subobjects of `X` would have strictly increasing underlying objects in `ℕ`, all at most `X`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §5.3, unnumbered (prose), p. 84.
Catalogue: rt-def-artinian-abelian-category. -/
theorem isNoetherianObject_nat (X : ℕ) : IsNoetherianObject X := by
  rw [isNoetherianObject_iff_not_strictMono]
  intro f hf
  have hg : StrictMono (fun n : ℕ => ((f n : ℕ))) := by
    intro a b hab
    have hlt : f a < f b := hf hab
    have h1 : (f a : ℕ) ≤ (f b : ℕ) := leOfHom (Subobject.ofLE _ _ hlt.le)
    refine lt_of_le_of_ne h1 ?_
    intro heq
    have h2 : (f b : ℕ) ≤ (f a : ℕ) := heq.ge
    exact (not_le_of_gt hlt) (Subobject.le_of_comm (homOfLE h2) (Subsingleton.elim _ _))
  have hb : ((f (X + 1) : ℕ)) ≤ X := leOfHom (f (X + 1)).arrow
  have hid : X + 1 ≤ ((f (X + 1) : ℕ)) := hg.id_le (X + 1)
  omega

/-- The order category `ℕ` is Artinian and Noetherian in the sense of the declarations.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §5.3, unnumbered (prose), p. 84.
Catalogue: rt-def-artinian-abelian-category. -/
theorem isArtinianCategory_and_isNoetherianCategory_nat :
    IsArtinianCategory.{0, 0} ℕ ∧ IsNoetherianCategory.{0, 0} ℕ :=
  ⟨⟨isArtinianObject_nat⟩, ⟨isNoetherianObject_nat⟩⟩

/-- The order category `ℕ` carries no abelian structure: an abelian category has a zero
object `Z`, and then a morphism `Z + 1 ⟶ Z`, that is `Z + 1 ≤ Z`, would exist. So the
source's standing assumption (an abelian category) fails at
this instance.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §5.3, unnumbered (prose), p. 84.
Catalogue: rt-def-artinian-abelian-category. -/
theorem isEmpty_abelian_nat : IsEmpty (Abelian.{0, 0} ℕ) := by
  refine ⟨fun h => ?_⟩
  let _ : Abelian.{0, 0} ℕ := h
  obtain ⟨Z, hZ⟩ := Limits.HasZeroObject.zero (C := ℕ)
  have hle : Z + 1 ≤ Z := leOfHom (hZ.from_ (Z + 1))
  omega

end ArtinianNotAbelianWidening
