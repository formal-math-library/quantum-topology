/-
Adjunctions, dual pairs and Calabi–Yau objects in the thin symmetric monoidal bicategory of an
ordered commutative group.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.CalabiYauObject
import Canon.Lemmas.Bicategory.ThinSymmetricBundle

/-!
# Duality in the thin symmetric monoidal bicategory of an ordered commutative group

In `LocallyDiscrete P`, for an ordered additive commutative group `P`, there is a 1-cell
`a ⟶ b` exactly when `a ≤ b`, and every 2-cell is an identity.  So an equation between 2-cells
always holds, and what the data of a dual pair or of a Calabi–Yau object say is read off their
objects:

* `ThinModel.thinAdj f g`: two 1-cells in opposite directions are adjoint.
* `ThinModel.dualPair a`: the dual pair of `a` with `-a`; every object is fully dualizable
  (`isFullyDualizableObject`), and the two objects of a dual pair add up to zero
  (`left_add_right`).
* `ThinModel.calabiYau a`: the Calabi–Yau object on `a`.
-/

universe u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.ThinModel

section Preorder

variable {P : Type u} [Preorder P]

/-- Two invertible 2-cells of `LocallyDiscrete P` between the same 1-cells are equal. -/
theorem iso_ext {a b : LocallyDiscrete P} {f g : a ⟶ b} (e e' : f ≅ g) : e = e' :=
  Iso.ext (Subsingleton.elim _ _)

/-- Two 1-cells of `LocallyDiscrete P` in opposite directions are adjoint. -/
def thinAdj {a b : LocallyDiscrete P} (f : a ⟶ b) (g : b ⟶ a) : f ⊣ g where
  unit := (thinIso _ _).hom
  counit := (thinIso _ _).hom
  left_triangle := Subsingleton.elim _ _
  right_triangle := Subsingleton.elim _ _

/-- A 1-cell `a ⟶ b` of `LocallyDiscrete P` with `b ≤ a` has all adjoints. -/
theorem hasAllAdjoints {a b : LocallyDiscrete P} (f : a ⟶ b) (h : b.as ≤ a.as) :
    HasAllAdjoints f :=
  ⟨fun x y _ => y.as ≤ x.as, fun _ _ g hg =>
    ⟨⟨ofLE hg, le_of_hom g, ⟨thinAdj _ _⟩⟩, ⟨ofLE hg, le_of_hom g, ⟨thinAdj _ _⟩⟩⟩, h⟩

end Preorder

variable {P : Type u} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]

/-- The dual pair of `a` with `-a` in `LocallyDiscrete P`. -/
def dualPair (a : P) : (monoidal P).DualPair where
  left := ⟨a⟩
  right := ⟨-a⟩
  ev := ofLE (le_of_eq (add_neg_cancel a))
  coev := ofLE (le_of_eq (neg_add_cancel a).symm)
  cuspLeft := thinIso _ _
  cuspRight := thinIso _ _

/-- In every dual pair of `LocallyDiscrete P` the two objects add up to zero. -/
theorem left_add_right (D : (monoidal P).DualPair) : D.left.as + D.right.as = 0 := by
  have h₁ : D.left.as + D.right.as ≤ 0 := le_of_hom D.ev
  have h₂ : (0 : P) ≤ D.right.as + D.left.as := le_of_hom D.coev
  rw [add_comm] at h₂
  exact le_antisymm h₁ h₂

/-- Every object of `LocallyDiscrete P` is fully dualizable. -/
theorem isFullyDualizableObject (a : LocallyDiscrete P) :
    (monoidal P).IsFullyDualizableObject a :=
  ⟨dualPair a.as, rfl, hasAllAdjoints _ (le_of_eq (add_neg_cancel a.as).symm),
    hasAllAdjoints _ (le_of_eq (neg_add_cancel a.as))⟩

variable (P) in
/-- The Calabi–Yau object of `LocallyDiscrete P` on the object `a`, with dual `-a`. -/
def calabiYau (a : P) : (symMonBicat P).CalabiYauObject where
  dual := ⟨dualPair a, ofLE (le_of_eq (add_neg_cancel a).symm), thinAdj _ _⟩
  fullyDualizable := isFullyDualizableObject ⟨a⟩
  triv := thinIso _ _

end CategoryTheory.Bicategory.ThinModel
