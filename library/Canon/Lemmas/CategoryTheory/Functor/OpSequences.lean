import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Isomorphisms of projective systems

A projective system is determined by the maps between adjacent objects, and so are its
isomorphisms.

## Main definitions

* `CategoryTheory.NatIso.ofOpSequence`: the isomorphism of projective systems given by compatible
  isomorphisms of the objects.
* `CategoryTheory.Functor.ofOpSequenceCompIso`: the image of a projective system under a functor.
-/

open Opposite

namespace CategoryTheory

variable {C D : Type*} [Category* C] [Category* D]

/-- Isomorphisms between the objects of two projective systems that are compatible with the maps
between adjacent objects. -/
def NatIso.ofOpSequence {H K : ℕᵒᵖ ⥤ C} (e : ∀ n : ℕ, H.obj (op n) ≅ K.obj (op n))
    (h : ∀ n : ℕ, H.map (homOfLE n.le_succ).op ≫ (e n).hom =
      (e (n + 1)).hom ≫ K.map (homOfLE n.le_succ).op) : H ≅ K :=
  NatIso.ofComponents (fun n ↦ e n.unop) fun f ↦
    (NatTrans.ofOpSequence (fun n ↦ (e n).hom) h).naturality f

/-- The image of the projective system with given maps between adjacent objects. -/
def Functor.ofOpSequenceCompIso {X : ℕ → C} (f : ∀ n, X (n + 1) ⟶ X n) (T : C ⥤ D) :
    ofOpSequence f ⋙ T ≅ ofOpSequence (X := fun n ↦ T.obj (X n)) fun n ↦ T.map (f n) :=
  NatIso.ofOpSequence (fun _ ↦ Iso.refl _) fun n ↦ by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact (congrArg T.map (ofOpSequence_map_homOfLE_succ f n)).trans
      (ofOpSequence_map_homOfLE_succ (X := fun n ↦ T.obj (X n)) (fun n ↦ T.map (f n)) n).symm

end CategoryTheory
