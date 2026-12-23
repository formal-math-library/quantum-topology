import Canon.HigherCat.NUple
import Canon.Other.Proofs.HigherCategory.SimplicialSpace.InjectiveReplacement
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.HomFibrant

/-!
# Renaming the directions of a multi-simplicial space

Along an equality of their numbers the directions of a multi-simplicial space are renamed. This
commutes with the spaces of morphisms in the first direction and keeps injective fibrancy.

## Main definitions and results

* `HigherCat.Bridge.castIndex h`: the renaming functor.
* `HigherCat.Bridge.castHomIso`: it commutes with the spaces of morphisms.
-/

universe u

open CategoryTheory Simplicial Opposite
open Canon.MultiSimplicialSpace (Hom identity mapHom)

namespace HigherCat.Bridge

variable {m n : ℕ}

/-- Renaming the directions along an equality of their numbers. -/
def castIndex (h : m = n) : NUpleSimplicialSpace.{u} m ⥤ NUpleSimplicialSpace.{u} n :=
  (Functor.whiskeringLeft _ _ _).obj
    (Functor.pi' fun i : Fin m => Pi.eval (fun _ : Fin n => SimplexCategory) (Fin.cast h i)).op

/-- Renaming keeps injective fibrancy. -/
theorem isInjectivelyFibrant_castIndex (h : m = n) {X : NUpleSimplicialSpace.{u} m}
    (hX : Canon.IsInjectivelyFibrant X) :
    Canon.IsInjectivelyFibrant ((castIndex h).obj X) := by
  subst h
  exact hX

/-- Renaming keeps the levels. -/
theorem kanComplex_castIndex_obj (h : m = n) {X : NUpleSimplicialSpace.{u} m}
    (hX : ∀ K, SSet.KanComplex (X.obj K)) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex (((castIndex h).obj X).obj K) :=
  hX _

/-- Renaming commutes with the spaces of morphisms in the first direction. -/
def castHomIso : ∀ {m n : ℕ} (h : m = n) (h' : m + 1 = n + 1)
    (X : NUpleSimplicialSpace.{u} (m + 1)) (c : X.Obj),
    Hom (X := (castIndex h').obj X) c c ≅ (castIndex h).obj (Hom (X := X) c c)
  | _, _, rfl, _, _, _ => Iso.refl _

/-- The comparison carries identities to identities. -/
theorem castHomIso_inv_identity (h : m = n) (h' : m + 1 = n + 1)
    (X : NUpleSimplicialSpace.{u} (m + 1)) (c : X.Obj) :
    ((castHomIso h h' X c).inv.app (op (zeroIndex n))).app (op ⦋0⦌) (identity (X := X) c) =
      identity (X := (castIndex h').obj X) c := by
  subst h
  rfl

/-- The comparison is natural. -/
theorem castHomIso_inv_naturality (h : m = n) (h' : m + 1 = n + 1)
    {X Y : NUpleSimplicialSpace.{u} (m + 1)} (F : X ⟶ Y) (c : X.Obj) :
    (castIndex h).map (mapHom F c c) ≫ (castHomIso h h' Y _).inv =
      (castHomIso h h' X c).inv ≫ mapHom ((castIndex h').map F) c c := by
  subst h
  rfl

end HigherCat.Bridge
