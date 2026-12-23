import Canon.Bridge.Proofs.HigherCat.HoEquivalence.Replacement
import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanComplete
import Canon.HigherCat.DwyerKan.Witnesses.SegalEquivalentObj
import Canon.Lemmas.HigherCat.HomSpaceDiscrete

/-!
# The categories of morphisms of a completion

Let `i : X ⟶ Y` be a completion of a 2-fold Segal space. Between the images of two objects whose
space of arrows in `X` is already complete, the space of arrows of `Y` is levelwise weakly
equivalent to that of `X`; so discreteness of the mapping spaces passes to `Y`. The homotopy
categories of the spaces of arrows are equivalent in any case.

## Main results

* `CobordismGeneral.Algebras.isWeakEquivalence_homSpaceMap_app_of_isCompletion`
* `CobordismGeneral.Algebras.isEquivalence_hoCat_map_homSpaceMap`
* `CobordismGeneral.Algebras.isHomotopicallyDiscrete_homSpace_of_isCompletion`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace CobordismGeneral.Algebras

variable {X Y : NUpleSimplicialSpace.{u} 2} {i : X ⟶ Y}

/-- A completion of a 2-fold Segal space is a levelwise weak equivalence on a space of arrows
that is already complete. -/
theorem isWeakEquivalence_homSpaceMap_app_of_isCompletion (hi : IsCompletion i) {x y : X.Obj}
    (hc : IsCompleteNFoldSegal (X.homSpace x y)) (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((homSpaceMap i x y).app K) :=
  IsDwyerKanEquivalence.isWeakEquivalence_app_of_isCompleteNFoldSegal (hi.2.2.2 x y) hc
    (isCompleteNFoldSegal_homSpace hi.2.1 _ _) K

/-- A completion of a 2-fold Segal space induces equivalences of the homotopy categories of the
spaces of arrows. -/
theorem isEquivalence_hoCat_map_homSpaceMap (hi : IsCompletion i) (x y : X.Obj) :
    (hoCat.map (homSpaceMap i x y)).IsEquivalence :=
  HoCatSanity.hoCat.map_isEquivalence_of_isDwyerKanEquivalence
    (hi.1.homSpace x y).isSegalSpace_zeroSlice (hi.2.1.1.homSpace _ _).isSegalSpace_zeroSlice _
    (hi.2.2.2 x y)

/-- If a space of arrows of `X` is complete with homotopically discrete mapping spaces, then so
are the mapping spaces of the corresponding space of arrows of a completion. -/
theorem isHomotopicallyDiscrete_homSpace_of_isCompletion (hi : IsCompletion i) {x y : X.Obj}
    (hc : IsCompleteNFoldSegal (X.homSpace x y))
    (h : ∀ f g : (X.homSpace x y).Obj,
      IsHomotopicallyDiscrete ((X.homSpace x y).homSpace f g).core)
    (f g : (Y.homSpace (objMap i x) (objMap i y)).Obj) :
    IsHomotopicallyDiscrete ((Y.homSpace (objMap i x) (objMap i y)).homSpace f g).core :=
  isHomotopicallyDiscrete_homSpace_of_isWeakEquivalence (homSpaceMap i x y)
    (fun K => hc.2.1 K.unop) (fun K => (isCompleteNFoldSegal_homSpace hi.2.1 _ _).2.1 K.unop)
    (isWeakEquivalence_homSpaceMap_app_of_isCompletion hi hc) h f g

end CobordismGeneral.Algebras
