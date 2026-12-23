import Canon.FusionFieldTheory.Framed.Proofs.Converse.ArrowClasses
import Canon.HigherCat.DwyerKan.Witnesses.SegalEquivalentObj
import Canon.HigherFusion.Condensation.Proofs.Completion

/-!
# Equivalences of arrow spaces and homotopy categories

A map of fold Segal spaces which is a Dwyer–Kan equivalence on the arrows between two objects is
bijective on the morphisms of the homotopy categories between them. Equality of classes of arrows
is read in a completion of the target.

## Main results

* `HigherFusion.SplitColimits.bijective_hoCat_map_map`
-/

noncomputable section

open CategoryTheory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace (homSpaceMap objMap)

namespace HigherFusion.SplitColimits

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{0} (n + 1)}

/-- In a fold Segal space with Kan levels arrows with one class are equivalent. -/
theorem isEquivalentObj_of_homMk_eq (hX : IsNFoldSegal X) (kX : ∀ K, SSet.KanComplex (X.obj K))
    {x y : X.Obj} {a b : (X.homSpace x y).Obj} (h : hoCat.homMk a = hoCat.homMk b) :
    IsEquivalentObj (X.homSpace x y) a b := by
  obtain ⟨Z, c, ⟨-, hZ, hc⟩, -⟩ := Condensation.exists_isCompletion_of_kan hX kX
  have h' := congrArg (hoCat.map c).map h
  rw [hoCat.map_map_homMk, hoCat.map_map_homMk] at h'
  exact (hc.2 x y).isEquivalentObj_of_map_of_isNFoldSegal (hX.homSpace x y) (hZ.1.homSpace _ _)
    ((FusionFieldTheory.homMk_eq_iff hZ).1 h')

/-- **Bijections of morphisms.** A Dwyer–Kan equivalence on the arrows between two objects is
bijective on the morphisms between them. -/
theorem bijective_hoCat_map_map (hX : IsNFoldSegal X) (hY : IsNFoldSegal Y)
    (kY : ∀ K, SSet.KanComplex (Y.obj K)) (f : X ⟶ Y) {x y : X.Obj}
    (h : IsDwyerKanEquivalence (homSpaceMap f x y)) :
    Function.Bijective ((hoCat.map f).map :
      (hoCat.mk x ⟶ hoCat.mk y) → ((hoCat.map f).obj (hoCat.mk x) ⟶
        (hoCat.map f).obj (hoCat.mk y))) := by
  refine ⟨fun g g' hg => ?_, fun g => ?_⟩
  · obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq hX.isSegalSpace_zeroSlice g
    obtain ⟨b, rfl⟩ := hoCat.exists_homMk_eq hX.isSegalSpace_zeroSlice g'
    rw [hoCat.map_map_homMk, hoCat.map_map_homMk] at hg
    exact hoCat.homMk_eq_of_isEquivalentObj (h.isEquivalentObj_of_map_of_isNFoldSegal
      (hX.homSpace x y) (hY.homSpace _ _) (isEquivalentObj_of_homMk_eq hY kY hg))
  · obtain ⟨b, hb⟩ := hoCat.exists_homMk_eq (x := objMap f x) (y := objMap f y)
      hY.isSegalSpace_zeroSlice g
    obtain ⟨q, hq⟩ := h.surjective_quot_map (Quot.mk _ b)
    obtain ⟨a, rfl⟩ := Quot.exists_rep q
    refine ⟨hoCat.homMk a, (hoCat.map_map_homMk f a).trans (Eq.trans ?_ hb)⟩
    exact congrArg (fun c => (CategoryTheory.Quotient.functor (hoRel Y)).map
      ((Paths.of (HoQuiver Y)).map c)) hq

end HigherFusion.SplitColimits
