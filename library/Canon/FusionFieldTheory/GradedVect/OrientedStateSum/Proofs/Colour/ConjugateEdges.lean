/-
The classes of edges of conjugate 1-morphisms.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Composition
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.TensorObjLabels
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.PartLabels

/-!
# The classes of edges of conjugate 1-morphisms

Over the forgetting of marks, a 1-morphism of a label composed with invertible ones, or replaced
by an isomorphic one, keeps the component of its edge: the arrow of a composite has the composite
class, and by completeness classes differing by isomorphisms have edges in one component.

## Main results

* `FusionFieldTheory.Colour.π₀_pinnedι_arr_eq`: arrows with one class of edges.
* `FusionFieldTheory.Colour.π₀_pinnedι_eq_of_conj`: **conjugate 1-morphisms.**
-/

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace
open HigherCat.Bridge (mapPoint pinnedι pinned levelPoint)
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable

noncomputable section

namespace FusionFieldTheory.Colour

/-- Arrows with one class of edges have 1-morphisms over edges in one component. -/
theorem π₀_pinnedι_arr_eq {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 2)}
    (hX : IsCompleteNFoldSegal X) {x y x' y' : X.Obj} {p : (X.homSpace x y).Obj}
    {q : (X.homSpace x' y').Obj}
    (h : Dualizable.arrowClass (n := n + 1) hX (hoCat.homMk p) =
      Dualizable.arrowClass (n := n + 1) hX (hoCat.homMk q)) :
    SSet.π₀.mk (mapPoint (pinnedι (X.cells 1)) (arr hX p).edge) =
      SSet.π₀.mk (mapPoint (pinnedι (X.cells 1)) (arr hX q).edge) := by
  have key : ∀ {a b : X.Obj} (r : (X.homSpace a b).Obj),
      mapPoint (pinnedι (X.cells 1)) (arr hX r).edge =
        ((placeInv X (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
          (((X.curry _⦋1⦌).map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op).app (op ⦋0⦌)
            (objMap (TensorCat.TCPresentation.homSpaceArrow X a b) r)) := fun {a b} r => by
    refine (mapPoint_pinnedι_arrFunctor hX a b r).trans ?_
    exact congrArg (((placeInv X (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌))
      (congrArg (fun θ => θ.app (op ⦋0⦌) r)
        ((TensorCat.TCPresentation.homSpaceArrow X a b).naturality
          (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op))
  rw [arrowClass_homMk, arrowClass_homMk] at h
  rw [key, key]
  exact HigherCat.Bridge.π₀_mk_app_eq ((placeInv X (op ⦋1⦌)).app (op ⦋0⦌))
    (HigherCat.Bridge.π₀_mk_app_eq
      ((X.curry _⦋1⦌).map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op) h)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hC : IsSymmetricMonoidalComplete C}
  {m : SegalGamma}

/-- Isomorphic 1-morphisms are over edges in one component. -/
theorem π₀_pinnedι_eq_of_iso {a b : LabelBicat hC m} {f g : a ⟶ b} (i : f ≅ g) :
    SSet.π₀.mk (mapPoint (pinnedι ((C.obj m).cells 1)) f.edge) =
      SSet.π₀.mk (mapPoint (pinnedι ((C.obj m).cells 1)) g.edge) :=
  π₀_mapPoint_eq_of_iso (isSegalSpace_cells_row hC m) (isSegalSpace_cells_column hC m)
    (CobordismLow.DimensionTwo.DualPart.isCompleteSegalSpace_cells_row hC m (op ⦋1⦌))
    (f := f.edge) (g := g.edge) ⟨i.hom, i.inv, i.hom_inv_id, i.inv_hom_id⟩

/-- An invertible 1-morphism on the left keeps the component. -/
theorem π₀_pinnedι_comp_left {a b c : LabelBicat hC m} {i : a ⟶ b} (hi : IsInvertible i)
    (g : b ⟶ c) :
    SSet.π₀.mk (mapPoint (pinnedι ((C.obj m).cells 1)) (i ≫ g).edge) =
      SSet.π₀.mk (mapPoint (pinnedι ((C.obj m).cells 1)) g.edge) := by
  obtain ⟨x, rfl⟩ : ∃ x, pt (n := 0) (hC.2 m) x = a :=
    Boundary.pt_surjective (n := 0) (hC.2 m) a
  obtain ⟨y, rfl⟩ : ∃ y, pt (n := 0) (hC.2 m) y = b :=
    Boundary.pt_surjective (n := 0) (hC.2 m) b
  obtain ⟨z, rfl⟩ : ∃ z, pt (n := 0) (hC.2 m) z = c :=
    Boundary.pt_surjective (n := 0) (hC.2 m) c
  obtain ⟨u, rfl⟩ := exists_arrFunctor_obj_eq (n := 0) (hC.2 m) x y i
  obtain ⟨v, rfl⟩ := exists_arrFunctor_obj_eq (n := 0) (hC.2 m) y z g
  have := Extension.isIso_homMk_of_isInvertible (n := 0) (hC.2 m) hi
  obtain ⟨w, hw, ⟨k⟩⟩ := exists_comp_arr_iso (n := 0) (hC.2 m) u v
  refine (π₀_pinnedι_eq_of_iso (hC := hC) k).trans (π₀_pinnedι_arr_eq (n := 0) (hC.2 m) ?_)
  rw [hw]
  exact arrowClass_comp_left (hC.2 m) _ _

/-- An invertible 1-morphism on the right keeps the component. -/
theorem π₀_pinnedι_comp_right {a b c : LabelBicat hC m} (g : a ⟶ b) {j : b ⟶ c}
    (hj : IsInvertible j) :
    SSet.π₀.mk (mapPoint (pinnedι ((C.obj m).cells 1)) (g ≫ j).edge) =
      SSet.π₀.mk (mapPoint (pinnedι ((C.obj m).cells 1)) g.edge) := by
  obtain ⟨x, rfl⟩ : ∃ x, pt (n := 0) (hC.2 m) x = a :=
    Boundary.pt_surjective (n := 0) (hC.2 m) a
  obtain ⟨y, rfl⟩ : ∃ y, pt (n := 0) (hC.2 m) y = b :=
    Boundary.pt_surjective (n := 0) (hC.2 m) b
  obtain ⟨z, rfl⟩ : ∃ z, pt (n := 0) (hC.2 m) z = c :=
    Boundary.pt_surjective (n := 0) (hC.2 m) c
  obtain ⟨u, rfl⟩ := exists_arrFunctor_obj_eq (n := 0) (hC.2 m) x y g
  obtain ⟨v, rfl⟩ := exists_arrFunctor_obj_eq (n := 0) (hC.2 m) y z j
  have := Extension.isIso_homMk_of_isInvertible (n := 0) (hC.2 m) hj
  obtain ⟨w, hw, ⟨k⟩⟩ := exists_comp_arr_iso (n := 0) (hC.2 m) u v
  refine (π₀_pinnedι_eq_of_iso (hC := hC) k).trans (π₀_pinnedι_arr_eq (n := 0) (hC.2 m) ?_)
  rw [hw]
  exact arrowClass_comp_right (hC.2 m) _ _

/-- **Conjugate 1-morphisms**: with invertible ends, in one component. -/
theorem π₀_pinnedι_eq_of_conj {a b a' b' : LabelBicat hC m} {i : a ⟶ a'} (hi : IsInvertible i)
    {j : b ⟶ b'} (hj : IsInvertible j) {f : a ⟶ b} {g : a' ⟶ b'} (e : f ≫ j ≅ i ≫ g) :
    SSet.π₀.mk (mapPoint (pinnedι ((C.obj m).cells 1)) f.edge) =
      SSet.π₀.mk (mapPoint (pinnedι ((C.obj m).cells 1)) g.edge) :=
  (π₀_pinnedι_comp_right f hj).symm.trans
    ((π₀_pinnedι_eq_of_iso e).trans (π₀_pinnedι_comp_left hi g))

end FusionFieldTheory.Colour
