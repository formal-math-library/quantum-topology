/-
Cyclic classes of 2-morphisms from the cells of the spaces of 1-morphisms.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.ArrowTranspose
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.CyclicPower

/-!
# Cyclic classes from cells

The morphisms of classes of the spaces of 2-morphisms are the 2-morphisms of the bicategories of
cells of the spaces of 1-morphisms of a target. So the morphisms of classes have fixed ones, are
symmetric at identities and are kept by cyclic permutation when the 2-morphisms of these
bicategories are.

## Main results

* `FusionFieldTheory.Extension.hasCyclicClassesAt_of_cells`: **cyclic classes from cells.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
  CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable (arr arrFunctor arrIdIso pt exists_comp_arr_iso nonempty_arr_iso
  nontrivial_hom_arr_iff)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

universe u

section Classes

variable {X : NUpleSimplicialSpace.{u} 2} (hX : IsCompleteNFoldSegal X) {x y : X.Obj}

variable (x y) in
/-- Between two points of the bicategory of cells some 2-morphism between any two 1-morphisms is
fixed by automorphisms, different 2-morphisms go both ways and are kept by cyclic permutation. -/
abbrev HaveCyclicCells : Prop :=
  (∀ f g : pt (n := 0) hX x ⟶ pt (n := 0) hX y, ∃ z : f ⟶ g,
      ∀ (i : f ≅ f) (j : g ≅ g), i.hom ≫ z ≫ j.hom = z) ∧
    (∀ f g : pt (n := 0) hX x ⟶ pt (n := 0) hX y, Nontrivial (f ⟶ g) ↔ Nontrivial (g ⟶ f)) ∧
    ∀ (d : pt (n := 0) hX x ⟶ pt (n := 0) hX y) (q : pt (n := 0) hX y ⟶ pt (n := 0) hX x),
      Nontrivial (d ≫ q ⟶ 𝟙 _) ↔ Nontrivial (q ≫ d ⟶ 𝟙 _)

/-- A fixed cell between 1-morphisms gives a fixed morphism of classes. -/
theorem exists_fixed_of_cells (h : HaveCyclicCells hX x y) (P Q : (X.homSpace x y).Obj) :
    ∃ z : hoCat.mk P ⟶ hoCat.mk Q,
      ∀ (i : hoCat.mk P ≅ hoCat.mk P) (j : hoCat.mk Q ≅ hoCat.mk Q), i.hom ≫ z ≫ j.hom = z := by
  obtain ⟨z, hz⟩ := h.1 (arr (n := 0) hX P) (arr (n := 0) hX Q)
  refine ⟨(arrFunctor (n := 0) hX x y).preimage z,
    fun i j => (arrFunctor (n := 0) hX x y).map_injective ?_⟩
  simp only [Functor.map_comp, Functor.map_preimage]
  exact hz ((arrFunctor (n := 0) hX x y).mapIso i) ((arrFunctor (n := 0) hX x y).mapIso j)

/-- The cells from a composite to the identity as morphisms of classes. -/
theorem nontrivial_comp_arr_iff {d : (X.homSpace x y).Obj} {e : (X.homSpace y x).Obj}
    {c : (X.homSpace x x).Obj} (hc : hoCat.homMk c = hoCat.homMk d ≫ hoCat.homMk e) :
    Nontrivial (hoCat.mk c ⟶ hoCat.mk (X.idHom x)) ↔
      Nontrivial (arr (n := 0) hX d ≫ arr (n := 0) hX e ⟶ 𝟙 (pt (n := 0) hX x)) := by
  obtain ⟨c', hc', ⟨i⟩⟩ := exists_comp_arr_iso (n := 0) hX d e
  obtain ⟨j⟩ := nonempty_arr_iso (n := 0) hX (hc.trans hc'.symm)
  rw [nontrivial_hom_arr_iff (n := 0) hX]
  exact (Iso.homCongr (j ≪≫ i.symm) (arrIdIso (n := 0) hX x)).nontrivial_congr

/-- Cyclic permutation of cells gives that of classes. -/
theorem nontrivial_classes_cyclic
    (h : HaveCyclicCells hX x y) {d : (X.homSpace x y).Obj}
    {e : (X.homSpace y x).Obj} {c : (X.homSpace x x).Obj}
    {c' : (X.homSpace y y).Obj} (hc : hoCat.homMk c = hoCat.homMk d ≫ hoCat.homMk e)
    (hc' : hoCat.homMk c' = hoCat.homMk e ≫ hoCat.homMk d) :
    Nontrivial (hoCat.mk c ⟶ hoCat.mk (X.idHom x)) ↔
      Nontrivial (hoCat.mk c' ⟶ hoCat.mk (X.idHom y)) :=
  (nontrivial_comp_arr_iff hX hc).trans ((h.2.2 _ _).trans (nontrivial_comp_arr_iff hX hc').symm)

/-- Symmetry of cells gives that of classes. -/
theorem nontrivial_classes_symm
    (h : HaveCyclicCells hX x y) (p q : (X.homSpace x y).Obj) :
    Nontrivial (hoCat.mk p ⟶ hoCat.mk q) ↔ Nontrivial (hoCat.mk q ⟶ hoCat.mk p) :=
  (nontrivial_hom_arr_iff (n := 0) hX p q).trans
    ((h.2.1 _ _).trans (nontrivial_hom_arr_iff (n := 0) hX q p).symm)

end Classes

variable {E : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hE : IsSymmetricMonoidalComplete E)

/-- **Cyclic classes from cells.** -/
theorem hasCyclicClassesAt_of_cells (x y : (E.obj oneLabel).Obj)
    (h : ∀ u v : ((E.obj oneLabel).homSpace x y).Obj,
      HaveCyclicCells (isCompleteNFoldSegal_homSpace (hE.2 oneLabel) x y) u v) :
    HasCyclicClassesAt E x y where
  fixed u P Q :=
    exists_fixed_of_cells (isCompleteNFoldSegal_homSpace (hE.2 oneLabel) x y) (h u u) P Q
  swap u c :=
    nontrivial_classes_symm (isCompleteNFoldSegal_homSpace (hE.2 oneLabel) x y) (h u u) c _
  cyclic u v _ _ _ _ hc hc' :=
    nontrivial_classes_cyclic (isCompleteNFoldSegal_homSpace (hE.2 oneLabel) x y) (h u v) hc hc'

end FusionFieldTheory.Extension
