/-
Labels of pairs at the marks of a hub.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.HubPairs
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.EdgeImage
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.PartLabels
import Canon.Lemmas.HigherCat.LoopActionUnit

/-!
# Labels of pairs at the marks of a hub

Marks of a hub to which the spaces of labels map by weak equivalences are, up to equivalence,
images of labels, and of labels with equivalent images the classes are isomorphic. So if the two
projections of marks of pairs are equivalent to the images of given labels, the marks are
equivalent to images of labels of pairs with these projections.

* `FusionFieldTheory.Handles.nonempty_iso_of_hub_equivalence`: labels with equivalent images.
* `FusionFieldTheory.Handles.exists_pairLabels`: **the labels of pairs at the marks.**
-/

open CategoryTheory CategoryTheory.Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable (pt isMarked_cells)
open FusionFieldTheory.Boundary (cellsMarkMap)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.Handles

variable {V B V' B' : NUpleSimplicialSpace.{0} 2}

/-- Equivalent objects of the bicategory of a complete space are in one component. -/
theorem π₀_mk_eq_of_pt_equivalence (hV : IsCompleteNFoldSegal V) {x y : V.Obj}
    (e : Equivalence (pt hV x) (pt hV y)) : SSet.π₀.mk x = SSet.π₀.mk y := by
  obtain ⟨w, hw⟩ := Dualizable.exists_arrFunctor_obj_eq hV x y e.hom
  have h : IsInvertible e.hom := ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩
  rw [← hw] at h
  have := Extension.isIso_homMk_of_isInvertible (n := 0) hV h
  exact Extension.π₀_mk_eq_of_iso hV (hoCat.homMk w)

/-- Equivalent marks are in one component. -/
theorem π₀_mk_mark_eq_of_equivalence (hV : IsCompleteNFoldSegal V)
    {a b : MarkedBicat (isMarked_cells hV)} (e : Equivalence a b) :
    SSet.π₀.mk a.mark = SSet.π₀.mk b.mark := by
  obtain ⟨x, rfl⟩ := Boundary.pt_surjective (n := 0) hV a
  obtain ⟨y, rfl⟩ := Boundary.pt_surjective (n := 0) hV b
  exact π₀_mk_app_eq _ (π₀_mk_eq_of_pt_equivalence hV e)

/-- Objects whose marks are in one component are in one component. -/
theorem π₀_mk_eq_of_mark (hV : IsCompleteNFoldSegal V) {x y : V.Obj}
    (h : SSet.π₀.mk (pt hV x).mark = SSet.π₀.mk (pt hV y).mark) :
    SSet.π₀.mk x = SSet.π₀.mk y := by
  obtain ⟨e⟩ := Extension.nonempty_equivalence_of_π₀_eq
    (fun a => hV.1.1.isSegalSpace_cells_row (by omega) a)
    (fun b => hV.1.1.isSegalSpace_cells_column one_pos (by omega) b) h
  exact π₀_mk_eq_of_pt_equivalence hV e

/-- **Labels with equivalent images in a hub have isomorphic classes.** -/
theorem nonempty_iso_of_hub_equivalence (hB : IsCompleteNFoldSegal B)
    (hB' : IsCompleteNFoldSegal B') (Θ : B ⟶ B') (hΘ : ∀ K, IsWeakEquivalence (Θ.app K))
    {x y : B.Obj} (h : SSet.π₀.mk ((cellsMarkMap hB hB' Θ).pseudofunctor.obj (pt hB x)).mark =
      SSet.π₀.mk ((cellsMarkMap hB hB' Θ).pseudofunctor.obj (pt hB y)).mark) :
    Nonempty (hoCat.mk x ≅ hoCat.mk y) := by
  refine hoCat.nonempty_iso_of_isEquivalentObj
    ((isEquivalentObj_iff_of_isCompleteNFoldSegal hB x y).2 ((hΘ _).bijective_mapπ₀.1 ?_))
  rw [Boundary.obj_cellsMarkMap hB hB' Θ rfl, Boundary.obj_cellsMarkMap hB hB' Θ rfl] at h
  exact π₀_mk_eq_of_mark hB' h

variable {Y Y' : SimplicialObject (SimplicialObject SSet.{0})} {hr : ∀ a, IsSegalSpace (Y.obj a)}
  {hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)} {hr' : ∀ a, IsSegalSpace (Y'.obj a)}
  {hc' : ∀ b, IsSegalSpace (Y' ⋙ (evaluation _ _).obj b)}

/-- **The labels of pairs at the marks.** Marks of pairs whose projections are equivalent to the
images of given labels are equivalent to the images of labels of pairs with these projections. -/
theorem exists_pairLabels (hV : IsCompleteNFoldSegal V) (hB : IsCompleteNFoldSegal B)
    (hV' : IsCompleteNFoldSegal V') (hB' : IsCompleteNFoldSegal B') (Θ : V ⟶ V')
    (hΘ : ∀ K, IsWeakEquivalence (Θ.app K)) (Θ' : B ⟶ B')
    (hΘ' : ∀ K, IsWeakEquivalence (Θ'.app K)) (ψ : Y ⟶ V'.cells 1) (ψ' : Y' ⟶ B'.cells 1)
    {κ : Type} (a : κ → MarkedBicat (isMarked_pinned hr hc)) {σ : Type} (α : σ → (V ⟶ B))
    (χ : σ → (V' ⟶ B')) (g : σ → (Y ⟶ Y')) (hχ : ∀ s, α s ≫ Θ' = Θ ≫ χ s)
    (hg : ∀ s, g s ≫ ψ' = ψ ≫ HigherCat.Bridge.cellsMap 1 (χ s)) (M : σ → κ → B.Obj)
    (hM : ∀ s b, Nonempty (Equivalence
      ((cellsMarkMap hB hB' Θ').pseudofunctor.obj (pt hB (M s b)))
      ((markMapToHub hB' hr' hc' ψ').pseudofunctor.obj
        ((pinnedMarkMap (g s) hr hc hr' hc').pseudofunctor.obj (a b))))) :
    ∃ z : κ → V.Obj,
      (∀ b, Nonempty (Equivalence ((cellsMarkMap hV hV' Θ).pseudofunctor.obj (pt hV (z b)))
        ((markMapToHub hV' hr hc ψ).pseudofunctor.obj (a b)))) ∧
      ∀ s b, Nonempty (hoCat.mk (objMap (α s) (z b)) ≅ hoCat.mk (M s b)) := by
  have key : ∀ b, ∃ x : V.Obj,
      SSet.π₀.mk ((cellsMarkMap hV hV' Θ).pseudofunctor.obj (pt hV x)).mark =
        SSet.π₀.mk ((markMapToHub hV' hr hc ψ).pseudofunctor.obj (a b)).mark := fun b => by
    obtain ⟨y, hy⟩ := Boundary.pt_surjective (n := 0) hV'
      ((markMapToHub hV' hr hc ψ).pseudofunctor.obj (a b))
    obtain ⟨x, hx⟩ := (hΘ (op (zeroIndex 2))).bijective_mapπ₀.2 (SSet.π₀.mk y)
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective x
    rw [SSet.mapπ₀_mk] at hx
    refine ⟨x, ?_⟩
    rw [← hy, Boundary.obj_cellsMarkMap hV hV' Θ rfl]
    exact π₀_mk_app_eq _ hx
  choose z hz using key
  refine ⟨z, fun b => Extension.nonempty_equivalence_of_π₀_eq
    (fun a => hV'.1.1.isSegalSpace_cells_row (by omega) a)
    (fun b => hV'.1.1.isSegalSpace_cells_column one_pos (by omega) b) (hz b), fun s b => ?_⟩
  obtain ⟨e⟩ := hM s b
  refine nonempty_iso_of_hub_equivalence hB hB' Θ' hΘ' ?_
  refine Eq.trans ?_ (π₀_mk_mark_eq_of_equivalence hB' e).symm
  have h₁ := π₀_mk_app_eq (((HigherCat.Bridge.cellsMap 1 (χ s)).app (op ⦋0⦌)).app (op ⦋0⦌)) (hz b)
  have h₂ : mapPoint (HigherCat.Bridge.cellsMap 1 Θ')
      (mapPoint (HigherCat.Bridge.cellsMap 1 (α s)) (pt hV (z b)).mark) =
      mapPoint (HigherCat.Bridge.cellsMap 1 (χ s))
        (mapPoint (HigherCat.Bridge.cellsMap 1 Θ) (pt hV (z b)).mark) := by
    rw [← mapPoint_comp, ← mapPoint_comp]
    exact congrArg (fun t => mapPoint (HigherCat.Bridge.cellsMap 1 t) (pt hV (z b)).mark) (hχ s)
  have h₃ : mapPoint (HigherCat.Bridge.cellsMap 1 (χ s)) (mapPoint ψ (a b).mark) =
      mapPoint ψ' (mapPoint (g s) (a b).mark) := by
    rw [← mapPoint_comp, ← mapPoint_comp, hg s]
  rw [← Boundary.obj_cellsMarkMap hV hB (α s) (x := z b) rfl]
  exact (congrArg SSet.π₀.mk h₂).trans (h₁.trans (congrArg SSet.π₀.mk h₃))

end FusionFieldTheory.Handles
