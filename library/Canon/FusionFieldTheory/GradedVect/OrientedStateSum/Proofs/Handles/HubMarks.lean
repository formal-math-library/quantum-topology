/-
The marks of a hub as bimodule categories.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.BimoduleReading
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.EdgeImage

/-!
# Marks of a hub

When the space of 1-morphisms of a presentation maps to a hub by a weak equivalence, every mark
of the hub is equivalent to the image of a bimodule category.  So a marked space over the cells
of the hub is read in bimodule functors at any marks, in bimodule categories which these
determine up to equivalence.

## Main results

* `FusionFieldTheory.Handles.exists_twoPt_equivalence`: marks of the hub as bimodule categories.
* `FusionFieldTheory.Handles.exists_bimoduleReading_of_marks`: **the reading at given marks.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge TensorCat
open HigherCat.NUpleSimplicialSpace CobordismLow.DimensionTwo.DualPart CobordismGeneral.Values
open FusionFieldTheory.Dualizable (pt twoPt isMarked_cells)

noncomputable section

namespace FusionFieldTheory.Handles

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) {C D : FinTensorCat.{0, 0, 1} k}
  {H : NUpleSimplicialSpace.{0} 2} (hH : IsCompleteNFoldSegal H)
  (Φ : oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj D) ⟶ H) (hΦ : ∀ K, IsWeakEquivalence (Φ.app K))

include hΦ in
/-- **Marks of the hub are bimodule categories.** -/
theorem exists_twoPt_equivalence (b : MarkedBicat (isMarked_cells hH)) :
    ∃ M : FinBimodCat k C D, Nonempty (Bicategory.Equivalence
      ((hubMap P hH Φ).pseudofunctor.obj (twoPt P M)) b) := by
  have hX := isCompleteNFoldSegal_oneHom P C D
  obtain ⟨m, hm⟩ := (hΦ (op ((cellIndexFunctor 1 2).obj (⦋0⦌, ⦋0⦌)))).bijective_mapπ₀.2
    (SSet.π₀.mk b.mark)
  obtain ⟨m, rfl⟩ := SSet.π₀.mk_surjective m
  rw [SSet.mapπ₀_mk] at hm
  obtain ⟨x, hx⟩ := RotationSphere.exists_pt_eq (n := 0) hX ⟨m⟩
  obtain ⟨M, hM⟩ := P.one_essSurj x
  refine ⟨M, Extension.nonempty_equivalence_of_π₀_eq
    (fun a => hH.1.1.isSegalSpace_cells_row (by omega) a)
    (fun b => hH.1.1.isSegalSpace_cells_column one_pos (by omega) b) ?_⟩
  refine Eq.trans ?_ hm
  have hmark : SSet.π₀.mk (twoPt P M).mark = SSet.π₀.mk (pt hX x).mark :=
    π₀_mk_app_eq _ ((isEquivalentObj_iff_of_isCompleteNFoldSegal hX _ _).1 hM)
  exact (π₀_mk_app_eq _ hmark).trans
    (congrArg (fun a => SSet.π₀.mk (mapPoint (HigherCat.Bridge.cellsMap 1 Φ) a))
      (congrArg MarkedBicat.mark hx))

include hH hΦ in
/-- **A marked space over the hub is read in bimodule functors at any marks.** -/
theorem exists_bimoduleReading_of_marks {Y : SimplicialObject (SimplicialObject SSet.{0})}
    {hr : ∀ a, IsSegalSpace (Y.obj a)}
    {hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)} (ψ : Y ⟶ H.cells 1) {ι : Type}
    (a : ι → MarkedBicat (isMarked_pinned hr hc)) :
    ∃ M : ι → FinBimodCat k C D, Nonempty (HomReading a M) := by
  choose M hM using fun i =>
    exists_twoPt_equivalence P hH Φ hΦ ((markMapToHub hH hr hc ψ).pseudofunctor.obj (a i))
  exact ⟨M, ⟨(exists_bimoduleReading P hH Φ hΦ ψ a M fun i => (hM i).some).choose⟩⟩

end FusionFieldTheory.Handles
