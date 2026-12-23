/-
Functors of pairs in hubs at the images of marked spaces over them.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.HubPairs

/-!
# Pairs at the images of marks

Let a functor of pairs take, at marks of a hub of labels of pairs, the two projections of a
1-morphism to its fold.  At marks of a space over the hub whose images are equivalent to those, it
takes the images of the two projections to the image of the fold: a label of a pair of circles is
the pair of the labels of the circles, read at the marks of the hub.

* `FusionFieldTheory.Handles.exists_conj_hubImage`: images along a square at equivalent marks.
* `FusionFieldTheory.Handles.exists_pairImages`: **pairs at the images of marks.**
-/

open CategoryTheory CategoryTheory.Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable (isMarked_cells)
open FusionFieldTheory.Boundary (cellsMarkMap)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.Handles

variable {V B : NUpleSimplicialSpace.{0} 2} (hV : IsCompleteNFoldSegal V)
  (hB : IsCompleteNFoldSegal B) {Y Y' : SimplicialObject (SimplicialObject SSet.{0})}
  {hr : ∀ a, IsSegalSpace (Y.obj a)} {hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}
  {hr' : ∀ a, IsSegalSpace (Y'.obj a)} {hc' : ∀ b, IsSegalSpace (Y' ⋙ (evaluation _ _).obj b)}
  (ψ : Y ⟶ V.cells 1) (ψ' : Y' ⟶ B.cells 1) {ι : Type}
  (b : ι → MarkedBicat (isMarked_pinned hr hc)) (a : ι → MarkedBicat (isMarked_cells hV))
  (e : ∀ i, Equivalence (a i) ((markMapToHub hV hr hc ψ).pseudofunctor.obj (b i)))

/-- **Images along a square at equivalent marks**: the image of the map of hubs at equivalent
marks is the image of the map of the spaces, up to conjugation. -/
theorem exists_conj_hubImage {χ : V ⟶ B} {g : Y ⟶ Y'}
    (hg : g ≫ ψ' = ψ ≫ HigherCat.Bridge.cellsMap 1 χ) :
    let G := (pinnedMarkMap g hr hc hr' hc').pseudofunctor
    ∃ d : ∀ i, Equivalence ((cellsMarkMap hV hB χ).pseudofunctor.obj (a i))
        ((markMapToHub hB hr' hc' ψ').pseudofunctor.obj (G.obj (b i))), ∀ i j,
      Nonempty (G.toPrelaxFunctor.mapFunctor (b i) (b j) ⋙
          (markMapToHub hB hr' hc' ψ').pseudofunctor.toPrelaxFunctor.mapFunctor _ _ ⋙
          HomReading.conjFunctor (d i) (d j) ≅
        ((markMapToHub hV hr hc ψ).pseudofunctor.toPrelaxFunctor.mapFunctor (b i) (b j) ⋙
          HomReading.conjFunctor (e i) (e j)) ⋙
          (cellsMarkMap hV hB χ).pseudofunctor.toPrelaxFunctor.mapFunctor (a i) (a j)) := by
  intro G
  obtain ⟨d₁, hd₁⟩ := HomReading.exists_map_conj (cellsMarkMap hV hB χ).pseudofunctor e
  obtain ⟨ε, hε⟩ := exists_conj_markMap_square
    (f₁ := ψ) (f₂ := HigherCat.Bridge.cellsMap 1 χ) (g₁ := g) (g₂ := ψ')
    (hr₁ := fun a => hV.1.1.isSegalSpace_cells_row (by omega) a)
    (hc₁ := fun b => hV.1.1.isSegalSpace_cells_column one_pos (by omega) b)
    (hr₂ := hr') (hc₂ := hc')
    (hr₃ := fun a => hB.1.1.isSegalSpace_cells_row (by omega) a)
    (hc₃ := fun b => hB.1.1.isSegalSpace_cells_column one_pos (by omega) b) hg.symm b
  obtain ⟨d, hd⟩ := HomReading.exists_conj_conj ε d₁
  refine ⟨d, fun i j => ?_⟩
  obtain ⟨s⟩ := hε i j
  obtain ⟨t⟩ := hd₁ i j
  obtain ⟨u⟩ := hd i j
  exact ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerLeft _ u.symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Functor.associator _ _ _ ≪≫ s.symm) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ t.symm ≪≫
    (Functor.associator _ _ _).symm⟩

variable {χ : Fin 2 → (V ⟶ B)} {χm : V ⟶ B} {g : Fin 2 → (Y ⟶ Y')} {gm : Y ⟶ Y'}

include e in
/-- **Pairs at the images of marks.** A functor of pairs which takes the projections of a
1-morphism of a hub to its fold takes those of a space over the hub, at equivalent marks, to the
image of its fold. -/
theorem exists_pairImages (hg : ∀ β, g β ≫ ψ' = ψ ≫ HigherCat.Bridge.cellsMap 1 (χ β))
    (hgm : gm ≫ ψ' = ψ ≫ HigherCat.Bridge.cellsMap 1 χm) {C₀ C₁ C₂ : ι → ι → Type*}
    [∀ i j, Category (C₀ i j)] [∀ i j, Category (C₁ i j)] [∀ i j, Category (C₂ i j)]
    (E₀ : ∀ i j, ((cellsMarkMap hV hB (χ 0)).pseudofunctor.obj (a i) ⟶
      (cellsMarkMap hV hB (χ 0)).pseudofunctor.obj (a j)) ⥤ C₀ i j)
    (E₁ : ∀ i j, ((cellsMarkMap hV hB (χ 1)).pseudofunctor.obj (a i) ⟶
      (cellsMarkMap hV hB (χ 1)).pseudofunctor.obj (a j)) ⥤ C₁ i j)
    (E₂ : ∀ i j, ((cellsMarkMap hV hB χm).pseudofunctor.obj (a i) ⟶
      (cellsMarkMap hV hB χm).pseudofunctor.obj (a j)) ⥤ C₂ i j)
    (N : ∀ i j, C₀ i j × C₁ i j ⥤ C₂ i j)
    (hN : ∀ i j, Nonempty
      (((cellsMarkMap hV hB (χ 0)).pseudofunctor.toPrelaxFunctor.mapFunctor (a i) (a j) ⋙
          E₀ i j).prod'
        ((cellsMarkMap hV hB (χ 1)).pseudofunctor.toPrelaxFunctor.mapFunctor (a i) (a j) ⋙
          E₁ i j) ⋙ N i j ≅
        (cellsMarkMap hV hB χm).pseudofunctor.toPrelaxFunctor.mapFunctor (a i) (a j) ⋙ E₂ i j)) :
    let G := fun β => (pinnedMarkMap (g β) hr hc hr' hc').pseudofunctor
    let Gm := (pinnedMarkMap gm hr hc hr' hc').pseudofunctor
    let H := (markMapToHub hB hr' hc' ψ').pseudofunctor
    ∃ (d : ∀ β i, Equivalence ((cellsMarkMap hV hB (χ β)).pseudofunctor.obj (a i))
        (H.obj ((G β).obj (b i))))
      (dm : ∀ i, Equivalence ((cellsMarkMap hV hB χm).pseudofunctor.obj (a i))
        (H.obj (Gm.obj (b i)))), ∀ i j,
      Nonempty
        (((G 0).toPrelaxFunctor.mapFunctor (b i) (b j) ⋙ H.toPrelaxFunctor.mapFunctor _ _ ⋙
            HomReading.conjFunctor (d 0 i) (d 0 j) ⋙ E₀ i j).prod'
          ((G 1).toPrelaxFunctor.mapFunctor (b i) (b j) ⋙ H.toPrelaxFunctor.mapFunctor _ _ ⋙
            HomReading.conjFunctor (d 1 i) (d 1 j) ⋙ E₁ i j) ⋙ N i j ≅
        Gm.toPrelaxFunctor.mapFunctor (b i) (b j) ⋙ H.toPrelaxFunctor.mapFunctor _ _ ⋙
          HomReading.conjFunctor (dm i) (dm j) ⋙ E₂ i j) := by
  intro G Gm H
  choose d hd using fun β => exists_conj_hubImage (hr' := hr') (hc' := hc') hV hB ψ ψ' b a e (hg β)
  obtain ⟨dm, hdm⟩ := exists_conj_hubImage (hr' := hr') (hc' := hc') hV hB ψ ψ' b a e hgm
  refine ⟨d, dm, fun i j => ?_⟩
  obtain ⟨s₀⟩ := hd 0 i j
  obtain ⟨s₁⟩ := hd 1 i j
  obtain ⟨sm⟩ := hdm i j
  obtain ⟨η⟩ := hN i j
  let P := (markMapToHub hV hr hc ψ).pseudofunctor.toPrelaxFunctor.mapFunctor (b i) (b j) ⋙
    HomReading.conjFunctor (e i) (e j)
  let t₀ := Functor.isoWhiskerLeft _ (Functor.associator _ _ _).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight s₀ (E₀ i j) ≪≫
    Functor.associator _ _ _
  let t₁ := Functor.isoWhiskerLeft _ (Functor.associator _ _ _).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight s₁ (E₁ i j) ≪≫
    Functor.associator _ _ _
  exact ⟨Functor.isoWhiskerRight (NatIso.ofComponents (fun x => Iso.prod (t₀.app x) (t₁.app x))
      fun f => Prod.ext (t₀.hom.naturality f) (t₁.hom.naturality f) :
        _ ≅ P ⋙ ((cellsMarkMap hV hB (χ 0)).pseudofunctor.toPrelaxFunctor.mapFunctor (a i) (a j) ⋙
          E₀ i j).prod' ((cellsMarkMap hV hB (χ 1)).pseudofunctor.toPrelaxFunctor.mapFunctor
            (a i) (a j) ⋙ E₁ i j)) (N i j) ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft P η ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight sm.symm (E₂ i j) ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Functor.associator _ _ _)⟩

end FusionFieldTheory.Handles
