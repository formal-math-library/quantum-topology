/-
Readings in a hub of labels of pairs.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.FoldSlab
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.LoopedHub
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.ReadingSquare
import Canon.FusionFieldTheory.Proofs.Adjoints.TargetCartesian
import Canon.FusionFieldTheory.Proofs.Boundary.CellsImages

/-!
# Pairs of readings in hubs

Let the cells of a space of labels of pairs and of a space of labels map to hubs by weak
equivalences, in squares with two projections and a fold, and let marked spaces lie over the hubs.
Then marks equivalent to the images of labels of pairs are read in 1-morphisms of the labels, and
the functor of pairs takes the readings of the two projections of a 1-morphism to that of its fold,
naturally: the cells of a surface with two parts are the images of those of the parts.

* `FusionFieldTheory.Handles.exists_conj_markMap_square`: squares of marked spaces.
* `FusionFieldTheory.Handles.exists_arrBifunctor_reading`: pairs of images of 1-morphisms.
* `FusionFieldTheory.Handles.exists_pairReadings`: **readings of pairs in hubs.**
-/

open CategoryTheory CategoryTheory.Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable (pt isMarked_cells arrFunctor HomTransfer)
open FusionFieldTheory.Boundary (cellsMarkMap)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.Handles

/-- A commutative square of maps of Segal spaces commutes on their points and paths. -/
theorem nonempty_hoPointMap_square {Z₀ Z₁ Z₂ Z₃ : SimplicialObject SSet.{0}} {h₀ : IsSegalSpace Z₀}
    {h₁ : IsSegalSpace Z₁} {h₂ : IsSegalSpace Z₂} {h₃ : IsSegalSpace Z₃} {f₁ : Z₀ ⟶ Z₁}
    {f₂ : Z₁ ⟶ Z₃} {g₁ : Z₀ ⟶ Z₂} {g₂ : Z₂ ⟶ Z₃} (e : f₁ ≫ f₂ = g₁ ≫ g₂) :
    Nonempty (HoPoint.map (hZ := h₀) (hZ' := h₁) f₁ ⋙ HoPoint.map (hZ' := h₃) f₂ ≅
      HoPoint.map (hZ := h₀) (hZ' := h₂) g₁ ⋙ HoPoint.map (hZ' := h₃) g₂) := by
  have hobj : ∀ p : HoPoint h₀,
      (HoPoint.map (hZ' := h₃) f₂).obj ((HoPoint.map (hZ' := h₁) f₁).obj p) =
        (HoPoint.map (hZ' := h₃) g₂).obj ((HoPoint.map (hZ' := h₂) g₁).obj p) := fun p =>
    congrArg HoPoint.mk (congrArg (fun t : Z₀ ⟶ Z₃ => (t.app (op ⦋0⦌)).app (op ⦋0⦌) p.point) e)
  refine ⟨NatIso.ofComponents (fun p => eqToIso (hobj p)) fun {p q} t => ?_⟩
  rw [eqToIso.hom, eqToIso.hom]
  refine comp_eqToHom_of_arrow_eq (hobj p) (hobj q) ?_
  simp only [Functor.comp_map, HoPoint.arrow_map, HoArrow.map_map, e]

section MarkMaps

variable {Y₀ Y₁ Y₂ Y₃ : SimplicialObject (SimplicialObject SSet.{0})}
  {hr₀ : ∀ a, IsSegalSpace (Y₀.obj a)} {hc₀ : ∀ b, IsSegalSpace (Y₀ ⋙ (evaluation _ _).obj b)}
  {hr₁ : ∀ a, IsSegalSpace (Y₁.obj a)} {hc₁ : ∀ b, IsSegalSpace (Y₁ ⋙ (evaluation _ _).obj b)}
  {hr₂ : ∀ a, IsSegalSpace (Y₂.obj a)} {hc₂ : ∀ b, IsSegalSpace (Y₂ ⋙ (evaluation _ _).obj b)}
  {hr₃ : ∀ a, IsSegalSpace (Y₃.obj a)} {hc₃ : ∀ b, IsSegalSpace (Y₃ ⋙ (evaluation _ _).obj b)}

/-- **A commutative square of marked spaces commutes on 1-morphisms**, up to conjugation. -/
theorem exists_conj_markMap_square {f₁ : Y₀ ⟶ Y₁} {f₂ : Y₁ ⟶ Y₃} {g₁ : Y₀ ⟶ Y₂}
    {g₂ : Y₂ ⟶ Y₃} (e : f₁ ≫ f₂ = g₁ ≫ g₂) {ι : Type*}
    (a : ι → MarkedBicat (isMarked_pinned hr₀ hc₀)) :
    let F₁ := (pinnedMarkMap f₁ hr₀ hc₀ hr₁ hc₁).pseudofunctor
    let F₂ := (pinnedMarkMap f₂ hr₁ hc₁ hr₃ hc₃).pseudofunctor
    let G₁ := (pinnedMarkMap g₁ hr₀ hc₀ hr₂ hc₂).pseudofunctor
    let G₂ := (pinnedMarkMap g₂ hr₂ hc₂ hr₃ hc₃).pseudofunctor
    ∃ ε : ∀ i, Equivalence (F₂.obj (F₁.obj (a i))) (G₂.obj (G₁.obj (a i))), ∀ i j,
      Nonempty (F₁.toPrelaxFunctor.mapFunctor (a i) (a j) ⋙ F₂.toPrelaxFunctor.mapFunctor _ _ ≅
        G₁.toPrelaxFunctor.mapFunctor (a i) (a j) ⋙ G₂.toPrelaxFunctor.mapFunctor _ _ ⋙
          HomReading.conjFunctor (ε i) (ε j)) := by
  intro F₁ F₂ G₁ G₂
  obtain ⟨ε, hε⟩ := exists_conj_iso_of_eq (a' := fun i => F₂.obj (F₁.obj (a i)))
    (a := fun i => G₂.obj (G₁.obj (a i))) (funext fun i => congrArg MarkedBicat.mk
      ((mapPoint_comp f₁ f₂ _).symm.trans ((congrArg (fun t => mapPoint t (a i).mark) e).trans
        (mapPoint_comp g₁ g₂ _))))
  refine ⟨ε, fun i j => ?_⟩
  let M₁ := pinnedMarkMap f₁ hr₀ hc₀ hr₁ hc₁
  let M₂ := pinnedMarkMap f₂ hr₁ hc₁ hr₃ hc₃
  let N₁ := pinnedMarkMap g₁ hr₀ hc₀ hr₂ hc₂
  let N₂ := pinnedMarkMap g₂ hr₂ hc₂ hr₃ hc₃
  obtain ⟨s⟩ := nonempty_hoPointMap_square
    (h₀ := (isMarked_pinned hr₀ hc₀).isPinned.segal 1)
    (h₁ := (isMarked_pinned hr₁ hc₁).isPinned.segal 1)
    (h₂ := (isMarked_pinned hr₂ hc₂).isPinned.segal 1)
    (h₃ := (isMarked_pinned hr₃ hc₃).isPinned.segal 1)
    (f₁ := M₁.space.app (op ⦋1⦌)) (f₂ := M₂.space.app (op ⦋1⦌))
    (g₁ := N₁.space.app (op ⦋1⦌)) (g₂ := N₂.space.app (op ⦋1⦌))
    (by
      change (Bridge.pinnedMap f₁).app (op ⦋1⦌) ≫ (Bridge.pinnedMap f₂).app (op ⦋1⦌) =
        (Bridge.pinnedMap g₁).app (op ⦋1⦌) ≫ (Bridge.pinnedMap g₂).app (op ⦋1⦌)
      rw [← NatTrans.comp_app, ← NatTrans.comp_app, Bridge.pinnedMap_comp, Bridge.pinnedMap_comp,
        e])
  obtain ⟨r⟩ := hε i j
    (G₁.toPrelaxFunctor.mapFunctor (a i) (a j) ⋙ G₂.toPrelaxFunctor.mapFunctor _ _)
    (F₁.toPrelaxFunctor.mapFunctor (a i) (a j) ⋙ F₂.toPrelaxFunctor.mapFunctor _ _)
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (mapFunctorPointIso N₂ _ _) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (mapFunctorPointIso N₁ _ _) _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ s.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (mapFunctorPointIso M₁ _ _).symm _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (mapFunctorPointIso M₂ _ _).symm ≪≫ (Functor.associator _ _ _).symm)
  exact ⟨r.symm ≪≫ Functor.associator _ _ _⟩

end MarkMaps

variable {V B V' B' : NUpleSimplicialSpace.{0} 2}

variable (hV : IsCompleteNFoldSegal V) (hB : IsCompleteNFoldSegal B) (α β γ : V ⟶ B)
  (hpair : ∀ v v', (homPair α β v v').IsEquivalence) {ι : Type} (z : ι → V.Obj)

/-- **The functor of pairs takes the two images of a 1-morphism to the third.** -/
theorem exists_arrBifunctor_reading :
    ∃ (eα : ∀ i, Equivalence (pt hB (objMap α (z i)))
        ((cellsMarkMap hV hB α).pseudofunctor.obj (pt hV (z i))))
      (eβ : ∀ i, Equivalence (pt hB (objMap β (z i)))
        ((cellsMarkMap hV hB β).pseudofunctor.obj (pt hV (z i))))
      (eγ : ∀ i, Equivalence (pt hB (objMap γ (z i)))
        ((cellsMarkMap hV hB γ).pseudofunctor.obj (pt hV (z i)))), ∀ i j,
      Nonempty
        ((((cellsMarkMap hV hB α).pseudofunctor.toPrelaxFunctor.mapFunctor
              (pt hV (z i)) (pt hV (z j)) ⋙ HomReading.conjFunctor (eα i) (eα j)).prod'
            ((cellsMarkMap hV hB β).pseudofunctor.toPrelaxFunctor.mapFunctor
              (pt hV (z i)) (pt hV (z j)) ⋙ HomReading.conjFunctor (eβ i) (eβ j))) ⋙
          arrBifunctor hB hB hB α β γ (pairFunctor α β γ hpair) (z i) (z j) ≅
        (cellsMarkMap hV hB γ).pseudofunctor.toPrelaxFunctor.mapFunctor
          (pt hV (z i)) (pt hV (z j)) ⋙ HomReading.conjFunctor (eγ i) (eγ j)) := by
  obtain ⟨eα, hα⟩ := exists_conj_arrFunctor_iso hV hB α z fun _ => rfl
  obtain ⟨eβ, hβ⟩ := exists_conj_arrFunctor_iso hV hB β z fun _ => rfl
  obtain ⟨eγ, hγ⟩ := exists_conj_arrFunctor_iso hV hB γ z fun _ => rfl
  refine ⟨eα, eβ, eγ, fun i j => ?_⟩
  obtain ⟨a⟩ := hα i j
  obtain ⟨b⟩ := hβ i j
  obtain ⟨c⟩ := hγ i j
  let Rα := (cellsMarkMap hV hB α).pseudofunctor.toPrelaxFunctor.mapFunctor
    (pt hV (z i)) (pt hV (z j)) ⋙ HomReading.conjFunctor (eα i) (eα j)
  let Rβ := (cellsMarkMap hV hB β).pseudofunctor.toPrelaxFunctor.mapFunctor
    (pt hV (z i)) (pt hV (z j)) ⋙ HomReading.conjFunctor (eβ i) (eβ j)
  let p : arrFunctor hV (z i) (z j) ⋙ Rα.prod' Rβ ≅
      homPair α β (z i) (z j) ⋙
        (arrFunctor hB (objMap α (z i)) (objMap α (z j))).prod
          (arrFunctor hB (objMap β (z i)) (objMap β (z j))) :=
    NatIso.ofComponents (fun t => Iso.prod (a.app t) (b.app t))
      fun f => Prod.ext (a.hom.naturality f) (b.hom.naturality f)
  obtain ⟨q⟩ := nonempty_arrBifunctor_iso hB hB hB α β γ (pairFunctor α β γ hpair)
    (homPair α β (z i) (z j)) (hoCat.map (homSpaceMap γ (z i) (z j)))
    (pairFunctorIso α β γ hpair (z i) (z j))
  exact ⟨((Functor.whiskeringLeft _ _ _).obj (arrFunctor hV (z i) (z j))).preimageIso
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight p _ ≪≫
      Functor.associator _ _ _ ≪≫ q ≪≫ c.symm)⟩

variable {hV hB} (hV' : IsCompleteNFoldSegal V') (hB' : IsCompleteNFoldSegal B')
  (Θ : V ⟶ V') (Θ' : B ⟶ B') (hΘ' : ∀ K, IsWeakEquivalence (Θ'.app K))
  {Y Y' : SimplicialObject (SimplicialObject SSet.{0})} {hr : ∀ a, IsSegalSpace (Y.obj a)}
  {hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)} {hr' : ∀ a, IsSegalSpace (Y'.obj a)}
  {hc' : ∀ b, IsSegalSpace (Y' ⋙ (evaluation _ _).obj b)} (ψ : Y ⟶ V'.cells 1)
  (ψ' : Y' ⟶ B'.cells 1) (a : ι → MarkedBicat (isMarked_pinned hr hc))

include hΘ' in
/-- A reading in the labels of pairs, carried along a projection. -/
theorem exists_projReading {χ : V' ⟶ B'} {g : Y ⟶ Y'} (hχ : α ≫ Θ' = Θ ≫ χ)
    (hg : g ≫ ψ' = ψ ≫ HigherCat.Bridge.cellsMap 1 χ)
    (eα : ∀ i, Equivalence (pt hB (objMap α (z i)))
      ((cellsMarkMap hV hB α).pseudofunctor.obj (pt hV (z i))))
    {e : ∀ i, Equivalence ((cellsMarkMap hV hV' Θ).pseudofunctor.obj (pt hV (z i)))
      ((markMapToHub hV' hr hc ψ).pseudofunctor.obj (a i))}
    (R : HomReading a fun i => pt hV (z i))
    (hR : ∀ i j, Nonempty (R.hom i j ⋙
        (cellsMarkMap hV hV' Θ).pseudofunctor.toPrelaxFunctor.mapFunctor _ _ ≅
      (markMapToHub hV' hr hc ψ).pseudofunctor.toPrelaxFunctor.mapFunctor (a i) (a j) ⋙
        HomReading.conjFunctor (e i) (e j))) :
    let G := pinnedMarkMap g hr hc hr' hc'
    ∃ (δ : ∀ i, Equivalence ((cellsMarkMap hB hB' Θ').pseudofunctor.obj (pt hB (objMap α (z i))))
        ((markMapToHub hB' hr' hc' ψ').pseudofunctor.obj (G.pseudofunctor.obj (a i))))
      (R' : HomReading (fun i => G.pseudofunctor.obj (a i)) fun i => pt hB (objMap α (z i))),
      ∀ i j, Nonempty (R'.hom i j ⋙
          (cellsMarkMap hB hB' Θ').pseudofunctor.toPrelaxFunctor.mapFunctor _ _ ≅
        (markMapToHub hB' hr' hc' ψ').pseudofunctor.toPrelaxFunctor.mapFunctor _ _ ⋙
          HomReading.conjFunctor (δ i) (δ j)) ∧
      Nonempty (G.pseudofunctor.toPrelaxFunctor.mapFunctor (a i) (a j) ⋙ R'.hom i j ≅
        R.hom i j ⋙ (cellsMarkMap hV hB α).pseudofunctor.toPrelaxFunctor.mapFunctor _ _ ⋙
          HomReading.conjFunctor (eα i) (eα j)) := by
  intro G
  obtain ⟨ε₀, hε₀⟩ := exists_conj_markMap_square
    (f₁ := HigherCat.Bridge.cellsMap 1 α) (f₂ := HigherCat.Bridge.cellsMap 1 Θ')
    (g₁ := HigherCat.Bridge.cellsMap 1 Θ) (g₂ := HigherCat.Bridge.cellsMap 1 χ)
    (hr₁ := fun a => hB.1.1.isSegalSpace_cells_row (by omega) a)
    (hc₁ := fun b => hB.1.1.isSegalSpace_cells_column one_pos (by omega) b)
    (hr₂ := fun a => hV'.1.1.isSegalSpace_cells_row (by omega) a)
    (hc₂ := fun b => hV'.1.1.isSegalSpace_cells_column one_pos (by omega) b)
    (hr₃ := fun a => hB'.1.1.isSegalSpace_cells_row (by omega) a)
    (hc₃ := fun b => hB'.1.1.isSegalSpace_cells_column one_pos (by omega) b)
    (show HigherCat.Bridge.cellsMap 1 (α ≫ Θ') = HigherCat.Bridge.cellsMap 1 (Θ ≫ χ) by rw [hχ])
    fun i => pt hV (z i)
  obtain ⟨d, hd⟩ := HomReading.exists_map_conj (cellsMarkMap hB hB' Θ').pseudofunctor eα
  obtain ⟨ε, hε⟩ := HomReading.exists_conj_conj ε₀ d
  obtain ⟨ε', hε'⟩ := exists_conj_markMap_square
    (f₁ := ψ) (f₂ := HigherCat.Bridge.cellsMap 1 χ) (g₁ := g) (g₂ := ψ')
    (hr₁ := fun a => hV'.1.1.isSegalSpace_cells_row (by omega) a)
    (hc₁ := fun b => hV'.1.1.isSegalSpace_cells_column one_pos (by omega) b)
    (hr₂ := hr') (hc₂ := hc')
    (hr₃ := fun a => hB'.1.1.isSegalSpace_cells_row (by omega) a)
    (hc₃ := fun b => hB'.1.1.isSegalSpace_cells_column one_pos (by omega) b) hg.symm a
  exact HomReading.exists_square_reading (cellsMarkMap hV hV' Θ).pseudofunctor
    (cellsMarkMap hB hB' Θ').pseudofunctor (markMapToHub hV' hr hc ψ).pseudofunctor
    (markMapToHub hB' hr' hc' ψ').pseudofunctor (cellsMarkMap hV' hB' χ).pseudofunctor
    (fun i j => (cellsMarkMap hV hB α).pseudofunctor.toPrelaxFunctor.mapFunctor _ _ ⋙
      HomReading.conjFunctor (eα i) (eα j))
    (fun i j => G.pseudofunctor.toPrelaxFunctor.mapFunctor (a i) (a j))
    (fun i j => isEquivalence_homFunctor_of_isWeakEquivalence
      (fun a => hB.1.1.isSegalSpace_cells_row (by omega) a)
      (fun b => hB.1.1.isSegalSpace_cells_column one_pos (by omega) b)
      (fun a => hB'.1.1.isSegalSpace_cells_row (by omega) a)
      (fun b => hB'.1.1.isSegalSpace_cells_column one_pos (by omega) b) (fun _ _ => hΘ' _) _ _)
    (ε := ε) (fun i j => by
      obtain ⟨s⟩ := hε₀ i j
      obtain ⟨t⟩ := hd i j
      obtain ⟨u⟩ := hε i j
      exact ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ t ≪≫
        (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight s _ ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Functor.associator _ _ _) ≪≫
        Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ u)⟩)
    (ε' := ε') hε' R hR

include hΘ' hB' in
/-- **Readings of pairs in hubs.** At marks over labels of pairs, readings through transfers
exist for which the functor of pairs takes the readings of the two projections of a 1-morphism to
the reading of its fold, naturally. -/
theorem exists_pairReadings (hΘ : ∀ K, IsWeakEquivalence (Θ.app K)) {κ : Type} (z : κ → V.Obj)
    (f : ι → κ) {T : Type*} [Bicategory T] {q₁ q₂ q₃ : κ → T}
    (Ψ₁ : HomTransfer q₁ fun b => pt hB (objMap α (z b)))
    (Ψ₂ : HomTransfer q₂ fun b => pt hB (objMap β (z b)))
    (Ψ₃ : HomTransfer q₃ fun b => pt hB (objMap γ (z b)))
    {χα χβ χγ : V' ⟶ B'} {gα gβ gγ : Y ⟶ Y'} (hα : α ≫ Θ' = Θ ≫ χα)
    (hβ : β ≫ Θ' = Θ ≫ χβ) (hγ : γ ≫ Θ' = Θ ≫ χγ)
    (hgα : gα ≫ ψ' = ψ ≫ HigherCat.Bridge.cellsMap 1 χα)
    (hgβ : gβ ≫ ψ' = ψ ≫ HigherCat.Bridge.cellsMap 1 χβ)
    (hgγ : gγ ≫ ψ' = ψ ≫ HigherCat.Bridge.cellsMap 1 χγ)
    (e : ∀ i, Equivalence ((cellsMarkMap hV hV' Θ).pseudofunctor.obj (pt hV (z (f i))))
      ((markMapToHub hV' hr hc ψ).pseudofunctor.obj (a i))) :
    let Gα := (pinnedMarkMap gα hr hc hr' hc').pseudofunctor
    let Gβ := (pinnedMarkMap gβ hr hc hr' hc').pseudofunctor
    let Gγ := (pinnedMarkMap gγ hr hc hr' hc').pseudofunctor
    ∃ (E₁ : HomReading (fun i => Gα.obj (a i)) fun i => q₁ (f i))
      (E₂ : HomReading (fun i => Gβ.obj (a i)) fun i => q₂ (f i))
      (E₃ : HomReading (fun i => Gγ.obj (a i)) fun i => q₃ (f i)),
      (∀ i j, Nonempty ((Gα.toPrelaxFunctor.mapFunctor (a i) (a j) ⋙ E₁.hom i j).prod'
          (Gβ.toPrelaxFunctor.mapFunctor (a i) (a j) ⋙ E₂.hom i j) ⋙
          pairSlice Ψ₁ Ψ₂ Ψ₃
            (fun b b' => arrBifunctor hB hB hB α β γ (pairFunctor α β γ hpair) (z b) (z b'))
            (f i) (f j) ≅
        Gγ.toPrelaxFunctor.mapFunctor (a i) (a j) ⋙ E₃.hom i j)) ∧
      (∃ δ : ∀ i, Equivalence
          ((cellsMarkMap hB hB' Θ').pseudofunctor.obj (pt hB (objMap α (z (f i)))))
          ((markMapToHub hB' hr' hc' ψ').pseudofunctor.obj (Gα.obj (a i))), ∀ i j,
        Nonempty (E₁.hom i j ⋙ (HomReading.ofTransfer Ψ₁ f).hom i j ⋙
            (cellsMarkMap hB hB' Θ').pseudofunctor.toPrelaxFunctor.mapFunctor _ _ ≅
          (markMapToHub hB' hr' hc' ψ').pseudofunctor.toPrelaxFunctor.mapFunctor _ _ ⋙
            HomReading.conjFunctor (δ i) (δ j))) ∧
      (∃ δ : ∀ i, Equivalence
          ((cellsMarkMap hB hB' Θ').pseudofunctor.obj (pt hB (objMap β (z (f i)))))
          ((markMapToHub hB' hr' hc' ψ').pseudofunctor.obj (Gβ.obj (a i))), ∀ i j,
        Nonempty (E₂.hom i j ⋙ (HomReading.ofTransfer Ψ₂ f).hom i j ⋙
            (cellsMarkMap hB hB' Θ').pseudofunctor.toPrelaxFunctor.mapFunctor _ _ ≅
          (markMapToHub hB' hr' hc' ψ').pseudofunctor.toPrelaxFunctor.mapFunctor _ _ ⋙
            HomReading.conjFunctor (δ i) (δ j))) ∧
      (IsCartesianOnEdges ψ' → ∀ i j, (E₁.hom i j).IsEquivalence ∧
          (E₂.hom i j).IsEquivalence ∧ (E₃.hom i j).IsEquivalence) := by
  intro Gα Gβ Gγ
  obtain ⟨eα, eβ, eγ, hη⟩ := exists_arrBifunctor_reading hV hB α β γ hpair fun i => z (f i)
  obtain ⟨R, hR⟩ := HomReading.exists_reading_of_pseudofunctor
    (cellsMarkMap hV hV' Θ).pseudofunctor (markMapToHub hV' hr hc ψ).pseudofunctor
    (v := fun i => pt hV (z (f i))) (a := a)
    (fun i j => isEquivalence_homFunctor_of_isWeakEquivalence
      (fun a => hV.1.1.isSegalSpace_cells_row (by omega) a)
      (fun b => hV.1.1.isSegalSpace_cells_column one_pos (by omega) b)
      (fun a => hV'.1.1.isSegalSpace_cells_row (by omega) a)
      (fun b => hV'.1.1.isSegalSpace_cells_column one_pos (by omega) b) (fun _ _ => hΘ _) _ _) e
  obtain ⟨δ₁, R₁, h₁⟩ := exists_projReading (hr' := hr') (hc' := hc') α (fun i => z (f i)) hV' hB'
    Θ Θ' hΘ' ψ ψ' a hα hgα eα R hR
  obtain ⟨δ₂, R₂, h₂⟩ := exists_projReading (hr' := hr') (hc' := hc') β (fun i => z (f i)) hV' hB'
    Θ Θ' hΘ' ψ ψ' a hβ hgβ eβ R hR
  obtain ⟨δ₃, R₃, h₃⟩ := exists_projReading (hr' := hr') (hc' := hc') γ (fun i => z (f i)) hV' hB'
    Θ Θ' hΘ' ψ ψ' a hγ hgγ eγ R hR
  refine ⟨R₁.trans (HomReading.ofTransfer Ψ₁ f).inverse,
    R₂.trans (HomReading.ofTransfer Ψ₂ f).inverse,
    R₃.trans (HomReading.ofTransfer Ψ₃ f).inverse, fun i j => ?_,
    ⟨δ₁, fun i j => (h₁ i j).1.map fun s => Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
        ((HomReading.ofTransfer Ψ₁ f).hom i j).asEquivalence.counitIso _ ≪≫
        Functor.leftUnitor _) ≪≫ s⟩,
    ⟨δ₂, fun i j => (h₂ i j).1.map fun s => Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
        ((HomReading.ofTransfer Ψ₂ f).hom i j).asEquivalence.counitIso _ ≪≫
        Functor.leftUnitor _) ≪≫ s⟩, fun hψ' i j => ?_⟩
  rotate_left
  · have hH : ∀ x y, ((markMapToHub hB' hr' hc' ψ').pseudofunctor.toPrelaxFunctor.mapFunctor
        x y).IsEquivalence := fun x y =>
      isEquivalence_homFunctor_of_isCartesianOnEdges hr' hc'
        (fun a => hB'.1.1.isSegalSpace_cells_row (by omega) a)
        (fun b => hB'.1.1.isSegalSpace_cells_column one_pos (by omega) b) hψ' x y
    have hΘ₀ : ∀ x y, ((cellsMarkMap hB hB' Θ').pseudofunctor.toPrelaxFunctor.mapFunctor
        x y).IsEquivalence := fun x y =>
      isEquivalence_homFunctor_of_isWeakEquivalence
        (fun a => hB.1.1.isSegalSpace_cells_row (by omega) a)
        (fun b => hB.1.1.isSegalSpace_cells_column one_pos (by omega) b)
        (fun a => hB'.1.1.isSegalSpace_cells_row (by omega) a)
        (fun b => hB'.1.1.isSegalSpace_cells_column one_pos (by omega) b) (fun _ _ => hΘ' _) x y
    have := HomReading.isEquivalence_conjFunctor (δ₁ i) (δ₁ j)
    have := HomReading.isEquivalence_conjFunctor (δ₂ i) (δ₂ j)
    have := HomReading.isEquivalence_conjFunctor (δ₃ i) (δ₃ j)
    obtain ⟨s₁⟩ := (h₁ i j).1
    obtain ⟨s₂⟩ := (h₂ i j).1
    obtain ⟨s₃⟩ := (h₃ i j).1
    have := Functor.isEquivalence_of_iso s₁.symm
    have := Functor.isEquivalence_of_iso s₂.symm
    have := Functor.isEquivalence_of_iso s₃.symm
    have := Functor.isEquivalence_of_comp_right (R₁.hom i j)
      ((cellsMarkMap hB hB' Θ').pseudofunctor.toPrelaxFunctor.mapFunctor _ _)
    have := Functor.isEquivalence_of_comp_right (R₂.hom i j)
      ((cellsMarkMap hB hB' Θ').pseudofunctor.toPrelaxFunctor.mapFunctor _ _)
    have := Functor.isEquivalence_of_comp_right (R₃.hom i j)
      ((cellsMarkMap hB hB' Θ').pseudofunctor.toPrelaxFunctor.mapFunctor _ _)
    exact ⟨Functor.isEquivalence_trans (R₁.hom i j) ((HomReading.ofTransfer Ψ₁ f).hom i j).inv,
      Functor.isEquivalence_trans (R₂.hom i j) ((HomReading.ofTransfer Ψ₂ f).hom i j).inv,
      Functor.isEquivalence_trans (R₃.hom i j) ((HomReading.ofTransfer Ψ₃ f).hom i j).inv⟩
  obtain ⟨s₁⟩ := (h₁ i j).2
  obtain ⟨s₂⟩ := (h₂ i j).2
  obtain ⟨s₃⟩ := (h₃ i j).2
  obtain ⟨η⟩ := hη i j
  let θ : (Gα.toPrelaxFunctor.mapFunctor (a i) (a j) ⋙ R₁.hom i j).prod'
        (Gβ.toPrelaxFunctor.mapFunctor (a i) (a j) ⋙ R₂.hom i j) ≅
      R.hom i j ⋙
        ((cellsMarkMap hV hB α).pseudofunctor.toPrelaxFunctor.mapFunctor _ _ ⋙
            HomReading.conjFunctor (eα i) (eα j)).prod'
          ((cellsMarkMap hV hB β).pseudofunctor.toPrelaxFunctor.mapFunctor _ _ ⋙
            HomReading.conjFunctor (eβ i) (eβ j)) :=
    NatIso.ofComponents (fun t => Iso.prod (s₁.app t) (s₂.app t))
      fun t => Prod.ext (s₁.hom.naturality t) (s₂.hom.naturality t)
  exact nonempty_pairSlice_reading Ψ₁ Ψ₂ Ψ₃ _ _ _ _
    (Functor.isoWhiskerRight θ _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ η ≪≫ s₃.symm)

end FusionFieldTheory.Handles
