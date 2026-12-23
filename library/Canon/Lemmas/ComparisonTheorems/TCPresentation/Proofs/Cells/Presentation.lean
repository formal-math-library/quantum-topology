import Canon.Bridge.Proofs.TensorCat.TC.ModelPresentation
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Cells.FibrantCollapse
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Cells.LabelledModel
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Cells.SmallCells
import Canon.PrTensor.Presentation.Proofs.Model4.Small.Descend.Complete
import Canon.TensorCat.TC.Presentation.Proofs.Strings.AnchoredModel

/-!
# Labelled models in the universe of the field

A symmetric monoidal complete 3-fold Segal space in a large universe with a labelled model is weakly
equivalent to the lift of one in the universe of the field, with the same labels.

## Main results

* `ComparisonTheorems.TCPresentation.IsLabelling.exists_smallCellLabelling`: the universe of the labels
  suffices.
* `ComparisonTheorems.TCPresentation.HasLabelledModel.exists_from_ulift`
-/

universe w v

noncomputable section

open CategoryTheory Simplicial Opposite Canon Canon.MultiSimplicialSpace Canon.GammaSpace
open HigherCat (NUpleSimplicialSpace IsSymmetricMonoidalComplete)
open HigherCat.Bridge
open BraidedDualizability.BrTensModel.Small (UTrans UHom)

namespace ComparisonTheorems.TCPresentation

section Universes

variable {J : Type} [SmallCategory J] {X Y : J ⥤ SSet.{w}}

variable (X) in
/-- The comparison of a diagram with its lift to a larger universe. -/
def toUliftDiagram : UTrans X (X ⋙ SSet.uliftFunctor.{v}) where
  app _ := { app := fun _ ↦ ULift.up, naturality := fun _ _ ↦ rfl }
  natural _ _ _ := rfl

/-- A family of maps to the lift of a diagram, as a map of diagrams. -/
def downTrans (V : UTrans Y (X ⋙ SSet.uliftFunctor.{v})) : Y ⟶ X where
  app j :=
    { app m := ↾fun y ↦ ((V.app j).app m y).down
      naturality _ _ g := by
        ext y
        exact congrArg ULift.down ((V.app j).naturality g y) }
  naturality _ _ f := by
    ext m y
    exact congrArg ULift.down (V.natural f m y)

end Universes

variable {k : Type w} [Field k] {P : TensorMoritaDiagram.{w}} {d : TensorMoritaCellData k P}

/-- An injectively fibrant symmetric monoidal complete fold Segal space with a labelling is weakly
equivalent to the lift of one in the universe of the strings, with the same labels. -/
theorem IsLabelling.exists_smallCellLabelling {Z : GammaSpace.{max w v} 3}
    {V : UTrans P.stringSpace.anchored Z} (hV : IsLabelling d V) (hZ : IsInjectivelyFibrant Z)
    (hsym : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace) :
    ∃ (Z₀ : GammaSpace.{w} 3) (F : P.stringSpace.anchored ⟶ Z₀),
      IsInjectivelyFibrant Z₀ ∧ Z₀.IsSymmetricMonoidalCompleteNFoldSegalSpace ∧
        (d.cellsMap F).IsExhaustive ∧ TensorMoritaCellData.JoinsEnds F ∧
          ∃ r : ofGammaSpace Z ⟶
            ofGammaSpace Z₀ ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{v},
              (∀ m K, HigherCat.IsWeakEquivalence ((r.app m).app K)) ∧
                ∀ K (x : (P.stringSpace.anchored.obj (SegalGamma.mk 1, K)) _⦋0⦌),
                  ((r.app (1 : ℕ)).app K).app (op ⦋0⦌) ((V.app (SegalGamma.mk 1, K)).app _ x) =
                    ULift.up ((F.app (SegalGamma.mk 1, K)).app _ x) := by
  have hA := isSymmetricMonoidalComplete_ofGammaSpace hsym
  have hs := hV.isExhaustive.hasSmallClasses (hZ.gammaLevel _) (hA.2 (1 : ℕ))
  obtain ⟨Z₀, r, hZ₀, hZ₀', hr⟩ := exists_fibrantCollapse.{w, v} Z hZ.kanComplex_obj fun p ↦
    BraidedDualizability.BrTensModel.Small.isHoSmall_gammaLevel hA hs (fromCanonGamma.obj p.1) p.2
  have hW := hV.comp_ofHom hZ.kanComplex_obj hZ₀' fun p ↦ (isWeakEquivalence_iff _).2 (hr p)
  let r' : ofGammaSpace Z ⟶
      ofGammaSpace Z₀ ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{v} :=
    Functor.whiskerLeft toCanonGamma (Functor.curry.map r)
  have hr' : ∀ m K, HigherCat.IsWeakEquivalence ((r'.app m).app K) := fun m K ↦
    hr (toCanonGamma.obj m, K)
  have hb : (levelTrans (toUliftDiagram.{w, v} Z₀) 1).IsBijective := fun _ _ ↦
    Equiv.ulift.symm.bijective
  refine ⟨Z₀, downTrans (compTrans V (ofHom r)), hZ₀,
    isSymmetricMonoidalCompleteNFoldSegalSpace_of_ofGammaSpace hZ₀
      (BraidedDualizability.BrTensModel.Small.isSymmetricMonoidalComplete_of_ulift.{w, v}
        (BraidedDualizability.BrTensModel.Small.isSymmetricMonoidalComplete_target r'
          (fun m K ↦ hZ₀'.kanComplex_obj (toCanonGamma.obj m, K)) hr' hA)),
    isExhaustive_of_ofMorita (Cells.IsExhaustive.of_isBijective hb ?_),
    fun f ↦ (π₀_mk_onObject_iff hb).1 (hW.joinsEnds f), r', hr', fun K x ↦ rfl⟩
  rw [TensorMoritaCellData.cellsMap, ofMorita_map, ← Cells.map_comp]
  exact hW.isExhaustive

/-- A model whose cells are images of those of a diagram in which the exchange of the two points
takes pairs of products to those of the exchanged products has such pairs. -/
def pairsOfExchange (hd : ∀ {C C' Q : FiniteTensorCat.{w, w, w + 1} k}
      (e : FiniteTensorCat.ExternalProduct C C' Q),
      (P.restrGamma exchangePoints 0 0).obj (d.objProd e) = d.objProd e.flip)
    (T : TensorMoritaModel k) (F : P.stringSpace.anchored ⟶ T.category.space)
    (hT : T.cells = d.cellsMap F) : T.Pairs :=
  let L := (Functor.curry.map F).app (SegalGamma.mk 2)
  { objProd _ _ _ e := Object.map L (d.productCells.anchor.objProd e)
    faces_objProd e := by
      obtain ⟨e₁, e₂, e₃⟩ := d.productCells.anchor.faces_objProd e
      rw [hT]
      exact ⟨map_levelMap_of_levelMap F _ e₁, map_levelMap_of_levelMap F _ e₂,
        map_levelMap_of_levelMap F _ e₃⟩
    map_exchangePoints e := d.map_objProd_exchange F (hd e)
    bimoduleProd _ _ _ _ _ _ _ _ _ _ _ e :=
      Object.map (mapHom L _ _) (d.productCells.anchor.bimoduleProd e)
    faces_bimoduleProd e := by
      obtain ⟨e₁, e₂, e₃⟩ := d.productCells.anchor.faces_bimoduleProd e
      rw [hT]
      exact ⟨mapCell₁_levelMap_of_levelMap F _ e₁, mapCell₁_levelMap_of_levelMap F _ e₂,
        mapCell₁_levelMap_of_levelMap F _ e₃⟩ }

/-- A functor on Segal's category with Kan levels and a labelled model receives a levelwise weak
equivalence from the lift of one with Kan levels in the universe of the field. -/
theorem HasLabelledModel.exists_from_ulift
    {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{max w v} 3} (hC : HasLabelledModel d C)
    (kC : ∀ m K, SSet.KanComplex ((C.obj m).obj K)) :
    ∃ (A : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{w} 3)
      (r : A ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{v} ⟶ C),
      (∀ m K, SSet.KanComplex ((A.obj m).obj K)) ∧
        ∀ m K, HigherCat.IsWeakEquivalence ((r.app m).app K) := by
  obtain ⟨Z, V, hZ, hsym, hV, e⟩ := hC
  obtain ⟨Z₀, F, hZ₀, -, -, -, r, hr, -⟩ := hV.exists_smallCellLabelling.{w, v} hZ hsym
  exact TCPresentation.exists_from_ulift (C := ofGammaSpace Z₀) (.trans _ _ _ e (.rel _ _ ⟨r, hr⟩))
    kC fun m K ↦ hZ₀.kanComplex_obj _

end ComparisonTheorems.TCPresentation
