/-
The cells of the squares of the levels, read by values extending the squares of vertical edges.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.BaseValues

/-!
# The cells of the levels squares

Moving the strict end of a square along paths changes its cell only up to homotopy. Hence the cell
of a square of the levels is the value of its vertical edge, and every value on the replacements
of the levels which extends the squares of the vertical edges reads it.

## Main results

* `FusionFieldTheory.CosliceTwo.levelsReading_verCell`: the vertical edge of a reading.
* `FusionFieldTheory.CosliceTwo.sameClass_levelsSquareAt_cell`: **the cells.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CartesianMonoidalCategory (lift fst snd toUnit)
open FusionFieldTheory.Codiagonal (pairIndex pairHom decalageFunctor)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

section Moved

variable {J : Type} [SmallCategory J] {A R H W : J ⥤ SSet.{0}} {p : R ⟶ H}

/-- A transport of images along paths does not change a class out of the moved objects. -/
theorem sameClass_movedImage_comp (hR : Canon.IsInjectivelyFibrant R)
    (hH : Canon.IsInjectivelyFibrant H) (hW : Canon.IsInjectivelyFibrant W)
    {τ : resolved p ⟶ R} (hτ : resolve p ≫ τ = 𝟙 R) (g : R ⟶ W) (a : A ⟶ R)
    (π : A ⟶ Canon.pathDiagram H) (h : π ≫ Canon.pathDiagram.eval H 0 = a ≫ p) :
    SameClass (movedImage τ a π h ≫ g) (a ≫ g) := by
  let u : A ⟶ resolved p :=
    hoPullbackMk a (π ≫ Canon.pathDiagram.eval H 1) π h (Category.comp_id _).symm
  have k : SameClass (τ ≫ g) (resolvedCell p ≫ g) :=
    sameClass_of_precomp hW (i := resolve p)
      (fun j ↦ (Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_resolve p hR hH j))
      (congrArg (fun t ↦ SSet.π₀.mk (Canon.mapSpace.ofHom t))
        ((reassoc_of% hτ) g |>.trans ((reassoc_of% resolve_cell p) g).symm))
  have e : u ≫ resolvedCell p = a := hoPullbackMk_fst ..
  rw [movedImage, Category.assoc, show a ≫ g = u ≫ resolvedCell p ≫ g by
    rw [← Category.assoc, e]]
  exact Canon.mapSpace.π₀_mk_ofHom_comp_left u k

end Moved

variable (Z : Canon.GammaSpace.{0} 3) (m : ℕ)

/-- The vertical edge of the cell of a reading of the levels is their edge over the grids. -/
theorem levelsReading_verCell :
    levelsReading Z m ⦋1⦌ ≫ resolvedValueMap Z (verEval m) ≫
        resolvedCell (projValue Z (levelEval m ⦋0⦌ ⦋1⦌)) =
      ((toUnder Z).app (op ⦋1⦌)).app (m : SegalGamma) ≫ sideEdge Z m := by
  have a : resolvedValueMap Z (verEval m) ≫ resolvedCell _ =
      resolvedCell _ ≫ gridValueMap Z decalageFunctor (verEval m) :=
    hoPullbackFunctor.map_fst _ _ _ _ _
  have b : pinnedToResolved Z (totalEval m ⦋1⦌) ≫ resolvedCell _ =
      hoPullbackFunctor.fst (projValue Z (totalEval m ⦋1⦌)) (strictValue Z (totalEval m ⦋1⦌)) :=
    (hoPullbackFunctor.map_fst _ _ _ _ _).trans (Category.comp_id _)
  rw [a, levelsReading, Category.assoc, Category.assoc, reassoc_of% b]
  refine NatTrans.ext (funext fun q ↦ ?_)
  ext l x
  rfl

variable {Z} {m}

/-- **The cells of the squares of the levels** are read by any values extending the squares of
the vertical edges. -/
theorem sameClass_levelsSquareAt_cell (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hZ' : Canon.IsInjectivelyFibrant Z) (E : UnitExtensions Z)
    {Ψ : chainsFamily (levelsFamily Z ⦋1⦌) ⟶ stepFamily Z ⦋1⦌} (hΨ : IsEdgeRead Z Ψ) :
    SameClass (E.levelsSquareAt 1 ≫ hoPullbackFunctor.fst (stepEnds Z 1) (unitPair Z 1))
      (chainsInto ◁ Codiagonal.toLevels ((levels Z).obj (op ⦋1⦌)) 1 ≫
        Ψ.app ((1 : ℕ) : SegalGamma)) := by
  obtain ⟨v, hv, hvΨ⟩ := hΨ
  have hY : Canon.IsInjectivelyFibrant (stepCells Z 1 ⦋1⦌) :=
    isInjectivelyFibrant_stepCells 1 hZ' ⦋1⦌
  let c := hoPullbackFunctor.fst (stepEnds Z 1) (unitPair Z 1)
  let r := resolvedCell (projValue Z (levelEval 1 ⦋0⦌ ⦋1⦌))
  let v₁ : chainsTimes (gridModel Z 1 (sidePlace ⦋1⦌)) ⟶ stepCells Z 1 ⦋1⦌ :=
    v.app ((1 : ℕ) : SegalGamma)
  have hv₁ : chainsInto ◁ toGridModel Z 1 (sidePlace ⦋1⦌) ≫ v₁ = squareValue Z 1 :=
    NatTrans.congr_app hv ((1 : ℕ) : SegalGamma)
  let w : chainsTimes (resolvedValue Z (levelEval 1 ⦋0⦌ ⦋1⦌)) ⟶ unitResolved Z 1 :=
    E.square.app ((1 : ℕ) : SegalGamma)
  have hw : chainsInto ◁ toResolvedValue Z 1 ⦋0⦌ ⦋1⦌ ≫ w = unitSquareCell Z 1 :=
    E.square_app_cells 1
  have hsq : SameClass (w ≫ c) (chainsInto ◁ r ≫ v₁) := by
    refine sameClass_of_precomp hY (i := chainsInto ◁ toResolvedValue Z 1 ⦋0⦌ ⦋1⦌)
      (fun q ↦ ((Bridge.isWeakEquivalence_iff _).2
        (isWeakEquivalence_toResolvedValue 1 hZ hZ' _ _ q)).whiskerLeft (chainsInto.obj q))
      (congrArg (fun t ↦ SSet.π₀.mk (Canon.mapSpace.ofHom t)) ?_)
    have b : toResolvedValue Z 1 ⦋0⦌ ⦋1⦌ ≫ r = toGridModel Z 1 (sidePlace ⦋1⦌) :=
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (resolve_cell _)).trans (Category.comp_id _))
    exact ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ c) hw).trans (hoPullbackMk_fst ..))).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ v₁)
          ((MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans
            (congrArg (chainsInto ◁ ·) b))).trans hv₁)).symm
  have e : (chainsInto ◁ resolvedValueMap Z (verEval 1) ≫ w) ≫ c =
      chainsInto ◁ resolvedValueMap Z (verEval 1) ≫ w ≫ c := Category.assoc _ _ _
  have k : SameClass (E.levelsSquareAt 1 ≫ c)
      (chainsInto ◁ levelsReading Z 1 ⦋1⦌ ≫ chainsInto ◁ resolvedValueMap Z (verEval 1) ≫
        chainsInto ◁ r ≫ v₁) := by
    refine (congrArg (fun t ↦ SSet.π₀.mk (Canon.mapSpace.ofHom t)) (Category.assoc _ _ _)).trans ?_
    refine Canon.mapSpace.π₀_mk_ofHom_comp_left (chainsInto ◁ levelsReading Z 1 ⦋1⦌) ?_
    refine (sameClass_movedImage_comp (isInjectivelyFibrant_unitResolved (m := 1) hZ')
      (isInjectivelyFibrant_stepCells 1 hZ' ⦋0⦌) hY (E.transport_app_cells 1) c _ _ _).trans ?_
    exact (congrArg (fun t ↦ SSet.π₀.mk (Canon.mapSpace.ofHom t)) e).trans
      (Canon.mapSpace.π₀_mk_ofHom_comp_left (chainsInto ◁ resolvedValueMap Z (verEval 1)) hsq)
  refine k.trans (congrArg (fun t ↦ SSet.π₀.mk (Canon.mapSpace.ofHom t)) ?_)
  rw [← Category.assoc (chainsInto ◁ resolvedValueMap Z (verEval 1)),
    ← MonoidalCategory.whiskerLeft_comp, ← Category.assoc (chainsInto ◁ levelsReading Z 1 ⦋1⦌),
    ← MonoidalCategory.whiskerLeft_comp, levelsReading_verCell]
  exact (NatTrans.congr_app hvΨ ((1 : ℕ) : SegalGamma)).symm

end FusionFieldTheory.CosliceTwo
