import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.PairAdjointCells
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reduction.HigherCells
import Canon.Bridge.Proofs.HigherCat.Duals.Completion
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Composition
import Canon.HigherFusion.GappedBoundary.Proofs.DualizablePart.HomAdjoints

/-!
# Composites of cells with adjoints

In a complete Segal space of dimension three or more, cells with adjoints up to paths are closed
under composition along the last direction, horizontal composition and, across a pair span,
pairing. Horizontal composition is read in the composition witnesses between three objects, where
the two sides are jointly an equivalence.

## Main results

* `HigherFusion.DualizablePart.hasAdjointCells_composite`
* `HigherFusion.DualizablePart.hasAdjointCells_horizontal`
* `HigherFusion.DualizablePart.hasAdjointCells_pairSpan_two`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open BraidedDualizability (levelOneIndexIso levelOneCellsMap exists_homSpace_lift)
open TensorCat.TCPresentation (homSpaceArrow)

namespace HigherFusion.DualizablePart

/-- The long side of a triangle has adjoints up to paths when its short sides have. -/
theorem hasAdjointCells_composite {Y : SimplicialObject (SimplicialObject SSet.{u})}
    (hrows : ∀ a, IsSegalSpace (Y.obj a))
    (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))
    (hc₁ : IsCompleteSegalSpace (Y _⦋1⦌)) (hc₂ : IsCompleteSegalSpace (Y _⦋2⦌))
    {s : levelPoint Y 2} (h₁ : HasAdjointCells Y (edgeOf Y s 0 1))
    (h₂ : HasAdjointCells Y (edgeOf Y s 1 2)) : HasAdjointCells Y (edgeOf Y s 0 2) := by
  constructor
  · obtain ⟨z₁, hz₁, e₁⟩ := h₁.1
    obtain ⟨z₂, hz₂, e₂⟩ := h₂.1
    obtain ⟨ω, _, hω, e, -⟩ :=
      CobordismLow.DimensionTwo.DualPart.exists_isAdjunctionCell_composite_left hrows hcols hc₁ hc₂
        hz₁ e₁ hz₂ e₂
    exact ⟨ω, hω, e⟩
  · obtain ⟨z₁, hz₁, e₁⟩ := h₁.2
    obtain ⟨z₂, hz₂, e₂⟩ := h₂.2
    obtain ⟨ω, _, hω, e, -⟩ :=
      CobordismLow.DimensionTwo.DualPart.exists_isAdjunctionCell_composite hrows hcols hc₁ hc₂
        hz₁ e₁ hz₂ e₂
    exact ⟨ω, hω, e⟩

variable {n : ℕ}

/-- The `(j + 1)`-cells as `j`-cells of the level `1` of the first direction. -/
def cellsToLevelOne {j : ℕ} (hj : 0 < j) (X : NUpleSimplicialSpace.{u} (n + 1)) :
    X.cells (j + 1) ⟶ (X.curry _⦋1⦌).cells j :=
  Functor.curry.map (Functor.whiskerLeft _
      (Functor.whiskerRight (NatTrans.op (levelOneIndexIso j n hj).hom) X)) ≫
    Bridge.cellsMap j
      ({ app := fun _ => 𝟙 _
         naturality := fun _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm } :
      (Prod.sectR ⦋1⦌ _ ⋙ consFunctor n).op ⋙ X ⟶ X.curry _⦋1⦌)

/-- A `j`-cell of the level `1` has adjoints up to paths when it has them as a `(j + 1)`-cell. -/
theorem hasAdjointCells_levelOne {j : ℕ} (hj : 0 < j) {X : NUpleSimplicialSpace.{u} (n + 1)}
    {c : levelPoint ((X.curry _⦋1⦌).cells j) 1}
    (h : HasAdjointCells (X.cells (j + 1)) (mapPoint (levelOneCellsMap hj X) c)) :
    HasAdjointCells ((X.curry _⦋1⦌).cells j) c := by
  let m := (levelOneIndexIso j n hj).app (⦋1⦌, ⦋0⦌)
  refine (h.map (cellsToLevelOne hj X)).congr (congrArg SSet.π₀.mk ?_)
  refine (map_app_map_app X m.inv m.hom c).trans ?_
  rw [m.hom_inv_id, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- In a complete Segal space of dimension three or more, a 1-cell of the composable pairs whose
two sides have adjoints up to paths has a composite with adjoints up to paths. -/
theorem hasAdjointCells_horizontal {X : NUpleSimplicialSpace.{u} (n + 3)}
    (hX : IsCompleteNFoldSegal X) (d : levelPoint ((X.curry _⦋2⦌).cells 1) 1)
    (h₂ : HasAdjointCells ((X.curry _⦋1⦌).cells 1) (mapPoint (Bridge.cellsMap 1 (X.curry.δ 2)) d))
    (h₀ : HasAdjointCells ((X.curry _⦋1⦌).cells 1) (mapPoint (Bridge.cellsMap 1 (X.curry.δ 0)) d)) :
    HasAdjointCells ((X.curry _⦋1⦌).cells 1) (mapPoint (Bridge.cellsMap 1 (X.curry.δ 1)) d) := by
  let k := (cellIndexFunctor 1 (n + 2)).obj (⦋1⦌, ⦋0⦌)
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj (op k)) := hX.2.1 _
  have := kanComplex_tensor ((X.curry _⦋0⦌).obj (op k)) ((X.curry _⦋0⦌).obj (op k))
  have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj (op k)) :=
    kanComplex_tensor ((X.curry _⦋0⦌).obj (op k))
      ((X.curry _⦋0⦌).obj (op k) ⊗ (X.curry _⦋0⦌).obj (op k))
  have vertex : ∀ i : Fin 3, ∃ x : X.Obj, SSet.π₀.mk (((X.objPoint x).app (op k)).app (op ⦋0⦌)
      (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))) = SSet.π₀.mk
        (((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ i).op).app (op k)).app (op ⦋0⦌) d) := by
    intro i
    obtain ⟨x, -, hx⟩ := BraidedDualizability.exists_objPoint_π₀_eq hX Set.univ
      (fun x => ⟨x, trivial, HigherCat.Bridge.isEquivalentObj_refl X x⟩) k
      (((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ i).op).app (op k)).app (op ⦋0⦌) d)
    refine ⟨x, Eq.trans (congrArg SSet.π₀.mk ?_) hx⟩
    exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (Category.id_comp _)).trans (SSet.yonedaEquiv_const _))
  obtain ⟨x, ex⟩ := vertex 0
  obtain ⟨y, ey⟩ := vertex 1
  obtain ⟨z, ez⟩ := vertex 2
  obtain ⟨t, ht⟩ := exists_hoPullback_point
    ((lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
      (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
        (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op))).app (op k))
    ((lift (X.objPoint x) (lift (X.objPoint y) (X.objPoint z))).app (op k))
    (a := d) (b := SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))
    (π₀_mk_prod_eq (A := (X.curry _⦋0⦌).obj (op k))
      (B := (X.curry _⦋0⦌).obj (op k) ⊗ (X.curry _⦋0⦌).obj (op k)) ex.symm
      (π₀_mk_prod_eq (A := (X.curry _⦋0⦌).obj (op k)) (B := (X.curry _⦋0⦌).obj (op k))
        ey.symm ez.symm))
  let W := X.compSpace x y z
  let t' : levelPoint (W.cells 1) 1 := t
  have side : ∀ {a b : X.Obj} (p : W ⟶ X.homSpace a b) (i : Fin 3),
      p.app (op k) ≫ (homSpaceArrow X a b).app (op k) =
        hoPullback.fst _ _ ≫ (X.curry.δ i).app (op k) →
      mapPoint (Bridge.cellsMap 1 (homSpaceArrow X a b)) (mapPoint (Bridge.cellsMap 1 p) t') =
        mapPoint (Bridge.cellsMap 1 (X.curry.δ i)) d := fun p i hp =>
    (congrArg (fun q => q.app (op ⦋0⦌) t) hp).trans
      (congrArg (((X.curry.δ i).app (op k)).app (op ⦋0⦌)) ht)
  have first := side (X.compFirst x y z) 2 (by
    dsimp only [compFirst, hoPullbackFunctor.map, homSpaceArrow]
    exact hoPullback.map_fst _ _ _ _ _)
  have second := side (X.compSecond x y z) 0 (by
    dsimp only [compSecond, hoPullbackFunctor.map, homSpaceArrow]
    exact hoPullback.map_fst _ _ _ _ _)
  have third := side (X.compComposite x y z) 1 (by
    dsimp only [compComposite, hoPullbackFunctor.map, homSpaceArrow]
    exact hoPullback.map_fst _ _ _ _ _)
  have := ((BraidedDualizability.Reading.isPairSpan_comp hX x y z).hasAdjointCells_third
    (X.compComposite x y z) t' (hasAdjointCells_homSpace hX (first.symm ▸ h₂))
    (hasAdjointCells_homSpace hX (second.symm ▸ h₀))).map (Bridge.cellsMap 1 (homSpaceArrow X x z))
  exact third ▸ this

/-- A 2-cell of the apex of a pair span whose two images have adjoints up to paths has an image
under a third leg with adjoints up to paths. -/
theorem hasAdjointCells_pairSpan_two {P A B C : NUpleSimplicialSpace.{u} (n + 3)} {α : P ⟶ A}
    {β : P ⟶ B} (h : BraidedDualizability.Reading.IsPairSpan α β) (hP : IsCompleteNFoldSegal P)
    (γ : P ⟶ C) (c : levelPoint (P.cells 2) 1)
    (hα : HasAdjointCells (A.cells 2) (mapPoint (Bridge.cellsMap 2 α) c))
    (hβ : HasAdjointCells (B.cells 2) (mapPoint (Bridge.cellsMap 2 β) c)) :
    HasAdjointCells (C.cells 2) (mapPoint (Bridge.cellsMap 2 γ) c) := by
  let m := (levelOneIndexIso 1 (n + 2) one_pos).app (⦋1⦌, ⦋0⦌)
  obtain ⟨x, -, y, -, z, hz⟩ := exists_homSpace_lift hP Set.univ
    (fun x => ⟨x, trivial, HigherCat.Bridge.isEquivalentObj_refl P x⟩)
    ((cellIndexFunctor 1 (n + 2)).obj (⦋1⦌, ⦋0⦌)) ((P.map m.hom.op).app (op ⦋0⦌) c)
  let z' : levelPoint ((P.homSpace x y).cells 1) 1 := z
  have image : ∀ {Q : NUpleSimplicialSpace.{u} (n + 3)} (φ : P ⟶ Q),
      mapPoint (Bridge.cellsMap 1 (homSpaceArrow Q (objMap φ x) (objMap φ y)))
          (mapPoint (Bridge.cellsMap 1 (homSpaceMap φ x y)) z') =
        mapPoint (cellsToLevelOne one_pos Q) (mapPoint (Bridge.cellsMap 2 φ) c) := fun {Q} φ => by
    refine (congrArg (fun q => q.app (op ⦋0⦌) z) (show
        (homSpaceMap φ x y).app (op _) ≫ (homSpaceArrow Q _ _).app (op _) =
          (homSpaceArrow P x y).app (op _) ≫ ((curryMap φ).app (op ⦋1⦌)).app (op _) by
        dsimp only [homSpaceMap, hoPullbackFunctor.map, homSpaceArrow]
        exact hoPullback.map_fst _ _ _ _ _)).trans ?_
    refine (congrArg (((curryMap φ).app (op ⦋1⦌)).app (op _) |>.app (op ⦋0⦌)) hz).trans ?_
    exact congrArg (fun q => q.app (op ⦋0⦌) c) (φ.naturality m.hom.op)
  have component : ∀ {Q : NUpleSimplicialSpace.{u} (n + 3)} (φ : P ⟶ Q),
      IsCompleteNFoldSegal Q → HasAdjointCells (Q.cells 2) (mapPoint (Bridge.cellsMap 2 φ) c) →
      HasAdjointCells ((Q.homSpace (objMap φ x) (objMap φ y)).cells 1)
        (mapPoint (Bridge.cellsMap 1 (homSpaceMap φ x y)) z') := fun {Q} φ hQ hq =>
    hasAdjointCells_homSpace hQ ((image φ).symm ▸ hq.map (cellsToLevelOne one_pos Q))
  have hc := ((((h.homSpace x y).hasAdjointCells z' (component α h.fst_complete hα)
    (component β h.snd_complete hβ)).map (Bridge.cellsMap 1 (homSpaceArrow P x y))).map
      (levelOneCellsMap one_pos P))
  refine (hc.congr (congrArg SSet.π₀.mk ?_)).map (Bridge.cellsMap 2 γ)
  refine (congrArg ((P.map m.inv.op).app (op ⦋0⦌)) hz).trans ?_
  refine (map_app_map_app P m.hom m.inv c).trans ?_
  rw [m.inv_hom_id, op_id, CategoryTheory.Functor.map_id]
  rfl

end HigherFusion.DualizablePart
