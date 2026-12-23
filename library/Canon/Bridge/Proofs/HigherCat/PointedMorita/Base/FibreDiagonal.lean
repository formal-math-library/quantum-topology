import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.CellsFibre
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.CellsPlaceUnderlying
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.KernelPairStarts
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.LiftPoint
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.PairAdjoints
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.TerminalRows
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.Cells

/-!
# Adjoints from the diagonal objects of homotopy fibres

Let `i : Z ⟶ A` have a section `d` and let the edges of the cells of degree one of `Z` over the
diagonal with degenerate image have adjoints of the same kind.  Then the 1-morphisms of a homotopy
fibre of `i` starting at the diagonal object have adjoints in its underlying n-fold Segal space:
they come from the pinned homotopy fibre of the cells.

## Main results

* `HigherCat.Bridge.hasAdjointCells_fibre_of_hasDiagonalAdjoints`
* `HigherCat.Bridge.admitsAdjointCells_fibre_of_hasDiagonalAdjoints`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

open NUpleSimplicialSpace

variable {N : ℕ}

variable {n : ℕ} {Z A : NUpleSimplicialSpace.{u} (n + 2)} (i : Z ⟶ A) (x : A.Obj)

/-- The inclusion of the homotopy fibre on a point given by a commuting square. -/
theorem mapPoint_pairIncl_yonedaEquiv_lift {X Y : SimplicialObject (SimplicialObject SSet.{u})}
    (s : Y ⟶ X) (y : levelPoint X 0) (z : levelPoint Y 0)
    (w : (SSet.const z : Δ[0] ⟶ _) ≫ (s.app (op ⦋0⦌)).app (op ⦋0⦌) =
      𝟙 _ ≫ ((pointRows y ≫ 𝟙 X).app (op ⦋0⦌)).app (op ⦋0⦌))
    {w' : (SSet.const z : Δ[0] ⟶ _) ≫ (s.app (op ⦋0⦌)).app (op ⦋0⦌) =
      ((SSet.const z : Δ[0] ⟶ _) ≫ (s.app (op ⦋0⦌)).app (op ⦋0⦌)) ≫ 𝟙 _} :
    mapPoint (pairIncl s y) (SSet.yonedaEquiv (hoPullback.lift w)) =
      SSet.yonedaEquiv (hoPullback.lift w') :=
  hoPullback.map_app_yonedaEquiv_lift
    (h₁ := (Category.comp_id _).trans (Category.id_comp _).symm) (h₂ := Category.comp_id _)
    (Category.comp_id _) (w.trans (congrArg (𝟙 _ ≫ ·) (Category.comp_id _))).symm

/-- The constant path at a point, as a point of a homotopy fibre product. -/
theorem mapPoint_pairLift {X Y : SimplicialObject (SimplicialObject SSet.{u})} (s : Y ⟶ X)
    (z : levelPoint Y 0)
    (w' : (SSet.const z : Δ[0] ⟶ _) ≫ (s.app (op ⦋0⦌)).app (op ⦋0⦌) =
      ((SSet.const z : Δ[0] ⟶ _) ≫ (s.app (op ⦋0⦌)).app (op ⦋0⦌)) ≫ 𝟙 _) :
    mapPoint (pairLift s) z = SSet.yonedaEquiv (hoPullback.lift w') := by
  have w₀ : 𝟙 ((Y _⦋0⦌) _⦋0⦌) ≫ (s.app (op ⦋0⦌)).app (op ⦋0⦌) =
      (s.app (op ⦋0⦌)).app (op ⦋0⦌) ≫ 𝟙 ((X _⦋0⦌) _⦋0⦌) :=
    (Category.id_comp _).trans (Category.comp_id _).symm
  refine Eq.trans (b := (hoPullback.lift w₀).app (op ⦋0⦌) z) rfl ?_
  refine ((congrArg _ (SSet.yonedaEquiv_const z)).symm.trans (SSet.yonedaEquiv_comp _ _).symm).trans
    (congrArg SSet.yonedaEquiv ((hoPullback.comp_lift w₀ (SSet.const z)).trans
      (hoPullback.lift_congr _ (Category.comp_id _) rfl)))

/-- A constant path at the image of a point, in the paths ending at that image. -/
theorem mapPoint_pairIncl_lift {X Y : SimplicialObject (SimplicialObject SSet.{u})} (s : Y ⟶ X)
    {g : terminalRows ⟶ X} {y : levelPoint X 0} (e : g = pointRows y ≫ 𝟙 X) (z : levelPoint Y 0)
    (w : (SSet.const z : Δ[0] ⟶ _) ≫ (s.app (op ⦋0⦌)).app (op ⦋0⦌) =
      𝟙 _ ≫ (g.app (op ⦋0⦌)).app (op ⦋0⦌)) :
    mapPoint (pairIncl s y) (mapPoint (hoPullbackRowsCongr s e).hom
        (SSet.yonedaEquiv (hoPullback.lift w))) = mapPoint (pairLift s) z := by
  have h := congrArg (fun t => NatTrans.app (NatTrans.app t (op ⦋0⦌)) (op ⦋0⦌)) e
  refine Eq.trans (congrArg (mapPoint (pairIncl s y)) (hoPullback.map_app_yonedaEquiv_lift
    (h₁ := (Category.comp_id _).trans (Category.id_comp _).symm)
    (h₂ := (Category.comp_id _).trans (h.trans (Category.id_comp _).symm))
    (w' := w.trans (congrArg (𝟙 _ ≫ ·) h)) (Category.comp_id _) (Category.comp_id _)))
    ((mapPoint_pairIncl_yonedaEquiv_lift s y z (w.trans (congrArg (𝟙 _ ≫ ·) h))).trans
      (mapPoint_pairLift s z (Category.comp_id _).symm).symm)

variable (d : A ⟶ Z) (hd : d ≫ i = 𝟙 A)

/-- The identification of the cells takes the diagonal object to the diagonal. -/
theorem mapPoint_pairIncl_cellsFibre :
    mapPoint (pairIncl (cellsMap 1 i) (objectCell A x))
        (mapPoint (cellsFibre i x).hom
          (objectCell (fibre i x) (SSet.yonedaEquiv (hoPullback.lift
            (const_objMap_comp_app_zeroIndex hd x))))) =
      mapPoint (cellsMap 1 d ≫ pairLift (cellsMap 1 i)) (objectCell A x) := by
  let K : (Fin (n + 2) → SimplexCategory)ᵒᵖ := op ((cellIndexFunctor 1 (n + 2)).obj (⦋0⦌, ⦋0⦌))
  let k : op (zeroIndex (n + 2)) ⟶ K := (toZero _).op
  let z : (Z.obj K) _⦋0⦌ := (d.app K).app (op ⦋0⦌) ((A.map k).app (op ⦋0⦌) x)
  have ez : (Z.map k).app (op ⦋0⦌) (objMap d x) = z :=
    congrArg (fun t => t.app (op ⦋0⦌) x) (d.naturality k).symm
  have w : (SSet.const z : Δ[0] ⟶ Z.obj K) ≫ i.app K = 𝟙 _ ≫ (pointMap A x).app K := by
    rw [← ez, ← SSet.const_comp, Category.assoc, i.naturality, ← Category.assoc,
      const_objMap_comp_app_zeroIndex hd x, Category.assoc, ← (pointMap A x).naturality]
    rfl
  have e : objectCell (fibre i x) (SSet.yonedaEquiv (hoPullback.lift
      (const_objMap_comp_app_zeroIndex hd x))) = SSet.yonedaEquiv (hoPullback.lift w) :=
    hoPullback.map_app_yonedaEquiv_lift (h₁ := (i.naturality k).symm)
      (h₂ := ((pointMap A x).naturality k).symm)
      ((SSet.const_comp _ _).trans (congrArg SSet.const ez)) (Category.id_comp _)
  rw [e]
  exact mapPoint_pairIncl_lift (cellsMap 1 i) (pointRows_objectCell A x).symm z w

/-- A 1-morphism of the underlying n-fold Segal space has, in the step, the source mark. -/
theorem π₀_levelMap_cellsPlace_source {X : NUpleSimplicialSpace.{u} (n + 2)}
    {Ψ : ((underlyingSegal (n + 2)).obj X).cells 1 ⟶
        (onePlaceEach n).obj ((restrictObjects (n + 1)).obj ((splitFirst (n + 1)).obj X))}
    (eΨ : Ψ ≫ (onePlaceEach n).map ((restrictObjectsι (n + 1)).app ((splitFirst (n + 1)).obj X)) =
      cellsMap 1 ((underlyingSegalCounit (n + 2)).app X) ≫ (cellsPlace X).hom)
    (g : levelPoint (((underlyingSegal (n + 2)).obj X).cells 1) 1) (o : X.Obj)
    (hg : SSet.π₀.mk (startOf (mapPoint
      (cellsMap 1 ((underlyingSegalCounit (n + 2)).app X)) g)) = SSet.π₀.mk (objectCell X o)) :
    SSet.π₀.mk (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2))
      (mapPoint ((onePlaceEach n).map ((restrictObjectsι (n + 1)).app ((splitFirst (n + 1)).obj X)))
        (mapPoint Ψ g))) = SSet.π₀.mk (mapPoint (cellsPlace X).hom (objectCell X o)) := by
  rw [show mapPoint ((onePlaceEach n).map ((restrictObjectsι (n + 1)).app
      ((splitFirst (n + 1)).obj X))) (mapPoint Ψ g) =
    mapPoint (cellsPlace X).hom (mapPoint
      (cellsMap 1 ((underlyingSegalCounit (n + 2)).app X)) g) from
    congrArg (fun t => mapPoint t g) eΨ, levelMap_mapPoint,
    show SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2) = SimplexCategory.δ (1 : Fin 2) by decide]
  exact π₀_mapPoint_eq _ hg

variable (hZ : IsNUpleSegal Z) (hA : IsNUpleSegal A)

/-- A pinned edge of a space isomorphic to a homotopy fibre, with start mark at the diagonal, has
adjoints. -/
theorem hasAdjointCells_pinned_of_iso {X Y W : SimplicialObject (SimplicialObject SSet.{u})}
    {s : Y ⟶ X} (hX : ∀ a, IsSegalSpace (X.obj a))
    (hX' : ∀ b, IsSegalSpace (X ⋙ (evaluation _ _).obj b)) (hY : ∀ a, IsSegalSpace (Y.obj a))
    (hY' : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)) {Δ : X ⟶ Y} (hΔ : Δ ≫ s = 𝟙 X)
    (H : HasDiagonalAdjoints s Δ) {y : levelPoint X 0} (Φ : W ≅ pairFibre s y)
    {o : levelPoint (pairFibre s y) 0}
    (ho : mapPoint (pairIncl s y) o = mapPoint (Δ ≫ pairLift s) y) (p : levelPoint (pinned W) 1)
    (hp : mapPoint Φ.hom (marksOf p 0) = o) : HasAdjointCells (pinned W) p := by
  let c := mapPoint (pinnedMap Φ.hom) p
  have hc : SSet.π₀.mk (startOf c) = SSet.π₀.mk (markedPoint o) := by
    refine (π₀_eq_markedPoint (isSegalSpace_pairFibre_row _ hX hY) (fun b => ?_) _).trans ?_
    · have := kanComplex_stdSimplex_zero.{u}
      exact isSegalSpace_hoPullbackFunctor (Functor.whiskerRight s ((evaluation _ _).obj b))
        (Functor.whiskerRight (pointRows y ≫ 𝟙 _) ((evaluation _ _).obj b))
        (hY' b) (hX' b) (isSegalSpace_const (Δ[0] : SSet.{u}))
    · refine congrArg (fun z => SSet.π₀.mk (markedPoint z)) ?_
      rw [startOf, marksOf_levelMap, marksOf_mapPoint]
      exact hp
  have h := hasAdjointCells_pinned_pairFibre hX hX' hY hY' hΔ H y o ho c hc
  refine (h.map (pinnedMap Φ.inv)).congr (congrArg SSet.π₀.mk ?_)
  refine (congrArg (fun t => mapPoint t p) (pinnedMap_comp Φ.hom Φ.inv)).trans ?_
  rw [Φ.hom_inv_id, pinnedMap_id]
  rfl

/-- Going back along one identification and on along another. -/
theorem mapPoint_symm_trans_hom {U V W : SimplicialObject (SimplicialObject SSet.{u})} (e : V ≅ W)
    (f : V ≅ U) {a : ℕ} {m : levelPoint W a} {z : levelPoint V a} (h : m = mapPoint e.hom z) :
    mapPoint (e.symm ≪≫ f).hom m = mapPoint f.hom z := by
  rw [h]
  exact congrArg (fun t => mapPoint t z) (e.hom_inv_id_assoc f.hom)

include hZ hA hd in
/-- A pinned edge of the cells whose start mark is the diagonal object has adjoints. -/
theorem hasAdjointCells_pinned_place (H : HasDiagonalAdjoints (cellsMap 1 i) (cellsMap 1 d))
    (p : levelPoint (pinned ((onePlaceEach n).obj ((splitFirst (n + 1)).obj (fibre i x)))) 1)
    (hp : marksOf p 0 = mapPoint (cellsPlace (fibre i x)).hom (objectCell (fibre i x)
      (SSet.yonedaEquiv (hoPullback.lift (const_objMap_comp_app_zeroIndex hd x))))) :
    HasAdjointCells (pinned ((onePlaceEach n).obj ((splitFirst (n + 1)).obj (fibre i x)))) p := by
  have hs : cellsMap 1 d ≫ cellsMap 1 i = 𝟙 _ :=
    (show _ = cellsMap 1 (d ≫ i) from rfl).trans (by rw [hd]; rfl)
  exact hasAdjointCells_pinned_of_iso
    (fun a => hA.isSegalSpace_cells_row (by omega) a)
    (fun b => hA.isSegalSpace_cells_column (by omega) (by omega) b)
    (fun a => hZ.isSegalSpace_cells_row (by omega) a)
    (fun b => hZ.isSegalSpace_cells_column (by omega) (by omega) b) hs H
    ((cellsPlace (fibre i x)).symm ≪≫ cellsFibre i x) (mapPoint_pairIncl_cellsFibre i x d hd) p
    (mapPoint_symm_trans_hom (cellsPlace (fibre i x)) (cellsFibre i x) hp)

include hZ hA hd in
/-- **Adjoints from the diagonal objects**: diagonal adjoints for the cells of degree one of `i`
give adjoints for the 1-morphisms of its homotopy fibres which start at the diagonal objects. -/
theorem hasAdjointCells_fibre_of_hasDiagonalAdjoints
    (H : HasDiagonalAdjoints (cellsMap 1 i) (cellsMap 1 d)) (o : (fibre i x).Obj)
    (ho : o = SSet.yonedaEquiv (hoPullback.lift (const_objMap_comp_app_zeroIndex hd x)))
    (g : levelPoint (((underlyingSegal (n + 2)).obj (fibre i x)).cells 1) 1)
    (hg : SSet.π₀.mk (startOf (mapPoint
        (cellsMap 1 ((underlyingSegalCounit (n + 2)).app (fibre i x))) g)) =
      SSet.π₀.mk (objectCell (fibre i x) o)) :
    HasAdjointCells (((underlyingSegal (n + 2)).obj (fibre i x)).cells 1) g := by
  subst ho
  have kF := kanComplex_fibre i (fun K => hZ.kanComplex_obj 0 K.unop)
    (fun K => hA.kanComplex_obj 0 K.unop) x
  have kS := fun a κ => kF (op ((consFunctor (n + 1)).obj (Opposite.unop a, Opposite.unop κ)))
  obtain ⟨Ψ, hΨ, eΨ⟩ := exists_cellsPlace_underlyingSegal (fibre i x) kF
  obtain ⟨p, hp, e⟩ := exists_pinnedRestrict_lift ((splitFirst (n + 1)).obj (fibre i x)) kS
    (mapPoint Ψ g) _ (π₀_levelMap_cellsPlace_source eΨ g _ hg)
  exact HasAdjointCells.of_map Ψ (fun _ _ => kanComplex_underlyingSegal_obj (n + 2) _ kF _)
    (fun a _ => kanComplex_restrictObjects_obj_obj _ kS a _) hΨ
    (((hasAdjointCells_pinned_place i x d hd hZ hA H p hp).map (pinnedRestrict _)).congr e)

include hd hZ hA in
/-- For a kernel pair, diagonal adjoints for the cells of degree one of a leg give adjoints for all
1-morphisms of the homotopy fibres of the map. -/
theorem admitsAdjointCells_fibre_of_hasDiagonalAdjoints {B : NUpleSimplicialSpace.{u} (n + 2)}
    (φ : A ⟶ B) {i' : Z ⟶ A} (w : i' ≫ φ = i ≫ φ) (hd' : d ≫ i' = 𝟙 A)
    (kB : ∀ K, SSet.KanComplex (B.obj K))
    (hW : ∀ K, IsWeakEquivalence ((hoPullbackFunctor.lift w).app K))
    (H : HasDiagonalAdjoints (cellsMap 1 i) (cellsMap 1 d)) (q : B.Obj) :
    AdmitsAdjointCells (((underlyingSegal (n + 2)).obj (fibre φ q)).cells 1) :=
  admitsAdjointCells_fibre_of_starts φ d w hd hd' (fun K => hA.kanComplex_obj 0 K.unop) kB
    (fun K => hZ.kanComplex_obj 0 K.unop) hW
    (fun x o ho g hg => hasAdjointCells_fibre_of_hasDiagonalAdjoints i x d hd hZ hA H o ho g hg) q

end HigherCat.Bridge
