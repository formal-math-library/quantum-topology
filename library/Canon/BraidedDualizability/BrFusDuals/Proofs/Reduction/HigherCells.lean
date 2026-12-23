/-
Adjoints of higher cells read in the spaces of arrows between chosen objects.
-/
import Canon.Bridge.Proofs.HigherCat.Cells.Strict
import Canon.Bridge.Proofs.HigherCat.Duals.Reflect
import Canon.CobordismGeneral.DualPart.Proofs.CellsLevels
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.Bridge.Proofs.HigherCat.Duals.CellAdjoints
import Canon.Lemmas.HigherCat.LevelPoints
import Canon.TensorCat.TC.Presentation

/-!
# Adjoints of higher cells from spaces of arrows between chosen objects

Let `R` be a set of objects of a complete (n+1)-fold Segal space `X` that meets every class of
equivalent objects. By globularity every point of a level `X_{1, k}` has its two ends, up to
paths, at degenerate images of objects in `R`, so it lifts, up to a path, to the space of arrows
between two of them. Hence adjoints for the `j`-cells of these spaces of arrows give adjoints for
the `(j + 1)`-cells of `X`, without any transport along equivalences of objects.

## Main results

* `BraidedDualizability.exists_homSpace_lift`
* `BraidedDualizability.admitsAdjointCells_succ_of_homSpace`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace BraidedDualizability

open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open TensorCat.TCPresentation (homSpaceArrow)

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}

/-- The images of two objects in one component lie in one component. -/
theorem π₀_mk_degeneracy_congr {x y : X.Obj} (h : SSet.π₀.mk x = SSet.π₀.mk y)
    (K : Fin (n + 1) → SimplexCategory) :
    SSet.π₀.mk ((X.map (toZero K).op).app (op ⦋0⦌) x) =
      SSet.π₀.mk ((X.map (toZero K).op).app (op ⦋0⦌) y) :=
  (SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀ _) h).trans (SSet.mapπ₀_mk _ _))

/-- Every point of a level of objects is, up to a path, the degenerate image of a chosen
object. -/
theorem exists_objPoint_π₀_eq (hX : IsCompleteNFoldSegal X) (R : Set X.Obj)
    (hR : ∀ x, ∃ r ∈ R, IsEquivalentObj X r x) (k : Fin n → SimplexCategory)
    (v : ((X.curry _⦋0⦌).obj (op k)) _⦋0⦌) :
    ∃ r ∈ R, SSet.π₀.mk
      ((X.map (toZero ((consFunctor n).obj (⦋0⦌, k))).op).app (op ⦋0⦌) r) = SSet.π₀.mk v := by
  have h : IsWeakEquivalence (X.map (toZero ((consFunctor n).obj (⦋0⦌, k))).op) :=
    CobordismGeneral.DualPart.isWeakEquivalence_map_of_globular (i := (0 : Fin (n + 1)))
      (hX.1.2 0) _ (fun m hm => absurd hm (Fin.not_lt_zero m)) rfl rfl
  obtain ⟨c, hc⟩ := h.bijective_mapπ₀.2 (SSet.π₀.mk v)
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  obtain ⟨r, hr, e⟩ := hR x
  exact ⟨r, hr,
    (π₀_mk_degeneracy_congr ((isEquivalentObj_iff_of_isCompleteNFoldSegal hX r x).1 e) _).trans hc⟩

/-- **Lifting to spaces of arrows.** Every point of a level `X_{1, k}` is, up to a path, an arrow
between two chosen objects. -/
theorem exists_homSpace_lift (hX : IsCompleteNFoldSegal X) (R : Set X.Obj)
    (hR : ∀ x, ∃ r ∈ R, IsEquivalentObj X r x) (k : Fin n → SimplexCategory)
    (p : ((X.curry _⦋1⦌).obj (op k)) _⦋0⦌) :
    ∃ x ∈ R, ∃ y ∈ R, ∃ z : ((X.homSpace x y).obj (op k)) _⦋0⦌,
      ((homSpaceArrow X x y).app (op k)).app (op ⦋0⦌) z = p := by
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj (op k)) := hX.2.1 _
  have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj (op k)) :=
    kanComplex_tensor ((X.curry _⦋0⦌).obj (op k)) ((X.curry _⦋0⦌).obj (op k))
  obtain ⟨x, hx, ex⟩ := exists_objPoint_π₀_eq hX R hR k
    (((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op k)).app (op ⦋0⦌) p)
  obtain ⟨y, hy, ey⟩ := exists_objPoint_π₀_eq hX R hR k
    (((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op k)).app (op ⦋0⦌) p)
  have point : ∀ w : X.Obj,
      ((X.objPoint w).app (op k)).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) =
        (X.map (toZero ((consFunctor n).obj (⦋0⦌, k))).op).app (op ⦋0⦌) w := fun w =>
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (Category.id_comp _)).trans (SSet.yonedaEquiv_const _))
  obtain ⟨z, hz⟩ := exists_hoPullback_point
    ((lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op k))
    ((lift (X.objPoint x) (X.objPoint y)).app (op k))
    (a := p) (b := SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))
    (π₀_mk_prod_eq (A := (X.curry _⦋0⦌).obj (op k)) (B := (X.curry _⦋0⦌).obj (op k))
      (ex.symm.trans (congrArg SSet.π₀.mk (point x).symm))
      (ey.symm.trans (congrArg SSet.π₀.mk (point y).symm)))
  exact ⟨x, hx, y, hy, z, hz⟩

/-- The level `1` of the first direction as the part of the space with first index `⦋1⦌`. -/
def curryLevelOne (X : NUpleSimplicialSpace.{u} (n + 1)) :
    X.curry _⦋1⦌ ⟶ (Prod.sectR ⦋1⦌ _ ⋙ consFunctor n).op ⋙ X where
  app _ := 𝟙 _
  naturality _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm

/-- The indices of `j`-cells behind an entry `⦋1⦌` are those of `(j + 1)`-cells. -/
def levelOneIndexIso (j n : ℕ) (hj : 0 < j) :
    cellIndexFunctor j n ⋙ Prod.sectR ⦋1⦌ _ ⋙ consFunctor n ≅ cellIndexFunctor (j + 1) (n + 1) :=
  Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ (consIso n).symm) ≪≫
    cellIndexSuccIso j n hj

/-- The `j`-cells of the level `1` of the first direction as `(j + 1)`-cells. -/
def levelOneCellsMap {j : ℕ} (hj : 0 < j) (X : NUpleSimplicialSpace.{u} (n + 1)) :
    (X.curry _⦋1⦌).cells j ⟶ X.cells (j + 1) :=
  cellsMap j (curryLevelOne X) ≫ Functor.curry.map (Functor.whiskerLeft _
    (Functor.whiskerRight (NatTrans.op (levelOneIndexIso j n hj).inv) X))

/-- **One degree up.** Adjoints for the `j`-cells of the spaces of arrows between chosen objects
give adjoints for the `(j + 1)`-cells. -/
theorem admitsAdjointCells_succ_of_homSpace (hX : IsCompleteNFoldSegal X) (R : Set X.Obj)
    (hR : ∀ x, ∃ r ∈ R, IsEquivalentObj X r x) {j : ℕ} (hj : 0 < j)
    (h : ∀ x ∈ R, ∀ y ∈ R, AdmitsAdjointCells ((X.homSpace x y).cells j)) :
    AdmitsAdjointCells (X.cells (j + 1)) := by
  intro c
  let m := (levelOneIndexIso j n hj).app (⦋1⦌, ⦋0⦌)
  obtain ⟨x, hx, y, hy, z, hz⟩ := exists_homSpace_lift hX R hR
    ((cellIndexFunctor j n).obj (⦋1⦌, ⦋0⦌)) ((X.map m.hom.op).app (op ⦋0⦌) c)
  refine (((h x hx y hy z).map (cellsMap j (homSpaceArrow X x y))).map
    (levelOneCellsMap hj X)).congr (congrArg SSet.π₀.mk ?_)
  refine (congrArg ((X.map m.inv.op).app (op ⦋0⦌)) hz).trans ?_
  refine (map_app_map_app X m.hom m.inv c).trans ?_
  rw [m.inv_hom_id, op_id, CategoryTheory.Functor.map_id]
  rfl

end BraidedDualizability
