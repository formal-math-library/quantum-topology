import Canon.CobordismLurie.HomotopyBicategory.Proofs.FibreRows
import Canon.CobordismLurie.SimplexSpace

/-!
# Spaces of simplices over objects, inside the pinned space of the cells

The space of simplices over given objects is, in the first two directions, the part of the pinned
space of the cells with the marks of these objects, naturally in the labelled simplex.

## Main definitions and results

* `CobordismLurie.simplexToPinned X v`
* `CobordismLurie.simplexToPinned_map`, `markOf_simplexToPinned`, `exists_simplexToPinned_eq`,
  `bijective_mapπ₀_simplexToPinned`, `pinnedMarks_simplexToPinned`,
  `simplexToPinned_comp_pinnedι`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace HigherCat.Bridge

namespace CobordismLurie

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 2))

/-- The projections of a tuple are jointly bijective in each degree. -/
theorem bijective_tuplePr (A : NUpleSimplicialSpace.{u} (n + 1)) (N : ℕ)
    (k : (Fin (n + 1) → SimplexCategory)ᵒᵖ) (d : SimplexCategoryᵒᵖ) :
    Function.Bijective fun (w : ((tuplePow A N).obj k).obj d) (i : Fin (N + 1)) =>
      ((tuplePr A i).app k).app d w := by
  induction N with
  | zero =>
    exact ⟨fun _ _ h => congrFun h 0,
      fun f => ⟨f 0, funext fun i => congrArg f (Subsingleton.elim (α := Fin 1) 0 i)⟩⟩
  | succ N ih =>
    refine ⟨fun _ _ h => Prod.ext (congrFun h 0) (ih.1 (funext fun i => congrFun h i.succ)),
      fun f => ?_⟩
    obtain ⟨w, hw⟩ := ih.2 fun i => f i.succ
    exact ⟨(f 0, w), funext (Fin.cases rfl fun i => congrFun hw i)⟩

/-- The space of simplices over objects, in the fibre over their marks. -/
noncomputable def simplexToMarkFibre {N : ℕ} (v : Fin (N + 1) → X.Obj) :
    NUpleSimplicialSpace.zeroSlice (simplexSpace X v) ⟶
      markFibre (X.cells 1) (cellMark X ∘ v) :=
  rowToMarkFibre X (x := v) (proj := tuplePr _) (fun i => tupleLift_pr _ i)
    (fun i => tupleLift_pr _ i)

/-- The space of simplices over objects, in the pinned space of the cells. -/
noncomputable def simplexToPinned {N : ℕ} (v : Fin (N + 1) → X.Obj) :
    NUpleSimplicialSpace.zeroSlice (simplexSpace X v) ⟶ (pinned (X.cells 1)).obj (op ⦋N⦌) :=
  simplexToMarkFibre X v ≫ markFibreι (X.cells 1) (cellMark X ∘ v)

/-- The image of a point has the marks of the objects. -/
theorem pinnedMarks_simplexToPinned {N b : ℕ} (v : Fin (N + 1) → X.Obj)
    (w : ((NUpleSimplicialSpace.zeroSlice (simplexSpace X v)) _⦋b⦌) _⦋0⦌) :
    pinnedMarks (X.cells 1) (((simplexToPinned X v).app (op ⦋b⦌)).app (op ⦋0⦌) w) =
      cellMark X ∘ v :=
  pinnedMarks_markFibreι (Y := X.cells 1) (v := cellMark X ∘ v)
    (((simplexToMarkFibre X v).app (op ⦋b⦌)).app (op ⦋0⦌) w)

/-- Every point with the marks of the objects is an image. -/
theorem exists_simplexToPinned_eq {N b : ℕ} (v : Fin (N + 1) → X.Obj)
    (z : (((pinned (X.cells 1)) _⦋N⦌) _⦋b⦌) _⦋0⦌)
    (hz : pinnedMarks (X.cells 1) z = cellMark X ∘ v) :
    ∃ w, ((simplexToPinned X v).app (op ⦋b⦌)).app (op ⦋0⦌) w = z :=
  exists_rowToMarkFibre_eq X _ _ (bijective_tuplePr _ N) z hz

/-- The inclusion is bijective on classes of arrows. -/
theorem bijective_mapπ₀_simplexToPinned (hX : IsNFoldSegal X) {N : ℕ} (v : Fin (N + 1) → X.Obj)
    (s t : ((NUpleSimplicialSpace.zeroSlice (simplexSpace X v)) _⦋0⦌) _⦋0⦌) :
    Function.Bijective (SSet.mapπ₀ (mapSpace.map (simplexToPinned X v) s t)) :=
  bijective_mapπ₀_rowToMarkFibre X _ _ hX (bijective_tuplePr _ N) s t

/-- The underlying point of the cells of an image. -/
theorem simplexToPinned_comp_pinnedι {N : ℕ} (v : Fin (N + 1) → X.Obj) :
    simplexToPinned X v ≫ (pinnedι (X.cells 1)).app (op ⦋N⦌) =
      (firstRowFunctor n).map (hoPullbackFunctor.fst (vertexTuple X N) (objTuple X v)) ≫
        (cellsRowsIso X).inv.app (op ⦋N⦌) := by
  refine NatTrans.ext (funext fun b => ?_)
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (((simplexToMarkFibre X v).app b) ≫ ·) ?_).trans
    (hoPullback.map_fst _ _ _
      (congrArg (fun t => t.app b) (leg_comp_markTuple X (l := vertexTuple X N)
        (proj := tuplePr _) fun i => tupleLift_pr _ i))
      (congrArg (fun t => t.app b) ((point_comp_markTuple X (x := v)
        fun i => tupleLift_pr _ i).trans (Category.id_comp _).symm)))
  exact (hoPullback.map_fst _ _ _ ((Category.comp_id _).trans (Category.id_comp _).symm)
    (Category.comp_id _)).trans (Category.comp_id _)

/-- A map of labelled simplices is the simplicial operator between the pinned rows. -/
theorem simplexToPinned_naturality {N M : ℕ} (θ : ⦋M⦌ ⟶ ⦋N⦌) (v : Fin (N + 1) → X.Obj) :
    (firstRowFunctor n).map
        (simplexMap X (s := ⟨M, v ∘ θ.toOrderHom⟩) (t := ⟨N, v⟩) ⟨θ, fun _ => rfl⟩) ≫
        simplexToPinned X (v ∘ θ.toOrderHom) =
      simplexToPinned X v ≫ (pinned (X.cells 1)).map θ.op := by
  have e := rowToMarkFibre_naturality X (l := vertexTuple X N) (proj := tuplePr _) (x := v)
    (fun i => tupleLift_pr _ i) (fun i => tupleLift_pr _ i) θ
    (l' := vertexTuple X M) (proj' := tuplePr _) (fun i => tupleLift_pr _ i)
    (fun i => tupleLift_pr _ i) (tupleLift fun i => tuplePr (X.curry _⦋0⦌) (θ.toOrderHom i))
    (vertexTuple_comp X θ)
    (objTuple_comp X (s := ⟨M, v ∘ θ.toOrderHom⟩) (t := ⟨N, v⟩) ⟨θ, fun _ => rfl⟩)
    fun i => tupleLift_pr _ i
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ markFibreι (X.cells 1) _) e).trans ?_)
  refine (Category.assoc _ _ _).trans ?_
  exact (congrArg (simplexToMarkFibre X v ≫ ·) (markFibreMap_ι (X.cells 1) θ _)).trans
    (Category.assoc _ _ _).symm

/-- The maps into the pinned space are natural in the labelled simplex. -/
theorem simplexToPinned_map {s t : LabelledSimplex X.Obj} (f : s ⟶ t) :
    (firstRowFunctor n).map (simplexMap X f) ≫ simplexToPinned X s.vert =
      simplexToPinned X t.vert ≫ (pinned (X.cells 1)).map f.1.op := by
  obtain ⟨M, w⟩ := s
  obtain ⟨N, v⟩ := t
  obtain ⟨θ, hθ⟩ := f
  change (⦋M⦌ : SimplexCategory) ⟶ ⦋N⦌ at θ
  change ∀ i : Fin (M + 1), v (θ.toOrderHom i) = w i at hθ
  obtain rfl : v ∘ θ.toOrderHom = w := funext hθ
  exact simplexToPinned_naturality X θ v

/-- The mark of a vertex of an image is the object at that vertex. -/
theorem markOf_simplexToPinned {N : ℕ} (v : Fin (N + 1) → X.Obj)
    (w : ((NUpleSimplicialSpace.zeroSlice (simplexSpace X v)) _⦋0⦌) _⦋0⦌) (i : Fin (N + 1)) :
    markOf (pinnedMark (X.cells 1)) (levelMap (SimplexCategory.const ⦋0⦌ ⦋N⦌ i)
      (((simplexToPinned X v).app (op ⦋0⦌)).app (op ⦋0⦌) w)) = cellMark X (v i) :=
  (pinnedMarks_apply (X.cells 1) _ i).symm.trans (congrFun (pinnedMarks_simplexToPinned X v w) i)

end CobordismLurie
