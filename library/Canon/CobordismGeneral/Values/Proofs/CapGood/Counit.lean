import Canon.CobordismGeneral.Values.Proofs.CapGood.CounitTriple
import Canon.CobordismGeneral.Values.Proofs.CapGood.Plane
import Canon.CobordismGeneral.Values.Proofs.Exchange.Dictionary.Corners
import Canon.CobordismGeneral.Values.Proofs.Targets.Extrude

/-!
# The second short edge over a unit is a counit, in a diagram on three directions

Let a square of the plane of three directions carry a unit, and let it be the first short edge of
a triangle over an edge of the first direction whose square carries a unit.  Then the second short
edge, read in the plane, carries a counit.

## Main results

* `CobordismGeneral.Values.isCounitSquare_of_cap`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HomotopicalAlgebra CobordismLow
open SSet.modelCategoryQuillen MonoidalCategory CartesianMonoidalCategory
open CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink CobordismGeneral.Exchange
open scoped Bicategory

noncomputable section

namespace CobordismGeneral.Values

/-- The index of an object over an edge is that of an edge of the plane. -/
theorem planePointIndex :
    (fixIndex (.mk 1) 2).obj (Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 0 0)) =
      (Slices.appendLast 2).obj (Local.Index.mk 1 (DimensionTwo.DualPart.cellIndex 1 0)) :=
  Prod.ext rfl (congrArg op (funext fun i ↦ by fin_cases i <;> rfl))

variable {Z : Local.Diagram 3}

/-- The start of an edge over an edge is the first long side of its square of the plane. -/
theorem planeEdge_comp_start :
    Z.map (eqToHom planeEdgeIndex) ≫ (diagramCells (Slices.appendLast 2 ⋙ Z) _⦋1⦌).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op =
      vertexApp (diagramCells (fixIndex (.mk 1) 2 ⋙ Z)) (op ⦋1⦌) (op ⦋0⦌) (0 : Fin 2) ≫
        Z.map (eqToHom planePointIndex) := by
  refine (Z.map_comp _ _).symm.trans (Eq.trans (congrArg Z.map ?_) (Z.map_comp _ _))
  refine Prod.ext ?_ (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
  · simp
  · fin_cases i <;> simp <;> rfl

/-- An edge over an edge is determined by its square. -/
theorem planeEdge_injective : Function.Injective (planeEdge (Z := Z)) := fun e e' h ↦ by
  have hid : Z.map (eqToHom planeEdgeIndex) ≫ Z.map (eqToHom planeEdgeIndex.symm) = 𝟙 _ := by
    rw [← Functor.map_comp, eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id]
  have key : ∀ t, (Z.map (eqToHom planeEdgeIndex.symm)).app (op ⦋0⦌) (planeEdge t) = t :=
    fun t ↦ ConcreteCategory.congr_hom (NatTrans.congr_app hid (op ⦋0⦌)) t
  exact (key e).symm.trans ((congrArg _ h).trans (key e'))

variable {x y : Objects (diagramTriple Z)}

/-- The square of the image of an edge of a fibre is that of the edge without its paths. -/
theorem planeEdge_forgetEdge
    (u : levelPoint ((chainFibre (diagramTriple Z)).obj (edgeShape x y)) 1) :
    planeEdge (mapPoint (forgetEdge x y) u) =
      imageAt (planeIso Z).hom (mapPoint (chainForget (edgeShape x y)) u) := by
  rw [← planeIso_sliceIso_edge]
  refine congrArg (imageAt (planeIso Z).hom) ?_
  exact congrArg (fun t : (chainFibre (diagramTriple Z)).obj (edgeShape x y) ⟶ _ =>
      ((t.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) u)
    (show forgetEdge x y ≫ (sliceIso Z).inv = chainForget _ by
      rw [forgetEdge, Category.assoc, Iso.hom_inv_id, Category.comp_id])

/-- A path of edges over an edge with one start is a path of squares with one first side. -/
theorem planeEdge_path {c : levelPoint (diagramCells (fixIndex (.mk 1) 2 ⋙ Z)) 0}
    (R : (Δ[1] : SSet.{0}) ⟶ (diagramCells (fixIndex (.mk 1) 2 ⋙ Z) _⦋1⦌) _⦋0⦌)
    (hR : R ≫ vertexApp _ (op ⦋1⦌) (op ⦋0⦌) (0 : Fin 2) = SSet.const c) :
    (R ≫ Z.map (eqToHom planeEdgeIndex)) ≫ (diagramCells (Slices.appendLast 2 ⋙ Z) _⦋1⦌).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op =
      SSet.const ((Z.map (eqToHom planePointIndex)).app (op ⦋0⦌) c) :=
  (Category.assoc _ _ _).trans ((congrArg (R ≫ ·) planeEdge_comp_start).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hR).trans (SSet.const_comp _ _))))

variable {hZp : IsSymmetricMonoidalComplete (Functor.curry.obj (Slices.appendLast 2 ⋙ Z))}
  {hZs : IsSymmetricMonoidalComplete (Functor.curry.obj (fixIndex (.mk 1) 2 ⋙ Z))}
  (hF : Canon.IsInjectivelyFibrant Z) (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))

include hF hZ in
/-- **The right adjoint of a unit as an edge.** A square of the plane carrying a unit is the
square of an edge of the fibre over a loop, with a right adjoint edge whose square carries a
counit. -/
theorem exists_counit_planeEdge
    (hadj : ∀ (x y : Objects (diagramTriple Z))
      {a b : FibreBicat (isTripleSegal_diagramTriple hZ) (edgeShape x y)} (A : a ⟶ b),
      ∃ B : b ⟶ a, Nonempty (A ⊣ B))
    {U : ((diagramCells (Slices.appendLast 2 ⋙ Z) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    {z : levelPoint (diagramCells (Slices.appendLast 2 ⋙ Z)) 2}
    (hU : IsUnitSquare (edgeRows hZp) (edgeColumns hZp) U z) :
    ∃ (x : Objects (diagramTriple Z))
      (u e : levelPoint ((chainFibre (diagramTriple Z)).obj (edgeShape x x)) 1)
      (hes : startOf e = endOf u) (het : endOf e = startOf u),
      planeEdge (mapPoint (forgetEdge x x) u) = U ∧
        IsCounitSquare (edgeRows hZp) (edgeColumns hZp) (planeEdge (mapPoint (forgetEdge x x) e))
          z ∧
        Nonempty (valueArr ((isSegalFamily_chainFibre (isTripleSegal_diagramTriple hZ)).row _)
            ((isSegalFamily_chainFibre (isTripleSegal_diagramTriple hZ)).column _) u rfl rfl ⊣
          valueArr ((isSegalFamily_chainFibre (isTripleSegal_diagramTriple hZ)).row _)
            ((isSegalFamily_chainFibre (isTripleSegal_diagramTriple hZ)).column _) e hes het) := by
  have hW := isTripleSegal_diagramTriple hZ
  obtain ⟨_, _⟩ := fibration_squareColumns_diagramTriple hF
  obtain ⟨x, u, e, hes, het, hu, he, adj⟩ := exists_counit_edge hW
    (isCompleteSegalSpace_diagramTriple hZ) hadj
    (hU.map (planeIso Z).inv (isSegalSpace_plane_row hW) (isSegalSpace_plane_column hW))
  refine ⟨x, u, e, hes, het, ?_, ?_, adj⟩
  · rw [planeEdge_forgetEdge, hu]
    exact congrArg (fun t => imageAt t U) (planeIso Z).inv_hom_id
  · have h := he.map (planeIso Z).hom (edgeRows hZp) (edgeColumns hZp)
    rw [show mapPoint (planeIso Z).hom (mapPoint (planeIso Z).inv z) = z from
      congrArg (fun t => mapPoint t z) (planeIso Z).inv_hom_id] at h
    rwa [planeEdge_forgetEdge]

/-- Forgetting the paths keeps adjunctions between edges of a fibre. -/
theorem nonempty_adjunction_forgetEdge (u e : levelPoint ((chainFibre (diagramTriple Z)).obj
      (edgeShape x y)) 1) (hes : startOf e = endOf u) (het : endOf e = startOf u)
    (adj : valueArr ((isSegalFamily_chainFibre (isTripleSegal_diagramTriple hZ)).row _)
        ((isSegalFamily_chainFibre (isTripleSegal_diagramTriple hZ)).column _) u rfl rfl ⊣
      valueArr ((isSegalFamily_chainFibre (isTripleSegal_diagramTriple hZ)).row _)
        ((isSegalFamily_chainFibre (isTripleSegal_diagramTriple hZ)).column _) e hes het)
    {d d' : levelPoint (diagramCells (fixIndex (.mk 1) 2 ⋙ Z)) 1}
    (hd : mapPoint (forgetEdge x y) u = d) (hd' : mapPoint (forgetEdge x y) e = d') :
    ∃ (hs : startOf d = mapPoint (forgetEdge x y) (startOf u))
      (ht : endOf d = mapPoint (forgetEdge x y) (endOf u))
      (hs' : startOf d' = mapPoint (forgetEdge x y) (endOf u))
      (ht' : endOf d' = mapPoint (forgetEdge x y) (startOf u)),
      Nonempty (valueArr (edgeRows hZs) (edgeColumns hZs) d hs ht ⊣
        valueArr (edgeRows hZs) (edgeColumns hZs) d' hs' ht') := by
  subst hd hd'
  let hW := isTripleSegal_diagramTriple hZ
  let F := pinnedMarkMap (forgetEdge x y) ((isSegalFamily_chainFibre hW).row _)
    ((isSegalFamily_chainFibre hW).column _) (edgeRows hZs) (edgeColumns hZs)
  have hd : ∀ (n : ℕ) (θ : ⦋0⦌ ⟶ ⦋n⦌) (d : levelPoint ((chainFibre (diagramTriple Z)).obj
      (edgeShape x y)) n), levelMap θ (mapPoint (forgetEdge x y) d) =
        mapPoint (forgetEdge x y) (levelMap θ d) := fun _ θ d => levelMap_mapPoint _ θ d
  refine ⟨hd _ _ u, hd _ _ u, (hd _ _ e).trans (congrArg _ hes),
    (hd _ _ e).trans (congrArg _ het), ⟨?_⟩⟩
  refine ((F.pseudofunctor.mapAdjunction adj).ofIsoLeft (eqToIso ?_)).ofIsoRight (eqToIso ?_)
  · exact MarkedArr.ext' (mapPoint_pinnedMap_pinAt (forgetEdge x y) u)
  · exact MarkedArr.ext' (mapPoint_pinnedMap_pinAt (forgetEdge x y) e)

/-- The ends of the column of edges are the ends of the edges. -/
theorem fibration_arrowEndsMap_zeroColumn {H : SimplicialObject (SimplicialObject SSet.{0})}
    (h : Fibration (squareColumns H (op ⦋0⦌))) : Fibration (Algebras.arrowEndsMap (zeroColumn H)) :=
  h

include hF in
/-- The start of an edge over an edge is a fibration. -/
theorem fibration_vertexApp_fixIndex :
    Fibration (vertexApp (diagramCells (fixIndex (.mk 1) 2 ⋙ Z)) (op ⦋1⦌) (op ⦋0⦌)
      (0 : Fin 2)) := by
  let Y₁ := diagramCells (fixIndex (.mk 1) 2 ⋙ Z)
  have hFs := isInjectivelyFibrant_fixIndex hF (.mk 1)
  have := fibration_squareColumns_objects hFs
  have : SSet.KanComplex ((Y₁ _⦋0⦌) _⦋0⦌) :=
    hFs.kanComplex_obj (Local.Index.mk 1 (cellIndex 0 0))
  have := fibration_fst ((Y₁ _⦋0⦌) _⦋0⦌) ((Y₁ _⦋0⦌) _⦋0⦌)
  rw [← lift_fst (vertexApp Y₁ (op ⦋1⦌) (op ⦋0⦌) (0 : Fin 2))
    (vertexApp Y₁ (op ⦋1⦌) (op ⦋0⦌) (1 : Fin 2))]
  infer_instance

include hF hZ in
/-- **The second short edge over a unit is a counit.** -/
theorem isCounitSquare_of_cap
    (hadj : ∀ (x y : Objects (diagramTriple Z))
      {a b : FibreBicat (isTripleSegal_diagramTriple hZ) (edgeShape x y)} (A : a ⟶ b),
      ∃ B : b ⟶ a, Nonempty (A ⊣ B))
    {U : ((diagramCells (Slices.appendLast 2 ⋙ Z) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    {z : levelPoint (diagramCells (Slices.appendLast 2 ⋙ Z)) 2}
    {Ub : ((diagramCells (fixIndex (.mk 1) 2 ⋙ Z) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    {zb : levelPoint (diagramCells (fixIndex (.mk 1) 2 ⋙ Z)) 2}
    (hU : IsUnitSquare (edgeRows hZp) (edgeColumns hZp) U z)
    (hb : IsUnitSquare (edgeRows hZs) (edgeColumns hZs) Ub zb)
    (h01 : planeEdge (edgeOf _ zb 0 1) = U) :
    IsCounitSquare (edgeRows hZp) (edgeColumns hZp) (planeEdge (edgeOf _ zb 1 2)) z := by
  have hW := isTripleSegal_diagramTriple hZ
  obtain ⟨_, _⟩ := fibration_squareColumns_diagramTriple hF
  have hz : IsCompleteSegalSpace (zeroColumn ((diagramTriple Z) _⦋1⦌)) :=
    IsCompleteSegalSpace.of_iso (Functor.isoWhiskerRight (sliceIso Z).symm _)
      (isCompleteSegalSpace_zeroColumn_diagramCells hZs)
  have h := (isCounitSquare_edgeOf_one_two hW (isCompleteSegalSpace_diagramTriple hZ) hz hadj
    (hU.map (planeIso Z).inv (isSegalSpace_plane_row hW) (isSegalSpace_plane_column hW))
    (hb.map (sliceIso Z).inv (hW.row (op ⦋1⦌)) (hW.column (op ⦋1⦌))) (by
      rw [← IsPinned.mapPoint_edgeOf, ← h01, ← planeIso_sliceIso_edge]
      exact (congrArg (fun t => imageAt t _) (planeIso Z).hom_inv_id).symm)).map (planeIso Z).hom
        (edgeRows hZp) (edgeColumns hZp)
  rw [show mapPoint (planeIso Z).hom (mapPoint (planeIso Z).inv z) = z from
    congrArg (fun t => mapPoint t z) (planeIso Z).inv_hom_id, ← IsPinned.mapPoint_edgeOf] at h
  rwa [← planeIso_sliceIso_edge]

end CobordismGeneral.Values

end
