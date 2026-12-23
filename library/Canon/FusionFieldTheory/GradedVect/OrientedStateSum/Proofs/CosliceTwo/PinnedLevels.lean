import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.FirstRow
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.LevelsCartesian

/-!
# Cells of the pinned levels with constant paths

Where the comparison of the strict grids with all grids is an isomorphism, a simplex of the
undercategories has a preimage with constant path in the levels with the base pinned, and a
simplex whose vertices are exactly degenerate has one in the levels with the objects pinned.  Both
move with the operators, and at the grid without steps they are the sections of the first row.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.isoSection`: the section of a homotopy fibre product of diagrams.
* `FusionFieldTheory.CosliceTwo.objectLift`: the cell with given vertices.
* `FusionFieldTheory.CosliceTwo.isIso_strictBase_app`: the pin of the base over vertical grids.
* `FusionFieldTheory.CosliceTwo.pinBase_eq_isoSection`, `comp_pinObjects_eq_objectLift`.
-/

open CategoryTheory Simplicial Opposite HigherCat
open FusionFieldTheory.Codiagonal (colCollapse pairIndex)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

section Section

variable {D : Type*} [Category D] {A B C : D ⥤ SSet.{0}} (a : A ⟶ C) (b : B ⟶ C)

/-- The section of a homotopy fibre product of diagrams where the second leg is invertible. -/
def isoSection (x : D) [IsIso (b.app x)] : A.obj x ⟶ (hoPullbackFunctor a b).obj x :=
  hoPullback.lift (a := 𝟙 _) (b := a.app x ≫ inv (b.app x))
    (f := a.app x) (g := b.app x)
    (by rw [Category.id_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id])

/-- The section moves with the maps of the index. -/
theorem isoSection_map {x y : D} (v : x ⟶ y) [IsIso (b.app x)] [IsIso (b.app y)] :
    isoSection a b x ≫ (hoPullbackFunctor a b).map v = A.map v ≫ isoSection a b y := by
  refine (hoPullback.lift_map _ (A.map v) (B.map v) (C.map v) (a.naturality v).symm
    (b.naturality v).symm).trans ((hoPullback.lift_congr _ ?_ ?_).trans
      (hoPullback.comp_lift _ _).symm)
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  · refine (cancel_mono (b.app y)).1 ?_
    rw [Category.assoc, Category.assoc, b.naturality, IsIso.inv_hom_id_assoc, Category.assoc,
      Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    exact (a.naturality v).symm

end Section

section Objects

variable {K : SSet.{0}} (S : SimplicialObject (NUpleSimplicialSpace.{0} 2))
  {a : SimplexCategoryᵒᵖ} {q q' : (Fin 2 → SimplexCategory)ᵒᵖ}

/-- The vertices of a simplex which are exactly degenerate agree with the pins. -/
theorem objectLift_spec (x : K ⟶ (S.obj a).obj q)
    (o : Fin (a.unop.len + 1) → (K ⟶ (S.obj (op ⦋0⦌)).obj (op (zeroIndex 2))))
    (h : ∀ v, x ≫ (S.map (SimplexCategory.const ⦋0⦌ a.unop v).op).app q =
      o v ≫ (S.obj (op ⦋0⦌)).map (toZero q.unop).op) :
    x ≫ (((vertexMaps 2).app S).app a).app q =
      vertexPower.lift a o ≫
        (vertexPower.obj a).map ((S.obj (op ⦋0⦌)).map (toZero q.unop).op) :=
  vertexPower.hom_ext fun v ↦ h v

/-- **The cell of the levels with given vertices**, by constant paths. -/
def objectLift (x : K ⟶ (S.obj a).obj q)
    (o : Fin (a.unop.len + 1) → (K ⟶ (S.obj (op ⦋0⦌)).obj (op (zeroIndex 2))))
    (h : ∀ v, x ≫ (S.map (SimplexCategory.const ⦋0⦌ a.unop v).op).app q =
      o v ≫ (S.obj (op ⦋0⦌)).map (toZero q.unop).op) :
    K ⟶ (((restrictObjects 2).obj S).obj a).obj q :=
  hoPullback.lift (objectLift_spec S x o h)

/-- The vertices move with the maps of the grid. -/
theorem objectLift_vertices_map {x : K ⟶ (S.obj a).obj q}
    {o : Fin (a.unop.len + 1) → (K ⟶ (S.obj (op ⦋0⦌)).obj (op (zeroIndex 2)))}
    (h : ∀ v, x ≫ (S.map (SimplexCategory.const ⦋0⦌ a.unop v).op).app q =
      o v ≫ (S.obj (op ⦋0⦌)).map (toZero q.unop).op) (u : q ⟶ q') (v : Fin (a.unop.len + 1)) :
    (x ≫ (S.obj a).map u) ≫ (S.map (SimplexCategory.const ⦋0⦌ a.unop v).op).app q' =
      o v ≫ (S.obj (op ⦋0⦌)).map (toZero q'.unop).op := by
  refine (Category.assoc _ _ _).trans ((congrArg (x ≫ ·)
    ((S.map (SimplexCategory.const ⦋0⦌ a.unop v).op).naturality u)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (h v)).trans
        ((Category.assoc _ _ _).trans (congrArg (o v ≫ ·) ?_)))))
  refine ((S.obj (op ⦋0⦌)).map_comp _ _).symm.trans (congrArg (S.obj (op ⦋0⦌)).map ?_)
  exact Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _)

/-- The cell with given vertices moves with the maps of the grid. -/
theorem objectLift_map {x : K ⟶ (S.obj a).obj q}
    {o : Fin (a.unop.len + 1) → (K ⟶ (S.obj (op ⦋0⦌)).obj (op (zeroIndex 2)))}
    (h : ∀ v, x ≫ (S.map (SimplexCategory.const ⦋0⦌ a.unop v).op).app q =
      o v ≫ (S.obj (op ⦋0⦌)).map (toZero q.unop).op) (u : q ⟶ q') :
    objectLift S x o h ≫ (((restrictObjects 2).obj S).obj a).map u =
      objectLift S (x ≫ (S.obj a).map u) o (objectLift_vertices_map S h u) := by
  let H := hoPullbackFunctor (((vertexMaps 2).app S).app a)
    (Functor.whiskerRight ((zeroDegeneracies 2).app (S.obj (op ⦋0⦌))) (vertexPower.obj a))
  have e : (((restrictObjects 2).obj S).obj a).map u = H.map u :=
    (Category.comp_id _).symm.trans (((restrictObjectsLevelIso S a).hom.naturality u).trans
      (Category.id_comp _))
  refine (congrArg (objectLift S x o h ≫ ·) e).trans ((hoPullback.lift_map (objectLift_spec S x o h)
    ((S.obj a).map u) ((vertexPower.obj a).map (𝟙 _))
    ((vertexPower.obj a).map ((S.obj (op ⦋0⦌)).map u))
    ((((vertexMaps 2).app S).app a).naturality u).symm
    ((Functor.whiskerRight ((zeroDegeneracies 2).app (S.obj (op ⦋0⦌)))
      (vertexPower.obj a)).naturality u).symm).trans (hoPullback.lift_congr _ rfl ?_))
  exact (congrArg (_ ≫ ·) ((vertexPower.obj a).map_id _)).trans (Category.comp_id _)

/-- At the grid without steps the cell with given vertices is the section of the objects. -/
theorem comp_pinObjects_eq_objectLift (x : K ⟶ (S.obj a).obj (op (zeroIndex 2)))
    (o : Fin (a.unop.len + 1) → (K ⟶ (S.obj (op ⦋0⦌)).obj (op (zeroIndex 2))))
    (h : ∀ v, x ≫ (S.map (SimplexCategory.const ⦋0⦌ a.unop v).op).app (op (zeroIndex 2)) =
      o v ≫ (S.obj (op ⦋0⦌)).map (toZero (zeroIndex 2)).op) :
    x ≫ (pinObjects.app S).app a = objectLift S x o h := by
  have := isIso_zeroPins
  refine (hoPullback.comp_lift
    (congrArg (fun t ↦ t.app (S, a)) zeroVertices_spec) x).trans
      (hoPullback.lift_congr _ (Category.comp_id x) ?_)
  refine (cancel_mono (zeroPins.app (S, a))).1 ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (x ≫ ·) (NatTrans.congr_app zeroVertices_spec (S, a)).symm).trans ?_
  exact (congrArg (x ≫ ·) (Category.id_comp _)).trans (objectLift_spec S x o h)

end Objects

variable (Z : Canon.GammaSpace.{0} 3)

/-- The collapse of a vertical grid is invertible. -/
theorem isIso_colCollapse_vertical (b : SimplexCategory) :
    IsIso (colCollapse.app (pairIndex ⦋0⦌ b)) :=
  (isIso_pi_iff _).2 fun i ↦ by
    fin_cases i
    · exact ⟨SimplexCategory.const _ _ 0, SimplexCategory.isTerminalZero.hom_ext _ _,
        SimplexCategory.isTerminalZero.hom_ext _ _⟩
    · exact inferInstanceAs (IsIso (𝟙 b))

/-- The pin of the base is invertible where the collapse is. -/
theorem isIso_strictBase_app (r : SegalGamma × SimplexCategoryᵒᵖ) (q : Fin 2 → SimplexCategory)
    [IsIso (colCollapse.app q)] :
    IsIso (((byLength ⋙ asCells).map (strictBase Z)).app (r, op q)) := by
  change IsIso ((((gridBase Z).map (colCollapse.app q).op).app r.1).app
    (op (Codiagonal.lineFunctor.obj r.2.unop)))
  infer_instance

/-- The section of the base at the grid without steps is the section at an invertible pin. -/
theorem pinBase_eq_isoSection (r : SegalGamma) (n : SimplexCategoryᵒᵖ)
    [IsIso (((byLength ⋙ asCells).map (strictBase Z)).app ((r, n), op (zeroIndex 2)))] :
    ((pinBase Z).app r).app n =
      isoSection ((byLength ⋙ asCells).map (gridProj Z))
        ((byLength ⋙ asCells).map (strictBase Z)) ((r, n), op (zeroIndex 2)) := by
  have := isIso_strictBase_zeroCells Z
  refine hoPullback.lift_congr (congrArg (fun t ↦ t.app (r, n)) (zeroBase_spec Z)) rfl ?_
  refine (cancel_mono (((byLength ⋙ asCells).map (strictBase Z)).app
    ((r, n), op (zeroIndex 2)))).1 ?_
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  exact (NatTrans.congr_app (zeroBase_spec Z) (r, n)).symm.trans (Category.id_comp _)

end FusionFieldTheory.CosliceTwo
