import Canon.HigherFusion.Ribbon.Proofs.LoopAction
import Canon.HigherFusion.Ribbon.Proofs.TurnCandidate
import Canon.HigherFusion.Ribbon.Proofs.TurnPathChanges
import Canon.HigherFusion.Ribbon.Proofs.TurnPathPushed

/-!
# The candidates for the lift of the turn are natural

The path of the turn at an element of a cell with one gap is the path through each of its vertices,
so it commutes with operators that are the identity on the indices of the first two directions.
The candidates do so as well, and commute with morphisms of sections, with restrictions along
framed pictures and with changes of values along functors that respect the twists.

## Main results

* `HigherFusion.GapTurning.elementPath_comp_vertexLift`: the path through a vertex.
* `HigherFusion.turnCandidate_map`: naturality in operators.
* `HigherFusion.turnCandidate_naturality`, `HigherFusion.turnCandidate_precomp`,
  `HigherFusion.turnCandidate_postcomp`: naturality in morphisms, restrictions and values.
-/

universe v u

open CategoryTheory MonoidalCategory Opposite HigherBord

noncomputable section

namespace HigherFusion

namespace GapTurning

open PseudoSection

variable {P : BoxCellᵒᵖ ⥤ Type} (T : GapTurning P)
  {M : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Cat.{v, u}} (φ : PseudoSection P (indexed M))
  {c c' : BoxCell}

/-- The value at a vertex is that at the first moved along the parameters. -/
theorem vertexLift_conjugate_edge (h : P.obj (op c)) (k : Fin (c.cell.dim + 1)) :
    Conjugate (φ.vertexLift h k).hom
      ((φ.vertexLift h 0).hom ≫ eqToHom (congrArg φ.read.obj (ParamElement.full_vertex h 0)).symm ≫
        (φ.edge (ParamElement.full h) 0 k).hom) := by
  refine Conjugate.of_eq (φ.fullLift_comp_vertex h k).symm |>.trans ?_
  refine (Conjugate.comp_eqToHom _ _).trans ?_
  have hE : φ.fullLift h ≫ φ.read.map ((ParamElement.full h).vertexHom k) =
      (φ.fullLift h ≫ φ.read.map ((ParamElement.full h).vertexHom 0)) ≫
        (φ.edge (ParamElement.full h) 0 k).hom := by
    simp [PseudoSection.edge]
  exact (Conjugate.of_eq hE).trans
    (((Conjugate.of_eq (φ.fullLift_comp_vertex h 0).symm).trans
      (Conjugate.comp_eqToHom _ _)).symm.comp
      (Conjugate.eqToHom_comp _ _).symm)

/-- The path at an element, then the lift to the first vertex. -/
theorem elementPath_comp_vertexLift_zero (hc : HasOneGap c) (y : P.obj (op c)) :
    Conjugate ((T.elementPath φ hc y).hom ≫ (φ.vertexLift (T.shift.app (op c) y) 0).hom)
      ((φ.vertexLift y 0).hom ≫ (T.path φ hc 0 (vertexOf y 0)).hom) := by
  refine (Conjugate.of_eq ?_).trans (Conjugate.comp_eqToHom _
    (congrArg (φ.paramVal (OrderHom.const (Fin 1) 0)) (NatTrans.naturality_apply T.shift
      (restrictOperator c.cell (OrderHom.const (Fin 1) 0)).op y)))
  simp [GapTurning.elementPath]

/-- **The path at an element is the path at each of its vertices.** -/
theorem elementPath_comp_vertexLift (hc : HasOneGap c) (y : P.obj (op c))
    (k : Fin (c.cell.dim + 1)) :
    Conjugate ((T.elementPath φ hc y).hom ≫ (φ.vertexLift (T.shift.app (op c) y) k).hom)
      ((φ.vertexLift y k).hom ≫ (T.path φ hc k (vertexOf y k)).hom) := by
  have hv : ∀ i, (T.path φ hc ((ParamElement.full y).param i)
      ((ParamElement.full y).vertex i).element).hom =
        (T.path φ hc i ((ParamElement.full y).vertex i).element).hom := fun _ => rfl
  have hp : ∀ i, Conjugate (T.path φ hc i ((ParamElement.full y).vertex i).element).hom
      (T.path φ hc i (vertexOf y i)).hom := fun i =>
    T.path_congr φ hc rfl (congr_arg_heq ParamElement.element (ParamElement.full_vertex y i))
  have hf : (ParamElement.full y).mapAlong T.shift = ParamElement.full (T.shift.app (op c) y) :=
    congrArg (fun q => (⟨c.cell.dim, OrderHom.id, q⟩ : ParamElement c P))
      (NatTrans.naturality_apply T.shift _ y)
  have hsq := T.edge_comp_path φ hc (ParamElement.full y) 0 k
  rw [hv, hv] at hsq
  have hq : ((ParamElement.full y).mapAlong T.shift).vertex (0 : Fin (c.cell.dim + 1)) =
      ⟨0, OrderHom.const (Fin 1) 0, vertexOf (T.shift.app (op c) y) 0⟩ :=
    (congrArg (fun q => (⟨c.cell.dim, OrderHom.id, q⟩ : ParamElement c P).vertex
      (0 : Fin (c.cell.dim + 1))) (NatTrans.naturality_apply T.shift _ y)).trans
        (ParamElement.full_vertex (T.shift.app (op c) y) 0)
  have hS : Conjugate (φ.vertexLift (T.shift.app (op c) y) k).hom
      ((φ.vertexLift (T.shift.app (op c) y) 0).hom ≫
        eqToHom (congrArg φ.read.obj hq).symm ≫
          (φ.edge ((ParamElement.full y).mapAlong T.shift) 0 k).hom) := by
    refine (vertexLift_conjugate_edge φ _ k).trans ((Conjugate.refl _).comp ?_)
    exact ((Conjugate.eqToHom_comp _ _).trans
      (φ.edge_conjugate_congr hf.symm rfl rfl)).trans (Conjugate.eqToHom_comp _ _).symm
  exact conjugate_transfer (T.elementPath_comp_vertexLift_zero φ hc y) (Conjugate.refl _)
    _ (vertexLift_conjugate_edge φ y k) _ hS (hp 0).symm (hp k).symm _ _ hsq

/-- **The paths at elements are natural in operators that are the identity on the indices of the
first two directions.** -/
theorem elementPath_map (u : c' ⟶ c) (hc : HasOneGap c) (hc' : HasOneGap c')
    (hidx : ∀ i : Fin 3, i ≠ 2 → ∀ j, (u.1.2 i j : ℕ) = j) (y : P.obj (op c)) :
    Conjugate (((indexed M).map u.op).toFunctor.map (T.elementPath φ hc y).hom ≫
        (φ.lift u (T.shift.app (op c) y)).hom)
      ((φ.lift u y).hom ≫ (T.elementPath φ hc' (P.map u.op y)).hom) := by
  let F := ((indexed M).map u.op).toFunctor
  have hs := (NatTrans.naturality_apply T.shift u.op y).symm
  refine Conjugate.cancel_right (φ.vertexLift (P.map u.op (T.shift.app (op c) y)) 0)
    (φ.vertexLift (T.shift.app (op c') (P.map u.op y)) 0)
    (Conjugate.of_eq_congr (fun w => (φ.vertexLift w 0).hom) hs) ?_
  have hm : ∀ h : P.obj (op c), Conjugate
      ((φ.lift u h).hom ≫ (φ.vertexLift (P.map u.op h) 0).hom)
      (F.map (φ.vertexLift h (u.1.1 0)).hom ≫
        (φ.liftTo u (OrderHom.const (Fin 1) 0) (vertexOf h (u.1.1 0))).hom) := fun h => by
    refine Conjugate.trans ?_ (Conjugate.of_eq (vertexLift_map_eq φ u h 0).symm)
    exact (Conjugate.refl _).comp (Conjugate.comp_eqToHom _ _).symm
  have hS : Conjugate
      (φ.liftTo u (OrderHom.const (Fin 1) 0) (vertexOf (T.shift.app (op c) y) (u.1.1 0))).hom
      (φ.liftTo u (OrderHom.const (Fin 1) 0) (T.shift.app _ (vertexOf y (u.1.1 0)))).hom :=
    liftTo_conjugate φ u _ (NatTrans.naturality_apply T.shift _ y).symm
  refine (Conjugate.of_eq (Category.assoc _ _ _)).trans
    (((Conjugate.refl _).comp (hm (T.shift.app (op c) y))).trans ?_)
  refine (Conjugate.of_eq (Category.assoc _ _ _).symm).trans ?_
  refine ((((Conjugate.of_eq (F.map_comp _ _).symm).trans
    (Conjugate.map F (T.elementPath_comp_vertexLift φ hc y (u.1.1 0)))).trans
      (Conjugate.of_eq (F.map_comp _ _))).comp hS).trans ?_
  refine (Conjugate.of_eq (Category.assoc _ _ _)).trans
    (((Conjugate.refl _).comp (T.pathsNatural u (0 : Fin (c'.cell.dim + 1)) φ hc hc' hidx
      (vertexOf y (u.1.1 0)))).trans ?_)
  refine (Conjugate.of_eq (Category.assoc _ _ _).symm).trans ?_
  refine (((hm y).symm).comp (T.path_congr φ hc' rfl (heq_of_eq (vertexOf_map u y 0)))).trans ?_
  refine (Conjugate.of_eq (Category.assoc _ _ _)).trans
    (((Conjugate.refl _).comp (T.elementPath_comp_vertexLift_zero φ hc' (P.map u.op y)).symm).trans
      (Conjugate.of_eq (Category.assoc _ _ _).symm))

/-- A morphism commutes with the lifts to the vertices. -/
theorem valApp_comp_vertexLift {φ ψ : PseudoSection P (indexed M)} (f : φ ⟶ ψ) (h : P.obj (op c))
    (k : Fin (c.cell.dim + 1)) :
    (φ.vertexLift h k).hom ≫ Hom.valApp f (vertexOf h k) =
      Hom.valApp f h ≫ (ψ.vertexLift h k).hom :=
  natural_through (M.map_id _) (paramMap_obj (φ.val h)).symm (paramMap_obj (ψ.val h)).symm
    (φ.iso (restrictOperator c.cell (OrderHom.const (Fin 1) k)).op h).hom
    (ψ.iso (restrictOperator c.cell (OrderHom.const (Fin 1) k)).op h).hom _ _
    (f.naturality (restrictOperator c.cell (OrderHom.const (Fin 1) k)).op h)

/-- **The paths at elements are natural in morphisms.** -/
theorem elementPath_naturality {φ ψ : PseudoSection P (indexed M)} (f : φ ⟶ ψ) (hc : HasOneGap c)
    (y : P.obj (op c)) :
    (T.elementPath φ hc y).hom ≫ Hom.valApp f (T.shift.app (op c) y) =
      Hom.valApp f y ≫ (T.elementPath ψ hc y).hom := by
  refine (cancel_mono (ψ.vertexLift (T.shift.app (op c) y) 0).hom).1 (Conjugate.eq ?_)
  let e := congrArg (φ.paramVal (OrderHom.const (Fin 1) 0)) (NatTrans.naturality_apply T.shift
    (restrictOperator c.cell (OrderHom.const (Fin 1) 0)).op y)
  refine (Conjugate.of_eq ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (valApp_comp_vertexLift f _ 0).symm).trans
      (Category.assoc _ _ _).symm))).trans ?_
  refine ((T.elementPath_comp_vertexLift_zero φ hc y).comp
    (app_congr_conjugate f (NatTrans.naturality_apply T.shift
      (restrictOperator c.cell (OrderHom.const (Fin 1) 0)).op y).symm)).trans ?_
  refine (Conjugate.of_eq ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (T.path_naturality φ f hc 0 (vertexOf y 0))).trans
      (((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (valApp_comp_vertexLift f y 0))).trans (Category.assoc _ _ _))))).trans ?_
  exact ((Conjugate.refl _).comp (T.elementPath_comp_vertexLift_zero ψ hc y).symm).trans
    (Conjugate.of_eq (Category.assoc _ _ _).symm)
where
  /-- Components at equal pictures are conjugate. -/
  app_congr_conjugate {φ ψ : PseudoSection P (indexed M)} (f : φ ⟶ ψ) {e : BoxCell}
      {x x' : P.obj (op e)} (h : x = x') : Conjugate (Hom.valApp f x) (Hom.valApp f x') := by
    subst h
    exact Conjugate.refl _

variable {Q : BoxCellᵒᵖ ⥤ Type}

/-- A map of diagrams of sets that carries one system of turns to the other. -/
theorem path_precomp (S : GapTurning Q) (α : Q ⟶ P)
    (hα : ∀ {J K : BoxCell} (w : J ⟶ K) (hw : KeepsGap w) (τ : Fin (J.cell.dim + 1) →o Fin 2)
      (x : Q.obj (op K)), α.app _ (S.turned w hw τ x) = T.turned w hw τ (α.app _ x))
    (hc : HasOneGap c) (i : Fin (c.cell.dim + 1))
    (x : Q.obj (op (c.param (OrderHom.const (Fin 1) i)))) :
    Conjugate (S.path ((precomp α).obj φ) hc i x).hom (T.path φ hc i (α.app _ x)).hom := by
  refine ((S.path_conjugate_edge _ hc i x).trans ((φ.edge_precomp α _ _ _).trans
    (φ.edge_conjugate_congr ?_ rfl rfl))).trans (T.path_conjugate_edge φ hc i (α.app _ x)).symm
  exact congrArg (fun q => (⟨1, _, q⟩ : ParamElement c P)) (hα _ _ _ _)

/-- **The paths at elements of a restriction are those at the images.** -/
theorem elementPath_precomp (S : GapTurning Q) (α : Q ⟶ P)
    (hs : ∀ (d : BoxCellᵒᵖ) (x : Q.obj d), α.app d (S.shift.app d x) = T.shift.app d (α.app d x))
    (hα : ∀ {J K : BoxCell} (w : J ⟶ K) (hw : KeepsGap w) (τ : Fin (J.cell.dim + 1) →o Fin 2)
      (x : Q.obj (op K)), α.app _ (S.turned w hw τ x) = T.turned w hw τ (α.app _ x))
    (hc : HasOneGap c) (y : Q.obj (op c)) :
    Conjugate (S.elementPath ((precomp α).obj φ) hc y).hom
      (T.elementPath φ hc (α.app (op c) y)).hom := by
  refine Conjugate.cancel_right (((precomp α).obj φ).vertexLift (S.shift.app (op c) y) 0)
    (φ.vertexLift (T.shift.app (op c) (α.app (op c) y)) 0)
    ((vertexLift_precomp_conjugate α φ _ 0).trans
      (Conjugate.of_eq_congr (fun w => (φ.vertexLift w 0).hom) (hs (op c) y))) ?_
  refine (S.elementPath_comp_vertexLift_zero _ hc y).trans ?_
  refine ((vertexLift_precomp_conjugate α φ y 0).comp
    ((T.path_precomp φ S α hα hc 0 (vertexOf y 0)).trans
      (T.path_congr φ hc rfl (heq_of_eq (app_vertexOf α y 0))))).trans ?_
  exact (T.elementPath_comp_vertexLift_zero φ hc (α.app (op c) y)).symm

variable {M' : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Cat.{v, u}} (η : M ⟶ M')

/-- The lifts to the vertices of a pushed section are the images. -/
theorem vertexLift_postcomp (h : P.obj (op c)) (k : Fin (c.cell.dim + 1)) :
    Conjugate (((postcomp (Functor.whiskerLeft BoxCell.toIndex.op η)).obj φ).vertexLift h k).hom
      ((η.app (op (BoxCell.toIndex.obj c))).toFunctor.map (φ.vertexLift h k).hom) := by
  let F := (η.app (op (BoxCell.toIndex.obj c))).toFunctor
  refine (Conjugate.eqToHom_comp (paramMap_obj (F.obj (φ.val h))).symm _).trans
    ((Conjugate.eqToHom_comp (map_obj_app_obj (Functor.whiskerLeft BoxCell.toIndex.op η)
      (restrictOperator c.cell (OrderHom.const (Fin 1) k)).op (φ.val h)) _).trans ?_)
  refine Conjugate.trans ?_ (Conjugate.of_eq (F.map_comp _ _).symm)
  exact ((Conjugate.of_eq (congrArg (· ≫ _)
    (eqToHom_map F (paramMap_obj (φ.val h)).symm))).trans
    (Conjugate.eqToHom_comp _ _)).symm

/-- **The paths at elements commute with maps of the diagrams of values.** -/
theorem elementPath_postcomp (hc : HasOneGap c) (y : P.obj (op c)) :
    Conjugate
      (T.elementPath ((postcomp (Functor.whiskerLeft BoxCell.toIndex.op η)).obj φ) hc y).hom
      ((η.app (op (BoxCell.toIndex.obj c))).toFunctor.map (T.elementPath φ hc y).hom) := by
  let F := (η.app (op (BoxCell.toIndex.obj c))).toFunctor
  refine Conjugate.cancel_right
    (((postcomp (Functor.whiskerLeft BoxCell.toIndex.op η)).obj φ).vertexLift
      (T.shift.app (op c) y) 0)
    (F.mapIso (φ.vertexLift (T.shift.app (op c) y) 0)) (vertexLift_postcomp φ η _ 0) ?_
  refine (T.elementPath_comp_vertexLift_zero _ hc y).trans ?_
  refine ((vertexLift_postcomp φ η y 0).comp (T.path_postcomp η φ hc 0 (vertexOf y 0))).trans ?_
  exact ((Conjugate.of_eq (F.map_comp _ _).symm).trans
    (Conjugate.map F (T.elementPath_comp_vertexLift_zero φ hc y).symm)).trans
      (Conjugate.of_eq (F.map_comp _ _))

end GapTurning

/-- An operator that is the identity on the indices of the first two directions carries unit
intervals to unit intervals. -/
theorem exists_unit_of_index {c c' : BoxCell} (u : c' ⟶ c) (hc : HasOneGap c) (hc' : HasOneGap c')
    (hidx : ∀ i : Fin 3, i ≠ 2 → ∀ j, (u.1.2 i j : ℕ) = j) (i : Fin 3) (hi : i ≠ 2)
    (r : Fin (c'.cell.len i)) :
    ∃ r' : Fin (c.cell.len i),
      u.1.2 i r.castSucc = r'.castSucc ∧ u.1.2 i r.succ = r'.succ :=
  ⟨⟨r, r.isLt.trans_eq ((hc' i hi).trans (hc i hi).symm)⟩, Fin.ext (hidx i hi _),
    Fin.ext (hidx i hi _)⟩

section candidate

variable {E : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E] {θ : 𝟭 E ≅ 𝟭 E}
  {X : FramedPictureCell} {σ : PseudoSection (framedSet X) (cellGroupoids E)} {c c' : BoxCell}

/-- The twist at equal values. -/
theorem gapTwist_congr (t : 𝟭 E ≅ 𝟭 E) {k : (Fin 3 → SimplexCategory)ᵒᵖ}
    {z z' : ((gridDiagram E).obj k : Cat)} (h : z = z') :
    Conjugate (gridDiagram.gapTwist t z) (gridDiagram.gapTwist t z') := by
  subst h
  exact Conjugate.refl _

/-- The twist commutes with an isomorphism along such an operator. -/
theorem map_gapTwist_comp (t : 𝟭 E ≅ 𝟭 E) (u : c' ⟶ c) (hc : HasOneGap c) (hc' : HasOneGap c')
    (hidx : ∀ i : Fin 3, i ≠ 2 → ∀ j, (u.1.2 i j : ℕ) = j)
    {a : (indexed (gridDiagram E)).obj (op c)} {b : (indexed (gridDiagram E)).obj (op c')}
    (L : ((indexed (gridDiagram E)).map u.op).toFunctor.obj a ⟶ b) :
    ((indexed (gridDiagram E)).map u.op).toFunctor.map
        (gridDiagram.gapTwist (k := op (BoxCell.toIndex.obj c)) t a) ≫ L =
      L ≫ gridDiagram.gapTwist (k := op (BoxCell.toIndex.obj c')) t b :=
  (congrArg (· ≫ L) (gridDiagram.map_gapTwist t (BoxCell.toIndex.map u).op
    (exists_unit_of_index u hc hc' hidx 0 (by decide))
    (exists_unit_of_index u hc hc' hidx 1 (by decide)) a)).trans
      (gridDiagram.gapTwist_naturality t L).symm

/-- A square, and one for the twist after it, make one for the composite. -/
theorem conjugate_map_square (t : 𝟭 E ≅ 𝟭 E) (u : c' ⟶ c) (hc : HasOneGap c) (hc' : HasOneGap c')
    (hidx : ∀ i : Fin 3, i ≠ 2 → ∀ j, (u.1.2 i j : ℕ) = j)
    {a b : (indexed (gridDiagram E)).obj (op c)} {v w w' : (indexed (gridDiagram E)).obj (op c')}
    {f : a ⟶ b} {L : ((indexed (gridDiagram E)).map u.op).toFunctor.obj b ⟶ w}
    {M : ((indexed (gridDiagram E)).map u.op).toFunctor.obj a ⟶ v} {f' : v ⟶ w'}
    (hw : w = w')
    (hf : Conjugate (((indexed (gridDiagram E)).map u.op).toFunctor.map f ≫ L) (M ≫ f')) :
    Conjugate
      (((indexed (gridDiagram E)).map u.op).toFunctor.map
        (f ≫ gridDiagram.gapTwist (k := op (BoxCell.toIndex.obj c)) t b) ≫ L)
      (M ≫ f' ≫ gridDiagram.gapTwist (k := op (BoxCell.toIndex.obj c')) t w') := by
  refine (Conjugate.of_eq ((congrArg (· ≫ L) (Functor.map_comp _ f _)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (map_gapTwist_comp t u hc hc' hidx L)).trans
      (Category.assoc _ _ _).symm)))).trans ?_
  exact (hf.comp (gapTwist_congr t hw)).trans (Conjugate.of_eq (Category.assoc _ _ _))

/-- The paths at elements followed by a twist are natural in operators. -/
theorem elementPath_gapTwist_map {P : BoxCellᵒᵖ ⥤ Type} (T : GapTurning P)
    (φ : PseudoSection P (indexed (gridDiagram E))) (t : 𝟭 E ≅ 𝟭 E) (u : c' ⟶ c) (hc : HasOneGap c)
    (hc' : HasOneGap c') (hidx : ∀ i : Fin 3, i ≠ 2 → ∀ j, (u.1.2 i j : ℕ) = j)
    (y : P.obj (op c)) :
    Conjugate
      (((indexed (gridDiagram E)).map u.op).toFunctor.map ((T.elementPath φ hc y).hom ≫
          gridDiagram.gapTwist (k := op (BoxCell.toIndex.obj c)) t
            (φ.val (T.shift.app (op c) y))) ≫
        (φ.lift u (T.shift.app (op c) y)).hom)
      ((φ.lift u y).hom ≫ (T.elementPath φ hc' (P.map u.op y)).hom ≫
        gridDiagram.gapTwist (k := op (BoxCell.toIndex.obj c')) t
          (φ.val (T.shift.app (op c') (P.map u.op y)))) :=
  conjugate_map_square t u hc hc' hidx
    (PseudoSection.val_congr φ (NatTrans.naturality_apply T.shift u.op y).symm)
    (T.elementPath_map φ u hc hc' hidx y)

/-- **The candidates are natural in operators that are the identity on the indices of the first
two directions.** -/
theorem turnCandidate_map (u : c' ⟶ c) (hc : HasOneGap c) (hc' : HasOneGap c')
    (hidx : ∀ i : Fin 3, i ≠ 2 → ∀ j, (u.1.2 i j : ℕ) = j) (y : (framedSet X).obj (op c)) :
    Conjugate (((cellGroupoids E).map u.op).toFunctor.map (turnCandidate θ σ hc y) ≫
        (σ.iso u.op ((turnShift X).app (op c) y)).hom)
      ((σ.iso u.op y).hom ≫ turnCandidate θ σ hc' ((framedSet X).map u.op y)) :=
  @elementPath_gapTwist_map _ _ _ _ c c' (framedSet X) (framedTurning X) σ θ.symm u hc hc' hidx y

/-- **The candidates are natural in morphisms of sections.** -/
theorem turnCandidate_naturality {τ : PseudoSection (framedSet X) (cellGroupoids E)} (f : σ ⟶ τ)
    (hc : HasOneGap c) (y : (framedSet X).obj (op c)) :
    turnCandidate θ σ hc y ≫ PseudoSection.Hom.app f ((turnShift X).app (op c) y) =
      PseudoSection.Hom.app f y ≫ turnCandidate θ τ hc y :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (gridDiagram.gapTwist_naturality θ.symm
    (PseudoSection.Hom.app f ((turnShift X).app (op c) y))).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        ((framedTurning X).elementPath_naturality f hc y)).trans (Category.assoc _ _ _))))

/-- **The candidates of a restriction along a framed picture are those at the images.** -/
theorem turnCandidate_precomp {Y : FramedPictureCell} (g : Y ⟶ X) (hc : HasOneGap c)
    (y : (framedSet Y).obj (op c)) :
    Conjugate (turnCandidate θ ((PseudoSection.precomp (framedMap g)).obj σ) hc y)
      (turnCandidate θ σ hc ((framedMap g).app (op c) y)) :=
  ((framedTurning X).elementPath_precomp σ (framedTurning Y) (framedMap g)
    (fun _ _ => ULift.ext _ _ (congrArg Quiver.Hom.op (Category.assoc _ _ _)))
    (fun _ _ _ _ => ULift.ext _ _ (congrArg Quiver.Hom.op (Category.assoc _ _ _))) hc y).comp
      (gapTwist_congr θ.symm (congrArg σ.obj
        (ULift.ext _ _ (congrArg Quiver.Hom.op (Category.assoc _ _ _)))))

variable {E' : Type} [SmallCategory E'] [MonoidalCategory E'] [BraidedCategory E']
  {θ' : 𝟭 E' ≅ 𝟭 E'}

/-- **The candidates commute with changes of values along functors that respect the twists.** -/
theorem turnCandidate_postcomp (F : E ⥤ E') [F.Braided]
    (hF : ∀ z, F.map (θ.hom.app z) = θ'.hom.app (F.obj z)) (hc : HasOneGap c)
    (y : (framedSet X).obj (op c)) :
    Conjugate
      (turnCandidate θ' ((PseudoSection.postcomp
        (Functor.whiskerLeft BoxCell.toIndex.op (gridDiagramMap F))).obj σ) hc y)
      (((gridDiagramMap F).app (op (BoxCell.toIndex.obj c))).toFunctor.map
        (turnCandidate θ σ hc y)) := by
  let G := ((gridDiagramMap F).app (op (BoxCell.toIndex.obj c))).toFunctor
  have hF' : ∀ z, F.map (θ.symm.hom.app z) = θ'.symm.hom.app (F.obj z) := fun z => by
    rw [← cancel_mono (θ'.hom.app (F.obj z))]
    exact ((congrArg (_ ≫ ·) (hF z).symm).trans ((F.map_comp _ _).symm.trans
      ((congrArg F.map (θ.inv_hom_id_app z)).trans (F.map_id _)))).trans
        (θ'.inv_hom_id_app (F.obj z)).symm
  refine Conjugate.trans ?_ (Conjugate.of_eq (G.map_comp _ _).symm)
  exact ((framedTurning X).elementPath_postcomp (M := gridDiagram E) (M' := gridDiagram E') σ
    (gridDiagramMap F) hc y).comp (Conjugate.of_eq (gridDiagram.gridDiagramMap_gapTwist
      θ.symm θ'.symm F hF' _).symm)

end candidate

end HigherFusion

end
