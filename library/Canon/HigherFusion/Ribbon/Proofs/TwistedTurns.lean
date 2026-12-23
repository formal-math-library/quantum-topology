import Canon.HigherFusion.Ribbon.Proofs.TurnPathChanges
import Canon.HigherFusion.Ribbon.Proofs.CellMoves
import Canon.HigherFusion.Ribbon.Proofs.IntervalTransport
import Canon.HigherFusion.Ribbon.Proofs.TurnTransport
import Canon.HigherFusion.Ribbon.Proofs.TwistTransfer

/-!
# The paths of the turns in twisted sections

A section that turns by a twist at the cell of one point turns by it at every cell of one gap and
one height: such a cell is the end of a family that starts at the cell of one point, every picture
out of it extends along the family by moving the intervals, and a twist is natural.

## Main results

* `HigherFusion.IsTwisted.turnsAt`: the path of every turn is the twist.
-/

open scoped Matrix

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat
open TangleGeneral.Generation

noncomputable section

namespace HigherFusion

open GapTurning

variable {l : ℕ} {k : Fin 3 → ℕ} {I I' : ∀ i, IntSimplex (k i) l}
  {hI : ∀ i, IsSeparatedFamily (I i)} {hI' : ∀ i, IsSeparatedFamily (I' i)}

/-- A move that fixes every coordinate over an operator disappears after it. -/
theorem operator_comp_boxMovePicture (φ : BoxMove 3 l) (h : φ.intervals I' = I) {J N : BoxCell}
    (u : @Quiver.Hom BoxCell _ J (intervalsCell I hI))
    (v : @Quiver.Hom BoxCell _ (intervalsCell I' hI') N)
    (u' : J ⟶ N) (hu' : u'.1.1 = v.1.1.comp u.1.1)
    (hu : J.cell.tubeSpace ⊆ (CellOperator.tube u).U)
    (hv : (intervalsCell I' hI').tubeSpace ⊆ (CellOperator.tube v).U)
    (hfix : ∀ i (s : ExtSimplex J.cell.dim) t, φ.toFun i (ExtSimplex.map u.1.1 s) t = t) :
    BoxCell.toPicture.map u ≫ (boxMovePicture hI hI' φ h).1 ≫ BoxCell.toPicture.map v =
      BoxCell.toPicture.map u' := by
  let e := CellOperator.tube (J := J.cell) u
  let f := (boxMovePicture hI hI' φ h).1
  have he : ∀ x ∈ J.cell.tubeSpace,
      e.toTarget x = ((x.1, ExtSimplex.map u.1.1 x.2) : SpacePoint l) := fun x hx =>
    Prod.ext (Set.indicator_of_mem (hu hx) Prod.fst) rfl
  have heI : ∀ x ∈ J.cell.tubeSpace, e.toTarget x ∈ (intervalsCell I hI).tubeSpace :=
    fun x hx => e.mapsTo x (hu hx)
  have hf : ∀ x ∈ J.cell.tubeSpace, f.tube.toTarget (e.toTarget x) = e.toTarget x := fun x hx => by
    refine Prod.ext ((boxMoveMap_of_mem hI φ (heI x hx)).trans (funext fun i => ?_))
      (ExtSimplex.map_id _)
    rw [he x hx]
    exact hfix i x.2 (x.1 i)
  have hm : ∀ x ∈ J.cell.tubeSpace, x ∈ TubeMap.compSet e
      (f.tube ≫ CellOperator.tube v : TubeMap _ _) := fun x hx =>
    ⟨hu hx, heI x hx, hv (f.tube.mapsTo _ (heI x hx))⟩
  have hm' : J.cell.tubeSpace ⊆ (CellOperator.tube u').U := fun x hx => by
    have h' := (CellOperator.tube v).mapsTo _ (hm x hx).2.2
    rw [hf x hx, he x hx] at h'
    have hI'x : ((x.1, ExtSimplex.map u.1.1 x.2) : SpacePoint l) ∈ (CellOperator.tube v).U := by
      rw [← he x hx, ← hf x hx]
      exact (hm x hx).2.2
    rw [show (CellOperator.tube v).ψ (x.1, ExtSimplex.map u.1.1 x.2) = x.1 from
      Set.indicator_of_mem hI'x _] at h'
    refine ⟨hx.1, ?_⟩
    have e' : ExtSimplex.map u'.1.1 x.2 = ExtSimplex.map v.1.1 (ExtSimplex.map u.1.1 x.2) := by
      rw [hu', OrderHom.comp_coe]
      exact ExtSimplex.map_comp (u.1.1 : _ → _) (v.1.1 : _ → _) x.2
    rw [e']
    exact h'
  have hU : (BoxCell.toPicture.map u ≫ f ≫ BoxCell.toPicture.map v).tube.U =
      (CellOperator.tube u').U :=
    Set.Subset.antisymm (fun x h => hm' (e.subset h.1))
      fun x h => hm x ((CellOperator.tube u').subset h)
  refine Picture.ext (TubeMap.ext hu'.symm hU (funext fun x => ?_))
    (ContinuousMap.ext fun s => (mul_one _).trans (one_mul 1))
    (funext fun x => funext fun t => ?_)
  · by_cases hx : x ∈ J.cell.tubeSpace
    · refine (TubeMap.compMap_of_mem _ _ (hm x hx)).trans ?_
      refine (TubeMap.compMap_of_mem _ _ (hm x hx).2).trans ?_
      refine (Set.indicator_of_mem (hm x hx).2.2 Prod.fst).trans ?_
      rw [hf x hx, he x hx]
      exact (Set.indicator_of_mem (hm' hx) Prod.fst).symm
    · exact ((BoxCell.toPicture.map u ≫ f ≫ BoxCell.toPicture.map v).tube.eq_zero x
        fun h => hx ((CellOperator.tube u').subset (hU.le h))).trans
        ((CellOperator.tube u').eq_zero x fun h => hx ((CellOperator.tube u').subset h)).symm
  · by_cases hx : x ∈ J.cell.tubeSpace
    · refine (Picture.compFrame_of_mem _ _ (hm x hx) t).trans ?_
      refine (congrArg (· * _) (Picture.compFrame_of_mem f _ (hm x hx).2 t)).trans ?_
      change (CellOperator.tube v).U.indicator
          (1 : SpacePoint _ → unitInterval → Matrix (Fin 3) (Fin 3) ℝ)
            (f.tube.toTarget (e.toTarget x)) t * boxMoveFrame hI φ (e.toTarget x) t *
          e.U.indicator (1 : SpacePoint _ → unitInterval → Matrix (Fin 3) (Fin 3) ℝ) x t =
        (CellOperator.tube u').U.indicator
          (1 : SpacePoint _ → unitInterval → Matrix (Fin 3) (Fin 3) ℝ) x t
      rw [Set.indicator_of_mem (hm x hx).2.2, Set.indicator_of_mem (hu hx),
        Set.indicator_of_mem (hm' hx), boxMoveFrame_of_mem hI φ (heI x hx)]
      have hd : ∀ i, deriv (φ.toFun i (e.toTarget x).2) ((e.toTarget x).1 i) = 1 := fun i => by
        rw [show φ.toFun i (e.toTarget x).2 = id from funext fun t => hfix i x.2 t]
        exact deriv_id _
      simp [hd]
    · exact ((BoxCell.toPicture.map u ≫ f ≫ BoxCell.toPicture.map v).frame_eq_zero x
        (fun h => hx ((CellOperator.tube u').subset (hU.le h))) t).trans
        ((BoxCell.toPicture.map u').frame_eq_zero x
          (fun h => hx ((CellOperator.tube u').subset h)) t).symm

/-- The numbers of steps of a cell of one gap and one height. -/
abbrev unitLength : Fin 3 → ℕ :=
  ![1, 1, 0]

section

variable {n m : ℕ} {I : ∀ i, IntSimplex (unitLength i) n} {hI : ∀ i, IsSeparatedFamily (I i)}
  {J : ∀ i, IntSimplex (unitLength i) m} {hJ : ∀ i, IsSeparatedFamily (J i)}

/-- A cell of one gap and one height. -/
abbrev unitBox {n : ℕ} (I : ∀ i, IntSimplex (unitLength i) n)
    (hI : ∀ i, IsSeparatedFamily (I i)) : BoxCell :=
  intervalsCell I hI

/-- The operator of a family of cells of one gap and one height pulled back along an operator of the
parameters. -/
def pulledOperator (r : Fin (n + 1) →o Fin (m + 1)) (h : ∀ i, I i = (J i).spatial r) :
    @Quiver.Hom BoxCell _ (unitBox I hI) (unitBox J hJ) :=
  ⟨(r, fun _ => OrderHom.id), fun i j s => by
    change (J i).a j (ExtSimplex.map r s) ≤ (I i).a j s ∧
      (I i).b j s ≤ (J i).b j (ExtSimplex.map r s)
    rw [h i]
    exact ⟨le_rfl, le_rfl⟩⟩

/-- A cell of one gap and one height has one gap. -/
theorem hasOneGap_intervalsCell : HasOneGap (unitBox I hI) := fun i hi => by
  fin_cases i <;> first | rfl | exact absurd rfl hi

/-- Pulling back keeps the gap. -/
theorem keepsGap_pulledOperator (r : Fin (n + 1) →o Fin (m + 1))
    (h : ∀ i, I i = (J i).spatial r) : KeepsGap (pulledOperator (hI := hI) (hJ := hJ) r h) where
  len_source := hasOneGap_intervalsCell
  len_target := hasOneGap_intervalsCell
  left_eq i _ s := congrFun (congrFun (congrArg IntSimplex.b (h i)) 0) s
  right_eq i _ s := congrFun (congrFun (congrArg IntSimplex.a (h i)) _) s

/-- So does it at every point of the parameters. -/
theorem keepsGap_restrictMap_pulledOperator (r : Fin (n + 1) →o Fin (m + 1))
    (h : ∀ i, I i = (J i).spatial r) (t : Fin (n + 1)) :
    KeepsGap (restrictMap (pulledOperator (hI := hI) (hJ := hJ) r h)
      (OrderHom.const (Fin 1) (r t)) (OrderHom.const (Fin 1) t) OrderHom.id rfl) where
  len_source := hasOneGap_intervalsCell (hI := hI)
  len_target := hasOneGap_intervalsCell (hI := hJ)
  left_eq i hi s := ((keepsGap_pulledOperator (hI := hI) (hJ := hJ) r h).left_eq i hi _).trans
    (congrArg ((J i).b 0) ((ExtSimplex.map_comp _ _ s).symm.trans
      (congrArg (ExtSimplex.map _) (ExtSimplex.map_id s).symm)))
  right_eq i hi s := ((keepsGap_pulledOperator (hI := hI) (hJ := hJ) r h).right_eq i hi _).trans
    (congrArg ((J i).a _) ((ExtSimplex.map_comp _ _ s).symm.trans
      (congrArg (ExtSimplex.map _) (ExtSimplex.map_id s).symm)))

end

variable {E : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E]

omit [MonoidalCategory E] [BraidedCategory E] in
/-- Two endomorphisms that an isomorphism carries into each other are the twist together. -/
theorem twist_iff {θ : 𝟭 E ≅ 𝟭 E} {C : Cat.{0, 0}} {F : C ⟶ C} (hF : F = 𝟙 C) (V : C ⥤ E)
    {a a' : C} {f : a ⟶ a} {g : a' ⟶ a'} (L : F.toFunctor.obj a ≅ a')
    (h : F.toFunctor.map f ≫ L.hom = L.hom ≫ g) :
    V.map f = θ.hom.app (V.obj a) ↔ V.map g = θ.hom.app (V.obj a') := by
  subst hF
  have hV := congrArg V.map (h : f ≫ L.hom = L.hom ≫ g)
  have hn := θ.hom.naturality (V.map L.hom)
  change V.map (f ≫ L.hom) = _ at hV
  simp only [Functor.map_comp, Functor.id_map] at hV hn
  constructor
  · intro hf
    rw [hf] at hV
    exact (cancel_epi (V.map L.hom)).1 (hV.symm.trans hn.symm)
  · intro hg
    rw [hg] at hV
    exact (cancel_mono (V.map L.hom)).1 (hV.trans hn)

variable (θ : 𝟭 E ≅ 𝟭 E) {X : PictureCell}

/-- The value in `E` of a grid on a cell of one gap and one height. -/
abbrev oneGapValue {n : ℕ} (I : ∀ i, IntSimplex (unitLength i) n)
    (hI : ∀ i, IsSeparatedFamily (I i)) :
    ((indexed (gridDiagram E)).obj (op (unitBox I hI))) ⥤ E :=
  squareValue E

/-- The path of the turn at a picture over a point is the twist. -/
def TurnsAt (φ : PseudoSection (pictureSet X) (cellGroupoids E)) {n : ℕ}
    (I : ∀ i, IntSimplex (unitLength i) n) (hI : ∀ i, IsSeparatedFamily (I i)) (t : Fin (n + 1))
    (x : (pictureSet X).obj
      (op ((unitBox I hI).param (OrderHom.const (Fin 1) t)))) : Prop :=
  (oneGapValue I hI).map
      ((pictureTurning X).path (M := gridDiagram E) φ hasOneGap_intervalsCell t x).hom =
    θ.hom.app ((oneGapValue I hI).obj
      (PseudoSection.paramVal (M := gridDiagram E) φ (OrderHom.const (Fin 1) t) x))

variable {θ} {φ : PseudoSection (pictureSet X) (cellGroupoids E)}

/-- Turning by the twist passes along pulled back families. -/
theorem turnsAt_pulled {n m : ℕ} {I : ∀ i, IntSimplex (unitLength i) n}
    {hI : ∀ i, IsSeparatedFamily (I i)} {J : ∀ i, IntSimplex (unitLength i) m}
    {hJ : ∀ i, IsSeparatedFamily (J i)} (r : Fin (n + 1) →o Fin (m + 1))
    (h : ∀ i, I i = (J i).spatial r) (t : Fin (n + 1))
    (x : (pictureSet X).obj
      (op ((unitBox J hJ).param (OrderHom.const (Fin 1) (r t))))) :
    TurnsAt θ φ J hJ (r t) x ↔
      TurnsAt θ φ I hI t ((pictureSet X).map (restrictMap (pulledOperator (hI := hI) (hJ := hJ) r h)
        (OrderHom.const (Fin 1) (r t)) (OrderHom.const (Fin 1) t) OrderHom.id rfl).op x) :=
  twist_iff ((gridDiagram E).map_id _) (squareValue E)
    (PseudoSection.liftTo (M := gridDiagram E) φ (pulledOperator (hI := hI) (hJ := hJ) r h)
      (OrderHom.const (Fin 1) t) x)
    (((pictureTurning X).map_path (M := gridDiagram E) φ
      (pulledOperator (hI := hI) (hJ := hJ) r h) hasOneGap_intervalsCell hasOneGap_intervalsCell t
        (keepsGap_restrictMap_pulledOperator r h t) x).trans
      (congrArg (_ ≫ ·) (Category.comp_id _)))

/-- Turning by the twist passes along edges. -/
theorem turnsAt_vertex {n : ℕ} {I : ∀ i, IntSimplex (unitLength i) n}
    {hI : ∀ i, IsSeparatedFamily (I i)}
    (a : ParamElement (unitBox I hI) (pictureSet X)) (i j : Fin (a.dim + 1))
    (h : TurnsAt θ φ I hI (a.param i) (a.vertex i).element) :
    TurnsAt θ φ I hI (a.param j) (a.vertex j).element := by
  have he : (PseudoSection.edge (M := gridDiagram E) φ a i j).hom ≫
      ((pictureTurning X).path (M := gridDiagram E) φ hasOneGap_intervalsCell (a.param j)
        (a.vertex j).element).hom =
      ((pictureTurning X).path (M := gridDiagram E) φ hasOneGap_intervalsCell (a.param i)
        (a.vertex i).element).hom ≫ (PseudoSection.edge (M := gridDiagram E) φ a i j).hom :=
    ((pictureTurning X).edge_comp_path (M := gridDiagram E) φ hasOneGap_intervalsCell a i j).trans
      (congrArg (_ ≫ ·) ((Category.id_comp _).trans (Category.comp_id _)))
  exact (twist_iff (F := 𝟙 _) rfl (oneGapValue I hI)
    (PseudoSection.edge (M := gridDiagram E) φ a i j) he.symm).1 h

/-- At the cell of one point a twisted section turns by the twist. -/
theorem IsTwisted.turnsAt_square (hφ : IsTwisted θ φ)
    (hS : ∀ i, IsSeparatedFamily (HigherTangle.standardIntervals (unitLength i) 0))
    (x : (pictureSet X).obj (op ((unitBox (fun i => HigherTangle.standardIntervals
      (unitLength i) 0) hS).param (OrderHom.const (Fin 1) (0 : Fin 1))))) :
    TurnsAt θ φ _ hS (0 : Fin 1) x := by
  exact (turnsBy_iff_path θ φ x.down.unop).1 (hφ x.down.unop)

/-- A cell over a point in its restriction to the point. -/
def pointInclusion (A : ∀ i, IntSimplex (unitLength i) 0) (hA : ∀ i, IsSeparatedFamily (A i)) :
    unitBox A hA ⟶ (unitBox A hA).param (OrderHom.const (Fin 1) (0 : Fin 1)) :=
  ⟨(OrderHom.id, fun _ => OrderHom.id), fun i j s =>
    have hs : ExtSimplex.map (OrderHom.const (Fin 1) (0 : Fin 1)) (ExtSimplex.map OrderHom.id s) =
        s := extSimplex_zero_subsingleton _ _
    ⟨(congrArg ((A i).a j) hs).le, (congrArg ((A i).b j) hs).ge⟩⟩

/-- It is inverse to the restriction. -/
theorem restrictOperator_comp_pointInclusion (A : ∀ i, IntSimplex (unitLength i) 0)
    (hA : ∀ i, IsSeparatedFamily (A i)) :
    restrictOperator (unitBox A hA).cell (OrderHom.const (Fin 1) (0 : Fin 1)) ≫
        pointInclusion A hA =
      𝟙 _ :=
  Subtype.ext
    (Prod.ext (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)) rfl)

omit [MonoidalCategory E] [BraidedCategory E] in
/-- The picture on a cell over a point that has a given restriction to the point. -/
theorem vertexOf_map_pointInclusion {P : BoxCellᵒᵖ ⥤ Type} (A : ∀ i, IntSimplex (unitLength i) 0)
    (hA : ∀ i, IsSeparatedFamily (A i))
    (y : P.obj (op ((unitBox A hA).param (OrderHom.const (Fin 1) (0 : Fin 1))))) :
    vertexOf (P.map (pointInclusion A hA).op y) (0 : Fin 1) = y :=
  (P.map_comp_apply (pointInclusion A hA).op
    (restrictOperator (unitBox A hA).cell (OrderHom.const (Fin 1) (0 : Fin 1))).op y).symm.trans
    ((congrArg (fun f => P.map f y) (congrArg Quiver.Hom.op
      (restrictOperator_comp_pointInclusion A hA))).trans (P.map_id_apply _ y))

/-- At a cell at the end of a family that starts at the cell of one point a twisted section turns
by the twist. -/
theorem IsTwisted.turnsAt_end (hφ : IsTwisted θ φ) {A : ∀ i, IntSimplex (unitLength i) 0}
    {hA : ∀ i, IsSeparatedFamily (A i)} {M : ∀ i, IntSimplex (unitLength i) 1}
    (hM : ∀ i, IsSeparatedFamily (M i))
    (a : ∀ i, HigherTangle.standardIntervals (unitLength i) 0 =
      (M i).spatial (OrderHom.const (Fin 1) (0 : Fin 2)))
    (b : ∀ i, A i = (M i).spatial (OrderHom.const (Fin 1) (1 : Fin 2)))
    (g : (pictureSet X).obj (op (unitBox A hA))) :
    TurnsAt θ φ A hA (0 : Fin 1) (vertexOf g (0 : Fin 1)) := by
  have hS : ∀ i, IsSeparatedFamily (HigherTangle.standardIntervals (unitLength i) 0) :=
    fun _ => isSeparatedFamily_standardIntervals
  let L : ∀ i, IntSimplex (unitLength i) 1 := fun i =>
    (A i).spatial (OrderHom.const (Fin 2) (0 : Fin 1))
  have hL : ∀ i, IsSeparatedFamily (L i) := fun i => (hA i).spatial _
  have v₁ : ∀ i, A i = (L i).spatial (OrderHom.const (Fin 1) (1 : Fin 2)) := fun i => by
    refine IntSimplex.ext (funext fun j => funext fun s => ?_) (funext fun j => funext fun s => ?_)
    exacts [congrArg ((A i).a j) (extSimplex_zero_subsingleton _ _),
      congrArg ((A i).b j) (extSimplex_zero_subsingleton _ _)]
  let u₀ : unitBox (fun i => HigherTangle.standardIntervals (unitLength i) 0) hS ⟶ unitBox M hM :=
    pulledOperator _ a
  let u₁ : unitBox A hA ⟶ unitBox M hM := pulledOperator _ b
  let φm := transportMove M L hM hL
  let r : BoxCell.toPicture.obj (unitBox M hM) ⟶ BoxCell.toPicture.obj (unitBox A hA) :=
    (boxMovePicture hM hL φm (intervals_transportMove M L hM hL)).1 ≫
      BoxCell.toPicture.map (pulledOperator (hI := hL) (hJ := hA) _ fun _ => rfl)
  have hr : BoxCell.toPicture.map u₁ ≫ r = 𝟙 _ := by
    refine (operator_comp_boxMovePicture (hI := hM) (hI' := hL) φm
      (intervals_transportMove M L hM hL) u₁
      (pulledOperator (hJ := hA) _ fun _ => rfl) (𝟙 (unitBox A hA)) (OrderHom.ext _ _ (funext
        fun _ => Subsingleton.elim (α := Fin 1) _ _)) (keepsGap_pulledOperator _ b).tube_U.ge
      (keepsGap_pulledOperator _ fun _ => rfl).tube_U.ge fun i s t => ?_).trans
        (BoxCell.toPicture.map_id _)
    refine (congrFun (congrFun (congrFun (congrArg BoxMove.toFun
      (transportMove_spatial (OrderHom.const (Fin 1) (1 : Fin 2)) M L hM hL)) i) s) t).trans ?_
    exact transportMove_self _ _ (funext fun i => (b i).symm.trans (v₁ i)) _ _ i s t
  let h : (pictureSet X).obj (op (unitBox M hM)) := ULift.up (r ≫ g.down.unop).op
  have hg : (pictureSet X).map u₁.op h = g :=
    ULift.ext _ _ (congrArg Quiver.Hom.op ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ g.down.unop) hr).trans (Category.id_comp g.down.unop))))
  have h₀ : TurnsAt θ φ M hM (0 : Fin 2) (vertexOf h (0 : Fin 2)) :=
    (turnsAt_pulled (OrderHom.const (Fin 1) (0 : Fin 2)) a (0 : Fin 1) _).2
      (hφ.turnsAt_square hS _)
  have hv : ∀ v : Fin 2, ((ParamElement.full h).vertex v).element = vertexOf h v := fun v =>
    eq_of_heq (congr_arg_heq ParamElement.element (ParamElement.full_vertex h v))
  have h₀' : TurnsAt θ φ M hM (0 : Fin 2) ((ParamElement.full h).vertex (0 : Fin 2)).element := by
    rw [hv]
    exact h₀
  have h₁ : TurnsAt θ φ M hM (1 : Fin 2) (vertexOf h (1 : Fin 2)) :=
    hv 1 ▸ turnsAt_vertex (ParamElement.full h) (0 : Fin 2) (1 : Fin 2) h₀'
  have h₂ := (turnsAt_pulled (hI := hA) (OrderHom.const (Fin 1) (1 : Fin 2)) b (0 : Fin 1) _).1 h₁
  have e : vertexOf g (0 : Fin 1) = (pictureSet X).map (restrictMap u₁
      (OrderHom.const (Fin 1) (1 : Fin 2)) (OrderHom.const (Fin 1) (0 : Fin 1)) OrderHom.id rfl).op
        (vertexOf h (1 : Fin 2)) :=
    (congrArg (fun q => vertexOf q (0 : Fin 1)) hg.symm).trans
      (PseudoSection.vertexOf_map u₁ h (0 : Fin 1)).symm
  rw [e]
  exact h₂

/-- **A twisted section turns by the twist at every cell of one gap and one height**, at every
point of the parameters. -/
theorem IsTwisted.turnsAt (hφ : IsTwisted θ φ) {n : ℕ} {I : ∀ i, IntSimplex (unitLength i) n}
    {hI : ∀ i, IsSeparatedFamily (I i)} (t : Fin (n + 1))
    (x : (pictureSet X).obj (op ((unitBox I hI).param (OrderHom.const (Fin 1) t)))) :
    TurnsAt θ φ I hI t x := by
  let A : ∀ i, IntSimplex (unitLength i) 0 := fun i => (I i).spatial (OrderHom.const (Fin 1) t)
  have hA : ∀ i, IsSeparatedFamily (A i) := fun i => (hI i).spatial _
  refine (turnsAt_pulled (hI := hA) (OrderHom.const (Fin 1) t) (fun _ => rfl) (0 : Fin 1) x).2 ?_
  refine (congrArg (TurnsAt θ φ A hA (0 : Fin 1))
    (vertexOf_map_pointInclusion (P := pictureSet X) A hA _)).mp ?_
  exact IsTwisted.turnsAt_end hφ (fun i => isSeparatedFamily_coneFamily (hA i))
    (fun i => (coneFamily_spatial_zero (A i) _ fun _ => rfl).symm)
    (fun i => (coneFamily_spatial_succ (A i)).symm.trans
      (congrArg (IntSimplex.spatial · (coneFamily (A i)))
        (funext fun j => by fin_cases j; rfl))) _

variable {Y : FramedPictureCell}
  {ψ : PseudoSection (pictureSet (FramedPictureCell.incl.obj Y)) (cellGroupoids E)}

end HigherFusion

end
