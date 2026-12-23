import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.Bridge.Proofs.HigherCat.Spaces
import Canon.HigherFusion.Condensation.Proofs.Locality.SourceConstant
import Canon.HigherFusion.Condensation.Proofs.Locality.VertexConstantLines
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.ArrowCell

/-!
# Maps out of the walking cells

The maps out of the walking cells of a 2-uple simplicial space are its simplices whose vertices
in the first index are degenerate in the second. So when the space is injectively fibrant with
complete lines they form a 2-fold Segal space: along each index they are the pullback of the
space to the powers of its objects, over the powers of its levels at the vertex.

## Main definitions

* `HigherFusion.SplitColimits.cellMaps R`

## Main results

* `HigherFusion.SplitColimits.isPullback_cellMaps`
* `HigherFusion.SplitColimits.isNFoldSegal_cellMaps`
-/

noncomputable section

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open HomotopicalAlgebra SSet.modelCategoryQuillen

namespace HigherFusion.SplitColimits

open Canon Canon.MultiSimplicialSpace Condensation

/-- The maps out of the walking cells. -/
def cellMaps (R : MultiSimplicialSpace.{0} 2) : NUpleSimplicialSpace.{0} 2 :=
  (NUpleSimplicialSpace.cell.{0} 2).op ⋙ mapSpace.functor R

variable {R : MultiSimplicialSpace.{0} 2}

/-- The generic simplex of the product of a cell with a simplex, at a class of indices. -/
def cellPoint {k : Fin 2 → SimplexCategory} (b : (Fin 2 → SimplexCategory)ᵒᵖ)
    (m : SimplexCategoryᵒᵖ)
    (c : Quot (NUpleSimplicialSpace.CellRel (l := b.unop) (k := k))) :
    (((NUpleSimplicialSpace.cell.{0} 2).obj k ⋙
      tensorRight (SSet.stdSimplex.obj m.unop)).obj b).obj m :=
  (⟨c⟩, SSet.stdSimplex.objEquiv.symm (𝟙 m.unop))

/-- The value of a map out of a cell at a class of indices. -/
def cellEval {k b : Fin 2 → SimplexCategory} {m : SimplexCategoryᵒᵖ}
    (φ : ((cellMaps R).obj (op k)).obj m)
    (c : Quot (NUpleSimplicialSpace.CellRel (l := b) (k := k))) : (R.obj (op b)).obj m :=
  let f : (NUpleSimplicialSpace.cell.{0} 2).obj k ⋙
      tensorRight (SSet.stdSimplex.obj m.unop) ⟶ R := φ
  (f.app (op b)).app m (cellPoint (op b) m c)

/-- Values at classes of indices are natural. -/
theorem cellEval_naturality {k b b' : Fin 2 → SimplexCategory} {m : SimplexCategoryᵒᵖ}
    (φ : ((cellMaps R).obj (op k)).obj m) (u : b' ⟶ b) (g : b ⟶ k) :
    cellEval φ (Quot.mk _ (u ≫ g)) = (R.map u.op).app m (cellEval φ (Quot.mk _ g)) :=
  let f : (NUpleSimplicialSpace.cell.{0} 2).obj k ⋙
      tensorRight (SSet.stdSimplex.obj m.unop) ⟶ R := φ
  ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality u.op) m)
    (cellPoint (op b) m (Quot.mk _ g))

/-- A map out of a cell is determined by its value at the identity. -/
theorem cellMaps_ext {k : Fin 2 → SimplexCategory} {m : SimplexCategoryᵒᵖ}
    {φ φ' : ((cellMaps R).obj (op k)).obj m}
    (h : cellEval φ (Quot.mk _ (𝟙 k)) = cellEval φ' (Quot.mk _ (𝟙 k))) : φ = φ' := by
  refine NatTrans.ext (funext fun b => SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ ?_)
  rintro ⟨⟨⟨g⟩⟩, t⟩
  obtain ⟨θ, rfl⟩ : ∃ θ : d.unop ⟶ m.unop, SSet.stdSimplex.objEquiv.symm θ = t :=
    ⟨_, Equiv.symm_apply_apply _ t⟩
  have key : ∀ ψ : ((cellMaps R).obj (op k)).obj m,
      ((show (NUpleSimplicialSpace.cell.{0} 2).obj k ⋙
          tensorRight (SSet.stdSimplex.obj m.unop) ⟶ R from ψ).app b).app d
            (⟨Quot.mk _ g⟩, SSet.stdSimplex.objEquiv.symm θ) =
        (R.obj b).map θ.op ((R.map g.op).app m (cellEval ψ (Quot.mk _ (𝟙 k)))) := fun ψ => by
    rw [← cellEval_naturality, Category.comp_id]
    let f : (NUpleSimplicialSpace.cell.{0} 2).obj k ⋙
      tensorRight (SSet.stdSimplex.obj m.unop) ⟶ R := ψ
    refine Eq.trans ?_ (NatTrans.naturality_apply (f.app b) θ.op
      (cellPoint b m (Quot.mk _ g)))
    exact congrArg ((f.app b).app d) (Prod.ext rfl
      (SSet.stdSimplex.objEquiv.injective (by exact (Category.comp_id θ).symm)))
  exact (key φ).trans ((congrArg (fun x => (R.obj b).map θ.op ((R.map g.op).app m x)) h).trans
    (key φ').symm)

/-- The evaluation at the identity index. -/
def cellLevel : cellMaps R ⟶ R where
  app k :=
    { app := fun m => ↾fun φ => cellEval (k := k.unop) φ (Quot.mk _ (𝟙 k.unop))
      naturality := fun m m' θ => by
        ext φ
        let f : (NUpleSimplicialSpace.cell.{0} 2).obj k.unop ⋙
          tensorRight (SSet.stdSimplex.obj m.unop) ⟶ R := φ
        refine Eq.trans ?_ (NatTrans.naturality_apply (f.app k) θ
          (cellPoint k m (Quot.mk _ (𝟙 k.unop))))
        exact congrArg ((f.app k).app m') (Prod.ext rfl
          (SSet.stdSimplex.objEquiv.injective
            (by exact ((Category.id_comp θ.unop).trans (Category.comp_id θ.unop).symm)))) }
  naturality k k' u := by
    ext m φ
    refine Eq.trans ?_ (cellEval_naturality (k := k.unop) φ u.unop (𝟙 _))
    exact congrArg (fun g => cellEval (k := k.unop) φ (Quot.mk _ g))
      ((Category.id_comp u.unop).trans (Category.comp_id u.unop).symm)

/-- The index of the objects, split. -/
abbrev objectIndex : Fin 2 → SimplexCategory :=
  (consFunctor 1).obj (⦋0⦌, zeroIndex 1)

/-- There is one map to the index of the objects. -/
theorem hom_objectIndex_ext {b : Fin 2 → SimplexCategory} (f g : b ⟶ objectIndex) : f = g := by
  funext j
  induction j using Fin.cases <;> exact SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))

/-- The map to the index of the objects. -/
def toObjectIndex (b : Fin 2 → SimplexCategory) : b ⟶ objectIndex :=
  Fin.cases (SimplexCategory.const _ _ 0) fun _ => SimplexCategory.const _ _ 0

/-- The point of an index at a vertex of the first entry. -/
def vertexCell {k : Fin 2 → SimplexCategory} (i : Fin ((k 0).len + 1)) : objectIndex ⟶ k :=
  Fin.cases (SimplexCategory.const _ _ i) fun _ => SimplexCategory.const _ _ 0

/-- The objects, as a diagram over the later index. -/
abbrev objectsDiagram (R : MultiSimplicialSpace.{0} 2) :
    (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  (Functor.const _).obj (((vertexRestriction 1).obj (split R)).obj (op (zeroIndex 1)))

/-- The degeneracies of the objects. -/
def objectsDegeneracy (R : MultiSimplicialSpace.{0} 2) :
    objectsDiagram R ⟶ (vertexRestriction 1).obj (split R) where
  app l := ((vertexRestriction 1).obj (split R)).map (toZero l.unop).op
  naturality l l' f := by
    refine (Category.id_comp _).trans ?_
    exact (congrArg (fun u => ((vertexRestriction 1).obj (split R)).map (Quiver.Hom.op u))
      (hom_zeroIndex_ext _ _)).trans (Functor.map_comp _ _ _)

/-- The values at the vertices. -/
def cellVertices : split (cellMaps R) ⟶ (vertexPower 1).obj (objectsDiagram R) where
  app p :=
    { app := fun m => ↾fun φ i =>
        cellEval (k := (consFunctor 1).obj (p.1.unop, p.2.unop)) φ (Quot.mk _ (vertexCell i))
      naturality := fun m m' θ => by
        ext φ
        refine funext fun i => ?_
        let f : (NUpleSimplicialSpace.cell.{0} 2).obj ((consFunctor 1).obj (p.1.unop, p.2.unop)) ⋙
          tensorRight (SSet.stdSimplex.obj m.unop) ⟶ R := φ
        refine Eq.trans ?_ (NatTrans.naturality_apply (f.app (op objectIndex)) θ
          (cellPoint (op objectIndex) m (Quot.mk _ (vertexCell i))))
        exact congrArg ((f.app (op objectIndex)).app m') (Prod.ext rfl
          (SSet.stdSimplex.objEquiv.injective
            (by exact ((Category.id_comp θ.unop).trans (Category.comp_id θ.unop).symm)))) }
  naturality p p' u := by
    ext m φ
    refine funext fun i => ?_
    refine congrArg (cellEval (k := (consFunctor 1).obj (p.1.unop, p.2.unop)) φ) ?_
    refine quot_eq_of_const (c := u.1.unop.toOrderHom i) ?_ ?_ <;>
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))

/-- **Maps out of the walking cells.** They are the simplices with degenerate vertices. -/
theorem isPullback_cellMaps :
    IsPullback (Functor.whiskerLeft (splitEquivalence 1).functor (cellLevel (R := R)))
      cellVertices ((vertexPowerAdjunction 1).unit.app (split R))
      ((vertexPower 1).map (objectsDegeneracy R)) := by
  refine IsPullback.of_forall_isPullback_app fun p => IsPullback.of_forall_isPullback_app
    fun m => (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  all_goals set k := (consFunctor 1).obj (p.1.unop, p.2.unop) with hk
  · ext φ
    refine funext fun i => ?_
    refine (cellEval_naturality (k := k) φ _ (𝟙 k)).symm.trans
      (Eq.trans ?_ (cellEval_naturality (k := k) φ _ (vertexCell i)))
    refine congrArg (cellEval (k := k) φ) (quot_eq_of_const (c := i) ?_ ?_) <;>
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))
  · rintro φ φ' ⟨h, -⟩
    exact cellMaps_ext (k := k) h
  · intro x y h
    let z : ∀ i : Fin ((k 0).len + 1), (R.obj (op objectIndex)).obj m := y
    let val : ∀ (b : (Fin 2 → SimplexCategory)ᵒᵖ) (d : SimplexCategoryᵒᵖ),
        (b.unop ⟶ k) → (d.unop ⟶ m.unop) → (R.obj b).obj d := fun b d g θ =>
      (R.obj b).map θ.op ((R.map g.op).app m x)
    have hconst : ∀ (b : Fin 2 → SimplexCategory) (g : b ⟶ k) (c : Fin ((k 0).len + 1)),
        g 0 = (b 0).const (k 0) c →
        (R.map g.op).app m x = (R.map (toObjectIndex b).op).app m (z c) := by
      intro b g c hc
      let e : b ⟶ (consFunctor 1).obj (⦋0⦌, p.2.unop) :=
        Fin.cases (SimplexCategory.const _ _ 0) fun j => g j.succ
      let v : (consFunctor 1).obj (⦋0⦌, p.2.unop) ⟶ k :=
        (consFunctor 1).map ((SimplexCategory.const _ _ c, 𝟙 _) :
          (⦋0⦌, p.2.unop) ⟶ (p.1.unop, p.2.unop))
      have hg : g = e ≫ v := by
        funext j
        induction j using Fin.cases with
        | zero => exact hc.trans (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl))
        | succ j => exact (Category.comp_id (g j.succ)).symm
      rw [hg, op_comp, R.map_comp]
      refine (congrArg ((R.map e.op).app m) (congrFun h c)).trans ?_
      refine ConcreteCategory.congr_hom (NatTrans.congr_app (?_ :
        ((vertexRestriction 1).obj (split R)).map (toZero p.2.unop).op ≫ R.map e.op =
          R.map (toObjectIndex b).op) m) (z c)
      refine (R.map_comp _ _).symm.trans ?_
      exact congrArg R.map (Quiver.Hom.unop_inj (hom_objectIndex_ext _ _))
    have hval : ∀ (b : (Fin 2 → SimplexCategory)ᵒᵖ) (d : SimplexCategoryᵒᵖ)
        (g g' : b.unop ⟶ k) (θ : d.unop ⟶ m.unop),
        NUpleSimplicialSpace.CellRel g g' → val b d g θ = val b d g' θ := by
      intro b d g g' θ hr
      rcases eq_or_const_of_quot (Quot.sound hr) with rfl | ⟨h₀, c, hc⟩
      · rfl
      · exact congrArg ((R.obj b).map θ.op) ((hconst b.unop g c hc).trans
          (hconst b.unop g' c (h₀ ▸ hc)).symm)
    let φ : ((cellMaps R).obj (op k)).obj m :=
      { app := fun b =>
          { app := fun d => ↾fun w => Quot.liftOn w.1.down
              (fun g => val b d g (SSet.stdSimplex.objEquiv w.2))
              fun g g' hr => hval b d g g' _ hr
            naturality := fun d d' δ => by
              ext ⟨⟨⟨g⟩⟩, t⟩
              exact ConcreteCategory.congr_hom
                ((R.obj b).map_comp (SSet.stdSimplex.objEquiv t).op δ)
                ((R.map g.op).app m x) }
        naturality := fun b b' u => by
          refine SSet.hom_ext fun d => ?_
          ext ⟨⟨⟨g⟩⟩, t⟩
          exact (congrArg ((R.obj b').map _)
            (ConcreteCategory.congr_hom (NatTrans.congr_app (R.map_comp g.op u) m) x)).trans
              (NatTrans.naturality_apply (R.map u)
                (SSet.stdSimplex.objEquiv t).op ((R.map g.op).app m x)).symm }
    have hφ : ∀ (b : Fin 2 → SimplexCategory) (g : b ⟶ k),
        cellEval φ (Quot.mk _ g) = (R.map g.op).app m x := fun b g => by
      change (R.obj (op b)).map
        (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 m.unop))).op
          ((R.map g.op).app m x) = _
      rw [Equiv.apply_symm_apply]
      exact ConcreteCategory.congr_hom ((R.obj (op b)).map_id m) _
    refine ⟨φ, ?_, funext fun i => ?_⟩
    · exact (hφ _ _).trans (ConcreteCategory.congr_hom (NatTrans.congr_app (R.map_id (op k)) m) x)
    · refine (hφ _ _).trans ((hconst _ (vertexCell i) i rfl).trans ?_)
      rw [hom_objectIndex_ext (toObjectIndex objectIndex) (𝟙 _), op_id, R.map_id]
      rfl

variable (hR : IsInjectivelyFibrant R) (hc : ∀ i k, (R.direction i k).IsCompleteSegalSpace)

include hR in
/-- The maps out of the walking cells are Kan complexes. -/
theorem kanComplex_cellMaps (k : (Fin 2 → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((cellMaps R).obj k) :=
  mapSpace.kanComplex hR

include hR hc in
/-- Along the first index they form a Segal space. -/
theorem isSegalSpace_firstLine_cellMaps (l : MultiSimplex 1) :
    SimplicialSpace.IsSegalSpace
      (Prod.sectL SimplexCategoryᵒᵖ (op l) ⋙ split (cellMaps R)) := by
  have hX : IsInjectivelyFibrant (split R) := hR.comp_equivalence (splitEquivalence 1)
  have hX₀ : IsInjectivelyFibrant ((vertexRestriction 1).obj (split R)) :=
    hX.of_adjunction (constFirstAdjunction 1)
  let e : Prod.sectL SimplexCategoryᵒᵖ (op (MultiSimplex.zero 1)) ⋙
      (vertexPower 1).obj ((vertexRestriction 1).obj (split R)) ≅
        Prod.sectL SimplexCategoryᵒᵖ (op l) ⋙ (vertexPower 1).obj (objectsDiagram R) :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      ext q g
      refine funext fun i => ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app
        (((vertexRestriction 1).obj (split R)).map_id (op (MultiSimplex.zero 1))) q) _
  refine SimplicialSpace.IsSegalSpace.of_isPullback_fibration
    ((isPullback_cellMaps (R := R)).map
      ((Functor.whiskeringLeft _ _ _).obj (Prod.sectL SimplexCategoryᵒᵖ (op l))))
    (fun _ => (isInjectiveFibration_vertexPower_unit hX).fibration_app _)
    (isSegalSpace_firstLine_split hR.kanComplex_obj (fun k => (hc 0 k).toIsSegalSpace) l) ?_
    (isSegalSpace_firstLine_vertexPower _ hX₀ l)
  refine (isSegalSpace_firstLine_vertexPower _ hX₀ (MultiSimplex.zero 1)).of_levelwise
    (F := e.hom) (fun x => IsWeakEquivalence.of_isIso (e.hom.app x)) fun a => ?_
  exact (hX₀.of_adjunction (vertexPowerAdjunction 1)).kanComplex_obj
    (a, op (MultiSimplex.zero 1))

include hR hc in
/-- At each first index they form a Segal space. -/
theorem isSegalSpace_direction_cellMaps (a : SimplexCategory) (k : MultiSimplex 1) :
    SimplicialSpace.IsSegalSpace
      (MultiSimplicialSpace.direction (Prod.sectR (op a) _ ⋙ split (cellMaps R)) 0 k) := by
  have hX : IsInjectivelyFibrant (split R) := hR.comp_equivalence (splitEquivalence 1)
  have hX₀ : IsInjectivelyFibrant ((vertexRestriction 1).obj (split R)) :=
    hX.of_adjunction (constFirstAdjunction 1)
  let K : SSet.{0} := ((vertexPower 1).obj (objectsDiagram R)).obj (op a, op (MultiSimplex.zero 1))
  have hK : SSet.KanComplex K :=
    (hX₀.of_adjunction (vertexPowerAdjunction 1)).kanComplex_obj
      (op a, op (MultiSimplex.zero 1))
  let e : (Functor.const SimplexCategoryᵒᵖ).obj K ≅ MultiSimplicialSpace.direction
      (Prod.sectR (op a) _ ⋙ (vertexPower 1).obj (objectsDiagram R)) 0 k :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun f => by
      ext q g
      refine funext fun i => ?_
      rfl
  refine SimplicialSpace.IsSegalSpace.of_isPullback_fibration
    (((isPullback_cellMaps (R := R)).map
      ((Functor.whiskeringLeft _ _ _).obj (Prod.sectR (op a) _))).map
        ((Functor.whiskeringLeft _ _ _).obj (directionFunctor 0 k).op))
    (fun _ => (isInjectiveFibration_vertexPower_unit hX).fibration_app _)
    (isCompleteSegalSpace_direction_split hR (hc (Fin.succ 0)) a k).toIsSegalSpace ?_
    (isCompleteSegalSpace_direction_vertexPower _ hX₀ k
      (isCompleteSegalSpace_direction_split hR (hc (Fin.succ 0)) ⦋0⦌ k) a).toIsSegalSpace
  exact (Canon.isCompleteSegalSpace_const _ hK).toIsSegalSpace.of_levelwise
    (F := e.hom) (fun x => IsWeakEquivalence.of_isIso (e.hom.app x)) fun _ => hK

/-- At the vertex of the first index all degeneracies are isomorphisms. -/
theorem isIso_map_cellMaps_zero {k k' : Fin 2 → SimplexCategory} (hk : k 0 = ⦋0⦌)
    (hk' : k' 0 = ⦋0⦌) (u : k ⟶ k') : IsIso ((cellMaps R).map u.op) := by
  have hsub : ∀ {K : Fin 2 → SimplexCategory}, K 0 = ⦋0⦌ → ∀ {b : Fin 2 → SimplexCategory}
      (c c' : Quot (NUpleSimplicialSpace.CellRel (l := b) (k := K))), c = c' := by
    intro K hK b c c'
    induction c using Quot.ind with | _ f => ?_
    induction c' using Quot.ind with | _ g => ?_
    have hlen : (K 0).len + 1 = 1 := congrArg (fun a : SimplexCategory => a.len + 1) hK
    have hall : ∀ x y : b 0 ⟶ K 0, x = y := fun x y =>
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => Fin.ext
        ((Nat.lt_one_iff.1 (lt_of_lt_of_eq (Fin.isLt _) hlen)).trans
          (Nat.lt_one_iff.1 (lt_of_lt_of_eq (Fin.isLt _) hlen)).symm)))
    exact quot_eq_of_const (c := 0) (hall _ _) (hall _ _)
  have : ∀ b, IsIso (((NUpleSimplicialSpace.cell.{0} 2).map u).app b) := fun b => by
    have : ∀ m, IsIso ((((NUpleSimplicialSpace.cell.{0} 2).map u).app b).app m) := fun m =>
      (isIso_iff_bijective _).2 ⟨fun x y _ => ULift.ext _ _ (hsub hk _ _), fun y =>
        ⟨⟨Quot.mk _ (Fin.cases (SimplexCategory.const _ _ 0) fun _ =>
          SimplexCategory.const _ _ 0)⟩, ULift.ext _ _ (hsub hk' _ _)⟩⟩
    exact NatIso.isIso_of_isIso_app _
  have : IsIso ((NUpleSimplicialSpace.cell.{0} 2).map u) := NatIso.isIso_of_isIso_app _
  change IsIso ((mapSpace.functor R).map ((NUpleSimplicialSpace.cell.{0} 2).map u).op)
  infer_instance

include hR hc in
/-- **The maps out of the walking cells form a 2-fold Segal space.** -/
theorem isNFoldSegal_cellMaps : IsNFoldSegal (cellMaps R) := by
  refine isNFoldSegal_of_curry (fun l => ?_) (fun a => ?_) fun l => ?_
  · exact HigherCat.Bridge.isSegalSpace_of_canon (isSegalSpace_firstLine_cellMaps hR hc l.unop)
  · refine HigherCat.Bridge.isNFoldSegal_of_canon
      ⟨⟨fun _ => kanComplex_cellMaps hR _, fun i k => ?_⟩, fun i k _ => ?_⟩
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact isSegalSpace_direction_cellMaps hR hc a k
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      have hz : MultiSimplicialSpace.zeroAbove (0 : Fin 1) k = k := funext fun j =>
        if_neg (by rw [Subsingleton.elim j 0]; exact lt_irrefl _)
      have : IsIso (MultiSimplicialSpace.toZeroAbove (0 : Fin 1) k) := by
        refine ⟨eqToHom hz, funext fun j => ?_, funext fun j => ?_⟩ <;>
        · have hj : ¬ (0 : Fin 1) < j := by rw [Subsingleton.elim j 0]; exact lt_irrefl _
          rw [Pi.comp_apply, MultiSimplicialSpace.toZeroAbove, dif_neg hj, Functor.eqToHom_proj]
          exact eqToHom_trans _ _
      exact Canon.IsWeakEquivalence.of_isIso _
  · have := isIso_map_cellMaps_zero (R := R) (k := (consFunctor 1).obj (⦋0⦌, l))
      (k' := (consFunctor 1).obj (⦋0⦌, zeroIndex 1)) rfl rfl
      ((consFunctor 1).map ((𝟙 ⦋0⦌, toZero l) : (⦋0⦌, l) ⟶ (⦋0⦌, zeroIndex 1)))
    exact @isWeakEquivalence_of_isIso _ _ _ this

end HigherFusion.SplitColimits
