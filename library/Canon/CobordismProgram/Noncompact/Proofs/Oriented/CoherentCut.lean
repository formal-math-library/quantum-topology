import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CoherentCounit
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CounitArrow
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CounitReflect
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.CutCounitInvariant
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.DiscCornersDiscs

/-!
# Cuts of the values of a coherent transformation

The pair that a coherent transformation gives at a family of discs has, at a disc and a cut of
its boundary, the paths, the triangle and the 2-morphism of the transformation at the indices of
the disc and of the cut, read in the cells.  So its 2-morphism is a counit at the cut exactly when
the values of the transformation in the cobar construction carry a counit.

## Main results

* `CobordismProgram.Oriented.cutPath_evalFamily`, `discSourcePath_evalFamily`,
  `discArrow_evalFamily`, `cutTriangle_evalFamily`: the data.
* `CobordismProgram.Oriented.map_cutCells_pathHoArrow`: the paths in the cells.
* `CobordismProgram.Oriented.isCounitSquare_modelPoint_iff_isCounitCut`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open HigherCat hiding cellIndex
open HigherCat.Bridge
open CobordismLow CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (Index)
open CobordismProgram.Noncompact (pairLevelsCells cellLevel)

noncomputable section

namespace CobordismProgram.Oriented

/-- From a disc to the source of the disc. -/
def discEdge : cellTop ⟶ lowIndex.obj ((1 : ℕ), op fun _ ↦ ⦋1⦌) :=
  unitalCellIndex.map (Prod.mkHom (WidePushoutShape.Hom.init 0) (𝟙 _) : discIndex ⟶ discSource)

/-- The source of a disc is the lower side of the box. -/
theorem boxIndexHom_comp_lowerArrow : boxIndexHom ≫ lowerArrow = discEdge ≫ edgeIndexHom := by
  refine Prod.ext rfl (Quiver.Hom.unop_inj (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)))
  · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
  · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))

/-- Forgetting the middle of a cut is the long edge of the triangle. -/
theorem topIndexHom_comp_longArrow :
    topIndexHom ≫ longArrow = lowIndex.map cutToArrow ≫ edgeIndexHom := by
  refine Prod.ext rfl (Quiver.Hom.unop_inj (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)))
  · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
  · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦
      Subsingleton.elim (α := Fin 1) _ _))

/-- Values on edges after restriction are values on the images. -/
theorem reindex_evalEdge {D D' : Type} [SmallCategory D] [SmallCategory D'] (R : D' ⥤ D)
    (F G : D ⥤ SSet.{0}) {d d' : D'} (a : d ⟶ d') (x : (F.obj (R.obj d)) _⦋0⦌) :
    coherentNat.reindex R F G ≫ evalEdge (F := R ⋙ F) (G := R ⋙ G) a x =
      evalEdge (F := F) (G := G) (R.map a) x := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [MonoidalClosed.uncurry_natural_left, evalEdge, evalEdge, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_curry]
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun ⟨t, ψ⟩ ↦ ?_
  have key : ∀ (σ σ' : ComposableArrows D 1), σ = σ' → ∀ (w : (F.obj σ.left).obj l)
      (w' : (F.obj σ'.left).obj l), HEq w w' →
      HEq ((ψ.1 1 σ).app l (w, t, SSet.stdSimplex.objEquiv.symm (𝟙 l.unop)))
        ((ψ.1 1 σ').app l (w', t, SSet.stdSimplex.objEquiv.symm (𝟙 l.unop))) := by
    rintro σ _ rfl w w' h
    obtain rfl := eq_of_heq h
    rfl
  exact eq_of_heq (key (ComposableArrows.mk₁ a ⋙ R) (ComposableArrows.mk₁ (R.map a))
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
    _ _ HEq.rfl)

variable {K : SSet.{0}} {F : Local.Diagram 2}
  (d : (Functor.const (Ends × UnitalArrowShape)).obj K ⟶ unitalCellIndex ⋙ F)
  (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1))
  (φ : (coherentNat F (Functor.uncurry.obj C)) _⦋0⦌) (k : K _⦋0⦌)
  (T : (F.obj (lowIndex.obj cutIndex)) _⦋0⦌)

/-- The values on the family of a transformation. -/
theorem evalFamily_fst :
    (pullback.fst _ _ : discLifts d (Functor.uncurry.obj C) ⟶ _).app _
        ((evalFamily d (Functor.uncurry.obj C)).app _ φ) =
      (valuesOn d (Functor.uncurry.obj C)).app _ φ :=
  (NatTrans.comp_app_apply _ _ _ _).symm.trans
    (congrArg (fun g : coherentNat F _ ⟶ _ ↦ g.app _ φ) (pullback.lift_fst _ _ _))

/-- The restriction of a transformation to objects and 1-morphisms. -/
theorem evalFamily_snd :
    (pullback.snd _ _ : discLifts d (Functor.uncurry.obj C) ⟶ _).app _
        ((evalFamily d (Functor.uncurry.obj C)).app _ φ) =
      (coherentNat.reindex lowIndex F (Functor.uncurry.obj C)).app _ φ :=
  (NatTrans.comp_app_apply _ _ _ _).symm.trans
    (congrArg (fun g : coherentNat F _ ⟶ _ ↦ g.app _ φ) (pullback.lift_snd _ _ _))

/-- The path of a cut is that of the transformation on forgetting its middle. -/
theorem cutPath_evalFamily :
    cutPath d C ((evalFamily d (Functor.uncurry.obj C)).app _ φ) T =
      pathHoArrow (pairLevels (C.obj (1 : ℕ)) _⦋1⦌)
        (pathMap ((evalEdge (lowIndex.map cutToArrow) T).app _ φ) ≫
        (C.obj (1 : ℕ)).map (relabelLow ⦋1⦌).op) := by
  rw [cutPath, evalFamily_snd]
  refine congrArg (fun P ↦ pathHoArrow (pairLevels (C.obj (1 : ℕ)) _⦋1⦌)
    (pathMap P ≫ (C.obj (1 : ℕ)).map (relabelLow ⦋1⦌).op)) ?_
  rw [← NatTrans.comp_app_apply]
  exact congrArg (fun g : coherentNat F _ ⟶ _ ↦ g.app _ φ) (reindex_evalEdge lowIndex F _ _ T)

/-- The path from the source of a disc is that of the transformation to the source. -/
theorem discSourcePath_evalFamily :
    discSourcePath d C ((evalFamily d (Functor.uncurry.obj C)).app _ φ) k =
      pathHoArrow (pairLevels (C.obj (1 : ℕ)) _⦋1⦌)
        (pathMap ((evalEdge discEdge ((d.app discIndex).app _ k)).app _ φ) ≫
        (C.obj (1 : ℕ)).map (relabelLow ⦋1⦌).op) := by
  rw [discSourcePath, evalFamily_fst, valuesOn, NatTrans.comp_app_apply, evalEdge_precomp]
  refine congrArg (fun P ↦ pathHoArrow (pairLevels (C.obj (1 : ℕ)) _⦋1⦌)
    (pathMap P ≫ (C.obj (1 : ℕ)).map (relabelLow ⦋1⦌).op)) ?_
  rw [← NatTrans.comp_app_apply]
  exact congrArg (fun g : coherentNat F _ ⟶ _ ↦ g.app _ φ)
    (reindex_evalEdge unitalCellIndex F _ _ _)

/-- The 2-morphism of a disc is the value of the transformation on it. -/
theorem discArrow_evalFamily :
    discArrow d C ((evalFamily d (Functor.uncurry.obj C)).app _ φ) k =
      HoArrow.ofEdge (X := pairLevels (C.obj (1 : ℕ)) _⦋1⦌)
      (((C.obj (1 : ℕ)).map (relabelHigh ⦋1⦌).op).app _
        ((coherentNat.evalAt cellTop ((d.app discIndex).app _ k)).app _ φ)) := by
  rw [discArrow, evalFamily_fst]
  refine congrArg (fun P ↦ HoArrow.ofEdge (X := pairLevels (C.obj (1 : ℕ)) _⦋1⦌)
      (((C.obj (1 : ℕ)).map (relabelHigh ⦋1⦌).op).app _ P)) ?_
  rw [← NatTrans.comp_app_apply, valuesOn, Category.assoc, coherentNat.precomp_evalAt]
  exact congrArg (fun g : coherentNat F _ ⟶ _ ↦ g.app _ φ)
    (coherentNat.reindex_evalAt unitalCellIndex F _ _ _)

/-- The triangle of a cut is the value of the transformation on it. -/
theorem cutTriangle_evalFamily :
    cutTriangle d C ((evalFamily d (Functor.uncurry.obj C)).app _ φ) T =
      ((C.obj (1 : ℕ)).map (relabelLow ⦋2⦌).op).app _
        ((coherentNat.evalAt (lowIndex.obj cutIndex) T).app _ φ) := by
  rw [cutTriangle, evalFamily_snd]
  refine congrArg _ ?_
  rw [← NatTrans.comp_app_apply]
  exact congrArg (fun g : coherentNat F _ ⟶ _ ↦ g.app _ φ)
    (coherentNat.reindex_evalAt lowIndex F _ cutIndex T)

/-- The cells of a theory as the cells of its diagram. -/
def theoryCells : (C.obj (1 : ℕ)).cells 1 ⟶ diagramCells (Functor.uncurry.obj C) :=
  cellsMap 1 ((Functor.currying.unitIso.hom.app C).app (1 : ℕ))

/-- The cells of a theory are levelwise equivalent to those of its cobar construction. -/
theorem isWeakEquivalence_theoryCells (a b : SimplexCategoryᵒᵖ) :
    HigherCat.IsWeakEquivalence
      (((theoryCells C ≫ unitCells (Functor.uncurry.obj C)).app a).app b) :=
  (isWeakEquivalence_of_isIso (𝟙 _)).comp ((Bridge.isWeakEquivalence_iff _).1
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ _))

/-- The levels with the first entry apart in the cells of the diagram of a theory. -/
abbrev cutCells (a : SimplexCategoryᵒᵖ) :
    (pairLevels (C.obj (1 : ℕ))).obj a ⟶ (diagramCells (Functor.uncurry.obj C)).obj a :=
  (pairLevelsCells (C.obj (1 : ℕ))).hom.app a ≫ (theoryCells C).app a

/-- Relabellings, read in the cells, are the maps of the diagram. -/
theorem relabel_comp_cutCells {m : Fin 2 → SimplexCategory} (a b : SimplexCategory)
    (r : (consFunctor 1).obj (a, fun _ ↦ b) ⟶ m)
    (H : (((1 : ℕ), op m) : Index 2) ⟶ Index.mk 1 ((cellIndexFunctor 1 2).obj (a, b)))
    (h₁ : H.1 = 𝟙 _) (h₂ : ∀ i, ((cellLevel a b).hom ≫ r) i = H.2.unop i) :
    (C.obj (1 : ℕ)).map r.op ≫ (cutCells C (op a)).app (op b) =
      (Functor.uncurry.obj C).map H := by
  obtain ⟨g, f⟩ := H
  obtain rfl : g = 𝟙 _ := h₁
  refine Eq.trans ?_ (uncurry_map_obj C f _).symm
  refine Eq.trans ?_ (congrArg (fun t ↦ (C.obj (1 : ℕ)).map t)
    (Quiver.Hom.unop_inj (funext h₂) : ((cellLevel a b).hom ≫ r).op = f))
  have e : ((theoryCells C).app (op a)).app (op b) = 𝟙 _ := rfl
  refine (congrArg (fun g ↦ (C.obj (1 : ℕ)).map r.op ≫
    ((C.obj (1 : ℕ)).map (cellLevel a b).hom.op ≫ g)) e).trans ?_
  exact (congrArg ((C.obj (1 : ℕ)).map r.op ≫ ·) (Category.comp_id _)).trans
    ((C.obj (1 : ℕ)).map_comp r.op (cellLevel a b).hom.op).symm

/-- The arrow of a path of 1-morphisms, read in the cells. -/
theorem map_cutCells_pathHoArrow
    (γ : Δ[1] ⟶ (Functor.uncurry.obj C).obj (lowIndex.obj ((1 : ℕ), op fun _ ↦ ⦋1⦌))) :
    (pathHoArrow (pairLevels (C.obj (1 : ℕ)) _⦋1⦌)
        (γ ≫ (C.obj (1 : ℕ)).map (relabelLow ⦋1⦌).op)).map (cutCells C (op ⦋1⦌)) =
      (pathArrow (γ ≫ (Functor.uncurry.obj C).map edgeIndexHom)).map
        (constMap (diagramCells (Functor.uncurry.obj C) _⦋1⦌)) := by
  rw [pathHoArrow_eq, HoArrow.map_map, ← constMap_naturality, ← HoArrow.map_map, pathArrow_map]
  refine congrArg (fun g : (Δ[1] : SSet.{0}) ⟶ (diagramCells (Functor.uncurry.obj C) _⦋1⦌) _⦋0⦌ ↦
    (pathArrow g).map (constMap (diagramCells (Functor.uncurry.obj C) _⦋1⦌))) ?_
  refine (Category.assoc _ _ _).trans (congrArg (γ ≫ ·) ?_)
  exact relabel_comp_cutCells C ⦋1⦌ ⦋0⦌ (relabelLow ⦋1⦌) edgeIndexHom rfl
    (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

/-- The 2-morphism of a disc, read in the cells. -/
theorem map_cutCells_discArrow :
    (discArrow d C ((evalFamily d (Functor.uncurry.obj C)).app _ φ) k).map (cutCells C (op ⦋1⦌)) =
      boxArrow φ boxIndexHom ((d.app discIndex).app _ k) := by
  rw [discArrow_evalFamily]
  refine (HoArrow.map_ofEdge _ _).trans ?_
  refine congrArg (HoArrow.ofEdge (X := diagramCells (Functor.uncurry.obj C) _⦋1⦌)) ?_
  refine (NatTrans.comp_app_apply _ _ _ _).symm.trans ?_
  exact congrArg (fun g : (Functor.uncurry.obj C).obj cellTop ⟶
      (diagramCells (Functor.uncurry.obj C) _⦋1⦌) _⦋1⦌ ↦ g.app _
        ((coherentNat.evalAt cellTop ((d.app discIndex).app _ k)).app _ φ))
    (relabel_comp_cutCells C ⦋1⦌ ⦋1⦌ (relabelHigh ⦋1⦌) boxIndexHom rfl
      (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

/-- The triangle of a cut, read in the cells. -/
theorem map_cutCells_cutTriangle :
    ((cutCells C (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
        (cutTriangle d C ((evalFamily d (Functor.uncurry.obj C)).app _ φ) T) =
      ((Functor.uncurry.obj C).map topIndexHom).app _
        ((coherentNat.evalAt (lowIndex.obj cutIndex) T).app _ φ) := by
  rw [cutTriangle_evalFamily]
  refine (NatTrans.comp_app_apply _ _ _ _).symm.trans ?_
  exact congrArg (fun g : (Functor.uncurry.obj C).obj (lowIndex.obj cutIndex) ⟶
      (diagramCells (Functor.uncurry.obj C) _⦋2⦌) _⦋0⦌ ↦ g.app _
        ((coherentNat.evalAt (lowIndex.obj cutIndex) T).app _ φ))
    (relabel_comp_cutCells C ⦋2⦌ ⦋0⦌ (relabelLow ⦋2⦌) topIndexHom rfl
      (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

/-- The end of the arrow of a point of a path space. -/
theorem pathEnd_pathMap {Z : SSet.{0}} (p : (pathSpace Z) _⦋0⦌) (i : Fin 2) :
    SSet.yonedaEquiv (intervalVertex i ≫ pathMap p) = (pathSpace.ev Z i).app _ p := by
  refine Eq.symm ?_
  rw [← pathSpace.ofHom_ev, pathSpace.ofHom]
  unfold pathMap
  rw [← Category.assoc (CartesianMonoidalCategory.fst _ _) (CartesianMonoidalCategory.lift _ _),
    show CartesianMonoidalCategory.fst Δ[1] Δ[0] ≫ CartesianMonoidalCategory.lift (𝟙 Δ[1])
      (SSet.stdSimplex.isTerminalObj₀.from Δ[1]) = 𝟙 _ from
      CartesianMonoidalCategory.hom_ext _ _ (by simp)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _),
    Category.id_comp, MonoidalClosed.curry_uncurry, SSet.yonedaEquiv_comp]
  rfl

/-- The path from the source of a disc, as the path of a map of pairs. -/
theorem discSourcePath_eq (y : (discLifts d (Functor.uncurry.obj C)) _⦋0⦌) :
    discSourcePath d C y k = pathHoArrow _ (pathMap ((discPaths d C k).app _ y)) := by
  rw [discPaths, NatTrans.comp_app_apply, NatTrans.comp_app_apply]
  exact congrArg (pathHoArrow _) (pathMap_map _ _).symm

/-- The path of a cut, as the path of a map of pairs. -/
theorem cutPath_eq (y : (discLifts d (Functor.uncurry.obj C)) _⦋0⦌) :
    cutPath d C y T = pathHoArrow _ (pathMap ((cutPaths d C T).app _ y)) := by
  rw [cutPaths, NatTrans.comp_app_apply, NatTrans.comp_app_apply]
  exact congrArg (pathHoArrow _) (pathMap_map _ _).symm

/-- The source of the 2-morphism of a disc. -/
theorem src_discArrow (y : (discLifts d (Functor.uncurry.obj C)) _⦋0⦌) :
    (discArrow d C y k).src =
      ((pairLevels (C.obj (1 : ℕ)) _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app _
        ((discValue d C k).app _ y) := by
  rw [discArrow, discValue, NatTrans.comp_app_apply]
  rfl

/-- A disc and a cut of its boundary have the composites of the counit condition. -/
theorem exists_composites (hX : ∀ a, IsSegalSpace ((pairLevels (C.obj (1 : ℕ))).obj a))
    (hT : (F.map (lowIndex.map cutToArrow)).app _ T =
      ((familyFace d 0).app ⟨(1, none), Or.inl rfl⟩).app _ k)
    (y : (discLifts d (Functor.uncurry.obj C)) _⦋0⦌) :
    ∃ v u : HoArrow (pairLevels (C.obj (1 : ℕ)) _⦋1⦌),
      HoArrow.IsComposite u (discSourcePath d C y k) (cutPath d C y T) ∧
        HoArrow.IsComposite u (discArrow d C y k) v := by
  rw [discSourcePath_eq, cutPath_eq]
  obtain ⟨u, hu⟩ := exists_right_quotient (hX (op ⦋1⦌))
    (f := pathHoArrow _ (pathMap ((discPaths d C k).app _ y)))
    (w := pathHoArrow _ (pathMap ((cutPaths d C T).app _ y))) (isIso_pathHoArrow (hX _) _)
    ((pathEnd_pathMap _ 1).trans (((NatTrans.comp_app_apply _ _ _ _).symm.trans
      (congrArg (fun g : discLifts d _ ⟶ _ ↦ g.app _ y) (cutPaths_ev_one d C T k hT).symm)).trans
      ((NatTrans.comp_app_apply _ _ _ _).trans (pathEnd_pathMap _ 1).symm)))
  have h₀ := (NatTrans.comp_app_apply (discPaths d C k) _ (op ⦋0⦌) y).symm.trans
    ((congrArg (fun g : discLifts d _ ⟶ _ ↦ g.app _ y) (discPaths_ev_zero d C k)).trans
      (NatTrans.comp_app_apply _ _ _ _))
  have e : (discArrow d C y k).src = (pathHoArrow (pairLevels (C.obj (1 : ℕ)) _⦋1⦌)
      (pathMap ((discPaths d C k).app _ y))).src :=
    (src_discArrow d C k y).trans ((pathEnd_pathMap _ 0).trans h₀).symm
  obtain ⟨v, hv⟩ := IsSegalSpace.exists_composite (hX (op ⦋1⦌)) (f := u) (g := discArrow d C y k)
    (hu.endpoints.1.trans e.symm)
  exact ⟨v, u, hu, hv⟩

/-- The composites of the counit condition start at the long edge of the triangle. -/
theorem src_eq_of_composites (y : (discLifts d (Functor.uncurry.obj C)) _⦋0⦌)
    {u v : HoArrow (pairLevels (C.obj (1 : ℕ)) _⦋1⦌)}
    (hu : HoArrow.IsComposite u (discSourcePath d C y k) (cutPath d C y T))
    (hv : HoArrow.IsComposite u (discArrow d C y k) v) :
    v.src = (((pairLevels (C.obj (1 : ℕ))).δ 1).app (op ⦋0⦌)).app _ (cutTriangle d C y T) := by
  have h₀ := (NatTrans.comp_app_apply (cutPaths d C T) _ (op ⦋0⦌) y).symm.trans
    ((congrArg (fun g : discLifts d _ ⟶ _ ↦ g.app _ y) (cutPaths_ev_zero d C T)).trans
      (NatTrans.comp_app_apply _ _ _ _))
  have h₁ : (cutValues d C T).app _ y = cutTriangle d C y T := by
    rw [cutValues, NatTrans.comp_app_apply]
    rfl
  have h₂ : (cutPath d C y T).src = _ :=
    (congrArg HoArrow.src (cutPath_eq d C T y)).trans ((pathEnd_pathMap _ 0).trans h₀)
  rw [← h₁]
  exact (hv.endpoints.2.1.trans hu.endpoints.2.1.symm).trans h₂

/-- Long edges of triangles, read in the cells. -/
theorem map_δ_pairLevelsCells {X : NUpleSimplicialSpace.{0} 2}
    (t : ((pairLevels X _⦋2⦌) _⦋0⦌) _⦋0⦌) :
    ((((pairLevelsCells X).hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
        ((((pairLevels X).δ 1).app (op ⦋0⦌)).app _ t)) =
      (((X.cells 1).δ 1).app (op ⦋0⦌)).app _ (mapPoint (pairLevelsCells X).hom t) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    ((pairLevelsCells X).hom.naturality (SimplexCategory.δ (1 : Fin 3)).op) (op ⦋0⦌)) (op ⦋0⦌)) t

/-- The face of a family at a height is the family there. -/
theorem familyFace_app (j : Fin 2) (w : UnitalArrowShape) :
    (familyFace d j).app w = d.app (some j, w) :=
  (congrArg (d.app (some j, w) ≫ ·) (F.map_id _)).trans (Category.comp_id _)

/-- The value in the cobar construction at an index is natural. -/
theorem map_modelPoint {j j' : Local.Index 2} (H : j ⟶ j') (x : (F.obj j) _⦋0⦌) :
    ((Canon.InjectiveReplacement.obj (Functor.uncurry.obj C)).map H).app _ (modelPoint φ j x) =
      modelPoint φ j' ((F.map H).app _ x) :=
  map_app_idSimplex _ H x

/-- **Values in the cobar construction carry counits exactly at counit cuts.** -/
theorem isCounitSquare_modelPoint_iff_isCounitCut (hC : IsSymmetricMonoidalComplete C)
    (hT : (F.map (lowIndex.map cutToArrow)).app _ T =
      ((familyFace d 0).app ⟨(1, none), Or.inl rfl⟩).app _ k) :
    CobordismGeneral.Values.IsCounitSquare (Y := diagramCells (Local.model C))
        (isSegalSpace_cells_row (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ))
        (isSegalSpace_cells_column (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ))
        (modelPoint φ boxIndex ((F.map boxIndexHom).app _ ((d.app discIndex).app _ k)))
        (modelPoint φ topIndex ((F.map topIndexHom).app _ T)) ↔
      IsCounitCut d C ((evalFamily d (Functor.uncurry.obj C)).app _ φ) k T := by
  let y := (evalFamily d (Functor.uncurry.obj C)).app _ φ
  have hW := Local.isSymmetricMonoidalComplete_curry_model hC
  have H := Noncompact.hasCompleteCells hC (1 : ℕ)
  have hX := isSegalSpace_pairLevels H
  have hZ := (Local.isTarget_of_isSymmetricMonoidalComplete hC).kan
  have h : (F.map discEdge).app _ ((d.app discIndex).app _ k) =
      (F.map (lowIndex.map cutToArrow)).app _ T := by
    refine Eq.trans ?_ hT.symm
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (d.naturality (Prod.mkHom
      (WidePushoutShape.Hom.init 0) (𝟙 _) : discIndex ⟶ discSource)) (op ⦋0⦌)) k).symm.trans ?_
    rw [familyFace_app]
    rfl
  rw [← map_modelPoint C φ boxIndexHom, ← map_modelPoint C φ topIndexHom]
  have key : ∀ {u v : HoArrow (pairLevels (C.obj (1 : ℕ)) _⦋1⦌)},
      HoArrow.IsComposite u (discSourcePath d C y k) (cutPath d C y T) →
      HoArrow.IsComposite u (discArrow d C y k) v →
      (CobordismGeneral.Values.IsCounitSquare (isSegalSpace_cells_row hW (1 : ℕ))
          (isSegalSpace_cells_column hW (1 : ℕ))
          (((Local.model C).map boxIndexHom).app _
            (modelPoint φ cellTop ((d.app discIndex).app _ k)))
          (((Local.model C).map topIndexHom).app _ (modelPoint φ (lowIndex.obj cutIndex) T)) ↔
        IsCounitUpTo (C.obj (1 : ℕ)) (cutTriangle d C y T) v) := fun {u v} hu hv ↦ by
    have hu' := hu.map (cutCells C (op ⦋1⦌))
    have hv' := hv.map (cutCells C (op ⦋1⦌))
    rw [discSourcePath_evalFamily, cutPath_evalFamily, map_cutCells_pathHoArrow,
      map_cutCells_pathHoArrow] at hu'
    rw [map_cutCells_discArrow] at hv'
    refine (isCounitSquare_modelPoint_iff_class φ boxIndexHom topIndexHom edgeIndexHom hZ hW
      boxIndexHom_comp_lowerArrow topIndexHom_comp_longArrow h hu' hv').trans ?_
    refine Iff.trans ?_ (Noncompact.isCounitUpTo_iff H).symm
    refine Iff.trans (Eq.to_iff ?_) (Noncompact.isCounitClass_map_iff
      (ψ := theoryCells C ≫ unitCells (Functor.uncurry.obj C))
      (hrows' := isSegalSpace_cells_row hW (1 : ℕ))
      (hcols' := isSegalSpace_cells_column hW (1 : ℕ))
      (isWeakEquivalence_theoryCells C) ?_)
    · rw [← map_cutCells_cutTriangle d, HoArrow.map_map, HoArrow.map_map]
      rfl
    · rw [HoArrow.src_map, src_eq_of_composites d C k T y hu hv]
      exact map_δ_pairLevelsCells _
  constructor
  · intro hs
    obtain ⟨v, u, hu, hv⟩ := exists_composites d C k T hX hT y
    exact ⟨v, u, hu, hv, (key hu hv).1 hs⟩
  · rintro ⟨v, u, hu, hv, h⟩
    exact (key hu hv).2 h

end CobordismProgram.Oriented
