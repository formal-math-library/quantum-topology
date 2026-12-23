/-
Strict values of a lifted theory of curves in the cells of the target with the unit adjoined.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.StrictLift
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.HeadedTail
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.JoinRestrict
import Canon.Lemmas.HigherCat.Suspension
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Classes

/-!
# Strict values with first vertex at the unit

The cells of the décalage map naturally to the cells of the replacement of `C` with a first vertex
adjoined whose column is exactly the unit, the outer face staying in its component of natural
maps. Hence a theory of curves lifted to the undercategory has values there, natural on the nose
in the rectangles, with outer faces in the component of the rows of the theory.

## Main definitions

* `FusionFieldTheory.CircleValue.headRestrict`, `tailRestrict`: the new column and the outer face.
* `FusionFieldTheory.CircleValue.unitVertices`: the unit in the first columns.
* `FusionFieldTheory.CircleValue.IsShiftedUpToPath`: agreeing with the shifted cell up to a path.
* `FusionFieldTheory.CircleValue.toHeadFibre`: the décalage in the homotopy fibres of the head.
* `FusionFieldTheory.CircleValue.IsHeadedUpToPath`: agreeing with it there up to a path.
* `FusionFieldTheory.CircleValue.IsHeadedByPath`: agreeing with it there naturally up to a path.
* `FusionFieldTheory.CircleValue.rowTrack`: the rows of strict values over the rectangles.

## Main results

* `FusionFieldTheory.CircleValue.exists_headedCells`: cells with first vertex at the unit.
* `FusionFieldTheory.CircleValue.exists_strictTail`: homotopic values with exact outer faces.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HomotopicalAlgebra HigherBord Canon.Bordism CobordismLow
open scoped SSet.modelCategoryQuillen
open CobordismLow.Local (Index IsTarget model)
open CobordismLow.Slices (forgetLast)
open CobordismGeneral.Assembly (framesPoint)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels colLevels shiftHead shiftTail cellsAt
  cellsMap decalage decalageLeg unitLeg unitColumn proj rowCells constantColumns baseUnit
  joinIndex joinRight joinRestrict modelMap rowCollapse)

noncomputable section

namespace FusionFieldTheory.CircleValue

/-- The column of the new first vertex. -/
abbrev headRestrict (M : Local.Diagram 2) :
    onLevels shiftLevels ⋙ M ⟶ onLevels colLevels ⋙ M :=
  Functor.whiskerRight (NatTrans.prod (𝟙 (𝟭 SegalGamma)) (NatTrans.op shiftHead)) M

/-- The outer face. -/
abbrev tailRestrict (M : Local.Diagram 2) : onLevels shiftLevels ⋙ M ⟶ M :=
  Functor.whiskerRight (NatTrans.prod (𝟙 (𝟭 SegalGamma)) (NatTrans.op shiftTail)) M

/-- The map of a diagram to the point. -/
def pointFrom (X : Local.Diagram 2) : X ⟶ (Functor.const _).obj (𝟙_ SSet.{0}) where
  app _ := toUnit _
  naturality _ _ _ := toUnit_unique _ _

/-- Maps to the point agree. -/
theorem pointFrom_unique {X : Local.Diagram 2} (f : X ⟶ (Functor.const _).obj (𝟙_ SSet.{0})) :
    f = pointFrom X :=
  NatTrans.ext (funext fun _ ↦ toUnit_unique _ _)

/-- Shifted cells with a given first column extend along trivial cofibrations. -/
theorem exists_extension_headRestrict {M : Local.Diagram 2} (hM : Canon.IsInjectivelyFibrant M)
    (z : (Functor.const (Index 2)).obj (𝟙_ SSet.{0}) ⟶ onLevels colLevels ⋙ M)
    {P Q : Local.Diagram 2} (i : P ⟶ Q) [Mono i] (hi : Canon.IsLevelwiseWeakEquivalence i)
    (u : P ⟶ onLevels shiftLevels ⋙ M) (hu : u ≫ headRestrict M = pointFrom P ≫ z) :
    ∃ w : Q ⟶ onLevels shiftLevels ⋙ M,
      i ≫ w = u ∧ w ≫ headRestrict M = pointFrom Q ≫ z := by
  obtain ⟨w, hw, hwh⟩ := Codiagonal.exists_headed_extension hM z i hi u
    fun d ↦ congrArg (fun t ↦ NatTrans.app t d) hu
  exact ⟨w, hw, NatTrans.ext (funext hwh)⟩

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

variable (C) in
/-- A point of the unit in the first columns of the replacement. -/
def unitVertices (p : ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌) :
    (Functor.const (Index 2)).obj (𝟙_ SSet.{0}) ⟶ onLevels colLevels ⋙ model C :=
  (Functor.const _).map (SSet.const p) ≫ unitColumn C ≫
    Functor.whiskerLeft (onLevels colLevels) (Canon.InjectiveReplacement.unit _)

/-- Maps into a fibrant diagram which agree up to a path on a weakly equivalent part agree up to
a path. -/
theorem π₀_mk_ofHom_eq_of_comp {J : Type} [SmallCategory J] {X X' Y : J ⥤ SSet.{0}} (i : X ⟶ X')
    (hi : Canon.IsLevelwiseWeakEquivalence i) (hY : Canon.IsInjectivelyFibrant Y) {a b : X' ⟶ Y}
    (h : SSet.π₀.mk (Canon.mapSpace.ofHom (i ≫ a)) = SSet.π₀.mk (Canon.mapSpace.ofHom (i ≫ b))) :
    SSet.π₀.mk (Canon.mapSpace.ofHom a) = SSet.π₀.mk (Canon.mapSpace.ofHom b) := by
  refine ((Bridge.isWeakEquivalence_iff _).1
    (Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise hi hY)).bijective_mapπ₀.1 ?_
  rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk, Canon.mapSpace.precomp_ofHom, Canon.mapSpace.precomp_ofHom]

/-- The vertices of the unit form a contractible space. -/
theorem isWeakEquivalence_unitPoint (hC : IsTarget C)
    (p : ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌) :
    HigherCat.IsWeakEquivalence
      (SSet.const p : 𝟙_ SSet.{0} ⟶ (C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) := by
  let P := fun _ : Fin 0 ↦ (C.obj (1 : ℕ)).obj (op Codiagonal.pointIndex)
  have : IsIso (Limits.Pi.lift fun β : Fin 0 ↦ β.elim0 : 𝟙_ SSet.{0} ⟶ ∏ᶜ P) :=
    ⟨toUnit _, toUnit_unique _ _,
      Limits.Pi.hom_ext _ _ fun β ↦ β.elim0⟩
  refine HigherCat.IsWeakEquivalence.of_comp_right (hC.special 0 (op Codiagonal.pointIndex)) ?_
  convert (Bridge.isWeakEquivalence_iff _).1 (Canon.IsWeakEquivalence.of_isIso
    (Limits.Pi.lift fun β : Fin 0 ↦ β.elim0 : 𝟙_ SSet.{0} ⟶ ∏ᶜ P)) using 1
  exact Limits.Pi.hom_ext _ _ fun β ↦ β.elim0

/-- The new first columns restrict by Kan fibrations. -/
theorem fibration_headRestrict (hC : IsTarget C) (d : Index 2) :
    Fibration ((headRestrict (model C)).app d) := by
  let f := (NatTrans.prod (𝟙 (𝟭 SegalGamma)) (NatTrans.op shiftHead) :
    onLevels shiftLevels ⟶ onLevels colLevels).app d
  let s : (onLevels colLevels).obj d ⟶ (onLevels shiftLevels).obj d :=
    (𝟙 d.1, Quiver.Hom.op fun i ↦ match i with
      | 0 => SimplexCategory.isTerminalZero.from _
      | 1 => 𝟙 (d.2.unop 1))
  have hs : s ≫ f = 𝟙 _ := Prod.ext (Category.id_comp _) (Quiver.Hom.unop_inj (funext fun i ↦ by
    fin_cases i
    · exact SimplexCategory.isTerminalZero.hom_ext _ _
    · exact Category.id_comp (𝟙 (d.2.unop 1))))
  have hM : Canon.IsInjectivelyFibrant (model C) :=
    Canon.InjectiveReplacement.isInjectivelyFibrant fun x ↦ hC.kan x
  have : IsSplitMono (Canon.mapSpace.corepMap f) :=
    ⟨⟨⟨Canon.mapSpace.corepMap s, by
      ext e l w
      exact (Category.assoc s f _).symm.trans
        ((congrArg (· ≫ _) hs).trans (Category.id_comp _))⟩⟩⟩
  have := Canon.mapSpace.fibration_precomp (Canon.mapSpace.corepMap f) hM
  have e : (model C).map f = (Canon.mapSpace.evalCorep _ (model C)).inv ≫
      Canon.mapSpace.precomp (Canon.mapSpace.corepMap f) (model C) ≫
        (Canon.mapSpace.evalCorep _ (model C)).hom := by
    rw [Canon.mapSpace.precomp_corepMap, Iso.inv_hom_id_assoc]
  change Fibration ((model C).map f)
  rw [e]
  infer_instance

/-- A map out of the replacement of the décalage is the shifted cell on the décalage itself, up to
a path in the replacement of the shifted cells, so naturally in the indices. -/
def IsShiftedUpToPath (g : model (decalage C) ⟶ onLevels shiftLevels ⋙ model C) : Prop :=
  SSet.π₀.mk (Canon.mapSpace.ofHom ((Canon.InjectiveReplacement.unit _ ≫ g) ≫
      Canon.InjectiveReplacement.unit (onLevels shiftLevels ⋙ model C))) =
    SSet.π₀.mk (Canon.mapSpace.ofHom ((decalageShift C ≫
      Functor.whiskerLeft (onLevels shiftLevels) (Canon.InjectiveReplacement.unit _)) ≫
        Canon.InjectiveReplacement.unit (onLevels shiftLevels ⋙ model C)))

variable (C) in
/-- The homotopy fibre of the new first columns over the unit. -/
abbrev headFibre (d : Index 2) : SSet.{0} :=
  hoPullback ((headRestrict (model C)).app d)
    ((unitColumn C ≫ Functor.whiskerLeft (onLevels colLevels)
      (Canon.InjectiveReplacement.unit _)).app d)

variable (C) in
/-- The décalage in the homotopy fibres of the new first columns over the unit. -/
def toHeadFibre (d : Index 2) : (Functor.uncurry.obj (decalage C)).obj d ⟶ headFibre C d :=
  hoPullback.map (f := (decalageLeg C).app d) (g := (unitLeg C).app d)
    ((Canon.InjectiveReplacement.unit (Functor.uncurry.obj C)).app ((onLevels shiftLevels).obj d))
    (CartesianMonoidalCategory.snd _ _)
    (CartesianMonoidalCategory.snd ((cellsAt C (𝟭 _)).obj d) ((cellsAt C colLevels).obj d) ≫
      (Canon.InjectiveReplacement.unit (Functor.uncurry.obj C)).app ((onLevels colLevels).obj d))
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (lift_snd _ _)).trans
      ((Canon.InjectiveReplacement.unit (Functor.uncurry.obj C)).naturality _)))
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (tensorHom_snd _ _)).trans
      (Category.assoc _ _ _)))

/-- A map out of the replacement of the décalage with first column at the unit is, on the décalage
itself and in the homotopy fibre of the first column, the shifted cell with its path to the unit,
up to homotopy. -/
def IsHeadedUpToPath (p : ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌)
    (g : model (decalage C) ⟶ onLevels shiftLevels ⋙ model C) : Prop :=
  ∀ d (h : (Canon.InjectiveReplacement.unit _ ≫ g).app d ≫ (headRestrict (model C)).app d =
      SSet.const p ≫ (unitColumn C ≫ Functor.whiskerLeft (onLevels colLevels)
        (Canon.InjectiveReplacement.unit _)).app d),
    Canon.IsHomotopic (hoPullback.lift h : _ ⟶ headFibre C d) (toHeadFibre C d)

variable (C) in
/-- The homotopy fibres of the new first columns over the unit, as a diagram. -/
abbrev headFibres : Local.Diagram 2 :=
  hoPullbackFunctor (headRestrict (model C))
    (unitColumn C ≫ Functor.whiskerLeft (onLevels colLevels) (Canon.InjectiveReplacement.unit _))

variable (C) in
/-- The décalage in the homotopy fibres of the new first columns, naturally. -/
def toHeadFibres : Functor.uncurry.obj (decalage C) ⟶ headFibres C :=
  (Functor.currying.counitIso.app (hoPullbackFunctor (decalageLeg C) (unitLeg C))).hom ≫
    hoPullbackFunctor.map
      (Functor.whiskerLeft (onLevels shiftLevels) (Canon.InjectiveReplacement.unit _))
      (CartesianMonoidalCategory.snd _ _)
      (CartesianMonoidalCategory.snd (cellsAt C (𝟭 _)) (cellsAt C colLevels) ≫
        Functor.whiskerLeft (onLevels colLevels) (Canon.InjectiveReplacement.unit _))
      (NatTrans.ext (funext fun _ ↦ ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        (lift_snd _ _))).trans ((Canon.InjectiveReplacement.unit _).naturality _)))
      (NatTrans.ext (funext fun _ ↦ (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (tensorHom_snd _ _)).trans (Category.assoc _ _ _))))

/-- Its value is the décalage in the homotopy fibre. -/
theorem toHeadFibres_app (d : Index 2) : (toHeadFibres C).app d = toHeadFibre C d :=
  Category.id_comp _

/-- Shifted cells with first column at `p` in the homotopy fibres, with constant paths. -/
def liftHeadFibres {X : Local.Diagram 2}
    (p : ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌)
    (u : X ⟶ onLevels shiftLevels ⋙ model C)
    (hu : u ≫ headRestrict (model C) = pointFrom X ≫ unitVertices C p) : X ⟶ headFibres C :=
  hoPullbackFunctor.lift (a := u) (b := pointFrom X ≫ (Functor.const _).map (SSet.const p))
    (hu.trans (Category.assoc _ _ _).symm)

/-- A map out of the replacement of the décalage with first column at the unit is, on the décalage
itself and in the homotopy fibres of the first columns, the shifted cell with its path to the
unit, up to a path in the replacement and so naturally in the indices. -/
def IsHeadedByPath (p : ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌)
    (g : model (decalage C) ⟶ onLevels shiftLevels ⋙ model C) : Prop :=
  ∃ h : (Canon.InjectiveReplacement.unit _ ≫ g) ≫ headRestrict (model C) =
      pointFrom _ ≫ unitVertices C p,
    SSet.π₀.mk (Canon.mapSpace.ofHom
        (liftHeadFibres p _ h ≫ Canon.InjectiveReplacement.unit (headFibres C))) =
      SSet.π₀.mk (Canon.mapSpace.ofHom
        (toHeadFibres C ≫ Canon.InjectiveReplacement.unit (headFibres C)))

/-- The levels of the homotopy fibres of the heads of a target are Kan complexes. -/
theorem kanComplex_headFibres (hC : IsTarget C) (d : Index 2) :
    SSet.KanComplex ((headFibres C).obj d) :=
  have hM : Canon.IsInjectivelyFibrant (model C) :=
    Canon.InjectiveReplacement.isInjectivelyFibrant fun x ↦ hC.kan x
  have : SSet.KanComplex ((onLevels shiftLevels ⋙ model C).obj d) := hM.kanComplex_obj _
  have : SSet.KanComplex ((onLevels colLevels ⋙ model C).obj d) := hM.kanComplex_obj _
  have : SSet.KanComplex (((Functor.const (Index 2)).obj
      ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex))).obj d) :=
    hC.kan (((0 : ℕ) : SegalGamma), op Codiagonal.pointIndex)
  kanComplex_hoPullback _ _

/-- Natural agreement gives agreement at every index. -/
theorem IsHeadedByPath.isHeadedUpToPath (hC : IsTarget C)
    {p : ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌}
    {g : model (decalage C) ⟶ onLevels shiftLevels ⋙ model C} (hg : IsHeadedByPath p g) :
    IsHeadedUpToPath p g := fun d h ↦ by
  obtain ⟨_, hg⟩ := hg
  have hk := kanComplex_headFibres hC
  have hR := Canon.InjectiveReplacement.isInjectivelyFibrant (Y := headFibres C) hk
  obtain ⟨H, h₀, h₁⟩ := Canon.mapSpace.exists_homotopy_of_π₀_eq hR hg
  have := hk d
  have := hR.kanComplex_obj d
  refine (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit (headFibres C)
    d).isHomotopic_of_postcomp ?_
  exact (Canon.IsHomotopic.of_homotopy (H.app d) (h₀ d) (h₁ d)).trans
    (.of_eq (congrArg (· ≫ _) (toHeadFibres_app d)))

/-- The cells with first column exactly at the unit. -/
abbrev strictHeadFibres (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)
    (p : ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌) : Local.Diagram 2 :=
  Limits.pullback (headRestrict (model C)) (unitVertices C p)

variable (C) in
/-- They lie in the homotopy fibres of the first columns, with constant paths. -/
abbrev headIncl (p : ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌) :
    strictHeadFibres C p ⟶ headFibres C :=
  hoPullbackFunctor.lift (a := Limits.pullback.fst _ _)
    (b := Limits.pullback.snd (headRestrict (model C)) (unitVertices C p) ≫
      (Functor.const _).map (SSet.const p))
    (Limits.pullback.condition.trans (Category.assoc _ _ _).symm)

/-- Under them are the cells. -/
theorem headIncl_fst (p : ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌) :
    headIncl C p ≫ hoPullbackFunctor.fst _ _ = Limits.pullback.fst _ _ :=
  have h : Limits.pullback.fst (headRestrict (model C)) (unitVertices C p) ≫
      headRestrict (model C) = (Limits.pullback.snd _ _ ≫
        (Functor.const _).map (SSet.const p)) ≫ unitColumn C ≫
          Functor.whiskerLeft (onLevels colLevels) (Canon.InjectiveReplacement.unit _) :=
    Limits.pullback.condition.trans (Category.assoc _ _ _).symm
  NatTrans.ext (funext fun d ↦ hoPullback.lift_fst (congrArg (fun t ↦ NatTrans.app t d) h))

/-- The cells with first column exactly at the unit embed. -/
theorem mono_headIncl (p : ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌) :
    Mono (headIncl C p) := by
  let z := unitVertices C p
  have : Mono z :=
    have : ∀ d, Mono (z.app d) := fun d ↦
      have : IsSplitMono (z.app d) :=
        ⟨⟨⟨toUnit _, toUnit_unique _ _⟩⟩⟩
      inferInstance
    NatTrans.mono_of_mono_app z
  have : Mono (headIncl C p ≫ hoPullbackFunctor.fst _ _) :=
    (headIncl_fst p).symm ▸ inferInstanceAs (Mono (Limits.pullback.fst _ z))
  exact mono_of_mono _ (hoPullbackFunctor.fst _ _)

/-- The cells with first column exactly at the unit are all cells with first column there up to
homotopy. -/
theorem isLevelwiseWeakEquivalence_headIncl (hC : IsTarget C)
    (p : ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌) :
    Canon.IsLevelwiseWeakEquivalence (headIncl C p) := by
  let M := model C
  have hM : Canon.IsInjectivelyFibrant M :=
    Canon.InjectiveReplacement.isInjectivelyFibrant fun x ↦ hC.kan x
  let f := headRestrict M
  let γ := unitColumn C ≫ Functor.whiskerLeft (onLevels colLevels)
    (Canon.InjectiveReplacement.unit (Functor.uncurry.obj C))
  let z := unitVertices C p
  let a : strictHeadFibres C p ⟶ onLevels shiftLevels ⋙ M := Limits.pullback.fst f z
  let b := Limits.pullback.snd f z ≫ (Functor.const _).map (SSet.const p)
  have hab : a ≫ f = b ≫ γ := Limits.pullback.condition.trans (Category.assoc _ _ _).symm
  have hU := isWeakEquivalence_unitPoint hC p
  intro d
  have := fibration_headRestrict hC d
  have : SSet.KanComplex ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) :=
    hC.kan (((0 : ℕ) : SegalGamma), op Codiagonal.pointIndex)
  have : ∀ x, SSet.KanComplex (M.obj x) := fun x ↦ hM.kanComplex_obj x
  have : SSet.KanComplex ((onLevels shiftLevels ⋙ M).obj d) := hM.kanComplex_obj _
  have : SSet.KanComplex ((onLevels colLevels ⋙ M).obj d) := hM.kanComplex_obj _
  have : SSet.KanComplex (((Functor.const (Index 2)).obj (𝟙_ SSet.{0})).obj d) :=
    inferInstanceAs (SSet.KanComplex (𝟙_ SSet.{0}))
  have : SSet.KanComplex (((Functor.const (Index 2)).obj
      ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex))).obj d) := hC.kan (_, _)
  have sq : IsPullback (a.app d) ((Limits.pullback.snd f z).app d) (f.app d) (z.app d) :=
    (IsPullback.of_hasPullback f z).map ((evaluation _ _).obj d)
  have h₁ := isWeakEquivalence_hoPullback_lift_of_fibration_fst sq
  have h₂ := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (isWeakEquivalence_id _) hU (isWeakEquivalence_id _)
    (f := f.app d) (g := z.app d) (f' := f.app d) (g' := γ.app d)
    ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _)
  refine (Bridge.isWeakEquivalence_iff _).2 ?_
  have e := h₁.comp h₂
  exact (congrArg HigherCat.IsWeakEquivalence ((hoPullback.lift_map _ _ _ _ _ _).trans
    (hoPullback.lift_congr _ (Category.comp_id (a.app d)) rfl))).mp e
/-- **Cells with first vertex at the unit.** The replacement of the décalage maps naturally to the
shifted cells with first column exactly the unit, its outer face in the component of the outer
faces and on the décalage itself the shifted cell with its path to the unit up to homotopy. -/
theorem exists_headedCells (hC : IsTarget C)
    (p : ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌) :
    ∃ g : model (decalage C) ⟶ onLevels shiftLevels ⋙ model C,
      g ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p ∧
        SSet.π₀.mk (Canon.mapSpace.ofHom (g ≫ tailRestrict (model C))) =
          SSet.π₀.mk (Canon.mapSpace.ofHom (modelMap (outerCells C))) ∧
        IsShiftedUpToPath g ∧ IsHeadedByPath p g := by
  let M := model C
  have hM : Canon.IsInjectivelyFibrant M :=
    Canon.InjectiveReplacement.isInjectivelyFibrant fun x ↦ hC.kan x
  let η := Canon.InjectiveReplacement.unit (Functor.uncurry.obj C)
  let f := headRestrict M
  let γ := unitColumn C ≫ Functor.whiskerLeft (onLevels colLevels) η
  let z := unitVertices C p
  let Zs := Limits.pullback f z
  let Zh := hoPullbackFunctor f γ
  let a : Zs ⟶ onLevels shiftLevels ⋙ M := Limits.pullback.fst f z
  let b := Limits.pullback.snd f z ≫ (Functor.const _).map (SSet.const p)
  have hab : a ≫ f = b ≫ γ := Limits.pullback.condition.trans (Category.assoc _ _ _).symm
  let inc : Zs ⟶ Zh := headIncl C p
  have hinc : inc ≫ hoPullbackFunctor.fst f γ = a := headIncl_fst p
  have : Mono inc := mono_headIncl p
  have hincw : Canon.IsLevelwiseWeakEquivalence inc := isLevelwiseWeakEquivalence_headIncl hC p
  obtain ⟨r, hr, hrh⟩ := exists_extension_headRestrict hM z inc hincw a
    (Limits.pullback.condition.trans (congrArg (· ≫ z) (pointFrom_unique _)))
  let η' := Canon.InjectiveReplacement.unit (Functor.uncurry.obj (decalage C))
  let α := Functor.whiskerLeft (onLevels shiftLevels) η
  let γ' := CartesianMonoidalCategory.snd (cellsAt C (𝟭 _)) (cellsAt C colLevels) ≫
    Functor.whiskerLeft (onLevels colLevels) η
  have h₁ : decalageLeg C ≫ γ' = α ≫ f := NatTrans.ext (funext fun d ↦
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (lift_snd _ _))).trans (η.naturality _))
  have h₂ : unitLeg C ≫ γ' = CartesianMonoidalCategory.snd _ _ ≫ γ := NatTrans.ext (funext fun d ↦
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (tensorHom_snd _ _)).trans
      (Category.assoc _ _ _)))
  let m := hoPullbackFunctor.map α (CartesianMonoidalCategory.snd _ _) γ' h₁ h₂
  have hm : m ≫ hoPullbackFunctor.fst f γ = hoPullbackFunctor.fst _ _ ≫ α :=
    NatTrans.ext (funext fun d ↦ hoPullback.map_fst _ _ _ (congrArg (fun t ↦ NatTrans.app t d) h₁)
      (congrArg (fun t ↦ NatTrans.app t d) h₂))
  let wD : Functor.uncurry.obj (decalage C) ⟶ Zh :=
    (Functor.currying.counitIso.app (hoPullbackFunctor (decalageLeg C) (unitLeg C))).hom ≫ m
  have : Mono η' := Canon.InjectiveReplacement.mono_unit _
  have hη' : Canon.IsLevelwiseWeakEquivalence η' :=
    Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _
  obtain ⟨g, hg, hgh⟩ := exists_extension_headRestrict hM z η' hη' (wD ≫ r)
    ((Category.assoc _ _ _).trans ((congrArg (wD ≫ ·) hrh).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ z) (pointFrom_unique _)))))
  have hh : (η' ≫ g) ≫ f = pointFrom _ ≫ z := by
    rw [Category.assoc, hgh, ← Category.assoc, pointFrom_unique (η' ≫ pointFrom _)]
  refine ⟨g, hgh, π₀_mk_ofHom_eq_of_comp η' hη' hM ?_, ?_, hh, ?_⟩
  rotate_left
  · have hd : decalageShift C ≫ α = wD ≫ hoPullbackFunctor.fst f γ :=
      Eq.trans (NatTrans.ext (funext fun d ↦
        congrArg (· ≫ α.app d) (Category.id_comp _).symm)) (Eq.trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hm.symm)) (Category.assoc _ _ _).symm)
    have hR := Canon.InjectiveReplacement.isInjectivelyFibrant
      (Y := onLevels shiftLevels ⋙ M) fun d ↦ hM.kanComplex_obj _
    rw [IsShiftedUpToPath, hg, hd, Category.assoc, Category.assoc]
    refine Canon.mapSpace.π₀_mk_ofHom_comp_left _ (π₀_mk_ofHom_eq_of_comp inc hincw hR ?_)
    rw [← Category.assoc, hr, ← Category.assoc, hinc]
  · let ρ : Zh ⟶ Zs := Limits.pullback.lift r (pointFrom _) hrh
    have hρ : inc ≫ ρ = 𝟙 Zs := Limits.pullback.hom_ext
      ((Category.assoc _ _ _).trans ((congrArg (inc ≫ ·) (Limits.pullback.lift_fst _ _ _)).trans
        (hr.trans (Category.id_comp _).symm)))
      ((pointFrom_unique _).trans (pointFrom_unique _).symm)
    have e : liftHeadFibres p _ hh = wD ≫ ρ ≫ inc := by
      refine Eq.trans (NatTrans.ext (funext fun d ↦ ?_)) (Category.assoc wD ρ inc)
      refine (hoPullback.lift_congr (p' := (wD ≫ ρ).app d ≫ a.app d)
        (q' := (wD ≫ ρ).app d ≫ b.app d) (congrArg (fun t ↦ NatTrans.app t d)
        (hh.trans (Category.assoc _ _ _).symm)) ?_ ?_).trans (hoPullback.comp_lift
        (congrArg (fun t ↦ NatTrans.app t d) hab) ((wD ≫ ρ).app d)).symm
      · exact congrArg (fun t ↦ NatTrans.app t d) (hg.trans ((congrArg (wD ≫ ·)
          (Limits.pullback.lift_fst r (pointFrom _) hrh).symm).trans (Category.assoc _ _ _).symm))
      · exact (congrArg (· ≫ SSet.const p) (toUnit_unique _ _)).trans (Category.assoc _ _ _)
    have hR := Canon.InjectiveReplacement.isInjectivelyFibrant (Y := Zh) (kanComplex_headFibres hC)
    rw [e, Category.assoc]
    refine Canon.mapSpace.π₀_mk_ofHom_comp_left wD (π₀_mk_ofHom_eq_of_comp inc hincw hR ?_)
    rw [← Category.assoc, ← Category.assoc, hρ, Category.id_comp]
  have hout : wD ≫ hoPullbackFunctor.fst f γ ≫ tailRestrict M =
      η' ≫ modelMap (outerCells C) := by
    refine Eq.trans ?_ (Canon.InjectiveReplacement.unit_map _).symm
    refine NatTrans.ext (funext fun d ↦ ?_)
    change (𝟙 (hoPullback ((decalageLeg C).app d) ((unitLeg C).app d)) ≫ m.app d) ≫
      (hoPullbackFunctor.fst f γ).app d ≫ (tailRestrict M).app d = _
    refine (congrArg (· ≫ _) (Category.id_comp _)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (tailRestrict M).app d)
      (congrArg (fun t ↦ NatTrans.app t d) hm)).trans ((Category.assoc _ _ _).trans ?_))
    exact (congrArg (hoPullback.fst _ _ ≫ ·) (η.naturality _).symm).trans
      (Category.assoc _ _ _).symm
  rw [← hout, ← Category.assoc η', hg, Category.assoc]
  refine Canon.mapSpace.π₀_mk_ofHom_comp_left wD (π₀_mk_ofHom_eq_of_comp inc hincw hM ?_)
  rw [← Category.assoc, hr, ← Category.assoc, hinc]

/-- The diagram of the total simplicial space, uncurried. -/
def fromTotal (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :
    Functor.uncurry.obj (Codiagonal.obj D) ⟶ Codiagonal.diagram D :=
  (Functor.currying.counitIso.app (Codiagonal.diagram D)).hom

/-- It undoes `toTotal`. -/
@[reassoc]
theorem toTotal_fromTotal : toTotal C ≫ fromTotal C = 𝟙 _ :=
  Iso.inv_hom_id _

/-- It is natural in the functor. -/
theorem uncurry_map_fromTotal {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (α : D ⟶ C) :
    Functor.uncurry.map (Codiagonal.map α) ≫ fromTotal C =
      fromTotal D ≫ Codiagonal.diagramMap α :=
  Functor.currying.counitIso.hom.naturality (Codiagonal.diagramMap α)

/-- Curves over the rectangles, read at the join of their two sides. -/
abbrev joinCurves : Local.Diagram 2 := joinIndex ⋙ curves

/-- The rows of strict values, over the rectangles. -/
def rowTrack (φ : forgetLast ⋙ curves ⟶ model C) : joinCurves ⟶ model C :=
  Functor.whiskerRight joinRight curves ≫ φ

/-- Restriction to the rectangles extends to the replacement of the total simplicial space. -/
theorem exists_extendRestrict (hC : IsTarget C) :
    ∃ e : joinIndex ⋙ Canon.InjectiveReplacement.obj (Functor.uncurry.obj (Codiagonal.obj C)) ⟶
        model C,
      Functor.whiskerLeft joinIndex
          (Canon.InjectiveReplacement.unit (Functor.uncurry.obj (Codiagonal.obj C))) ≫ e =
        Functor.whiskerLeft joinIndex
            (fromTotal C) ≫ joinRestrict C :=
  Canon.InjectiveReplacement.isInjectivelyFibrant (fun x ↦ hC.kan x) _
    (Canon.mono_whiskerLeft _ (Canon.InjectiveReplacement.mono_unit _))
    (fun _ ↦ Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ _) _

/-- The filled rows of strict values, restricted to the rectangles, are their rows there. -/
theorem rowValue_joinRestrict (φ : forgetLast ⋙ curves ⟶ model C) :
    Functor.whiskerLeft joinIndex (rowValue φ ≫
        (fromTotal C)) ≫ joinRestrict C =
      rowTrack φ := by
  have e : rowValue φ ≫ fromTotal C = toRowLevel ≫ Functor.whiskerLeft rowLevel φ ≫ rowFill C := by
    simp only [rowValue, Category.assoc, toTotal_fromTotal, Category.comp_id]
  rw [e]
  refine NatTrans.ext (funext fun d ↦ ?_)
  change ((𝟙 _ ≫ curves.map _) ≫ φ.app _ ≫ (model C).map _ ≫
    (Local.evalModel C (Codiagonal.planeFunctor.obj (joinIndex.obj d))).inv ≫
      Canon.mapSpace.precomp _ (model C)) ≫ (joinRestrict C).app d =
        curves.map _ ≫ φ.app d
  simp only [Category.id_comp]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (Codiagonal.square_joinRestrict d))).trans
        ((model C).map_comp _ _).symm))).trans
          (φ.naturality _).symm))).trans ?_)
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  rw [Functor.comp_map, ← Functor.map_comp]
  congr 2
  refine Prod.ext ((Category.id_comp _).trans (Category.id_comp _)) (Quiver.Hom.unop_inj ?_)
  funext i
  fin_cases i
  simp
  rfl

/-- Three natural squares carried along one functor give one square. -/
private theorem whiskerLeft_map_comp {A B : Type} [SmallCategory A] [SmallCategory B] (J : A ⥤ B)
    {X X' R R' F F' : B ⥤ SSet.{0}} {T T' : A ⥤ SSet.{0}} {u : X ⟶ R} {u' : X' ⟶ R'}
    {β : X ⟶ X'} {β' : R ⟶ R'} (hu : u ≫ β' = β ≫ u') {t : X ⟶ F} {t' : X' ⟶ F'} {γ : F ⟶ F'}
    (ht : β ≫ t' = t ≫ γ) {j : J ⋙ F ⟶ T} {j' : J ⋙ F' ⟶ T'} {δ : T ⟶ T'}
    (hj : Functor.whiskerLeft J γ ≫ j' = j ≫ δ) {e : J ⋙ R ⟶ T} {e' : J ⋙ R' ⟶ T'}
    (he : Functor.whiskerLeft J u ≫ e = Functor.whiskerLeft J t ≫ j)
    (he' : Functor.whiskerLeft J u' ≫ e' = Functor.whiskerLeft J t' ≫ j') :
    Functor.whiskerLeft J u ≫ Functor.whiskerLeft J β' ≫ e' = Functor.whiskerLeft J u ≫ e ≫ δ := by
  rw [← Category.assoc, ← Functor.whiskerLeft_comp, hu, Functor.whiskerLeft_comp, Category.assoc,
    he', ← Category.assoc, ← Functor.whiskerLeft_comp, ht, Functor.whiskerLeft_comp, Category.assoc,
    hj, ← Category.assoc, ← he, Category.assoc]

/-- Extensions of restriction to the rectangles commute with maps of functors on the elements. -/
theorem unit_map_extend {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (α : D ⟶ C)
    {e : joinIndex ⋙ Canon.InjectiveReplacement.obj (Functor.uncurry.obj (Codiagonal.obj D)) ⟶
      model D}
    (he : Functor.whiskerLeft joinIndex
          (Canon.InjectiveReplacement.unit (Functor.uncurry.obj (Codiagonal.obj D))) ≫ e =
        Functor.whiskerLeft joinIndex
            (fromTotal D) ≫ joinRestrict D)
    {e' : joinIndex ⋙ Canon.InjectiveReplacement.obj (Functor.uncurry.obj (Codiagonal.obj C)) ⟶
      model C}
    (he' : Functor.whiskerLeft joinIndex
          (Canon.InjectiveReplacement.unit (Functor.uncurry.obj (Codiagonal.obj C))) ≫ e' =
        Functor.whiskerLeft joinIndex
            (fromTotal C) ≫ joinRestrict C) :
    Functor.whiskerLeft joinIndex
        (Canon.InjectiveReplacement.unit (Functor.uncurry.obj (Codiagonal.obj D))) ≫
      Functor.whiskerLeft joinIndex
        (Canon.InjectiveReplacement.map (Functor.uncurry.map (Codiagonal.map α))) ≫ e' =
    Functor.whiskerLeft joinIndex
        (Canon.InjectiveReplacement.unit (Functor.uncurry.obj (Codiagonal.obj D))) ≫
      e ≫ modelMap α :=
  whiskerLeft_map_comp joinIndex (Canon.InjectiveReplacement.unit_map _)
    (uncurry_map_fromTotal α) (Codiagonal.diagramMap_joinRestrict α) he he'

/-- Extensions of restriction to the rectangles commute up to a path with maps of functors. -/
theorem π₀_mk_ofHom_map_extend {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hC : IsTarget C)
    (α : D ⟶ C)
    {e : joinIndex ⋙ Canon.InjectiveReplacement.obj (Functor.uncurry.obj (Codiagonal.obj D)) ⟶
      model D}
    (he : Functor.whiskerLeft joinIndex
          (Canon.InjectiveReplacement.unit (Functor.uncurry.obj (Codiagonal.obj D))) ≫ e =
        Functor.whiskerLeft joinIndex
            (fromTotal D) ≫ joinRestrict D)
    {e' : joinIndex ⋙ Canon.InjectiveReplacement.obj (Functor.uncurry.obj (Codiagonal.obj C)) ⟶
      model C}
    (he' : Functor.whiskerLeft joinIndex
          (Canon.InjectiveReplacement.unit (Functor.uncurry.obj (Codiagonal.obj C))) ≫ e' =
        Functor.whiskerLeft joinIndex
            (fromTotal C) ≫ joinRestrict C) :
    SSet.π₀.mk (Canon.mapSpace.ofHom (Functor.whiskerLeft joinIndex
        (Canon.InjectiveReplacement.map (Functor.uncurry.map (Codiagonal.map α))) ≫ e')) =
      SSet.π₀.mk (Canon.mapSpace.ofHom (e ≫ modelMap α)) := by
  refine π₀_mk_ofHom_eq_of_comp (Functor.whiskerLeft joinIndex
    (Canon.InjectiveReplacement.unit (Functor.uncurry.obj (Codiagonal.obj D))))
    (fun _ ↦ Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ _)
    (Canon.InjectiveReplacement.isInjectivelyFibrant fun x ↦ hC.kan x)
    (congrArg (fun t ↦ SSet.π₀.mk (Canon.mapSpace.ofHom t)) ?_)
  exact unit_map_extend α he he'

/-- **Moved outer faces.** Shifted cells with first column at the unit move, keeping the first
column, along any homotopy of their outer faces. -/
theorem exists_movedTail (hC : IsTarget C)
    (p : ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌) {X : Local.Diagram 2}
    (W : X ⟶ onLevels shiftLevels ⋙ model C)
    (hW : W ≫ headRestrict (model C) = pointFrom X ≫ unitVertices C p)
    (K : X ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ model C)
    (hK : ∀ d, SSet.ι₀ ≫ K.app d = (W ≫ tailRestrict (model C)).app d) :
    ∃ (W' : X ⟶ onLevels shiftLevels ⋙ model C)
      (H : X ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ onLevels shiftLevels ⋙ model C),
      W' ≫ headRestrict (model C) = pointFrom X ≫ unitVertices C p ∧
        (∀ d, (W' ≫ tailRestrict (model C)).app d = SSet.ι₁ ≫ K.app d) ∧
        (∀ d, SSet.ι₀ ≫ H.app d = W.app d) ∧ (∀ d, SSet.ι₁ ≫ H.app d = W'.app d) ∧
        H ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p ∧
        H ≫ tailRestrict (model C) = K := by
  let i₀ : X ⟶ X ⋙ tensorRight (Δ[1] : SSet.{0}) := { app _ := SSet.ι₀ }
  let i₁ : X ⟶ X ⋙ tensorRight (Δ[1] : SSet.{0}) := { app _ := SSet.ι₁ }
  have : Mono i₀ :=
    have : ∀ d, Mono (i₀.app d) := fun d ↦
      have : IsSplitMono (i₀.app d) := ⟨⟨⟨fst _ _, SSet.ι₀_fst _⟩⟩⟩
      inferInstance
    NatTrans.mono_of_mono_app i₀
  obtain ⟨H, hH₀, hHh, hHt⟩ := Codiagonal.exists_headed_tail_extension
    (Canon.InjectiveReplacement.isInjectivelyFibrant fun x ↦ hC.kan x) (unitVertices C p) i₀
    (fun _ ↦ (Canon.isWeakEquivalence_ι _).1) W (fun d ↦ congrArg (fun t ↦ NatTrans.app t d) hW)
    K (NatTrans.ext (funext fun d ↦ (hK d).symm))
  have hH : H ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p :=
    NatTrans.ext (funext hHh)
  refine ⟨i₁ ≫ H, H, ?_, fun d ↦ ?_, fun d ↦ congrArg (fun t ↦ NatTrans.app t d) hH₀, fun _ ↦ rfl,
    hH, hHt⟩
  · rw [Category.assoc, hH, ← Category.assoc, pointFrom_unique (i₁ ≫ pointFrom _)]
  · exact (Category.assoc _ _ _).trans
      (congrArg (SSet.ι₁ ≫ ·) (NatTrans.congr_app hHt d))

/-- **Exact outer faces.** Shifted cells with first column at the unit whose outer faces are in the
component of `R` move, keeping the first column, to cells with outer faces exactly `R`. -/
theorem exists_strictTail (hC : IsTarget C)
    (p : ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌) {X : Local.Diagram 2}
    (W : X ⟶ onLevels shiftLevels ⋙ model C)
    (hW : W ≫ headRestrict (model C) = pointFrom X ≫ unitVertices C p) (R : X ⟶ model C)
    (h : SSet.π₀.mk (Canon.mapSpace.ofHom (W ≫ tailRestrict (model C))) =
      SSet.π₀.mk (Canon.mapSpace.ofHom R)) :
    ∃ (W' : X ⟶ onLevels shiftLevels ⋙ model C)
      (H : X ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ onLevels shiftLevels ⋙ model C),
      W' ≫ headRestrict (model C) = pointFrom X ≫ unitVertices C p ∧
        W' ≫ tailRestrict (model C) = R ∧ (∀ d, SSet.ι₀ ≫ H.app d = W.app d) ∧
        (∀ d, SSet.ι₁ ≫ H.app d = W'.app d) ∧
        H ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p := by
  obtain ⟨K, hK₀, hK₁⟩ := Canon.mapSpace.exists_homotopy_of_π₀_eq
    (Canon.InjectiveReplacement.isInjectivelyFibrant fun x ↦ hC.kan x) h
  obtain ⟨W', H, hh, ht, h₀, h₁, hH, -⟩ := exists_movedTail hC p W hW K hK₀
  exact ⟨W', H, hh, NatTrans.ext (funext fun d ↦ (ht d).trans (hK₁ d)), h₀, h₁, hH⟩

end FusionFieldTheory.CircleValue
